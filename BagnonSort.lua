--[[
	BagnonSort — сортировка предметов в сумках для Bagnon.

	Планирование ходов основано на движке ElvUI (modules/bags/sort.lua), портированном
	на WoW 1.12.1:
	  1. ScanBags     — читает все слоты в локальные таблицы (ключ = bag*100 + slot).
	  2. Stack + Sort — считают список перемещений "оффлайн", симулируя изменения
	                    состояния через UpdateLocation (реальные предметы не двигаются).
	  3. DoMoves      — исполняет ходы на таймере, по одному, дожидаясь снятия блокировок.

	Исполнение упрощено против ElvUI: каждый ход — обмен двух слотов через 3 захвата
	(Pickup source / Pickup target / Pickup source). Это одинаково корректно для
	перемещения в пустой слот, обмена двух предметов и слияния стаков одинаковых
	предметов (игра сама объединяет стаки при выкладывании на занятый слот).

	Область: только сумки инвентаря (контейнеры 0..4). Спец-сумки (колчаны / сумки для
	душ) из пула сортировки исключаются. Порядок: категория -> подтип -> качество -> имя.
]]

--[[ Локальные ссылки на API/утилиты ]]--
local GetItemInfo              = GetItemInfo
local GetContainerItemInfo     = GetContainerItemInfo
local GetContainerItemLink     = GetContainerItemLink
local GetContainerNumSlots     = GetContainerNumSlots
local PickupContainerItem      = PickupContainerItem
local ContainerIDToInventoryID = ContainerIDToInventoryID
local GetInventoryItemLink     = GetInventoryItemLink
local CursorHasItem            = CursorHasItem
local ClearCursor              = ClearCursor
local GetTime                  = GetTime
local GetAuctionItemClasses    = GetAuctionItemClasses
local GetAuctionItemSubClasses = GetAuctionItemSubClasses

local tinsert  = table.insert
local tremove  = table.remove
local tsort    = table.sort
local getn     = table.getn
local floor    = math.floor
local strfind  = string.find
local ipairs   = ipairs
local pairs    = pairs
local tonumber = tonumber

local function wipe(t)
	for k in pairs(t) do t[k] = nil end
	return t
end

local function Print(msg)
	if DEFAULT_CHAT_FRAME then DEFAULT_CHAT_FRAME:AddMessage(msg) end
end

--[[ Константы и таблицы состояния (sort.lua:36-116) ]]--
local playerBags = {0, 1, 2, 3, 4}
local bankBags   = {-1, 5, 6, 7, 8, 9, 10}   -- основной банк (-1) + купленные банковские сумки

local MAX_MOVE_TIME = 1.25
local WAIT_TIME = 0.05

local bagIDs       = {}
local bagQualities = {}
local bagStacks    = {}
local bagMaxStacks = {}
local bagBound     = {}   -- true, если предмет в слоте привязан (soulbound)
local bagSorted    = {}
local bagLocked    = {}
local initialOrder = {}
local itemTypes    = {}
local itemSubTypes = {}
local moves        = {}
local targetItems  = {}
local targetSlots  = {}
local sourceUsed   = {}

local sortOrderBuilt = false

-- INVTYPE_* -> порядок слота экипировки (sort.lua:89-116)
local inventorySlots = {
	INVTYPE_AMMO = 0,
	INVTYPE_HEAD = 1,
	INVTYPE_NECK = 2,
	INVTYPE_SHOULDER = 3,
	INVTYPE_BODY = 4,
	INVTYPE_CHEST = 5,
	INVTYPE_ROBE = 5,
	INVTYPE_WAIST = 6,
	INVTYPE_LEGS = 7,
	INVTYPE_FEET = 8,
	INVTYPE_WRIST = 9,
	INVTYPE_HAND = 10,
	INVTYPE_FINGER = 11,
	INVTYPE_TRINKET = 12,
	INVTYPE_CLOAK = 13,
	INVTYPE_WEAPON = 14,
	INVTYPE_SHIELD = 15,
	INVTYPE_2HWEAPON = 16,
	INVTYPE_WEAPONMAINHAND = 18,
	INVTYPE_WEAPONOFFHAND = 19,
	INVTYPE_HOLDABLE = 20,
	INVTYPE_RANGED = 21,
	INVTYPE_THROWN = 22,
	INVTYPE_RANGEDRIGHT = 23,
	INVTYPE_RELIC = 24,
	INVTYPE_TABARD = 25,
}

-- Предварительные объявления взаимно-рекурсивных функций
local DoMoves, StartStacking, StopStacking, Run, RunBank

--[[ Кодирование слота (sort.lua:376-382) ]]--
local function EncodeBagSlot(bag, slot)
	return (bag * 100) + slot
end

local function DecodeBagSlot(int)
	local bag = floor(int / 100)
	return bag, int - (bag * 100)
end

--[[ Разбор ID предмета из ссылки (pfUI/aux; sort.lua:364-370) ]]--
local function LinkToID(link)
	if not link then return end
	local _, _, id = strfind(link, "item:(%d+)")
	return id and tonumber(id)
end

local function GetItemID(bag, slot)
	return LinkToID(GetContainerItemLink(bag, slot))
end

--[[ Обход слотов сумок (sort.lua:269-311), без guild-ролей ]]--
local function IterateForwards(bagList, i)
	i = i + 1
	local step = 1
	for _, bag in ipairs(bagList) do
		local slots = GetContainerNumSlots(bag)
		if i > slots + step then
			step = step + slots
		else
			for slot = 1, slots do
				if step == i then
					return i, bag, slot
				end
				step = step + 1
			end
		end
	end
end

local function IterateBackwards(bagList, i)
	i = i + 1
	local step = 1
	for ii = getn(bagList), 1, -1 do
		local bag = bagList[ii]
		local slots = GetContainerNumSlots(bag)
		if i > slots + step then
			step = step + slots
		else
			for slot = slots, 1, -1 do
				if step == i then
					return i, bag, slot
				end
				step = step + 1
			end
		end
	end
end

local function IterateBags(bagList, reverse)
	return (reverse and IterateBackwards or IterateForwards), bagList, 0
end

--[[ Порядок типов/подтипов из окна аукциона (sort.lua:139-147) ]]--
local function BuildSortOrder()
	local classes = { GetAuctionItemClasses() }
	for i, iType in ipairs(classes) do
		itemTypes[iType] = i
		itemSubTypes[iType] = {}
		local subs = { GetAuctionItemSubClasses(i) }
		for ii, isType in ipairs(subs) do
			itemSubTypes[iType][isType] = ii
		end
	end
	sortOrderBuilt = true
end

--[[ Компараторы ]]--

-- Вторичный порядок: уровень предмета (убыв.), затем имя. Цена выкинута (нет ItemPrice).
local function PrimarySort(a, b)
	local aName, _, _, aLvl = GetItemInfo(bagIDs[a])
	local bName, _, _, bLvl = GetItemInfo(bagIDs[b])

	if aLvl ~= bLvl and aLvl and bLvl then
		return aLvl > bLvl
	end

	if aName and bName then
		return aName < bName
	end
end

-- Основной компаратор: категория -> подтип -> качество(убыв.) -> слот экипировки -> ур./имя.
local function DefaultSort(a, b)
	local aID = bagIDs[a]
	local bID = bagIDs[b]

	-- пустые слоты в конец
	if (not aID) or (not bID) then return aID end

	-- привязанные (soulbound) — раньше всех остальных
	local aBound = bagBound[a] and true or false
	local bBound = bagBound[b] and true or false
	if aBound ~= bBound then
		return aBound
	end

	-- одинаковые предметы держим рядом
	if aID == bID then
		local aCount = bagStacks[a]
		local bCount = bagStacks[b]
		if aCount and bCount and aCount == bCount then
			return initialOrder[a] < initialOrder[b]
		elseif aCount and bCount then
			return aCount < bCount
		end
	end

	local _, _, _, _, aType, aSubType, _, aEquipLoc = GetItemInfo(aID)
	local _, _, _, _, bType, bSubType, _, bEquipLoc = GetItemInfo(bID)

	-- 1) категория (класс предмета)
	local aClassId = itemTypes[aType] or 99
	local bClassId = itemTypes[bType] or 99
	if aClassId ~= bClassId then
		return aClassId < bClassId
	end

	-- 2) подтип (подкласс)
	local aSubId = (itemSubTypes[aType] and itemSubTypes[aType][aSubType]) or 99
	local bSubId = (itemSubTypes[bType] and itemSubTypes[bType][bSubType]) or 99
	if aSubId ~= bSubId then
		return aSubId < bSubId
	end

	-- 3) качество по убыванию (эпик выше серого)
	local aRarity = bagQualities[a]
	local bRarity = bagQualities[b]
	if aRarity ~= bRarity and aRarity and bRarity then
		return aRarity > bRarity
	end

	-- 4) слот экипировки (для брони/оружия внутри одного подтипа)
	local aE = inventorySlots[aEquipLoc] or -1
	local bE = inventorySlots[bEquipLoc] or -1
	if aE ~= bE then
		return aE < bE
	end

	-- 5) уровень предмета, затем имя
	return PrimarySort(a, b)
end

--[[ Симуляция состояния при планировании (sort.lua:149-168) ]]--
local function UpdateLocation(from, to)
	if (bagIDs[from] == bagIDs[to]) and bagMaxStacks[to] and (bagStacks[to] < bagMaxStacks[to]) then
		local stackSize = bagMaxStacks[to]
		if (bagStacks[to] + bagStacks[from]) > stackSize then
			bagStacks[from] = bagStacks[from] - (stackSize - bagStacks[to])
			bagStacks[to] = stackSize
		else
			bagStacks[to] = bagStacks[to] + bagStacks[from]
			bagStacks[from] = nil
			bagIDs[from] = nil
			bagQualities[from] = nil
			bagMaxStacks[from] = nil
		end
	else
		bagIDs[from], bagIDs[to] = bagIDs[to], bagIDs[from]
		bagQualities[from], bagQualities[to] = bagQualities[to], bagQualities[from]
		bagStacks[from], bagStacks[to] = bagStacks[to], bagStacks[from]
		bagMaxStacks[from], bagMaxStacks[to] = bagMaxStacks[to], bagMaxStacks[from]
	end
end

local function UpdateSorted(source, destination)
	for i, bs in pairs(bagSorted) do
		if bs == source then
			bagSorted[i] = destination
		elseif bs == destination then
			bagSorted[i] = source
		end
	end
end

local function ShouldMove(source, destination)
	if destination == source then return end
	if not bagIDs[source] then return end
	if bagIDs[source] == bagIDs[destination] and bagStacks[source] == bagStacks[destination] then return end
	return true
end

-- Ход сохраняем в порядке добавления (FIFO): сначала слияния (Stack), затем сортировка (Sort).
local function AddMove(source, destination)
	UpdateLocation(source, destination)
	tinsert(moves, { source, destination })
end

local function IsPartial(_, bag, slot)
	local key = EncodeBagSlot(bag, slot)
	return ((bagMaxStacks[key] or 0) - (bagStacks[key] or 0)) > 0
end

local function DefaultCanMove()
	return true
end

--[[ Определение привязки (soulbound) сканированием тултипа.
     Паттерн ItemRack.lua:484-497 / aux info.lua:274-296 — статус привязки в 1.12
     не отдаётся через GetItemInfo. ITEM_SOULBOUND — локализованный глобал ("Привязано"). ]]--
local scanTip = CreateFrame("GameTooltip", "BagnonSortScanTooltip", nil, "GameTooltipTemplate")

local function IsSoulbound(bag, slot)
	scanTip:SetOwner(UIParent, "ANCHOR_NONE")
	scanTip:SetBagItem(bag, slot)
	for i = 2, 5 do
		local fs = getglobal("BagnonSortScanTooltipTextLeft" .. i)
		local text = fs and fs:GetText()
		if text == ITEM_SOULBOUND then
			return true
		end
	end
	return false
end

--[[ Считывание сумок (sort.lua:406-417).
     Сигнатура 1.12: GetItemInfo -> name,link,quality,iLvl,type,subType,maxStack(#7),equipLoc,texture
     (без minLevel, поэтому maxStack на позиции 7, а не 8, как в TBC). ]]--
local function ScanBags(bags)
	for _, bag, slot in IterateBags(bags) do
		local key = EncodeBagSlot(bag, slot)
		local link = GetContainerItemLink(bag, slot)
		local itemID = LinkToID(link)
		if itemID then
			local _, _, quality, _, _, _, maxStack = GetItemInfo(link)
			local _, count = GetContainerItemInfo(bag, slot)
			bagMaxStacks[key] = maxStack
			bagIDs[key] = itemID
			bagQualities[key] = quality
			bagStacks[key] = count
			bagBound[key] = IsSoulbound(bag, slot)
		end
	end
end

--[[ Фаза A: слияние неполных стаков (sort.lua:460-498) ]]--
local function Stack(sourceBags, targetBags, canMove)
	if not canMove then canMove = DefaultCanMove end

	for _, bag, slot in IterateBags(targetBags) do
		local key = EncodeBagSlot(bag, slot)
		local itemID = bagIDs[key]
		if itemID and bagMaxStacks[key] and (bagStacks[key] ~= bagMaxStacks[key]) then
			targetItems[itemID] = (targetItems[itemID] or 0) + 1
			tinsert(targetSlots, key)
		end
	end

	for _, bag, slot in IterateBags(sourceBags, true) do
		local sourceSlot = EncodeBagSlot(bag, slot)
		local itemID = bagIDs[sourceSlot]
		if itemID and targetItems[itemID] and canMove(itemID, bag, slot) then
			for i = getn(targetSlots), 1, -1 do
				local targetedSlot = targetSlots[i]
				if bagIDs[sourceSlot] and bagIDs[targetedSlot] == itemID and targetedSlot ~= sourceSlot
					and not (bagStacks[targetedSlot] == bagMaxStacks[targetedSlot]) and not sourceUsed[targetedSlot] then

					AddMove(sourceSlot, targetedSlot)
					sourceUsed[sourceSlot] = true

					if bagStacks[targetedSlot] == bagMaxStacks[targetedSlot] then
						targetItems[itemID] = (targetItems[itemID] > 1) and (targetItems[itemID] - 1) or nil
					end
					if (not bagStacks[sourceSlot]) or bagStacks[sourceSlot] == 0 then
						targetItems[itemID] = (targetItems[itemID] and targetItems[itemID] > 1) and (targetItems[itemID] - 1) or nil
						break
					end
					if not targetItems[itemID] then break end
				end
			end
		end
	end

	wipe(targetItems)
	wipe(targetSlots)
	wipe(sourceUsed)
end

--[[ Фаза B: сортировка (sort.lua:520-588), без blacklist ]]--
local function Sort(bags, sorter)
	if not sorter then sorter = DefaultSort end
	if not sortOrderBuilt then BuildSortOrder() end

	for i, bag, slot in IterateBags(bags) do
		local key = EncodeBagSlot(bag, slot)
		initialOrder[key] = i
		tinsert(bagSorted, key)
	end

	tsort(bagSorted, sorter)

	local passNeeded = true
	while passNeeded do
		passNeeded = false
		local i = 1
		for _, bag, slot in IterateBags(bags) do
			local destination = EncodeBagSlot(bag, slot)
			local source = bagSorted[i]

			if ShouldMove(source, destination) then
				if not (bagLocked[source] or bagLocked[destination]) then
					AddMove(source, destination)
					UpdateSorted(source, destination)
					bagLocked[source] = true
					bagLocked[destination] = true
				else
					passNeeded = true
				end
			end
			i = i + 1
		end
		wipe(bagLocked)
	end

	wipe(bagSorted)
	wipe(initialOrder)
end

--[[ Спец-сумки (sort.lua:419-432): колчаны, сумки для душ и т.п. ]]--
local hasItemFamily = (type(GetItemFamily) == "function")

local function IsSpecialtyBag(bagID)
	if bagID <= 0 then return false end   -- рюкзак (0) и основной банк (-1) — не спец-сумки
	local inventorySlot = ContainerIDToInventoryID(bagID)
	if not inventorySlot then return false end
	local link = GetInventoryItemLink("player", inventorySlot)
	if not link then return false end
	local family = GetItemFamily(link)
	return family and family > 0
end

-- Пул сортировки из переданного списка контейнеров, без спец-сумок
-- (если GetItemFamily недоступна — берём все переданные контейнеры).
local function BuildPool(bags)
	local pool = {}
	for _, bag in ipairs(bags) do
		if not (hasItemFamily and IsSpecialtyBag(bag)) then
			tinsert(pool, bag)
		end
	end
	return pool
end

--[[ Исполнение перемещений ]]--

-- Обмен двух слотов через 3 захвата. Корректно для: перемещения в пустой слот,
-- обмена двух разных предметов и слияния стаков одинаковых предметов.
local function PerformMove(move)
	local sBag, sSlot = DecodeBagSlot(move[1])
	local tBag, tSlot = DecodeBagSlot(move[2])

	ClearCursor()
	PickupContainerItem(sBag, sSlot)
	if not CursorHasItem() then
		-- в исходном слоте нечего двигать (состояние изменилось) — пропускаем ход
		ClearCursor()
		return false
	end
	PickupContainerItem(tBag, tSlot)          -- пусто -> кладём; занято -> обмен/слияние
	if CursorHasItem() then
		PickupContainerItem(sBag, sSlot)      -- вытесненный предмет / остаток -> в исходный слот
	end
	if CursorHasItem() then
		ClearCursor()                         -- страховка: не оставляем предмет на курсоре
	end
	return true
end

local current   -- ход, ожидающий подтверждения сервером
local waitStart -- время начала ожидания (снятия блокировок / очистки курсора)

local function SlotsLocked(move)
	local sBag, sSlot = DecodeBagSlot(move[1])
	local tBag, tSlot = DecodeBagSlot(move[2])
	local _, _, sLocked = GetContainerItemInfo(sBag, sSlot)
	local _, _, tLocked = GetContainerItemInfo(tBag, tSlot)
	return sLocked or tLocked
end

-- Возвращает true, если ждём дольше timeout (секунд) с момента начала ожидания.
local function Waited(timeout)
	if not waitStart then waitStart = GetTime() end
	return (GetTime() - waitStart) > timeout
end

DoMoves = function()
	-- курсор занят посторонним предметом — подождём, затем сбросим
	if CursorHasItem() then
		if Waited(MAX_MOVE_TIME) then
			ClearCursor()
			waitStart = nil
		end
		return
	end

	-- ждём, пока сервер применит предыдущий ход (слоты разблокируются)
	if current then
		if SlotsLocked(current) then
			if Waited(MAX_MOVE_TIME * 2) then
				StopStacking(BagnonSort_L.CONFUSED)
			end
			return
		end
		current = nil
		waitStart = nil
	end

	-- следующий ход
	local move = moves[1]
	if not move then
		StopStacking(BagnonSort_L.DONE)
		return
	end

	if SlotsLocked(move) then
		if Waited(MAX_MOVE_TIME * 2) then
			StopStacking(BagnonSort_L.CONFUSED)
		end
		return
	end

	waitStart = nil
	tremove(moves, 1)
	if PerformMove(move) then
		current = move
	end
end

--[[ Таймер-исполнитель (sort.lua:123-133) ]]--
local timer = CreateFrame("Frame")
local t = 0
timer:SetScript("OnUpdate", function()
	t = t + (arg1 or 0)
	if t > WAIT_TIME then
		t = 0
		DoMoves()
	end
end)
timer:Hide()

local sortButtonNames = { "BagnonSortButton", "BanknonSortButton" }

local function SetButtonEnabled(enabled)
	for _, name in ipairs(sortButtonNames) do
		local btn = getglobal(name)
		if btn then
			local fs = btn:GetFontString()
			if enabled then
				btn:Enable()
				if fs then fs:SetTextColor(1, 0.82, 0) end     -- обычный (жёлтый)
			else
				btn:Disable()
				if fs then fs:SetTextColor(0.5, 0.5, 0.5) end   -- серый (недоступна)
			end
		end
	end
end

StartStacking = function()
	wipe(bagMaxStacks)
	wipe(bagStacks)
	wipe(bagIDs)
	wipe(bagQualities)
	wipe(bagBound)

	if getn(moves) > 0 then
		SetButtonEnabled(false)
		waitStart = nil
		current = nil
		t = 0
		timer:Show()
	else
		StopStacking()
	end
end

StopStacking = function(message)
	wipe(moves)
	current = nil
	waitStart = nil
	t = 0
	timer:Hide()
	SetButtonEnabled(true)
	if message then Print(message) end
end

--[[ Точка входа (sort.lua:874-905) ]]--
local function StartSort(bags, requireBank)
	if timer:IsShown() then
		Print(BagnonSort_L.RUNNING)
		return
	end
	if requireBank and not bgn_atBank then   -- предметы банка можно двигать только при открытом банке
		Print(BagnonSort_L.NEED_BANK)
		return
	end

	local pool = BuildPool(bags)

	ScanBags(pool)
	Stack(pool, pool, IsPartial)
	Sort(pool)
	StartStacking()
end

Run = function()
	StartSort(playerBags, false)
end

RunBank = function()
	StartSort(bankBags, true)
end

--[[ Слэш-команда: /bsort — сумки, /bsort bank — банк ]]--
SLASH_BAGNONSORT1 = "/bsort"
SlashCmdList["BAGNONSORT"] = function(msg)
	if msg and string.lower(msg) == "bank" then
		RunBank()
	else
		Run()
	end
end

--[[ Кнопка на окнах Bagnon/Banknon: обёртка глобальной BagnonFrame_Generate
     (паттерн из Bagnon_Core/core/Frame.lua:71-78 и spot/spot.lua).
     Кнопка текстовая, как "Показать сумки" (BagnonShowBags): без графической рамки,
     шрифт GameFontNormal, подсветка при наведении сменой цвета текста. ]]--
local function AttachButton(frame)
	local frameName = frame:GetName()
	local onClick
	if frameName == "Bagnon" then
		onClick = Run
	elseif frameName == "Banknon" then
		onClick = RunBank
	else
		return
	end

	local btnName = frameName .. "SortButton"
	if getglobal(btnName) then return end

	local btn = CreateFrame("Button", btnName, frame)
	btn:SetHeight(32)
	btn:SetWidth(60)

	local fs = btn:CreateFontString(nil, "OVERLAY", "GameFontNormal")
	fs:SetAllPoints(btn)
	fs:SetJustifyH("LEFT")
	btn:SetFontString(fs)
	btn:SetText(BagnonSort_L.BUTTON)

	local anchor = getglobal(frameName .. "ShowBags")
	if anchor then
		btn:SetPoint("BOTTOMLEFT", anchor, "BOTTOMRIGHT", 4, 0)
	else
		btn:SetPoint("BOTTOMLEFT", frame, "BOTTOMLEFT", 88, 0)
	end

	btn:SetScript("OnClick", function() onClick() end)
	btn:SetScript("OnEnter", function()
		if this:IsEnabled() == 1 then
			this:GetFontString():SetTextColor(1, 1, 1)   -- highlight (белый)
		end
		GameTooltip:SetOwner(this, "ANCHOR_LEFT")
		GameTooltip:SetText(BagnonSort_L.TOOLTIP)
		GameTooltip:Show()
	end)
	btn:SetScript("OnLeave", function()
		if this:IsEnabled() == 1 then
			this:GetFontString():SetTextColor(1, 0.82, 0)  -- обычный (жёлтый)
		end
		GameTooltip:Hide()
	end)
end

if type(BagnonFrame_Generate) == "function" then
	local orig_Generate = BagnonFrame_Generate
	BagnonFrame_Generate = function(frame)
		orig_Generate(frame)
		AttachButton(frame)
	end
end
