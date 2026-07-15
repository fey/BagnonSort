--[[
	BagnonSort localization

	enUS is the default and must always be present; ruRU overrides on Russian clients.
	Все пользовательские строки живут здесь, а не в логике.
]]

BagnonSort_L = {
	BUTTON    = "Sort",
	TOOLTIP   = "Sort the items in your bags",
	RUNNING   = "BagnonSort: sorting is already in progress.",
	DONE      = "BagnonSort: done.",
	CONFUSED  = "BagnonSort: could not finish, please try again.",
	NEED_BANK = "BagnonSort: open the bank to sort it.",
}

if GetLocale() == "ruRU" then
	BagnonSort_L.BUTTON    = "Сорт."
	BagnonSort_L.TOOLTIP   = "Отсортировать предметы в сумках"
	BagnonSort_L.RUNNING   = "BagnonSort: сортировка уже выполняется."
	BagnonSort_L.DONE      = "BagnonSort: готово."
	BagnonSort_L.CONFUSED  = "BagnonSort: не удалось разложить, попробуйте ещё раз."
	BagnonSort_L.NEED_BANK = "BagnonSort: откройте банк, чтобы отсортировать."
end
