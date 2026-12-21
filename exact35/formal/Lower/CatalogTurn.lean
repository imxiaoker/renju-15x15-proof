import Lower.TurnParts
import Lower.Catalog

namespace Renju.Lower.CatalogTurn

abbrev num := Catalog.num
abbrev goal := Catalog.goal
abbrev item := Catalog.item
abbrev jobs := Catalog.jobs

theorem jobs_eq (data : ByteArray) : jobs data = Catalog.jobs data := rfl

end Renju.Lower.CatalogTurn
