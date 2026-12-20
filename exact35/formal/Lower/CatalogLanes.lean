import Lower.LanesParts
import Lower.Catalog

/-! Reuse the existing catalog encoding. Both segmented readers receive
exactly the same jobs, dependency lists and byte ranges. -/
namespace Renju.Lower.CatalogLanes

abbrev num := Catalog.num
abbrev goal := Catalog.goal
abbrev item := Catalog.item
abbrev jobs := Catalog.jobs

theorem jobs_eq (data : ByteArray) : jobs data = Catalog.jobs data := rfl

end Renju.Lower.CatalogLanes
