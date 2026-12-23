import Canon.Surface.Curve

/-!
# Jordan domains

A Jordan domain is a bounded domain of the plane whose boundary is a Jordan curve. By the Jordan
curve theorem each Jordan curve bounds exactly one of them, and by the Schoenflies theorem its
closure is a closed disc.

## Main definitions

* `Published2.PlaneTopology.IsJordanDomain G`: the plane set `G` is a Jordan domain.
-/

namespace Published2.PlaneTopology

/-- A subset `G` of the complex plane is a **Jordan domain** if it is a domain, that is open,
connected and not empty, if it is bounded, and if its boundary is a Jordan curve.

See more: standard textbooks
Convention: only the bounded side of a Jordan curve counts, and no domain of the extended plane that contains the point at infinity. -/
structure IsJordanDomain (G : Set ℂ) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen G
  /-- The set is connected and not empty. -/
  isConnected : IsConnected G
  /-- The set is bounded. -/
  isBounded : Bornology.IsBounded G
  /-- The boundary is a simple closed curve. -/
  isSimpleClosedCurve_frontier : Surface.IsSimpleClosedCurve (frontier G)

end Published2.PlaneTopology
