/-
The disjoint union of two bordisms.
-/
import Canon.Bordism.Monoidal
import Canon.Bordism.Unoriented.Monoidal

/-!
# Disjoint unions of bordisms

Two bordisms, one from `M` to `N` and one from `M'` to `N'`, have a disjoint union, a bordism from
`M ⊔ M'` to `N ⊔ N'`.  This is the monoidal product of the bordism category.

## Main definitions

* `Published2.Bordism.disjointUnion W W'`: the disjoint union of two oriented bordisms.
* `Published2.UnorientedBordism.disjointUnion W W'`: the same for bordisms without orientation.
-/

noncomputable section

namespace Published2

namespace Bordism

variable {m : ℕ} {M N M' N' : BordismB.ClosedOrientedManifold m}

/-- The **disjoint union** of two oriented bordisms, `W` from `M` to `N` and `W'` from `M'` to `N'`:
the disjoint union of the two oriented manifolds, a bordism from `M ⊔ M'` to `N ⊔ N'`.

See more: kock-frobenius-algebras-2d-tqft-notes p.11 -/
def disjointUnion (W : BordismB M N) (W' : BordismB M' N') : BordismB (M.sum M') (N.sum N') :=
  W.sum W'

end Bordism

namespace UnorientedBordism

variable {m : ℕ} {M N M' N' : Unoriented.BordismB.ClosedManifold m}

/-- The **disjoint union** of two bordisms without orientation, `W` from `M` to `N` and `W'` from
`M'` to `N'`: the disjoint union of the two manifolds, a bordism from `M ⊔ M'` to `N ⊔ N'`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.66 -/
def disjointUnion (W : Unoriented.BordismB M N) (W' : Unoriented.BordismB M' N') :
    Unoriented.BordismB (M.sum M') (N.sum N') :=
  W.sum W'

end UnorientedBordism

end Published2
