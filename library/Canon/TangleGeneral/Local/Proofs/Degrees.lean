import Canon.TangleGeneral.Local.Proofs.Diagonal

/-!
# Locality degree by degree

A diagram of spaces is the diagonal of the simplicial diagram of its discrete degrees.  So a map
which is local in each degree is local.

The file adapts `CobordismLow.Structured.Proofs.Local.Degrees` from diagrams with a monoidal
direction to diagrams in `N` directions alone.

## Main results

* `TangleGeneral.Local.isLocal_of_degrees`: locality degree by degree.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ} {X Y : Diagram N}

/-- The degrees of a map of diagrams. -/
def degreesMap (α : X ⟶ Y) : degrees X ⟶ degrees Y where
  app := degreeMap α
  naturality a b f := by
    ext d l x
    exact NatTrans.naturality_apply (α.app d) f x

/-- **Locality degree by degree.** A map which is local in each degree is local. -/
theorem isLocal_of_degrees (α : X ⟶ Y) (h : ∀ a, IsLocal (degreeMap α a)) : IsLocal α :=
  (isLocal_diagonal_map_of_isLocal (degreesMap α) h).of_arrowIso
    (Arrow.isoMk (degreesIso X) (degreesIso Y) (by ext d l x; rfl))

end TangleGeneral.Local
