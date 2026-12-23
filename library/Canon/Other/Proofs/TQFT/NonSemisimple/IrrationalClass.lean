import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedSurface

/-!
# Irrational classes on decorated surfaces

The class of a decorated surface is irrational when none of its values on non-zero homology
classes of the complement of the points is rational modulo two.

## Main definitions

* `Canon.DecoratedSurface.IsIrrational S`.
-/

noncomputable section

namespace Canon.DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

/-- The class of a decorated surface is irrational: its value on every non-zero class of first
homology of the complement of the marked points lies outside `ℚ / 2ℤ`.


-/
def IsIrrational (S : DecoratedSurface r) : Prop :=
  ∀ x : singularHomology 1 S.Punctured, x ≠ 0 → ∀ t : ℚ,
    RelativeCohomologyOne.toHomologyHom S.omega x ≠ QuotientAddGroup.mk (t : ℂ)

end Canon.DecoratedSurface

end
