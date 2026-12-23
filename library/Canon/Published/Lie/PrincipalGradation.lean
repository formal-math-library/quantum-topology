/-
The principal gradation of a split semisimple Lie algebra.
-/
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# The principal gradation

Let `g` be a split semisimple Lie algebra with a splitting Cartan subalgebra `H` and a base of its
roots.  The height of a root is the sum of its coefficients on the simple roots.  The principal
gradation gives `H` the degree `0` and each root vector the height of its root.  It is the
decomposition into the eigenspaces of `ad ρ̌`, where `ρ̌` is half the sum of the positive coroots.

## Main definitions

* `Published.Lie.principalGradation b j`: the component of degree `j` of the principal gradation.
-/

namespace Published.Lie

open LieAlgebra

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H g]

/-- The component of degree `j` of the **principal gradation** of a split semisimple Lie algebra,
for a base `b` of its roots: the sum of the root spaces of the roots of height `j`, or the Cartan
subalgebra if `j = 0`.

See more: frenkel-langlands-loop-groups p.126 -/
noncomputable def principalGradation (b : (IsKilling.rootSystem H).Base) (j : ℤ) : Submodule K g :=
  (⨆ _ : j = 0, H.toSubmodule) ⊔ ⨆ (β : H.root) (_ : b.height β = j),
    (rootSpace H ((IsKilling.rootSystem H).root β)).toSubmodule

end Published.Lie
