import Canon.Other.Proofs.LinkHomology.Spectrum.CupProduct
import Canon.Other.Proofs.LinkHomology.Spectrum.ModTwoCohomology

/-!
# Cubes in the cohomology ring modulo two

Whether the singular cohomology of a space modulo two has a class of degree one whose cube is
not zero. For closed oriented 3-manifolds this is the condition for the Kirby–Melvin invariant
`τ₃` to vanish.
-/

noncomputable section

namespace Canon

open LinkHomology

/-- Some class `α ∈ H¹(X; ℤ/2)` has `α ∪ α ∪ α ≠ 0` in `H³(X; ℤ/2)`: a singular cocycle of
degree one modulo two has a triple cup product that is no coboundary.

-/
def HasNonzeroCupCube (X : Type) [TopologicalSpace X] : Prop :=
  ∃ a : SingularSimplex X 1 → ZMod 2, modTwoCoboundary X 1 a = 0 ∧
    ∀ b : SingularSimplex X 2 → ZMod 2,
      modTwoCoboundary X 2 b ≠ cupProductModTwo 0 (cupProductModTwo 0 a a 2) a 3

end Canon

end
