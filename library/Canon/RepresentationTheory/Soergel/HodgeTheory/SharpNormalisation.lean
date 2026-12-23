import Canon.RepresentationTheory.Soergel.HodgeTheory.BottSamelson

universe u₁ u₂

open Module CategoryTheory
open scoped TensorProduct

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k : Type u₁} {h : Type u₂} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-- A normalised isomorphism `φ_x : B_x♯ ≅ B_{x⁻¹}` with `B_x`, `B_{x⁻¹}` the indecomposable
Soergel bimodules of `x`, `x⁻¹` (`hBx`, `hBx'`; ungraded), relative to chosen generators `c`, `c'`
of the lines `(^{R_x}B_x)‾`, `(^{R_{x⁻¹}}B_{x⁻¹})‾` (`‾` = modulo `R_{>0}` on the right; `hc`: `c`
is not in `R_{>0} · Hom`): `c' ∘ φ = x⁻¹ ∘ c` modulo `R_{>0}` (`λ = 1`). Not claimed: that `c`, `c'`
are the source's generators (its identification of the degree-`ℓ(x)` lines with `C`), existence of
`φ`, or its uniqueness.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.16, unnumbered.
Catalogue: rt-con-canonically-normalised-isomorphism-x-b-x-b-x-1. -/
structure SharpNormalisationOfBx (x : W) {Bx Bx' : ModuleCat.{max u₁ u₂} ((SymmetricAlgebra k (Dual
    k h)) ⊗[k] (SymmetricAlgebra k (Dual k h)))}
    (c : Bx ⟶ P.StandardBimodule cs x)
    (c' : Bx' ⟶ P.StandardBimodule cs x⁻¹)
    (hc : c.hom ∉
      SymmetricAlgebra.rightPositive k (Dual k h) • (⊤ : Submodule ((SymmetricAlgebra k (Dual k h))
          ⊗[k] (SymmetricAlgebra k (Dual k h))) (Bx →ₗ[_] _)))
    extends SharpNormalisation x c c' hc where
  /-- `B_x` is the indecomposable Soergel bimodule of `x`. -/
  hBx : P.IsIndecomposableSoergel cs x Bx
  /-- `B_{x⁻¹}` is the indecomposable Soergel bimodule of `x⁻¹`. -/
  hBx' : P.IsIndecomposableSoergel cs x⁻¹ Bx'

end CoxeterMatrix.Realization
