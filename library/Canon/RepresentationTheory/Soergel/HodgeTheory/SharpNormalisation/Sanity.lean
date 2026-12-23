import Canon.RepresentationTheory.Soergel.HodgeTheory.SharpNormalisation
import Canon.RepresentationTheory.Soergel.HodgeTheory.BottSamelson.Sanity

universe u₁ u₂ v₁ v₂

open Module CategoryTheory Limits
open scoped TensorProduct

namespace CoxeterMatrix.Realization.SharpNormalisationSanity

variable {B : Type v₁} {M : CoxeterMatrix B} {k : Type u₁} {h : Type u₂} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type v₂} [Group W] (cs : CoxeterSystem M W)

/-- The first projection `R_x × R_x → R_x` is not in `R_{>0} · Hom(R_x × R_x, R_x)`: at `(1, 0)`
it takes the value `1`, of constant term `1 ≠ 0` (the hypothesis `hc` of
`isEmpty_sharpNormalisationOfBx_prod`). -/
theorem fst_not_mem [Nontrivial k] (x : W) :
    LinearMap.fst ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h)))
        (P.StandardBimodule cs x) (P.StandardBimodule cs x) ∉
      SymmetricAlgebra.rightPositive k (Dual k h) • (⊤ : Submodule ((SymmetricAlgebra k (Dual k h))
          ⊗[k] (SymmetricAlgebra k (Dual k h))) _) := fun hm ↦ by
  have h1 := CoxeterMatrix.Realization.HodgeSanity.algebraMapInv_apply_of_mem P cs x
    (N := ModuleCat.of ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h)))
        (P.StandardBimodule cs x × P.StandardBimodule cs x)) hm
    (((1 : (SymmetricAlgebra k (Dual k h))) : P.StandardBimodule cs x), 0)
  change SymmetricAlgebra.algebraMapInv (1 : (SymmetricAlgebra k (Dual k h))) = 0 at h1
  rw [map_one] at h1
  exact one_ne_zero h1

/-- Sanity (non-instance, `B_x` tied): `R_x × R_x`, with `c`, `c'` the first projections onto
`R_x`, `R_{x⁻¹}`, carries no tied normalisation, for every `x` and every proof `hc`: it is the
biproduct of two non-zero bimodules, so not indecomposable; fails if `B_x` is a free parameter
(at `x = 1` the identity `(R_1 × R_1)♯ → R_1 × R_1` is then normalised).
`hc` holds for every `x`: `fst_not_mem`.
Catalogue: rt-con-canonically-normalised-isomorphism-x-b-x-b-x-1. -/
theorem isEmpty_sharpNormalisationOfBx_prod [Nontrivial k] (x : W)
    (hc : LinearMap.fst ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h)))
        (P.StandardBimodule cs x) (P.StandardBimodule cs x) ∉
      SymmetricAlgebra.rightPositive k (Dual k h) • (⊤ : Submodule ((SymmetricAlgebra k (Dual k h))
          ⊗[k] (SymmetricAlgebra k (Dual k h)))
        (ModuleCat.of ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h)))
            (P.StandardBimodule cs x × P.StandardBimodule cs x) →ₗ[_]
          ModuleCat.of ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h)))
              (P.StandardBimodule cs x)))) :
    IsEmpty (SharpNormalisationOfBx (P := P) (cs := cs) x
      (ModuleCat.ofHom (X := P.StandardBimodule cs x × P.StandardBimodule cs x)
        (Y := P.StandardBimodule cs x) (LinearMap.fst ((SymmetricAlgebra k (Dual k h)) ⊗[k]
            (SymmetricAlgebra k (Dual k h))) (P.StandardBimodule cs x)
        (P.StandardBimodule cs x)))
      (ModuleCat.ofHom (X := P.StandardBimodule cs x⁻¹ × P.StandardBimodule cs x⁻¹)
        (Y := P.StandardBimodule cs x⁻¹) (LinearMap.fst ((SymmetricAlgebra k (Dual k h)) ⊗[k]
            (SymmetricAlgebra k (Dual k h))) (P.StandardBimodule cs x⁻¹)
        (P.StandardBimodule cs x⁻¹))) hc) := by
  refine ⟨fun N ↦ ?_⟩
  have hz : ¬ IsZero (ModuleCat.of ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual
      k h))) (P.StandardBimodule cs x)) := fun hZ ↦ by
    have hs := ModuleCat.subsingleton_of_isZero hZ
    exact one_ne_zero (α := (SymmetricAlgebra k (Dual k h))) (Subsingleton.elim (α :=
        P.StandardBimodule cs x) (1 : (SymmetricAlgebra k (Dual k h))) 0)
  rcases N.hBx.indecomposable.2 _ _ (ModuleCat.biprodIsoProd
      (ModuleCat.of ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h)))
          (P.StandardBimodule cs x))
      (ModuleCat.of ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h)))
          (P.StandardBimodule cs x))).symm with h0 | h0 <;>
    exact hz h0

end CoxeterMatrix.Realization.SharpNormalisationSanity

namespace CoxeterMatrix.Realization.SharpNormalisationSanity.A1

open CoxeterMatrix CoxeterMatrix.Realization.HodgeSanity.A1

/-- `α_s ≠ 0` in `R = ℚ[x]` for the realization of `A₁` of `Soergel.Hodge.Sanity`. -/
theorem root_ne_zero : SymmetricAlgebra.ι ℚ (Dual ℚ ℚ) (realA1.root 0) ≠ 0 := fun H ↦ by
  have h2 := congrArg (SymmetricAlgebra.lift (Module.Dual.eval ℚ ℚ 1)) H
  rw [SymmetricAlgebra.lift_ι_apply, map_zero] at h2
  norm_num [realA1] at h2

/-- `B_s` (the quotient-ring presentation) is the indecomposable Soergel bimodule of `s`. -/
theorem isIndecomposableSoergel_Bs : realA1.IsIndecomposableSoergel cs₁ sA1 Bs :=
  BottSamelsonSanity.isIndecomposableSoergel_of_iso realA1 cs₁ (HodgeSanity.iso₁ realA1 cs₁ 0)
    (BottSamelsonSanity.isIndecomposableSoergel_simple realA1 cs₁ 0 LinearMap.id rfl root_ne_zero
      fun _ _ ↦ Subsingleton.elim _ _)

/-- The normalised isomorphism `φ_s : B_s♯ ≅ B_{s⁻¹} = B_s` for `A₁` over `ℚ`, on the
indecomposable Soergel bimodule `B_s`: `φ_s(f ⊗ g) = g ⊗ f`, with `c = c' : B_s → R_s`,
`f ⊗ g ↦ f s(g)` (`λ = 1`, Lusztig, *Hecke algebras with unequal parameters*, §18.16). -/
noncomputable def sharpNormalisationOfBxA1 :
    SharpNormalisationOfBx sA1 cA1 cA1' cA1_not_mem where
  toSharpNormalisation := sharpNormalisationA1
  hBx := isIndecomposableSoergel_Bs
  hBx' := by
    rw [CoxeterSystem.inv_simple]
    exact isIndecomposableSoergel_Bs

/-- Sanity (non-instance, `λ = 2`, tied): for `A₁` over `ℚ`, `(2 : ℚ) • φ_s` is not a tied
normalisation for the generators `c = c' : f ⊗ g ↦ f s(g)` of `φ_s`; fails if `c'` is chosen
together with `φ`.
Catalogue: rt-con-canonically-normalised-isomorphism-x-b-x-b-x-1. -/
theorem not_normalisedOfBx_two_smul :
    ¬ ∃ N : SharpNormalisationOfBx sA1 cA1 cA1' cA1_not_mem,
      N.φ.hom = algebraMap ℚ (SymmetricAlgebra ℚ (Dual ℚ ℚ) ⊗[ℚ] SymmetricAlgebra ℚ (Dual ℚ ℚ)) 2 •
        sharpIso.hom :=
  fun ⟨N, hN⟩ ↦ HodgeSanity.A1.not_normalised_two_smul ⟨N.toSharpNormalisation, hN⟩

end CoxeterMatrix.Realization.SharpNormalisationSanity.A1

