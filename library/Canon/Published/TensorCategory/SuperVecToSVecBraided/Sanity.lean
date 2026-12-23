import Canon.Lemmas.TensorCat.VecG.SingleBraiding
import Canon.Published.TensorCategory.GradedToSVec.Sanity
import Canon.Published.TensorCategory.SuperVecToSVecBraided

/-!
# Tests for super vector spaces as graded spaces and as representations

The equivalence from `SuperVec ℂ` to `SVec` takes the degree to the parity involution, and its
tensorator takes the tensor of two basis vectors to their pair. The Koszul sign is needed: for the
exchange of the factors without sign as the braiding of the graded spaces, the functor has no
braided structure.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat groupCohomology Functor.LaxMonoidal

open scoped TensorProduct

namespace Published.TensorCategory.SuperVecToSVecBraidedSanity

/-- The parity involution of the image of a super vector space is `1` on the even and `-1` on the
odd basis vectors. -/
theorem parity_single (X : VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))) (i : X.ι) :
    (SVec.parity (superVecToSVec.1.obj X)).hom.hom.hom (Pi.single i 1 : X.ι → ℂ) =
      if X.deg i = 1 then (Pi.single i 1 : X.ι → ℂ) else -Pi.single i 1 :=
  GradedToSVecSanity.parity_single X i

/-- The unit isomorphism sends `1` to the basis vector of the unit object. -/
theorem ε_one :
    letI := superVecToSVec.2.1
    (ε superVecToSVec.1).hom.hom.hom (1 : ℂ) = (fun _ => 1 : PUnit.{1} → ℂ) := rfl

/-- The tensorator sends the tensor of two basis vectors to their pair. -/
theorem μ_single (X Y : VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))) (i : X.ι)
    (j : Y.ι) :
    letI := superVecToSVec.2.1
    (μ superVecToSVec.1 X Y).hom.hom.hom
      ((Pi.single i 1 : X.ι → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Y.ι → ℂ)) =
        (Pi.single (i, j) 1 : X.ι × Y.ι → ℂ) := by
  funext p
  refine (tensorCoordinates_tmul ℂ _ _ p).trans ?_
  obtain ⟨i', j'⟩ := p
  by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj]

/-- If the functor has a braided structure for the braiding of an abelian 3-cocycle `(ω, c)` on the
graded spaces, then `c` is `-1` on the pair of odd degrees. -/
theorem braid_odd (ζ : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)
    (F : (gradedToSVec (mulAbelianCocycles₃.toCocycle ζ)).Braided) :
    (ζ.1.2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : ℂ) = -1 := by
  let X := VecG.single ℂ (mulAbelianCocycles₃.toCocycle ζ) (Multiplicative.ofAdd 1)
  let V := (gradedToSVec (mulAbelianCocycles₃.toCocycle ζ)).obj X
  let e : PUnit → ℂ := Pi.single ⟨⟩ 1
  let T : (PUnit → ℂ) ⊗[ℂ] (PUnit → ℂ) →ₗ[ℂ] (PUnit × PUnit → ℂ) :=
    (μ (gradedToSVec (mulAbelianCocycles₃.toCocycle ζ)) X X).hom.hom.hom
  have h1 : (β_ V V).hom.hom.hom.hom (e ⊗ₜ[ℂ] e) = -(e ⊗ₜ[ℂ] e) := by
    have h2 : parityMap X e = -e := (GradedToSVecSanity.parity_single X ⟨⟩).trans
      (if_neg (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide))
    have h3 : ∀ t : (PUnit → ℂ) ⊗[ℂ] (PUnit → ℂ), (2⁻¹ : ℂ) • (t + -t + -t - - -t) = -t :=
      fun t => by module
    refine (braiding_degreeRep X X e e).trans ?_
    rw [h2, TensorProduct.tmul_neg, TensorProduct.neg_tmul, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg]
    exact h3 _
  have h2 : (ζ.1.2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : ℂ) • T (e ⊗ₜ[ℂ] e) =
      -T (e ⊗ₜ[ℂ] e) := by
    have h := F.braided X X
    rw [VecG.braiding_hom_single_self] at h
    have h2 : Matrix.vecMul (T (e ⊗ₜ[ℂ] e))
        ((ζ.1.2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : ℂ) •
          (1 : Matrix (PUnit × PUnit) (PUnit × PUnit) ℂ)) =
        T ((β_ V V).hom.hom.hom.hom (e ⊗ₜ[ℂ] e)) :=
      congrArg (fun φ => φ.hom.hom.hom (e ⊗ₜ[ℂ] e)) h
    rwa [Matrix.vecMul_smul, Matrix.vecMul_one, h1, map_neg] at h2
  have h3 : T (e ⊗ₜ[ℂ] e) ≠ 0 := by
    intro h
    let D : (PUnit × PUnit → ℂ) →ₗ[ℂ] (PUnit → ℂ) ⊗[ℂ] (PUnit → ℂ) :=
      (Functor.OplaxMonoidal.δ (gradedToSVec _) X X).hom.hom.hom
    have h3 : D (T (e ⊗ₜ[ℂ] e)) = e ⊗ₜ[ℂ] e :=
      congrArg (fun φ => φ.hom.hom.hom (e ⊗ₜ[ℂ] e)) (Functor.Monoidal.μ_δ (gradedToSVec _) X X)
    rw [h, map_zero] at h3
    have h4 := congrFun (congrArg (tensorCoordinates ℂ PUnit PUnit) h3) (⟨⟩, ⟨⟩)
    have h5 : e ⟨⟩ = 1 := Pi.single_eq_same _ _
    rw [tensorCoordinates_tmul, map_zero, Pi.zero_apply] at h4
    exact zero_ne_one (h4.trans ((congrArg₂ (· * ·) h5 h5).trans (one_mul 1)))
  rw [← neg_one_smul ℂ] at h2
  exact smul_left_injective ℂ h3 h2

/-- The functor has no braided structure for the exchange of the factors without sign. -/
theorem isEmpty_braided_one : IsEmpty (gradedToSVec (mulAbelianCocycles₃.toCocycle 1)).Braided :=
  ⟨fun F => by
    have h : (1 : ℂ) = -1 := braid_odd 1 F
    norm_num at h⟩

end Published.TensorCategory.SuperVecToSVecBraidedSanity

end
