/-
Tests of the pairing of Serre duality.
-/
import Canon.Lemmas.Links3.FunctionField.Divisor
import Canon.Lemmas.Links3.FunctionField.Duality
import Canon.Lemmas.Links3.FunctionField.FormDivisor
import Canon.Lemmas.Links3.FunctionField.LineResidue
import Canon.Published3.FunctionField.Adeles.Sanity
import Canon.Published3.FunctionField.Duality
import Canon.Published3.FunctionField.LatticeFamily.Sanity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests of the pairing of Serre duality

For the line bundle of a divisor `D` the sections of the Serre dual are the differentials whose
divisor is at least `D`, and for a vector bundle they have the dimension of the first cohomology. On
the projective line there is no differential without poles except zero. The differential `dX` is a
section of the dual of the functions with a double zero at infinity, and its pairing with the first
cohomology is not zero.
-/

namespace Published3.FunctionField.DualitySanity

open AlgebraicSet KaehlerDifferential Module Polynomial

section

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]

/-- The residue theorem: the pairing with a constant adele is zero. -/
theorem formPairing_const (ω : Ω[K⁄k]) :
    formPairing (LinearMap.toSpanSingleton K _ ω) (fun _ : Place k K => 1) = 0 := by
  simp only [formPairing, LinearMap.toSpanSingleton_apply, one_smul]
  exact (finsum_residue_eq_zero ω).2

variable [IsAlgClosed k] [CharZero k]

/-- At a place the dual of the family of the local rings consists of the regular differentials. -/
theorem mem_serreDual_localRing_iff {x : Place k K} {φ : K →ₗ[K] Ω[K⁄k]} :
    φ ∈ serreDual localRing x ↔ φ 1 ∈ regularForms x := by
  refine ⟨fun h => h 1 (one_mem x.ring), fun h f hf => ?_⟩
  rw [regularForms_eq] at h ⊢
  have h1 := CurveField.smul_mem_regularForms hf h
  rwa [← map_smul, smul_eq_mul, mul_one] at h1

/-- The sections of the dual of the line bundle of a divisor `D` are the differentials whose divisor
is at least `D`. -/
theorem toSpanSingleton_mem_dualForms_iff (D : Place k K →₀ ℤ) {ω : Ω[K⁄k]} (hω : ω ≠ 0) :
    LinearMap.toSpanSingleton K _ ω ∈ dualForms (divisorLattice D) ↔ D ≤ formDivisor ω := by
  have h := CurveField.toSpanSingleton_mem_dualForms_iff hω D 1
  rw [one_smul] at h
  rw [dualForms_eq, formDivisor_eq]
  refine h.trans (forall_congr' fun x => ?_)
  simp [CurveField.mem_ordGE]

/-- The sections of the dual of a vector bundle have the dimension of its first cohomology. -/
theorem finrank_dualForms [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
    {L : Place k K → Submodule k V} (hL : IsLatticeFamily L) :
    finrank k (dualForms L) = finrank k (H1 L) :=
  (LinearEquiv.ofBijective _ (bijective_dualityPairing hL)).finrank_eq.trans
    Subspace.dual_finrank_eq

end

/-- There is no differential without poles on the projective line except zero. -/
theorem dualForms_localRing : dualForms (localRing (k := ℂ) (K := RatFunc ℂ)) = ⊥ := by
  have h : (localRing : Place ℂ (RatFunc ℂ) → _) = divisorLattice 0 := by
    refine funext fun x => Submodule.ext fun f => x.ord_nonneg_iff.symm.trans ?_
    rw [mem_divisorLattice, Finsupp.zero_apply, neg_zero, or_iff_right_of_imp]
    rintro rfl
    exact x.ord_zero.ge
  have := isCurveField_ratFunc ℂ
  have := AdelesSanity.subsingleton_H1_ratFunc ℂ
  rw [h] at this ⊢
  have := (LinearEquiv.ofBijective _ (bijective_dualityPairing
    (LatticeFamilySanity.isLatticeFamily_divisorLattice
      (0 : Place ℂ (RatFunc ℂ) →₀ ℤ)))).toEquiv.subsingleton
  exact Submodule.eq_bot_of_subsingleton

/-- For the functions with a double zero at infinity `dX` is a section of the dual. -/
theorem dX_mem_dualForms : LinearMap.toSpanSingleton _ _ (D ℂ (RatFunc ℂ) RatFunc.X) ∈
    dualForms (divisorLattice (Finsupp.single (placeInfty ℂ) (-2))) :=
  (Submodule.mem_iInf _).2 fun _ _ => smul_D_X_mem_regularForms

open scoped Classical in
private theorem formPairing_single (x : Place ℂ (RatFunc ℂ)) (f : RatFunc ℂ) (ω : Ω[RatFunc ℂ⁄ℂ]) :
    formPairing (LinearMap.toSpanSingleton _ _ ω) (Pi.single x f) = residue x (f • ω) := by
  rw [formPairing, finsum_eq_single _ x fun y hy => by
    rw [Pi.single_eq_of_ne hy, map_zero, map_zero], Pi.single_eq_same,
    LinearMap.toSpanSingleton_apply]

open scoped Classical in
/-- The pairing of `dX` with the function `1 / X` at the origin is one. -/
theorem formPairing_origin : formPairing (LinearMap.toSpanSingleton _ _ (D ℂ (RatFunc ℂ) RatFunc.X))
    (Pi.single (placeAt 0) RatFunc.X⁻¹) = 1 :=
  (formPairing_single _ _ _).trans residue_placeAt_zero

open scoped Classical in
/-- The pairing of `dX` with the function `1 / X` at another point of the line is zero. -/
theorem formPairing_one : formPairing (LinearMap.toSpanSingleton _ _ (D ℂ (RatFunc ℂ) RatFunc.X))
    (Pi.single (placeAt 1) RatFunc.X⁻¹) = 0 := by
  have h := ord_placeOfPrime_of_notMem (idealXSubC (1 : ℂ)) (p := X) fun h => by
    simpa using dvd_iff_isRoot.1 (Ideal.mem_span_singleton.1 h)
  rw [RatFunc.algebraMap_X] at h
  rw [formPairing_single]
  exact residue_eq_zero_of_mem (Submodule.subset_span ⟨_,
    (Place.ord_nonneg_iff _).1 (by rw [Place.ord_inv]; exact (neg_eq_zero.2 h).ge), _,
    (Place.ord_nonneg_iff _).1 h.ge, rfl⟩)

open scoped Classical in
/-- For the functions with a double zero at infinity, the pairing of `dX` with the class of the
function `1 / X` at infinity is minus one. -/
theorem dualityPairing_infty (φ : dualForms (divisorLattice (Finsupp.single (placeInfty ℂ) (-2))))
    (r : adeles (divisorLattice (Finsupp.single (placeInfty ℂ) (-2))))
    (hφ : φ.1 = LinearMap.toSpanSingleton _ _ (D ℂ (RatFunc ℂ) RatFunc.X))
    (hr : r.1 = Pi.single (placeInfty ℂ) RatFunc.X⁻¹) :
    dualityPairing _ φ (Submodule.Quotient.mk r) = -1 := by
  have := isCurveField_ratFunc ℂ
  have : IsFunctionField ℂ (RatFunc ℂ) := isFunctionField
  rw [dualityPairing_mk, hφ, hr]
  exact (formPairing_single _ _ _).trans residue_placeInfty

end Published3.FunctionField.DualitySanity
