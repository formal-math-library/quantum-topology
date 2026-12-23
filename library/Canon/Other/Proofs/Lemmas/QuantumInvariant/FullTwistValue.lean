import Canon.Other.Proofs.HopfAlgebra.Factorizable
import Canon.Other.Proofs.Lemmas.HopfAlgebra.RibbonIntegral
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BottomTangle.Values
import Canon.Other.Proofs.QuantumInvariant.Hennings.FullTwist

/-!
# Full twist forms and the bottom-tangle Hennings number

The clasp is the monodromy with the antipode on its first leg, so full twist forms are preimages of
the powers of the ribbon element under the Drinfeld map; and with the forms
`λ(r ^ (-ε) x) / λ(r ^ (-ε))` the number of a presentation with unit framings is the normalised
number of the integral, the positive and negative framings being counted.
-/

noncomputable section

open scoped TensorProduct
open HopfAlgebra

namespace Canon

open SlicedTangle SlicedTangle.StrandTrace BeadCalculus

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  (hv : IsRibbonElement R v)

/-- Two functionals on the universal invariant of the clasp: the first leg of `R₂₁ R` carries the
antipode. -/
theorem tensorFunctional_universalInvariant_clasp (φ ψ : H →ₗ[k] k) :
    tensorFunctional ![φ, ψ] (universalInvariant hv claspBottomTangle) =
      ψ (drinfeldMap R (φ ∘ₗ antipode k)) := by
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  classical
  have hS : ∀ o, crossingElement hv o = ∑ e ∈ (Finset.univ : Finset s),
      (if o then e.1.1 else antipode k e.1.1) ⊗ₜ[k] e.1.2 := fun o => by
    cases o
    · have : (antipode k).rTensor H R = ∑ e ∈ s, antipode k e.1 ⊗ₜ[k] e.2 := by simp [hs]
      rw [crossingElement, if_neg Bool.false_ne_true,
        Units.inv_eq_of_mul_eq_one_right hv.isUniversalRMatrix.mul_antipode_rTensor, this,
        ← Finset.sum_coe_sort]
      simp
    · rw [crossingElement, if_pos rfl, hs, ← Finset.sum_coe_sort]
      simp
  have hw : wordTensor hv BottomTangleExamples.clasp = wordSum hv
      (fun _ => (Finset.univ : Finset s))
      (fun o e => if o then e.1.1 else antipode k e.1.1) (fun _ e => e.1.2)
      BottomTangleExamples.clasp.slices BottomTangleExamples.clasp.isPath
      (StrandTrace.initial _) fun _ => 1 :=
    addWord_tprod hv _ _ _ hS _ _ _ _
  simp only [universalInvariant, claspBottomTangle, tensorFunctional, hw]
  simp only [BottomTangleExamples.clasp, wordSum, labelSum]
  refine (lift_sum₂ _ _ _).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    (Fin.prod_univ_two _).trans
    (show _ = φ (readFrom 0 (1 * (1 * (TensorAlgebra.ι k (antipode k b.1.1) *
        (TensorAlgebra.ι k (antipode k a.1.2) * 1))))) *
      ψ (readFrom 0 ((1 * TensorAlgebra.ι k a.1.1 * TensorAlgebra.ι k b.1.2) * (1 * 1)))
        from rfl)) ?_
  rw [drinfeldMap, monodromy, show R = crossingElement hv true by simp [crossingElement],
    hS true]
  simp [readFrom_zero, Finset.sum_mul_sum, map_sum, antipode_mul_antidistrib, tensorFlip]

/-- Full twist forms are the ad-invariant functionals that the Drinfeld map, after the antipode,
sends to the powers of the ribbon element. -/
theorem isFullTwistForms_iff {Tp Tm : H →ₗ[k] k} :
    IsFullTwistForms hv Tp Tm ↔ IsAdInvariant Tp ∧ IsAdInvariant Tm ∧
      drinfeldMap R (Tp ∘ₗ antipode k) = v ∧
      drinfeldMap R (Tm ∘ₗ antipode k) = ((hv.isUnit.unit⁻¹ : Hˣ) : H) := by
  have h1 : ribbonPower hv 1 = v := by simp [ribbonPower]
  have h2 : ribbonPower hv (-1) = ((hv.isUnit.unit⁻¹ : Hˣ) : H) := by simp [ribbonPower]
  simp only [IsFullTwistForms, tensorFunctional_universalInvariant_clasp, h1, h2]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ⟨?_, ?_⟩, fun h φ => by
    rw [h.1, h.2]; exact ⟨rfl, rfl⟩⟩
  · exact sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => by
      rw [map_sub, (h φ).1, sub_self])
  · exact sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => by
      rw [map_sub, (h φ).2, sub_self])

/-- The forms `λ(r ^ (-ε) x) / λ(r ^ (-ε))` on a presentation with unit framings give the
normalised number of `λ`, the counts of the two signs being the exponents. -/
theorem fullTwistValue_eq_henningsTangleValue (lam : H →ₗ[k] k) {n : ℕ}
    (T : BottomTangleDiagram n) {ε : Fin n → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    fullTwistValue hv ((lam (ribbonPower hv (-1)))⁻¹ • lam ∘ₗ
          LinearMap.mulLeft k (ribbonPower hv (-1)))
        ((lam (ribbonPower hv 1))⁻¹ • lam ∘ₗ LinearMap.mulLeft k (ribbonPower hv 1)) T ε =
      henningsTangleValue hv lam T ε (Finset.univ.filter fun i => ε i = 1).card
        (Finset.univ.filter fun i => ε i = -1).card := by
  rw [fullTwistValue, henningsTangleValue]
  generalize universalInvariant hv T = x
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  | smul_tprod r f =>
    simp only [tensorFunctional, map_smul, PiTensorProduct.lift.tprod, PiTensorProduct.map_tprod,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, smul_eq_mul,
      LinearMap.mulLeft_apply]
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← inv_pow,
      ← Finset.prod_const, ← Finset.prod_const, Finset.prod_filter, Finset.prod_filter,
      ← Finset.prod_mul_distrib, ← mul_assoc (∏ i, _), mul_comm (∏ i, _) r, mul_assoc r,
      ← Finset.prod_mul_distrib]
    refine congrArg (r * ·) (Finset.prod_congr rfl fun i _ => ?_)
    rcases hε i with h | h <;> simp [h]

section Factorizable

variable [FiniteDimensional k H]

/-- For a factorizable R-matrix the contraction of a functional with the clasp element is
bijective. -/
theorem bijective_drinfeldMap_comp_antipode (hR : IsFactorizable R) :
    Function.Bijective fun f : H →ₗ[k] k => drinfeldMap R (f ∘ₗ antipode k) :=
  hR.bijective.comp ((LinearEquiv.ofBijective (antipode k)
    antipode_bijective).dualMap.bijective)

variable (hR : IsFactorizable R) {lam : H →ₗ[k] k} (hlam : IsLeftIntegral lam) (hne : lam ≠ 0)

include hv hR hlam hne

/-- For a non-zero left integral `λ` of a factorizable ribbon Hopf algebra the functionals that
the clasp sends to `r` and to `r⁻¹` are `x ↦ λ(r^∓1 x) / λ(r^∓1)`, and they are full twist
forms. -/
theorem eq_and_isFullTwistForms_of_clasp {Tp Tm : H →ₗ[k] k}
    (hp : drinfeldMap R (Tp ∘ₗ antipode k) = v)
    (hm : drinfeldMap R (Tm ∘ₗ antipode k) = ((hv.isUnit.unit⁻¹ : Hˣ) : H)) :
    Tp = (lam (ribbonPower hv (-1)))⁻¹ • lam ∘ₗ LinearMap.mulLeft k (ribbonPower hv (-1)) ∧
      Tm = (lam (ribbonPower hv 1))⁻¹ • lam ∘ₗ LinearMap.mulLeft k (ribbonPower hv 1) ∧
      IsFullTwistForms hv Tp Tm := by
  have had := hR.isAdInvariant hlam
  have h1 : ribbonPower hv 1 = v := by simp [ribbonPower]
  have h2 : ribbonPower hv (-1) = ((hv.isUnit.unit⁻¹ : Hˣ) : H) := by simp [ribbonPower]
  have hp0 := hv.apply_inv_ne_zero hlam hR hne
  have hm0 := hv.apply_ne_zero hlam hR hne
  have ep : Tp = (lam (ribbonPower hv (-1)))⁻¹ •
      lam ∘ₗ LinearMap.mulLeft k (ribbonPower hv (-1)) := by
    refine (bijective_drinfeldMap_comp_antipode hR).1 ?_
    simp only [h2, LinearMap.smul_comp, map_smul, hv.drinfeldMap_mulLeft_inv_comp_antipode hlam,
      smul_smul, inv_mul_cancel₀ hp0, one_smul, hp]
  have em : Tm = (lam (ribbonPower hv 1))⁻¹ • lam ∘ₗ LinearMap.mulLeft k (ribbonPower hv 1) := by
    refine (bijective_drinfeldMap_comp_antipode hR).1 ?_
    simp only [h1, LinearMap.smul_comp, map_smul, hv.drinfeldMap_mulLeft_comp_antipode hlam had,
      smul_smul, inv_mul_cancel₀ hm0, one_smul, hm]
  have hadp := had.comp_mulLeft hv.inv_mem_center
  have hadm := had.comp_mulLeft hv.mem_center
  refine ⟨ep, em, (isFullTwistForms_iff hv).2 ⟨fun h x => ?_, fun h x => ?_, hp, hm⟩⟩
  · rw [ep, h2, LinearMap.smul_apply, LinearMap.smul_apply, hadp h x, smul_eq_mul, smul_eq_mul]
    ring
  · rw [em, h1, LinearMap.smul_apply, LinearMap.smul_apply, hadm h x, smul_eq_mul, smul_eq_mul]
    ring

end Factorizable

end Canon

end
