import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Damped
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Gauge
import Mathlib.MeasureTheory.Function.Floor

/-!
# Integrals that only converge as oscillatory ones

The modulus of the integrand of a partition function may be constant along some direction of the
face variables.  Then the integral does not converge absolutely, though the damped integrals may
have a limit.  The smallest closed example has two tetrahedra.

## Main results

* `OrderedTriangulation.Shape.not_integrable_integrand`
* `OrderedTriangulation.foldedPair_isConvergent`
-/

noncomputable section

open MeasureTheory TuraevViro

namespace QuantumTeichmuller.OrderedTriangulation

variable {X : OrderedTriangulation}

/-- If the modulus of the integrand is constant along a direction of the common zero set of the
forms, the integrand is not integrable. -/
theorem Shape.not_integrable_integrand (α : X.Shape) {b : ℂ} {Q : ℝ} (hQ : 0 < Q)
    (hb : b + b⁻¹ = (Q : ℂ)) (hX : Function.Surjective X.faceForms) {n : X.Face → ℝ} (hn : n ≠ 0)
    (h0 : X.faceForms n = 0) (h1 : X.shearVar n = 0) :
    ¬ Integrable (α.integrand b) X.constraintMeasure := by
  intro hi
  obtain ⟨f, hf⟩ := Function.ne_iff.1 hn
  have hf : n f ≠ 0 := hf
  set μ := X.constraintMeasure with hμ
  have hm := (α.continuous_integrand hQ hb).measurable.enorm
  let S : ℤ → Set (X.Face → ℝ) := fun k => {x | ⌊x f / n f⌋ = k}
  have hS : ∀ k, MeasurableSet (S k) := fun k =>
    ((measurable_pi_apply f).div_const _).floor (measurableSet_singleton k)
  have hI : ∀ k, ∫⁻ x in S k, ‖α.integrand b x‖ₑ ∂μ = ∫⁻ x in S 0, ‖α.integrand b x‖ₑ ∂μ := by
    intro k
    have hv : X.shearVar ((k : ℝ) • n) = 0 := funext fun t => by
      have := congrFun h1 t
      simp only [shearVar, Pi.zero_apply] at this
      simp [shearVar, ← mul_sub, this]
    have hpre : (· + (k : ℝ) • n) ⁻¹' S k = S 0 := by
      ext x
      simp [S, add_div, hf]
    rw [← (measurePreserving_add_right_constraintMeasure hX (v := (k : ℝ) • n)
      (by rw [map_smul, h0, smul_zero])).setLIntegral_comp_preimage (hS k) hm, hpre]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ← ofReal_norm, α.integrand_add hQ hb hv, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsum : ∫⁻ x, ‖α.integrand b x‖ₑ ∂μ = ∑' _ : ℤ, ∫⁻ x in S 0, ‖α.integrand b x‖ₑ ∂μ := by
    have hU : ⋃ k, S k = Set.univ := Set.iUnion_eq_univ_iff.2 fun x => ⟨⌊x f / n f⌋, rfl⟩
    rw [← setLIntegral_univ, ← hU, lintegral_iUnion hS fun k l hkl =>
      Set.disjoint_left.2 fun x hk hl => hkl (hk.symm.trans hl)]
    exact tsum_congr hI
  rcases eq_or_ne (∫⁻ x in S 0, ‖α.integrand b x‖ₑ ∂μ) 0 with h | h
  · rw [h, tsum_zero, lintegral_eq_zero_iff hm] at hsum
    obtain ⟨ν, hν, hνμ⟩ := exists_map_subtype_eq_constraintMeasure hX
    have : μ Set.univ = 0 := by
      refine measure_mono_null (fun x _ => ?_) hsum
      simpa using α.integrand_ne_zero hQ hb x
    rw [hμ, ← hνμ, Measure.map_apply measurable_subtype_coe .univ] at this
    exact (isOpen_univ.measure_pos ν Set.univ_nonempty).ne' this
  · exact hi.2.ne (hsum.trans (ENNReal.tsum_const_eq_top_of_ne_zero h))

/-- Two positive tetrahedra, each with two of its sides glued to one another and the other two to
sides of the other. -/
@[reducible] def foldedPair : OrderedTriangulation where
  Tet := Fin 2
  sign := ![1, 1]
  partner := fun (t, i) => (![![(0, 1), (0, 0), (1, 1), (1, 0)], ![(0, 3), (0, 2), (1, 3), (1, 2)]] :
    Fin 2 → Fin 4 → Fin 2 × Fin 4) t i
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

/-- The faces of the folded pair. -/
def foldedPairFace : Fin 4 ≃ foldedPair.Face where
  toFun := fun i => (![foldedPair.face 0 0, foldedPair.face 0 2, foldedPair.face 0 3,
    foldedPair.face 1 2] : Fin 4 → foldedPair.Face) i
  invFun := Quot.lift (fun s => (![![0, 0, 1, 2], ![2, 1, 3, 3]] : Fin 2 → Fin 4 → Fin 4) s.1 s.2)
    (by decide)
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    rintro ⟨t, i⟩
    fin_cases t <;> fin_cases i <;> first | rfl | exact Quot.sound (by decide)

theorem foldedPair_face (t : Fin 2) (i : Fin 4) : foldedPair.face t i =
    foldedPairFace ((![![0, 0, 1, 2], ![2, 1, 3, 3]] : Fin 2 → Fin 4 → Fin 4) t i) :=
  (foldedPairFace.apply_symm_apply _).symm

/-- The forms of the delta factors of the folded pair. -/
theorem foldedPair_faceForms (x : foldedPair.Face → ℝ) : foldedPair.faceForms x =
    ![x (foldedPairFace 1), x (foldedPairFace 2) - x (foldedPairFace 1) + x (foldedPairFace 3)] := by
  funext t
  change x (foldedPair.face t 0) - x (foldedPair.face t 1) + x (foldedPair.face t 2) = _
  simp only [foldedPair_face]
  fin_cases t <;> simp

/-- The arguments of the dilogarithms of the folded pair. -/
theorem foldedPair_shearVar (x : foldedPair.Face → ℝ) :
    foldedPair.shearVar x = ![x (foldedPairFace 2) - x (foldedPairFace 1), 0] := by
  funext t
  simp only [shearVar, foldedPair_face]
  fin_cases t <;> simp

/-- **An oscillatory integral**: the partition function of two tetrahedra, each with two of its sides
glued to one another, converges at every shape, but not absolutely. -/
theorem foldedPair_isConvergent (α : foldedPair.Shape) {b : ℂ} {Q : ℝ} (hQ : 0 < Q)
    (hb : b + b⁻¹ = (Q : ℂ)) :
    α.IsConvergent b ∧ ¬ Integrable (α.integrand b) foldedPair.constraintMeasure := by
  let y : (Fin 4 → ℝ) → foldedPair.Face → ℝ := fun a f => a (foldedPairFace.symm f)
  have hs : Function.Surjective foldedPair.faceForms := fun u => ⟨y ![0, u 0, u 0, u 1], by
    rw [foldedPair_faceForms]
    funext t
    fin_cases t <;> simp [y]⟩
  refine ⟨α.isConvergent_of_isNondegenerate hQ hb ⟨hs, fun n h0 _ h1 h2 => ?_⟩,
    α.not_integrable_integrand hQ hb hs (n := y ![1, 0, 0, 0]) ?_ ?_ ?_⟩
  · have h3 := h2 (y ![0, 0, 1, -1]) (by rw [foldedPair_faceForms]; simp [y])
    rw [foldedPair_faceForms] at h0
    rw [foldedPair_shearVar] at h1
    rw [phaseForm_apply, foldedPair_shearVar] at h3
    simp [y, foldedPair_face, Fin.sum_univ_two] at h0 h1 h3
    funext f
    obtain ⟨i, rfl⟩ := foldedPairFace.surjective f
    fin_cases i <;> simp <;> linarith
  · exact fun h => by simpa [y] using congrFun h (foldedPairFace 0)
  · rw [foldedPair_faceForms]; simp [y]
  · rw [foldedPair_shearVar]; simp [y]

end QuantumTeichmuller.OrderedTriangulation
