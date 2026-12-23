import Canon.QuantumTeichmuller.TetrahedralWeight.Statements
import Canon.Lemmas.AndersenKashaev.Decay
import Canon.Lemmas.AndersenKashaev.Strip
import Canon.Lemmas.AndersenKashaev.Tempered
import Canon.Lemmas.QuantumTeichmuller.Damping
import Canon.Lemmas.QuantumTeichmuller.DeltaFactor
import Canon.Lemmas.QuantumTeichmuller.GluedWeights
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Basic

/-!
# Tetrahedral weights and the closed partition function: proofs

The bounds on the tetrahedral weight come from the line integral of Faddeev's quantum dilogarithm.
-/

open Complex Filter MeasureTheory Topology
open scoped ContDiff SchwartzMap

namespace QuantumTeichmuller

/-- The tetrahedral weights decay exponentially, the partition function of an admissible shaped
triangulation converges, and in closed triangulations where the weights decay it does so absolutely.

Route: the weight extends to complex variables, where it is holomorphic as long as the argument of
the quantum dilogarithm stays in its strip (`QuantumTeichmuller.differentiableAt_extWeight_line`).
There the dilogarithm is the exponential of a line integral, so the modulus of the weight is the
exponential of a piecewise linear rate up to constants
(`QuantumTeichmuller.exists_norm_extWeight_bounds`), and positivity of the total rate on the kernel
gives exponential decay there (`AndersenKashaev.exists_norm_prod_le`). The constraint measure is a
Haar measure of the kernel
(`QuantumTeichmuller.OrderedTriangulation.exists_map_subtype_eq_constraintMeasure`). Departures: the
bounds are obtained from the line integral rather than quoted from the asymptotics of Faddeev's
function.  The source glues one pair of faces at a time: the equations of the annihilating operators
split off the delta factors, the product of two distributions exists by their wave front sets (Reed
and Simon, Theorem IX.45), and a density of exponential decay can be pushed forward.  None of the
three is used: here all delta factors are integrated out at once, which leaves an absolutely
convergent integral over the kernel. -/
theorem tetrahedralWeight_partition_converges_proved (ħ : ℝ) (hħ : 0 < ħ) (b : ℂ)
    (hb : b + b⁻¹ = (((Real.sqrt ħ)⁻¹ : ℝ) : ℂ)) :
    let Q : ℝ := (Real.sqrt ħ)⁻¹
    let cb : ℂ := I * Q / 2
    let g : ℝ → ℝ → ℝ → ℂ := fun a c x =>
      let φ : ℝ := 4 * a * c + 2 * (a - c) / 3 - (2 * ħ + 1) / 6
      exp (2 * Real.pi * Q * c * x) * exp (I * Real.pi * φ / (4 * ħ)) /
        faddeevPhiC b (x - cb + 2 * cb * a)
    let w : ℤˣ → (Fin 3 → ℝ) → (Fin 4 → ℝ) → ℂ := fun ε α y =>
      let k : ℂ := exp (2 * Real.pi * I * y 0 * (y 3 - y 2)) *
        g (α 0 / (2 * Real.pi)) (α 2 / (2 * Real.pi)) (y 3 - y 2)
      if ε = 1 then k else starRingEnd ℂ k
    (∀ z : ℂ, faddeevPhiC b⁻¹ z = faddeevPhiC b z) ∧
    (∀ a c : ℝ, 0 < a → 0 < c → a + c < 1 / 2 →
      AnalyticOnNhd ℝ (g a c) Set.univ ∧
      ∃ C : ℝ, (∀ x ≤ 0, ‖g a c x‖ ≤ C * Real.exp (2 * Real.pi * Q * c * x)) ∧
        ∀ x ≥ 0, ‖g a c x‖ ≤ C * Real.exp (-(Real.pi * Q * (1 - 2 * a - 2 * c) * x))) ∧
    (∀ (ε : ℤˣ) (α : Fin 3 → ℝ), (∀ j, 0 < α j) → ∑ j, α j = Real.pi →
      ∃ Z : 𝓢'(Fin 4 → ℝ, ℂ), ∀ φ : 𝓢(Fin 4 → ℝ, ℂ),
        Integrable (fun y => w ε α y * φ y) deltaFactor ∧
        Z φ = ∫ y, w ε α y * φ y ∂deltaFactor ∧
        Z φ = tetrahedralWeight b ε (α 0 / Real.pi) (α 2 / Real.pi) φ) ∧
    (∀ (X : OrderedTriangulation) (α : X.Shape), X.IsAdmissible →
      ∃ Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ, α.IsConvergent b ∧
        (∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ), Z φ = α.partitionFunction b φ) ∧
        ∀ (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) (ρ : ℝ → ℝ) (χ : (X.Face → ℝ) → ℂ),
          Continuous ρ → HasCompactSupport ρ → (∀ s, 0 ≤ ρ s) → ∫ s, ρ s = 1 →
          ContDiff ℝ ∞ χ → HasCompactSupport χ → χ 0 = 1 →
          ∃ J : ℕ → ℂ, (∀ N : ℕ, Tendsto (fun c : ℝ => ∫ x : X.Face → ℝ,
            (∏ t, (c * ρ (c * (x (X.face t 0) - x (X.face t 1) + x (X.face t 2))) : ℝ) *
              w (X.sign t) (α.angle t) fun i => x (X.face t i)) *
            (φ (X.boundaryValues x) * χ ((1 / ((N : ℝ) + 1)) • x))) atTop (𝓝 (J N))) ∧
            Tendsto J atTop (𝓝 (Z φ))) ∧
    ∀ (X : OrderedTriangulation) (α : X.Shape), X.IsClosed →
      let ℓ : (X.Face → ℝ) →ₗ[ℝ] (X.Tet → ℝ) := LinearMap.pi fun t =>
        (LinearMap.proj (X.face t 0) : (X.Face → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj (X.face t 1) +
          LinearMap.proj (X.face t 2)
      let f : (X.Face → ℝ) → ℂ := fun x =>
        ∏ t, w (X.sign t) (α.angle t) fun i => x (X.face t i)
      let Λ : (X.Face → ℝ) → ℝ := fun x => ∑ t,
        let a := α.angle t 0 / (2 * Real.pi)
        let c := α.angle t 2 / (2 * Real.pi)
        let u := x (X.face t 3) - x (X.face t 2)
        if u ≤ 0 then -(2 * Real.pi * Q * c * u) else Real.pi * Q * (1 - 2 * a - 2 * c) * u
      Function.Surjective ℓ → (∀ x ∈ LinearMap.ker ℓ, x ≠ 0 → 0 < Λ x) →
        ContinuousOn f (LinearMap.ker ℓ : Set (X.Face → ℝ)) ∧
        (∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧
          ∀ x ∈ LinearMap.ker ℓ, ‖f x‖ ≤ K * Real.exp (-(κ * ‖x‖))) ∧
        Integrable f X.constraintMeasure ∧
        α.partitionFunction b (fun _ => 1) = ∫ x, f x ∂X.constraintMeasure := by
  intro Q cb g w
  have hQ : 0 < Q := inv_pos.2 (Real.sqrt_pos.2 hħ)
  have hQ0 : (Q : ℂ) ≠ 0 := ofReal_ne_zero.2 hQ.ne'
  have hħQ : (ħ : ℂ) = ((Q : ℂ) ^ 2)⁻¹ := by
    rw [← ofReal_pow, ← ofReal_inv, inv_pow, inv_inv, Real.sq_sqrt hħ.le]
  have hg : ∀ a c x : ℝ, g a c x = extWeight b Q 1 (2 * a) (2 * c) x 0 := by
    intro a c x
    simp only [g, cb, extWeight, if_true, posWeight, weightPhase]
    rw [← exp_add]
    push_cast
    rw [hħQ]
    congr 2 <;> field_simp <;> ring
  have hw : ∀ (ε : ℤˣ) (α : Fin 3 → ℝ) (y : Fin 4 → ℝ),
      w ε α y = tetrahedralFactor b ε (α 0 / Real.pi) (α 2 / Real.pi) y := by
    intro ε α y
    have hk : exp (2 * Real.pi * I * y 0 * (y 3 - y 2)) *
        g (α 0 / (2 * Real.pi)) (α 2 / (2 * Real.pi)) (y 3 - y 2) =
        posWeight b Q (α 0 / Real.pi) (α 2 / Real.pi) ((y 3 - y 2 : ℝ) : ℂ) (y 0) := by
      have e : ∀ t : ℝ, 2 * (t / (2 * Real.pi)) = t / Real.pi := fun t => by ring
      rw [hg, extWeight, if_pos rfl, posWeight, posWeight, ← mul_div_assoc, ← exp_add, e, e]
      congr 2
      push_cast
      ring
    rw [tetrahedralFactor_eq_extWeight hQ hb, extWeight, conj_ofReal, conj_ofReal, ← hk]
  have hbd : ∀ (ε : ℤˣ) (α : Fin 3 → ℝ), (∀ j, 0 < α j) → ∑ j, α j = Real.pi →
      Continuous (w ε α) ∧ ∃ C : ℝ, 0 < C ∧ ∀ y, ‖w ε α y‖ ≤ C * Real.exp
        (-AndersenKashaev.rate (2 * Real.pi * Q * (α 2 / (2 * Real.pi)))
          (Real.pi * Q * (1 - 2 * (α 0 / (2 * Real.pi)) - 2 * (α 2 / (2 * Real.pi))))
          (y 3 - y 2)) := by
    intro ε α hα hs
    rw [Fin.sum_univ_three] at hs
    have h0 : 0 < α 0 / Real.pi := div_pos (hα 0) Real.pi_pos
    have h1 : α 0 / Real.pi ≤ 1 :=
      (div_le_one Real.pi_pos).2 (by linarith [hα 1, hα 2])
    have he : w ε α = fun y => extWeight b Q ε (α 0 / Real.pi) (α 2 / Real.pi)
        ((y 3 - y 2 : ℝ) : ℂ) (y 0) :=
      funext fun y => (hw ε α y).trans (tetrahedralFactor_eq_extWeight hQ hb ε _ _ y)
    obtain ⟨C, hC⟩ := exists_norm_extWeight_bounds hQ hb h0
    rw [he]
    refine ⟨continuous_iff_continuousAt.2 fun y => ?_, Real.exp C, Real.exp_pos C, fun y => ?_⟩
    · exact ContinuousAt.comp_of_eq (continuousAt_extWeight hQ hb ε _ _
        (q := (((y 3 - y 2 : ℝ) : ℂ), (y 0 : ℂ))) (by simpa using abs_shift_lt hQ h0 h1))
        (f := fun y : Fin 4 → ℝ => (((y 3 - y 2 : ℝ) : ℂ), (y 0 : ℂ))) (by fun_prop) rfl
    · refine (hC ε _ (α 2 / Real.pi) le_rfl h1 (y 3 - y 2) (y 0)).2.trans_eq ?_
      rw [← Real.exp_add, add_comm, weightRate, AndersenKashaev.rate]
      congr 2
      split_ifs with h
      · rw [max_eq_right h]
        field_simp
        ring
      · rw [max_eq_left (le_of_not_ge h)]
        field_simp
        ring
  clear_value w
  refine ⟨AndersenKashaev.faddeevPhiC_inv_of_re_pos (AndersenKashaev.parameter_cases hQ hb).1,
    fun a c ha hc hac => ⟨fun x _ => ?_, ?_⟩, fun ε α hα hs => ?_, fun X α hX => ?_, ?_⟩
  · have hs : |(1 - 2 * a) * (Q / 2)| < Q / 2 := abs_shift_lt hQ (by linarith) (by linarith)
    have ho : IsOpen {z : ℂ | |z.im - (1 - 2 * a) * (Q / 2)| < Q / 2} :=
      isOpen_lt (continuous_im.sub continuous_const).abs continuous_const
    have hF : AnalyticAt ℂ (fun z : ℂ => extWeight b Q 1 (2 * a) (2 * c) z 0) x := by
      refine DifferentiableOn.analyticAt (fun z hz => ?_) (ho.mem_nhds (by simpa using hs))
      simpa using (differentiableAt_extWeight_line hQ hb 1 (2 * a) (2 * c) 0 0 1 0 (z := z)
        (by simpa using hz)).differentiableWithinAt
    exact (hF.restrictScalars.comp (ofRealCLM.analyticAt x)).congr
      (Filter.Eventually.of_forall fun y => (hg a c y).symm)
  · obtain ⟨C, hC⟩ := exists_norm_extWeight_bounds hQ hb (δ := 2 * a) (by linarith)
    refine ⟨Real.exp C, fun x hx => ?_, fun x hx => ?_⟩ <;>
      rw [hg, ← Real.exp_add, ← ofReal_zero] <;>
      refine (hC 1 (2 * a) (2 * c) le_rfl (by linarith) x 0).2.trans_eq ?_ <;>
      rw [weightRate]
    · rw [max_eq_right hx]
      ring_nf
    · rw [max_eq_left hx]
      ring_nf
  · obtain ⟨hcont, C, hC0, hC⟩ := hbd ε α hα hs
    let E : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun u => ![u 0, u 0 + u 1, u 1, u 2]
        map_add' := fun u v => by funext i; fin_cases i <;> simp; ring
        map_smul' := fun r u => by funext i; fin_cases i <;> simp; ring }
    have hE : ∀ u, E u = ![u 0, u 0 + u 1, u 1, u 2] := fun u => rfl
    have hinj : Function.Injective E := fun u v huv => by
      rw [hE, hE] at huv
      funext i
      fin_cases i
      · simpa using congrFun huv 0
      · simpa using congrFun huv 2
      · simpa using congrFun huv 3
    have hle : ∀ u : Fin 3 → ℝ, ‖w ε α (E u)‖ ≤ C := fun u => by
      refine (hC (E u)).trans (mul_le_of_le_one_right hC0.le (Real.exp_le_one_iff.2 ?_))
      rw [Fin.sum_univ_three] at hs
      rw [neg_nonpos, AndersenKashaev.rate]
      have h1 : 0 < 2 * Real.pi * Q * (α 2 / (2 * Real.pi)) := by
        have := hα 2
        positivity
      have h2 : 0 < Real.pi * Q *
          (1 - 2 * (α 0 / (2 * Real.pi)) - 2 * (α 2 / (2 * Real.pi))) := by
        refine mul_pos (mul_pos Real.pi_pos hQ) ?_
        rw [show 1 - 2 * (α 0 / (2 * Real.pi)) - 2 * (α 2 / (2 * Real.pi)) = α 1 / Real.pi by
          field_simp
          linarith]
        exact div_pos (hα 1) Real.pi_pos
      split_ifs with h <;> nlinarith
    obtain ⟨T, hT⟩ := AndersenKashaev.exists_clm_eq_integral_comp volume E hinj
      (hcont.comp E.continuous) hle
    refine ⟨ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ T, fun φ => ?_⟩
    have hφ : T φ = ∫ y, w ε α y * φ y ∂deltaFactor := by
      rw [integral_deltaFactor]
      exact (hT φ).2
    refine ⟨(integrable_deltaFactor_iff _).2 (hT φ).1, hφ, hφ.trans ?_⟩
    simp only [tetrahedralWeight, hw]
  · obtain ⟨Z, hZ⟩ := α.exists_clm_of_isNondegenerate hQ hb hX.isNondegenerate
    refine ⟨Z, α.isConvergent_of_isNondegenerate hQ hb hX.isNondegenerate, hZ,
      fun φ ρ χ hρ hρc hρ₀ hρ₁ hχ hχc h0 => ?_⟩
    obtain ⟨J, hJ, hJ'⟩ := α.exists_tendsto_glued hQ hb hX.isNondegenerate φ hρ hρc hρ₀ hρ₁ hχ hχc
      h0
    refine ⟨J, fun N => (hJ N).congr fun c => integral_congr_ae (.of_forall fun x => ?_),
      hZ φ ▸ hJ'⟩
    refine (mul_assoc _ _ _).symm.trans (congrArg (· * _) ?_)
    rw [ofReal_prod]
    exact (Finset.prod_mul_distrib.trans
      (congrArg (_ * ·) (Finset.prod_congr rfl fun t _ => hw _ _ _))).symm
  · intro X α _ ℓ f Λ hℓ hpos
    have hbt := fun t : X.Tet => hbd (X.sign t) (α.angle t) (α.angle_pos t) (α.sum_angle t)
    have hf : f = α.integrand b := funext fun x => Finset.prod_congr rfl fun t _ => hw _ _ _
    have hfc : Continuous f := hf ▸ α.continuous_integrand hQ hb
    choose C hC0 hC using fun t => (hbt t).2
    obtain ⟨K, κ, hK, hκ, hdec⟩ := AndersenKashaev.exists_norm_prod_le
      (E := LinearMap.ker ℓ)
      (f := fun t x => w (X.sign t) (α.angle t) fun i => (x : X.Face → ℝ) (X.face t i))
      (fun t => ((LinearMap.proj (X.face t 3) : (X.Face → ℝ) →ₗ[ℝ] ℝ) -
        LinearMap.proj (X.face t 2)) ∘ₗ (LinearMap.ker ℓ).subtype)
      _ _ C (fun t x => hC t _)
      (fun x hx => by
        have h := hpos x x.2 (by simpa using hx)
        refine lt_of_lt_of_eq h (Finset.sum_congr rfl fun t _ => ?_)
        simp only [AndersenKashaev.rate, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.proj_apply, Submodule.subtype_apply, neg_mul])
    have hint : Integrable f X.constraintMeasure := by
      obtain ⟨μ, hμ, hmap⟩ :=
        OrderedTriangulation.exists_map_subtype_eq_constraintMeasure (X := X) hℓ
      rw [← hmap]
      exact (integrable_map_measure hfc.aestronglyMeasurable
        measurable_subtype_coe.aemeasurable).2 (AndersenKashaev.integrable_of_norm_le_exp μ
          (hfc.comp continuous_subtype_val) hκ fun x => hdec x)
    refine ⟨hfc.continuousOn, ⟨K, κ, hK, hκ, fun x hx => ?_⟩, hint, ?_⟩
    · simpa [f] using hdec ⟨x, hx⟩
    · rw [hf] at hint ⊢
      rw [α.partitionFunction_eq_integral (φ := fun _ => 1) (by simpa using hint)]
      simp

end QuantumTeichmuller
