import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Homeomorphisms of space moving discs of directions

Parametrised discs of directions of space, no two points of them on one ray, are moved each by a
compactly supported homeomorphism of the plane; the rays elsewhere stay. The result is a
homeomorphism of punctured space commuting with positive dilations, and so it may be made to keep
lengths.

## Main results

* `Canon.exists_equivariant_squeeze`;
* `Canon.exists_homeomorph_norm_eq`: equivariant maps made to keep lengths.
-/

noncomputable section

open Set Metric Filter Function
open scoped Topology

namespace Canon

/-- A map of space that is continuous off the origin and commutes with positive dilations, with
an inverse of the same kind, gives a homeomorphism keeping lengths and sending each ray where the
map sends it. -/
theorem exists_homeomorph_norm_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G G' : V → V} (hl : LeftInverse G' G) (hr : LeftInverse G G') (h0 : G 0 = 0)
    (hG : ContinuousOn G {0}ᶜ) (hG' : ContinuousOn G' {0}ᶜ)
    (hs : ∀ a : ℝ, 0 < a → ∀ x, G (a • x) = a • G x) :
    ∃ Ψ : V ≃ₜ V, ∀ x, Ψ x = (‖x‖ / ‖G x‖) • G x ∧ ‖Ψ x‖ = ‖x‖ := by
  have h0' : G' 0 = 0 := by
    conv_lhs => rw [← h0]
    exact hl 0
  have hs' : ∀ a : ℝ, 0 < a → ∀ x, G' (a • x) = a • G' x := fun a ha x => by
    apply hl.injective
    rw [hr, hs a ha, hr]
  have key : ∀ {G G' : V → V}, LeftInverse G' G → G 0 = 0 → ContinuousOn G {0}ᶜ →
      (∀ a : ℝ, 0 < a → ∀ x, G (a • x) = a • G x) →
      (∀ x, ‖(‖x‖ / ‖G x‖) • G x‖ = ‖x‖) ∧ Continuous (fun x => (‖x‖ / ‖G x‖) • G x) := by
    intro G G' hl h0 hG hs
    have hne : ∀ x, x ≠ 0 → G x ≠ 0 := fun x hx e => hx (hl.injective (e.trans h0.symm))
    have hn : ∀ x, ‖(‖x‖ / ‖G x‖) • G x‖ = ‖x‖ := fun x => by
      by_cases hx : x = 0
      · simp [hx]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hne x hx))]
    refine ⟨hn, continuous_iff_continuousAt.2 fun x => ?_⟩
    by_cases hx : x = 0
    · rw [ContinuousAt, hx, norm_zero, zero_div, zero_smul, tendsto_zero_iff_norm_tendsto_zero]
      simp only [hn]
      simpa using (continuous_norm (E := V)).tendsto 0
    · have hc := hG.continuousAt (isOpen_compl_singleton.mem_nhds hx)
      exact (continuous_norm.continuousAt.div hc.norm (norm_ne_zero_iff.2 (hne x hx))).smul hc
  obtain ⟨hn, hc⟩ := key hl h0 hG hs
  obtain ⟨hn', hc'⟩ := key hr h0' hG' hs'
  have inv : ∀ {G G' : V → V}, LeftInverse G' G → G 0 = 0 → G' 0 = 0 →
      (∀ a : ℝ, 0 < a → ∀ x, G' (a • x) = a • G' x) → ∀ x,
      (‖(‖x‖ / ‖G x‖) • G x‖ / ‖G' ((‖x‖ / ‖G x‖) • G x)‖) • G' ((‖x‖ / ‖G x‖) • G x) = x := by
    intro G G' hl h0 h0' hs x
    by_cases hx : x = 0
    · simp [hx]
    · have hg : 0 < ‖G x‖ := norm_pos_iff.2 fun e => hx (hl.injective (e.trans h0.symm))
      have ha : 0 < ‖x‖ / ‖G x‖ := div_pos (norm_pos_iff.2 hx) hg
      rw [hs _ ha, hl, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_smul]
      field_simp [hg.ne', norm_ne_zero_iff.2 hx]
      exact one_smul _ x
  exact ⟨{ toFun := fun x => (‖x‖ / ‖G x‖) • G x
           invFun := fun x => (‖x‖ / ‖G' x‖) • G' x
           left_inv := inv hl h0 h0' hs'
           right_inv := inv hr h0' h0 hs
           continuous_toFun := hc
           continuous_invFun := hc' }, fun x => ⟨rfl, hn x⟩⟩

variable {ι : Type*} [Finite ι] {F : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
  {ρ L : ℝ} {k : ι → EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}

open scoped Classical in
/-- Each disc of rays moved by its map of the plane; the other rays stay. -/
def squeezeRays (F : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (ρ : ℝ)
    (k : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if h : ∃ (i : ι) (a : ℝ) (u : EuclideanSpace ℝ (Fin 2)), 0 < a ∧ ‖u‖ < ρ ∧ a • F i u = x then
    h.choose_spec.choose • F h.choose (k h.choose h.choose_spec.choose_spec.choose)
  else x

variable (hρ : L < ρ) (hF : ∀ i, ContinuousOn (F i) (ball 0 ρ))
  (hne : ∀ i u, ‖u‖ < ρ → F i u ≠ 0)
  (hray : ∀ i i' u u' (a : ℝ), 0 < a → ‖u‖ < ρ → ‖u'‖ < ρ → F i u = a • F i' u' → i = i' ∧ u = u')
  (hk : ∀ i u, L ≤ ‖u‖ → k i u = u)

omit [Finite ι] in
include hne hray in
theorem squeezeRays_apply (k : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) {i : ι}
    {a : ℝ} {u : EuclideanSpace ℝ (Fin 2)} (ha : 0 < a) (hu : ‖u‖ < ρ) :
    squeezeRays F ρ k (a • F i u) = a • F i (k i u) := by
  have h : ∃ (i' : ι) (a' : ℝ) (u' : EuclideanSpace ℝ (Fin 2)),
      0 < a' ∧ ‖u'‖ < ρ ∧ a' • F i' u' = a • F i u := ⟨i, a, u, ha, hu, rfl⟩
  have uniq : ∀ i' (a' : ℝ) u', 0 < a' → ‖u'‖ < ρ → a' • F i' u' = a • F i u →
      a' • F i' (k i' u') = a • F i (k i u) := fun i' a' u' ha' hu' e => by
    have e1 : F i' u' = (a / a') • F i u := by
      rw [div_eq_inv_mul, mul_smul, ← e, inv_smul_smul₀ ha'.ne']
    obtain ⟨rfl, rfl⟩ := hray _ _ _ _ _ (div_pos ha ha') hu' hu e1
    rw [smul_left_injective ℝ (hne _ _ hu) e]
  obtain ⟨ha', hu', e⟩ := h.choose_spec.choose_spec.choose_spec
  rw [squeezeRays, dif_pos h]
  exact uniq _ _ _ ha' hu' e

omit [Finite ι] in
include hk in
theorem norm_lt_of_norm_lt (hρ : L < ρ) {i : ι} {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ < ρ) :
    ‖k i u‖ < ρ := by
  rcases le_or_gt L ‖u‖ with h | h
  · rwa [hk i u h]
  · by_contra h'
    have e := (k i).injective (hk i (k i u) (hρ.le.trans (not_lt.1 h')))
    rw [e] at h'
    exact h' hu

include hρ hF hne hray hk

theorem continuousAt_squeezeRays {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ContinuousAt (squeezeRays F ρ fun i => k i) x := by
  by_cases h : ∃ (i : ι) (a : ℝ) (u : EuclideanSpace ℝ (Fin 2)), 0 < a ∧ ‖u‖ < ρ ∧ a • F i u = x
  · obtain ⟨i, a, u, ha, hu, rfl⟩ := h
    let pl : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun q => !₂[q 1, q 2]
    have hpl : Continuous pl := by fun_prop
    let Q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun q => Real.exp (q 0) • F i (pl q)
    let Θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun q => !₂[q 0, k i (pl q) 0, k i (pl q) 1]
    set S : Set (EuclideanSpace ℝ (Fin 3)) := {q | ‖pl q‖ < ρ}
    have hS : IsOpen S := isOpen_lt hpl.norm continuous_const
    have hQ : ContinuousOn Q S :=
      ((Real.continuous_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).continuousOn).smul
        ((hF i).comp hpl.continuousOn fun q hq => mem_ball_zero_iff.2 hq)
    have hQi : InjOn Q S := fun q hq q' hq' e => by
      have e1 : F i (pl q) = (Real.exp (q' 0) / Real.exp (q 0)) • F i (pl q') := by
        rw [div_eq_inv_mul, mul_smul, ← show Q q = Real.exp (q' 0) • F i (pl q') from e,
          inv_smul_smul₀ (Real.exp_pos _).ne']
      obtain ⟨-, e2⟩ := hray _ _ _ _ _ (div_pos (Real.exp_pos _) (Real.exp_pos _)) hq hq' e1
      rw [← e2] at e1
      have e3 : Real.exp (q' 0) / Real.exp (q 0) = 1 :=
        smul_left_injective ℝ (hne i _ hq) (e1.symm.trans (one_smul ℝ _).symm)
      have e4 := Real.exp_injective ((div_eq_one_iff_eq (Real.exp_pos _).ne').1 e3)
      ext l
      fin_cases l
      · exact e4.symm
      · simpa [pl] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) e2
      · simpa [pl] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) e2
    set q₀ : EuclideanSpace ℝ (Fin 3) := !₂[Real.log a, u 0, u 1]
    have hpl0 : pl q₀ = u := by ext l; fin_cases l <;> simp [pl, q₀]
    have hq₀ : q₀ ∈ S := by rw [mem_ofPred_eq, hpl0]; exact hu
    have hQ0 : Q q₀ = a • F i u := by simp [Q, hpl0, q₀, Real.exp_log ha]
    have hΘ : Continuous Θ := by fun_prop
    have hplΘ : ∀ q, pl (Θ q) = k i (pl q) := fun q => by
      ext l; fin_cases l <;> simp [pl, Θ]
    have hΘS : MapsTo Θ S S := fun q hq => by
      rw [mem_ofPred_eq, hplΘ]; exact norm_lt_of_norm_lt hk hρ hq
    have hKQ : ∀ q ∈ S, squeezeRays F ρ (fun i => k i) (Q q) = Q (Θ q) := fun q hq => by
      simp only [Q, squeezeRays_apply hne hray _ (Real.exp_pos _) hq, hplΘ]
      simp [Θ]
    have hnhds : 𝓝 (Q q₀) ≤ map Q (𝓝 q₀) := fun s hs => by
      obtain ⟨O, hOs, hO, hq⟩ := _root_.mem_nhds_iff.1 (mem_map.1 hs)
      refine mem_of_superset ((isOpen_image_of_continuousOn_injOn (hO.inter hS)
        (hQ.mono inter_subset_right) (hQi.mono inter_subset_right)).mem_nhds
        ⟨q₀, ⟨hq, hq₀⟩, rfl⟩) (image_subset_iff.2 fun q hq => hOs hq.1)
    rw [ContinuousAt, ← hQ0, hKQ q₀ hq₀]
    refine Tendsto.mono_left (tendsto_map'_iff.2 ?_) hnhds
    exact (((hQ.continuousAt (hS.mem_nhds (hΘS hq₀))).comp hΘ.continuousAt)).tendsto.congr'
      (eventuallyEq_of_mem (hS.mem_nhds hq₀) fun q hq => (hKQ q hq).symm)
  · have hfix : ∀ y, y ≠ 0 → (∀ (i : ι) (a : ℝ) (u : EuclideanSpace ℝ (Fin 2)), 0 < a → ‖u‖ < ρ →
        a • F i u = y → L ≤ ‖u‖) → squeezeRays F ρ (fun i => k i) y = y := fun y _ hy => by
      by_cases h' : ∃ (i : ι) (a : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
          0 < a ∧ ‖u‖ < ρ ∧ a • F i u = y
      · obtain ⟨i, a, u, ha, hu, rfl⟩ := h'
        rw [squeezeRays_apply hne hray _ ha hu, hk i u (hy i a u ha hu rfl)]
      · rw [squeezeRays, dif_neg h']
    set D : Set (EuclideanSpace ℝ (Fin 3)) :=
      ⋃ i, (fun u => ‖F i u‖⁻¹ • F i u) '' closedBall 0 L
    have hD : IsClosed D := isClosed_iUnion_of_finite fun i => by
      have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 2)) L ⊆ ball 0 ρ :=
        closedBall_subset_ball hρ
      exact ((isCompact_closedBall _ _).image_of_continuousOn ((((hF i).mono hsub).norm.inv₀
        fun u hu => norm_ne_zero_iff.2 (hne i u (mem_ball_zero_iff.1 (hsub hu)))).smul
          ((hF i).mono hsub))).isClosed
    set W : Set (EuclideanSpace ℝ (Fin 3)) := {0}ᶜ ∩ (fun y => ‖y‖⁻¹ • y) ⁻¹' Dᶜ
    have hW : IsOpen W :=
      ((continuous_norm.continuousOn.inv₀ fun y hy => norm_ne_zero_iff.2 hy).smul
        continuousOn_id).isOpen_inter_preimage isOpen_compl_singleton hD.isOpen_compl
    have hWfix : ∀ y ∈ W, squeezeRays F ρ (fun i => k i) y = y := fun y hy =>
      hfix y hy.1 fun i a u ha hu e => by
        by_contra hlt
        refine hy.2 (mem_iUnion.2 ⟨i, u, mem_closedBall_zero_iff.2 (not_le.1 hlt).le, ?_⟩)
        have hn := norm_ne_zero_iff.2 (hne i u hu)
        simp only [← e, norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_smul]
        congr 1
        field_simp
    have hxW : x ∈ W := ⟨hx, fun hm => by
      obtain ⟨i, u, hu, e⟩ := mem_iUnion.1 hm
      have hu' : ‖u‖ < ρ := (mem_closedBall_zero_iff.1 hu).trans_lt hρ
      simp only at e
      refine h ⟨i, ‖x‖ * ‖F i u‖⁻¹, u, mul_pos (norm_pos_iff.2 hx)
        (inv_pos.2 (norm_pos_iff.2 (hne i u hu'))), hu', ?_⟩
      rw [mul_smul, e, smul_inv_smul₀ (norm_ne_zero_iff.2 hx)]⟩
    exact continuousAt_id.congr
      (eventuallyEq_of_mem (hW.mem_nhds hxW) fun y hy => (hWfix y hy).symm)

omit [Finite ι] hF in
theorem squeezeRays_leftInverse :
    LeftInverse (squeezeRays F ρ fun i => (k i).symm) (squeezeRays F ρ fun i => k i) := fun x => by
  by_cases h : ∃ (i : ι) (a : ℝ) (u : EuclideanSpace ℝ (Fin 2)), 0 < a ∧ ‖u‖ < ρ ∧ a • F i u = x
  · obtain ⟨i, a, u, ha, hu, rfl⟩ := h
    rw [squeezeRays_apply hne hray _ ha hu,
      squeezeRays_apply hne hray _ ha (norm_lt_of_norm_lt hk hρ hu), Homeomorph.symm_apply_apply]
  · rw [show squeezeRays F ρ (fun i => k i) x = x by rw [squeezeRays, dif_neg h],
      squeezeRays, dif_neg h]

/-- Discs of rays moved by compactly supported homeomorphisms of their parameters. -/
theorem exists_equivariant_squeeze :
    ∃ K K' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      LeftInverse K' K ∧ LeftInverse K K' ∧ K 0 = 0 ∧ ContinuousOn K {0}ᶜ ∧
      ContinuousOn K' {0}ᶜ ∧ (∀ a : ℝ, 0 < a → ∀ x, K (a • x) = a • K x) ∧
      ∀ i u, ‖u‖ < ρ → K (F i u) = F i (k i u) := by
  have hk' : ∀ i u, L ≤ ‖u‖ → (k i).symm u = u := fun i u hu => by
    rw [Homeomorph.symm_apply_eq, hk i u hu]
  have happ := fun {i} {a : ℝ} {u} (ha : 0 < a) (hu : ‖u‖ < ρ) =>
    squeezeRays_apply (i := i) (a := a) (u := u) hne hray (fun i => k i) ha hu
  refine ⟨squeezeRays F ρ fun i => k i, squeezeRays F ρ fun i => (k i).symm,
    squeezeRays_leftInverse hρ hne hray hk, ?_, ?_, fun x hx =>
      (continuousAt_squeezeRays hρ hF hne hray hk hx).continuousWithinAt, fun x hx =>
      (continuousAt_squeezeRays hρ hF hne hray hk' hx).continuousWithinAt, fun b hb x => ?_,
    fun i u hu => by simpa using happ (i := i) one_pos hu⟩
  · simpa using squeezeRays_leftInverse (k := fun i => (k i).symm) hρ hne hray hk'
  · rw [squeezeRays, dif_neg]
    rintro ⟨i, a, u, ha, hu, e⟩
    exact hne i u hu ((smul_eq_zero.1 e).resolve_left ha.ne')
  · by_cases h : ∃ (i : ι) (a : ℝ) (u : EuclideanSpace ℝ (Fin 2)), 0 < a ∧ ‖u‖ < ρ ∧ a • F i u = x
    · obtain ⟨i, a, u, ha, hu, rfl⟩ := h
      rw [smul_smul, happ (mul_pos hb ha) hu, happ ha hu, smul_smul]
    · have h' : ¬∃ (i : ι) (a : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
          0 < a ∧ ‖u‖ < ρ ∧ a • F i u = b • x := by
        rintro ⟨i, a, u, ha, hu, e⟩
        exact h ⟨i, b⁻¹ * a, u, mul_pos (inv_pos.2 hb) ha, hu, by
          rw [mul_smul, e, inv_smul_smul₀ hb.ne']⟩
      rw [squeezeRays, dif_neg h', squeezeRays, dif_neg h]

end Canon
