import Canon.TangleGeneral.Higher.Proofs.Birth.Near

/-!
# An open condition on the data along a moving axis

In smooth coordinates of a family the data along the axis depend continuously on the point, the
frame and the second derivative, and the frames orthonormal for positive forms varying
continuously stay in a compact set.  So where the data in all these frames lie in an open condition
at one point of the axis with one second derivative, so do they nearby.

## Main results

* `TangleGeneral.Higher.eventually_orthoAxisValue`: the data in all orthonormal frames nearby.
-/

open Set Filter Metric Canon.Bordism CobordismGeneral CobordismGeneral.Generation
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {n : ℕ} {p : Fin (n + 1)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : (Fin (n + 1) → ℝ) × E → ℝ} {O : Set ((Fin (n + 1) → ℝ) × E)}
  {Z Lab : Type} [TopologicalSpace Z] [TopologicalSpace Lab]

/-- The frames orthonormal for a form close to a positive one are bounded. -/
theorem exists_eventually_orthonormal_bound
    {G : Z → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ} (hG : Continuous G) {z₀ : Z}
    (hpos : ∀ u, u ≠ 0 → 0 < G z₀ u u) :
    ∃ R, ∀ᶠ z in 𝓝 z₀, ∀ M : Fin (n + 1) → Fin (n + 1) → ℝ,
      (∀ i, G z (M i) (M i) = 1) → M ∈ closedBall 0 R := by
  obtain ⟨δ, hδ, hδG⟩ := (isCompact_sphere (0 : Fin (n + 1) → ℝ) 1).exists_forall_le'
    (f := fun u ↦ G z₀ u u)
    ((G z₀).continuous.clm_apply continuous_id).continuousOn (a := 0)
    fun u hu ↦ hpos u fun h ↦ by simp [h] at hu
  refine ⟨max 1 (2 / δ), ((isCompact_sphere (0 : Fin (n + 1) → ℝ) 1)
    |>.eventually_forall_of_forall_eventually
      (P := fun z u ↦ δ / 2 < G z u u) fun u hu ↦ ?_).mono fun z hz M hM ↦ ?_⟩
  · have hc : Continuous fun x : Z × (Fin (n + 1) → ℝ) ↦ G x.1 x.2 x.2 :=
      ((hG.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
    exact (hc.tendsto (z₀, u)).eventually_const_lt (by linarith [hδG u hu])
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_of_le_left zero_le_one)]
  intro i
  rcases le_or_gt ‖M i‖ 1 with h | h
  · exact h.trans (le_max_left _ _)
  refine le_max_of_le_right ?_
  have hu := hz (‖M i‖⁻¹ • M i) (by
    rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm (norm_pos_iff.1 (zero_lt_one.trans h)))
  simp only [map_smul, smul_apply, smul_eq_mul, hM i, mul_one] at hu
  rw [le_div_iff₀ hδ]
  have hn : 0 < ‖M i‖ := zero_lt_one.trans h
  have h₁ : δ / 2 * (‖M i‖ * ‖M i‖) < 1 := by
    have := mul_lt_mul_of_pos_right hu (mul_pos hn hn)
    rwa [show ‖M i‖⁻¹ * ‖M i‖⁻¹ * (‖M i‖ * ‖M i‖) = 1 by field_simp] at this
  nlinarith

/-- **The data in all orthonormal frames nearby**: near a point of the axis where with a second
derivative they lie in an open condition, they do so with second derivatives near it. -/
theorem eventually_orthoAxisValue (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O)
    {Q : CriticalData (n + 1) Lab → Prop} (hQ : IsOpenCondition Q)
    {q : Z → (Fin (n + 1) → ℝ) × E} (hq : Continuous q) (hqO : ∀ z, q z ∈ O)
    (hqax : ∀ z, (q z).1 = Pi.single p ((q z).1 p))
    {A : Z → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} (hA : Continuous A)
    {G : Z → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ} (hG : Continuous G)
    {L : Z × (Fin (n + 1) → Fin (n + 1) → ℝ) → Lab} (hL : Continuous L) {c : Z → ℝ}
    (hc : Continuous c) {z₀ : Z} (hpos : ∀ u, u ≠ 0 → 0 < G z₀ u u)
    (h : ∀ M : Fin (n + 1) → Fin (n + 1) → ℝ,
      (∀ i j, G z₀ (M i) (M j) = if i = j then 1 else 0) →
        Q (ofJet (axisJet (fun y ↦ F (y, (q z₀).2)) p ((q z₀).1 p) (A z₀) M (L (z₀, M))
          (c z₀)))) :
    ∀ᶠ z in 𝓝 z₀, ∀ M : Fin (n + 1) → Fin (n + 1) → ℝ,
      (∀ i j, G z (M i) (M j) = if i = j then 1 else 0) →
        Q (ofJet (axisJet (fun y ↦ F (y, (q z).2)) p ((q z).1 p) (A z) M (L (z, M)) (c z))) := by
  let J : Z × (Fin (n + 1) → Fin (n + 1) → ℝ) → CriticalJet (n + 1) Lab := fun x ↦
    axisJet (fun y ↦ F (y, (q x.1).2)) p ((q x.1).1 p) (A x.1) x.2 (L x) (c x.1)
  have hmem : ∀ z, ((Pi.single p ((q z).1 p) : Fin (n + 1) → ℝ), (q z).2) ∈ O := fun z ↦ by
    rw [← hqax]
    exact hqO z
  have hsymm : ∀ x u v, (J x).1 u v = (J x).1 v u := fun x u v ↦ by
    have h2 : ContDiffAt ℝ 2 (fun y ↦ F (y, (q x.1).2)) (Pi.single p ((q x.1).1 p)) :=
      (((hF.contDiffAt (hO.mem_nhds (hmem x.1))).of_le
          (WithTop.coe_le_coe.2 le_top)).comp (f := fun y ↦ (y, (q x.1).2)) _
            (contDiffAt_id.prodMk contDiffAt_const) :)
    rw [axisJet_hessian, axisJet_hessian, (h2.isSymmSndFDerivAt (by simp)).eq]
    ring
  have hJ : Continuous J := by
    let π : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) × E :=
      fun y ↦ (y.1, y.2.1)
    have hπ : ContDiff ℝ ∞ π := contDiff_fst.prodMk contDiff_snd.fst
    have hm : Continuous fun x : Z × (Fin (n + 1) → Fin (n + 1) → ℝ) ↦
        ((((q x.1).1, (q x.1).2, x.2), c x.1) :
          ((Fin (n + 1) → ℝ) × E × (Fin (n + 1) → Fin (n + 1) → ℝ)) × ℝ) :=
      (((hq.comp continuous_fst).fst).prodMk (((hq.comp continuous_fst).snd).prodMk
        continuous_snd)).prodMk (hc.comp continuous_fst)
    have hjet := (continuousOn_axisJet (p := p) (hO.preimage hπ.continuous)
      (hF.comp hπ.contDiffOn fun y hy ↦ hy) (A := fun _ ↦ 0) continuousOn_const
      (M := fun y ↦ y.2.2) continuous_snd.snd.continuousOn (L := fun _ ↦ 0)
      continuousOn_const).comp_continuous hm fun x ↦ ⟨hqO x.1, hmem x.1⟩
    have hM : Continuous fun x : Z × (Fin (n + 1) → Fin (n + 1) → ℝ) ↦ frameMap x.2 :=
      (continuous_finsetSum _ fun i _ ↦
        (ContinuousLinearMap.smulRightL ℝ (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ)
          (ContinuousLinearMap.proj i : (Fin (n + 1) → ℝ) →L[ℝ] ℝ)).continuous.comp
            (continuous_apply i)).comp continuous_snd
    exact hjet.fst.prodMk
      (hjet.snd.fst.prodMk (((hA.comp continuous_fst).clm_comp hM).prodMk hL))
  let Ω : Set (Z × (Fin (n + 1) → Fin (n + 1) → ℝ)) := {x | Q (ofJet (J x))}
  have hΩ : IsOpen Ω := hQ.isOpen.preimage (hJ.subtype_mk hsymm)
  obtain ⟨R, hR⟩ := exists_eventually_orthonormal_bound hG hpos
  have hclosed : IsClosed {x : Z × (Fin (n + 1) → Fin (n + 1) → ℝ) |
      ∀ i j, G x.1 (x.2 i) (x.2 j) = if i = j then 1 else 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq
      (((hG.comp continuous_fst).clm_apply ((continuous_apply i).comp continuous_snd)).clm_apply
        ((continuous_apply j).comp continuous_snd)) continuous_const
  have hnear := (isCompact_closedBall (0 : Fin (n + 1) → Fin (n + 1) → ℝ) R)
    |>.eventually_forall_of_forall_eventually (x₀ := z₀)
      (P := fun z M ↦ (∀ i j, G z (M i) (M j) = if i = j then 1 else 0) → (z, M) ∈ Ω)
      fun M _ ↦ ?_
  · filter_upwards [hR, hnear] with z hz hgood M hM
    exact hgood M (hz M fun i ↦ by simp [hM i i]) hM
  · by_cases hM₀ : ∀ i j, G z₀ (M i) (M j) = if i = j then 1 else 0
    · exact (hΩ.eventually_mem (show (z₀, M) ∈ Ω from h M hM₀)).mono fun x hx _ ↦ hx
    · exact (hclosed.isOpen_compl.eventually_mem
        (show (z₀, M) ∈ _ from hM₀)).mono fun x hx hx' ↦ absurd hx' hx

end TangleGeneral.Higher
