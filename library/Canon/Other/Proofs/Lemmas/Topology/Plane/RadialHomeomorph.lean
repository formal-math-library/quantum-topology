import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Radial homeomorphisms of the plane

A new length that grows along each ray, vanishes at the origin and is the usual one far away gives
a homeomorphism of the plane that keeps the rays. So a homogeneous gauge on a disc is that of a
homeomorphism supported in a larger one, and homeomorphisms with disjoint supports combine.

## Main results

* `Canon.exists_homeomorph_radial`
* `Canon.exists_homeomorph_gauge`: the homogeneous case on a disc.
* `Canon.exists_homeomorph_of_disjoint_supports`
-/

noncomputable section

open Set Metric Filter Function
open scoped Topology

namespace Canon

/-- A homeomorphism of the plane that keeps the rays and has a prescribed length. -/
theorem exists_homeomorph_radial {ψ : ℂ → ℝ} (hψ : Continuous ψ) (h0 : ψ 0 = 0) {R : ℝ}
    (hR : ∀ u, R ≤ ‖u‖ → ψ u = ‖u‖)
    (hmono : ∀ u : ℂ, ‖u‖ = 1 → StrictMonoOn (fun t : ℝ ↦ ψ (t • u)) (Ici 0)) :
    ∃ h : ℂ ≃ₜ ℂ, ∀ u, h u = (ψ u / ‖u‖) • u := by
  have hdir : ∀ {u : ℂ}, u ≠ 0 → ‖‖u‖⁻¹ • u‖ = 1 := fun h ↦ norm_smul_inv_norm (𝕜 := ℝ) h
  have hpos : ∀ u : ℂ, u ≠ 0 → 0 < ψ u := fun u hu ↦ by
    have h := hmono (‖u‖⁻¹ • u) (hdir hu) self_mem_Ici
      (show ‖u‖ ∈ Ici (0 : ℝ) from norm_nonneg u) (norm_pos_iff.2 hu)
    simp only [zero_smul, smul_inv_smul₀ (norm_ne_zero_iff.2 hu)] at h
    rwa [h0] at h
  set f : ℂ → ℂ := fun u ↦ (ψ u / ‖u‖) • u
  have hn : ∀ u, ‖f u‖ = ψ u := fun u ↦ by
    rcases eq_or_ne u 0 with rfl | hu
    · simp [f, h0]
    · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hpos u hu).le (norm_nonneg u)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu)]
  have hfdir : ∀ u : ℂ, u ≠ 0 → ‖f u‖⁻¹ • f u = ‖u‖⁻¹ • u := fun u hu ↦ by
    rw [hn, smul_smul, div_eq_mul_inv, inv_mul_cancel_left₀ (hpos u hu).ne']
  have hc : Continuous f := continuous_iff_continuousAt.2 fun u ↦ by
    rcases eq_or_ne u 0 with rfl | hu
    · rw [ContinuousAt, show f 0 = 0 by simp [f]]
      exact squeeze_zero_norm (fun v ↦ (hn v).le) (hψ.tendsto' 0 0 h0)
    · exact (hψ.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.2 hu)).smul
        continuousAt_id
  have hinj : Injective f := fun u v h ↦ by
    have hψe : ψ u = ψ v := by rw [← hn, h, hn]
    rcases eq_or_ne u 0 with rfl | hu
    · exact (not_ne_iff.1 fun hv ↦ (hpos v hv).ne' (hψe ▸ h0)).symm
    · have hv : v ≠ 0 := fun hv ↦ (hpos u hu).ne' (by rw [hψe, hv, h0])
      have he := hfdir u hu
      rw [h, hfdir v hv] at he
      have hu' : ‖u‖ • (‖u‖⁻¹ • u) = u := smul_inv_smul₀ (norm_ne_zero_iff.2 hu) u
      have hv' : ‖v‖ • (‖u‖⁻¹ • u) = v := by rw [← he, smul_inv_smul₀ (norm_ne_zero_iff.2 hv)]
      have := (hmono _ (hdir hu)).injOn (norm_nonneg u) (norm_nonneg v)
        (show ψ (‖u‖ • (‖u‖⁻¹ • u)) = ψ (‖v‖ • (‖u‖⁻¹ • u)) by rw [hu', hv', hψe])
      exact hu'.symm.trans ((congrArg (fun t : ℝ ↦ t • (‖u‖⁻¹ • u)) this).trans hv')
  have hsurj : Surjective f := fun w ↦ by
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨0, by simp [f]⟩
    set e : ℂ := ‖w‖⁻¹ • w
    have hM : ‖max R ‖w‖ • e‖ = max R ‖w‖ := by
      rw [norm_smul, hdir hw, mul_one,
        Real.norm_of_nonneg ((norm_nonneg w).trans (le_max_right _ _))]
    obtain ⟨t, ⟨ht, -⟩, htw⟩ := intermediate_value_Icc ((norm_nonneg w).trans (le_max_right R ‖w‖))
      (f := fun t : ℝ ↦ ψ (t • e)) (hψ.comp (by fun_prop)).continuousOn
      (show ‖w‖ ∈ Icc (ψ ((0 : ℝ) • e)) (ψ (max R ‖w‖ • e)) by
        rw [zero_smul, h0, hR _ (hM.symm ▸ le_max_left R ‖w‖), hM]
        exact ⟨norm_nonneg w, le_max_right _ _⟩)
    simp only at htw
    have ht0 : t ≠ 0 := fun h ↦ norm_ne_zero_iff.2 hw (by rw [← htw, h, zero_smul, h0])
    refine ⟨t • e, ?_⟩
    simp only [f, htw]
    rw [norm_smul, hdir hw, mul_one, Real.norm_of_nonneg ht, smul_smul,
      div_mul_cancel₀ _ ht0, smul_inv_smul₀ (norm_ne_zero_iff.2 hw)]
  have hh : IsHomeomorph f := ⟨hc, fun U hU ↦
    isOpen_image_of_continuousOn_injOn hU hc.continuousOn hinj.injOn, hinj, hsurj⟩
  exact ⟨hh.homeomorph f, fun u ↦ rfl⟩

/-- A homeomorphism supported in a disc that multiplies the length on a smaller disc by a
homogeneous gauge. -/
theorem exists_homeomorph_gauge {N : ℂ → ℝ} (hN : Continuous N)
    (hhom : ∀ t : ℝ, 0 ≤ t → ∀ u, N (t • u) = t * N u) (hpos : ∀ u ≠ 0, 0 < N u) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hlt : ∀ u : ℂ, ‖u‖ = 1 → r * N u < R) :
    ∃ h : ℂ ≃ₜ ℂ, (∀ u, R ≤ ‖u‖ → h u = u) ∧ ∀ u, ‖u‖ ≤ r → h u = (N u / ‖u‖) • u := by
  have hd : 0 < R - r := sub_pos.2 hrR
  set q : ℝ := r / (R - r)
  have hq : 0 < q := div_pos hr hd
  set c : ℝ → ℝ := fun t ↦ max 0 (min 1 (q * (R - t) / max t r))
  have hcc : Continuous c := continuous_const.max (continuous_const.min
    (Continuous.div (by fun_prop) (by fun_prop) fun t ↦ (hr.trans_le (le_max_right t r)).ne'))
  have hc1 : ∀ t, t ≤ r → c t = 1 := fun t ht ↦ by
    have : (1 : ℝ) ≤ q * (R - t) / max t r := by
      rw [max_eq_right ht, le_div_iff₀ hr, one_mul, show q * (R - t) = r * ((R - t) / (R - r)) by
        simp only [q]; ring]
      exact le_mul_of_one_le_right hr.le ((one_le_div hd).2 (by linarith))
    simp [c, min_eq_left this]
  have hc0 : ∀ t, R ≤ t → c t = 0 := fun t ht ↦ by
    refine max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg ?_ ?_))
    · exact mul_nonpos_of_nonneg_of_nonpos hq.le (by linarith)
    · exact hr.le.trans (le_max_right _ _)
  have htent : ∀ t, 0 ≤ t → t * c t = max 0 (min t (q * (R - t))) := fun t ht ↦ by
    rcases le_or_gt t r with h | h
    · have : t ≤ q * (R - t) := h.trans (by
        rw [show q * (R - t) = r * ((R - t) / (R - r)) by simp only [q]; ring]
        exact le_mul_of_one_le_right hr.le ((one_le_div hd).2 (by linarith)))
      rw [hc1 t h, min_eq_left this, max_eq_right ht, mul_one]
    · simp only [c]
      rw [max_eq_left h.le, mul_max_of_nonneg _ _ ht, mul_min_of_nonneg _ _ ht, mul_zero, mul_one,
        mul_div_cancel₀ _ (hr.trans h).ne']
  obtain ⟨h, hh⟩ := exists_homeomorph_radial (ψ := fun u ↦ ‖u‖ + (N u - ‖u‖) * c ‖u‖)
    (R := R) (by fun_prop)
    (by simp [show N 0 = 0 by simpa using hhom 0 le_rfl 0])
    (fun u hu ↦ by simp [hc0 _ hu]) fun e he s hs t ht hst ↦ by
      rw [mem_Ici] at hs ht
      simp only [norm_smul, he, mul_one, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht,
        hhom _ hs, hhom _ ht]
      have hk : 0 < N e := hpos e fun h ↦ by simp [h] at he
      have hkR := hlt e he
      set T : ℝ → ℝ := fun t ↦ max 0 (min t (q * (R - t)))
      have hTs : s * c s = T s := htent s hs
      have hTt : t * c t = T t := htent t ht
      have h1 : T t ≤ T s + (t - s) := by
        have := le_max_left 0 (min s (q * (R - s)))
        have := le_max_right 0 (min s (q * (R - s)))
        refine max_le (by simp only [T]; linarith) ?_
        have hm : min t (q * (R - t)) ≤ min s (q * (R - s)) + (t - s) := by
          rw [← sub_le_iff_le_add]
          exact le_min (by linarith [min_le_left t (q * (R - t))])
            (by linarith [min_le_right t (q * (R - t)),
              mul_le_mul_of_nonneg_left (show R - t ≤ R - s by linarith) hq.le])
        simp only [T]; linarith
      have h2 : T s ≤ T t + q * (t - s) := by
        have := le_max_left 0 (min t (q * (R - t)))
        have := le_max_right 0 (min t (q * (R - t)))
        have hqt : 0 < q * (t - s) := mul_pos hq (sub_pos.2 hst)
        refine max_le (by simp only [T]; linarith) ?_
        have hm : min s (q * (R - s)) ≤ min t (q * (R - t)) + q * (t - s) := by
          rw [← sub_le_iff_le_add]
          exact le_min (by linarith [min_le_left s (q * (R - s))])
            (by linarith [min_le_right s (q * (R - s))])
        simp only [T]; linarith
      have hgoal : s + (N e - 1) * T s < t + (N e - 1) * T t := by
        rcases le_total 1 (N e) with hk1 | hk1
        · have hq' : (N e - 1) * q < 1 := by
            simp only [q]
            rw [← mul_div_assoc, div_lt_one hd]
            nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hk1),
            mul_pos (sub_pos.2 hq') (sub_pos.2 hst)]
        · nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hk1),
            mul_pos hk (sub_pos.2 hst)]
      rw [← hTs, ← hTt] at hgoal
      linarith
  refine ⟨h, fun u hu ↦ ?_, fun u hu ↦ by simp [hh, hc1 _ hu]⟩
  rw [hh]
  have : u ≠ 0 := fun h' ↦ by simp [h'] at hu; linarith
  simp [hc0 _ hu, this]

/-- Homeomorphisms supported in disjoint sets combine to one. -/
theorem exists_homeomorph_of_disjoint_supports {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (f : ι → X ≃ₜ X) (U : ι → Set X) (hU : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (hf : ∀ i, ∀ x ∉ U i, f i x = x) :
    ∃ H : X ≃ₜ X, (∀ i, ∀ x ∈ U i, H x = f i x) ∧ ∀ x, (∀ i, x ∉ U i) → H x = x := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, ∃ H : X ≃ₜ X, (∀ i ∈ s, ∀ x ∈ U i, H x = f i x) ∧
      ∀ x, (∀ i ∈ s, x ∉ U i) → H x = x by
    obtain ⟨H, h1, h2⟩ := key Finset.univ
    exact ⟨H, fun i ↦ h1 i (Finset.mem_univ i), fun x hx ↦ h2 x fun i _ ↦ hx i⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl X, by simp, fun _ _ ↦ rfl⟩
  | @insert a s ha ih =>
    obtain ⟨H, h1, h2⟩ := ih
    have hmaps : ∀ i, ∀ x ∈ U i, f i x ∈ U i := fun i x hx ↦ by
      by_contra h
      exact h ((f i).injective (hf i _ h) |>.symm ▸ hx)
    refine ⟨H.trans (f a), fun i hi x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [Homeomorph.trans_apply]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [h2 x fun j hj h ↦ disjoint_left.1 (hU (ne_of_mem_of_not_mem hj ha)) h hx]
      · rw [h1 i hi x hx, hf a _ fun h ↦
          disjoint_left.1 (hU (ne_of_mem_of_not_mem hi ha).symm) h (hmaps i x hx)]
    · simp only [Homeomorph.trans_apply]
      rw [h2 x fun j hj ↦ hx j (Finset.mem_insert_of_mem hj), 
        hf a _ (hx a (Finset.mem_insert_self a s))]

end Canon

end
