import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarEnds
import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Band
import Canon.Other.Proofs.Lemmas.Topology.Plane.PunctureCuts

/-!
# Winding about a point, counted modulo two

A point off a subset of the plane gives a homomorphism on its fundamental group to a group of
exponent two, which sees a core or a circle at an end according to the side the point is on.

## Main results

* `Canon.AxisPunctures.exists_parityHom`: the homomorphism;
* `Canon.AxisPunctures.none_mem_farEnds_iff`: infinity beyond a core.
-/

noncomputable section

open Set Function Metric Filter Topology
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon.AxisPunctures

variable {n : ℕ}

/-- Whether infinity is beyond a core does not depend on the punctures. -/
theorem none_mem_farEnds_iff {b : ℝ × ℝ → ℂ} (hb : IsAnnularBand 𝓘(ℝ, ℂ) b)
    (hn : range b ⊆ complement n) (s : Bool) :
    (none : Option (Fin n)) ∈ farEnds n b s ↔ ∃ R, ∀ z : ℂ, R < ‖z‖ → z ∈ sideRegion b (!s) := by
  rw [mem_farEnds hb hn]
  refine ⟨fun h => ?_, fun ⟨R, hR⟩ => isEndIn_none hR⟩
  obtain ⟨R, s', hR⟩ := exists_forall_lt_norm hb
  rcases Bool.eq_or_eq_not s' (!s) with rfl | rfl
  · exact ⟨R, hR⟩
  · exact (h.not_of_disjoint
      ((disjoint_sideRegion hb (!s)).mono inter_subset_left inter_subset_left)
      (isEndIn_none hR)).elim

/-- A homomorphism counting, modulo two, the winding about a point. -/
theorem exists_parityHom {Y : Set ℂ} (y : Y) {p : ℂ} (hp : p ∉ Y) {A : Type*} [CommGroup A]
    (hA : ∀ a : A, a * a = 1) (a : A) :
    ∃ χ : FundamentalGroup Y y →* A,
      (∀ {b : ℝ × ℝ → ℂ} (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) {s : Bool}
        (_ : ∀ q, b q = p → coreSide s * q.2 ≤ -1) {u : ℝ} (he : ∀ t, b (t, u) ∈ Y)
        (z : FundamentalGroup Y y), 0 < coreSide s * u → IsLoopClass z (cls (edgeLoop hb u he)) →
          (((p ∈ sideRegion b (!s)) ↔ ∃ R, ∀ w : ℂ, R < ‖w‖ → w ∈ sideRegion b (!s)) → χ z = 1) ∧
          (¬((p ∈ sideRegion b (!s)) ↔ ∃ R, ∀ w : ℂ, R < ‖w‖ → w ∈ sideRegion b (!s)) → χ z = a)) ∧
      (∀ {n : ℕ} (m : Fin n) {r : ℝ} (hr : 0 < r)
        (h : ∀ r' ∈ Ioc 0 r, ∀ t, endPoint (some m) r' t ∈ Y) (z : FundamentalGroup Y y),
          IsLoopClass z (cls (endLoop (some m) r (h r ⟨hr, le_rfl⟩))) →
            (p = ((m : ℕ) : ℂ) → χ z = a) ∧ (p ≠ ((m : ℕ) : ℂ) → χ z = 1)) ∧
      ∀ {n : ℕ} {r : ℝ} (hr : 0 < r)
        (h : ∀ r' ∈ Ioc 0 r, ∀ t, endPoint (none : Option (Fin n)) r' t ∈ Y)
        (z : FundamentalGroup Y y),
          IsLoopClass z (cls (endLoop none r (h r ⟨hr, le_rfl⟩))) → χ z = a := by
  -- translate the point to the puncture of the plane with one puncture
  have hT : ∀ w : Y, (w : ℂ) - p ∈ complement 1 := fun w k hk => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact hp (by rw [← show (w : ℂ) = p by simpa [sub_eq_zero] using hk]; exact w.2)
  let τ : C(Y, complement 1) := ⟨fun w => ⟨(w : ℂ) - p, hT w⟩, by fun_prop⟩
  have hpc : PathConnectedSpace (complement 1) := isPathConnected_iff_pathConnectedSpace.1
    ((isOpen_complement.isConnected_iff_isPathConnected).1 ⟨⟨_, (base 1).2⟩, by
      simpa using isPreconnected_inter_complement (n := 1) isOpen_univ isPreconnected_univ⟩)
  let w₀ : Path (τ y) (base 1) := PathConnectedSpace.somePath _ _
  obtain ⟨e, he1, hespan⟩ := exists_exponentHom (n := 1) 0
  let χ₁ : FundamentalGroup (complement 1) (base 1) →* A := (zpowersHom A a).comp e
  have hend : ∀ l : Option (Fin 1), χ₁ (endWord l) = a := fun l => by
    cases l with
    | some k =>
      obtain rfl : k = 0 := Subsingleton.elim _ _
      simp [χ₁, endWord, he1]
    | none => simp [χ₁, endWord, hespan]
  have hconj : ∀ (l : Option (Fin 1)) (z g : FundamentalGroup (complement 1) (base 1)),
      (z = g * endWord l * g⁻¹ ∨ z = g * (endWord l)⁻¹ * g⁻¹) → χ₁ z = a := by
    rintro l z g (rfl | rfl)
    · rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, hend]
    · rw [map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, hend, inv_eq_iff_mul_eq_one, hA]
  let F : FundamentalGroup Y y →* FundamentalGroup (complement 1) (base 1) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath w₀).toMonoidHom.comp
      (FundamentalGroup.map τ y)
  refine ⟨χ₁.comp F, ?_, ?_, ?_⟩
  · intro b hb s hpb u he z hu hz
    -- squeeze the band away from the point, then translate it
    let φ : ℝ → ℝ := fun v => (1 / 4) * Real.arctan v
    have hφ1 : ∀ v, |φ v| < 1 := fun v => by
      simp only [φ, abs_mul]
      rw [abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)]
      have := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan v, Real.arctan_lt_pi_div_two v⟩
      linarith [Real.pi_le_four]
    have hφs : ∀ v, 0 < coreSide s * v → 0 < coreSide s * φ v := fun v hv => by
      cases s <;> simp [coreSide, φ] at hv ⊢
      · exact mul_neg_of_pos_of_neg (by norm_num) (Real.arctan_lt_zero.2 hv)
      · exact hv
    have hb' : IsAnnularBand 𝓘(ℝ, ℂ) fun q => b (q.1, φ q.2) :=
      hb.comp_height (contDiff_const.mul Real.contDiff_arctan)
        (fun v w h => Real.arctan_injective (mul_left_cancel₀ (by norm_num) h))
        fun v => by rw [((Real.hasDerivAt_arctan v).const_mul _).deriv]; positivity
    have hside : ∀ s', sideRegion (fun q => b (q.1, φ q.2)) s' = sideRegion b s' := fun s' => by
      have hpos : 0 < coreSide s' * φ (coreSide s') := by
        cases s' <;> simp [coreSide, φ, Real.pi_pos]
      show connectedComponentIn (range fun t => b (t, φ 0))ᶜ _ = _
      rw [show φ 0 = 0 by simp [φ]]
      exact (connectedComponentIn_eq (apply_mem_sideRegion hb 0 hpos)).symm
    let b₂ : ℝ × ℝ → ℂ := fun q => b (q.1, φ q.2) - p
    have hb₂ : IsAnnularBand 𝓘(ℝ, ℂ) b₂ :=
      ⟨contMDiff_iff_contDiff.2 ((contMDiff_iff_contDiff.1 hb'.contMDiff).sub contDiff_const),
        fun x t => congrArg (· - p) (hb'.periodic x t),
        fun q q' h => hb'.injective_mod q q' (sub_left_injective h), fun q => by
          have := hb'.bijective_mfderiv q
          rw [mfderiv_eq_fderiv] at this ⊢
          rwa [fderiv_sub_const]⟩
    have hp2 : ∀ q : ℝ × ℝ, b (q.1, φ q.2) ≠ p := fun q hq => by
      have := hpb _ hq
      have := abs_lt.1 (hφ1 q.2)
      cases s <;> simp [coreSide] at * <;> linarith
    have hn₂ : range b₂ ⊆ complement 1 := by
      rintro _ ⟨q, rfl⟩ k hk
      obtain rfl : k = 0 := Subsingleton.elim _ _
      exact hp2 q (by simpa [b₂, sub_eq_zero] using hk)
    let h : ℂ ≃ₜ ℂ := Homeomorph.subRight p
    have hside₂ : ∀ s', sideRegion b₂ s' = h '' sideRegion b s' := fun s' => by
      have hm : b (0, φ (coreSide s')) ∈ (range fun t => b (t, φ 0))ᶜ :=
        apply_notMem_core hb' 0 (coreSide_ne_zero s')
      rw [← hside s']
      show _ = h '' connectedComponentIn _ _
      rw [h.image_connectedComponentIn hm, h.image_compl, ← range_comp]
      rfl
    have hsome : (some 0 : Option (Fin 1)) ∈ farEnds 1 b₂ s ↔ p ∈ sideRegion b (!s) := by
      rw [some_mem_farEnds hb₂ hn₂, hside₂]
      simp [h, sub_eq_zero]
    have hnone : (none : Option (Fin 1)) ∈ farEnds 1 b₂ s ↔
        ∃ R, ∀ w : ℂ, R < ‖w‖ → w ∈ sideRegion b (!s) := by
      rw [none_mem_farEnds_iff hb₂ hn₂, hside₂]
      constructor
      · rintro ⟨R, hR⟩
        refine ⟨R + ‖p‖, fun w hw => ?_⟩
        obtain ⟨w', hw', he'⟩ := hR (w - p) (by linarith [norm_sub_norm_le w p])
        rwa [← h.injective (show h w' = h w from he')]
      · rintro ⟨R, hR⟩
        exact ⟨R + ‖p‖, fun w hw => ⟨w + p, hR _ (by
          have := norm_sub_norm_le w (-p); rw [norm_neg, sub_neg_eq_add] at this; linarith),
          show (w + p) - p = w by ring⟩⟩
    -- the class, read on the translated band
    have hu0 : ∀ t, ∀ v ∈ uIcc u (φ u), b (t, v) - p ∈ complement 1 := fun t v hv k hk => by
      obtain rfl : k = 0 := Subsingleton.elim _ _
      have h1 := hpb (t, v) (by simpa [sub_eq_zero] using hk)
      have h2 := hφs u hu
      rcases mem_uIcc.1 hv with h3 | h3 <;> cases s <;> simp [coreSide] at * <;> linarith
    have hz1 : IsLoopClass (F z) (cls (periodLoop (fun t => b (t, u) - p)
        ((hb.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)).sub
          continuous_const)
        (fun t => congrArg (· - p) (hb.periodic t u)) fun t => hT ⟨_, he t⟩)) :=
      ((hz.map τ).base w₀ : _)
    have hz2 : IsLoopClass (F z) (cls (edgeLoop hb₂ u fun t => hn₂ (mem_range_self (t, u)))) :=
      hz1.periodLoop_deform (F := fun x => b (x.1, AffineMap.lineMap u (φ u) x.2) - p)
        ((hb.contMDiff.continuous.comp (continuous_fst.prodMk
          (AffineMap.lineMap_continuous.comp continuous_snd))).sub continuous_const)
        (fun t σ => congrArg (· - p) (hb.periodic t _))
        (fun t σ hσ => hu0 t _ (segment_eq_uIcc u (φ u) ▸ segment_eq_image_lineMap ℝ u (φ u) ▸
          ⟨σ, hσ, rfl⟩)) _ _ _ (fun t => by simp) fun t => by simp [b₂]
    constructor
    · intro hiff
      have hone : F z = 1 := by
        by_cases hP : p ∈ sideRegion b (!s)
        · refine eq_one_of_farEnds_eq_empty hb₂ hn₂ (s := !s) ?_ hz2
          refine eq_empty_iff_forall_notMem.2 fun l hl => ?_
          have hl' : l ∈ farEnds 1 b₂ s := by
            cases l with
            | some k => rw [Subsingleton.elim k 0]; exact hsome.2 hP
            | none => exact hnone.2 (hiff.1 hP)
          rw [mem_farEnds hb₂ hn₂] at hl'
          rw [mem_farEnds hb₂ hn₂, Bool.not_not] at hl
          exact hl.not_of_disjoint ((disjoint_sideRegion hb₂ s).mono inter_subset_left
            inter_subset_left) hl'
        · refine eq_one_of_farEnds_eq_empty hb₂ hn₂ (s := s) ?_ hz2
          refine eq_empty_iff_forall_notMem.2 fun l hl => ?_
          cases l with
          | some k => exact hP (hsome.1 (Subsingleton.elim k 0 ▸ hl))
          | none => exact hP (hiff.2 (hnone.1 hl))
      show χ₁ (F z) = 1
      rw [hone, map_one]
    · intro hiff
      obtain ⟨l, hl⟩ : ∃ l, farEnds 1 b₂ s = {l} := by
        by_cases hP : p ∈ sideRegion b (!s)
        · refine ⟨some 0, eq_singleton_iff_unique_mem.2 ⟨hsome.2 hP, fun l hl => ?_⟩⟩
          cases l with
          | some k => rw [Subsingleton.elim k 0]
          | none => exact absurd (iff_of_true hP (hnone.1 hl)) hiff
        · refine ⟨none, eq_singleton_iff_unique_mem.2 ⟨hnone.2 ?_, fun l hl => ?_⟩⟩
          · by_contra hO; exact hiff (iff_of_false hP hO)
          cases l with
          | some k => exact absurd (hsome.1 (Subsingleton.elim k 0 ▸ hl)) hP
          | none => rfl
      obtain ⟨g, hg⟩ := exists_eq_conj_of_farEnds_eq_singleton hb₂ hn₂ hl hz2
      exact hconj l _ g hg
  · intro n m r hr h z hz
    have hz1 : IsLoopClass (F z) (cls (periodLoop (fun t => endPoint (some m) r t - p)
        ((continuous_endPoint _ r).sub continuous_const)
        (fun t => congrArg (· - p) (endPoint_periodic _ r t))
        fun t => hT ⟨_, h r ⟨hr, le_rfl⟩ t⟩)) := ((hz.map τ).base w₀ : _)
    constructor
    · intro hpm
      have hmem : ∀ t : ℝ, ∀ σ ∈ Icc (0 : ℝ) 1,
          circlePoint 0 ((1 - σ) * r + σ * (1 / 5)) t ∈ complement 1 := fun t σ hσ =>
        circlePoint_mem_complement (by nlinarith [hσ.1, hσ.2]) (fun k => by
          rw [Subsingleton.elim k 0]
          simp only [Fin.val_zero, Nat.cast_zero, sub_zero, norm_zero]
          refine (ne_of_lt ?_)
          rcases hσ.1.eq_or_lt with h' | h'
          · rw [← h']; simpa using hr
          · nlinarith [hσ.2]) t
      obtain ⟨g, hg⟩ := exists_eq_conj_endWord (n := 1) (l := some 0) (r := 1 / 5) (by norm_num)
        (by norm_num) (h := endPoint_mem_complement _ (by norm_num) (by norm_num))
        (hz1.periodLoop_deform (F := fun x => circlePoint 0 ((1 - x.2) * r + x.2 * (1 / 5)) x.1)
          (by unfold circlePoint; fun_prop) (fun t σ => circlePoint_periodic _ _ t) hmem _ _ _
          (fun t => by simp [endPoint, circlePoint, hpm])
          (fun t => by simp [endPoint, circlePoint]))
      exact hconj _ _ g hg
    · intro hpm
      show χ₁ (F z) = 1
      have hmem : ∀ t : ℝ, ∀ σ ∈ Icc (0 : ℝ) 1,
          circlePoint (((m : ℕ) : ℂ) - p) ((1 - σ) * r) t ∈ complement 1 := fun t σ hσ k hk => by
        rw [Subsingleton.elim k 0] at hk
        have e : circlePoint ((m : ℕ) : ℂ) ((1 - σ) * r) t = p := by
          simp [circlePoint] at hk ⊢
          linear_combination hk
        rcases hσ.2.lt_or_eq with h' | h'
        · exact hp (e ▸ h ((1 - σ) * r) ⟨by nlinarith, by nlinarith [hσ.1]⟩ t)
        · exact hpm (by rw [← e, h']; simp [circlePoint])
      rw [(hz1.periodLoop_deform
        (F := fun x => circlePoint (((m : ℕ) : ℂ) - p) ((1 - x.2) * r) x.1)
        (by unfold circlePoint; fun_prop) (fun t σ => circlePoint_periodic _ _ t) hmem
        (c' := fun _ => ((m : ℕ) : ℂ) - p) continuous_const (fun _ => rfl)
        (fun t => by simpa [circlePoint] using hmem t 1 ⟨zero_le_one, le_rfl⟩)
        (fun t => by simp [endPoint, circlePoint]; ring)
        fun t => by simp [circlePoint]).eq_one_of_const, map_one]
  · intro n r hr h z hz
    have hz1 : IsLoopClass (F z) (cls (periodLoop
        (fun t => endPoint (none : Option (Fin n)) r t - p)
        ((continuous_endPoint _ r).sub continuous_const)
        (fun t => congrArg (· - p) (endPoint_periodic _ r t))
        fun t => hT ⟨_, h r ⟨hr, le_rfl⟩ t⟩)) := ((hz.map τ).base w₀ : _)
    -- the point is within the circle
    have hpr : ‖p‖ < r⁻¹ := by
      by_contra hle
      rw [not_lt] at hle
      have hp0 : 0 < ‖p‖ := (inv_pos.2 hr).trans_le hle
      refine hp ?_
      have := h ‖p‖⁻¹ ⟨inv_pos.2 hp0, inv_le_of_inv_le₀ hr hle⟩ (p.arg / (2 * Real.pi))
      rwa [endPoint, inv_inv, mul_div_cancel₀ _ Real.two_pi_pos.ne',
        Complex.norm_mul_exp_arg_mul_I] at this
    set R := max r⁻¹ 5
    have hR : 0 < R := lt_max_of_lt_right (by norm_num)
    have hmem : ∀ t : ℝ, ∀ σ ∈ Icc (0 : ℝ) 1,
        circlePoint (-((1 - σ : ℝ) : ℂ) * p) ((1 - σ) * r⁻¹ + σ * R) t ∈ complement 1 :=
      fun t σ hσ => by
      have hle : (1 - σ) * r⁻¹ + σ * r⁻¹ ≤ (1 - σ) * r⁻¹ + σ * R := by
        nlinarith [le_max_left r⁻¹ 5, hσ.1]
      refine circlePoint_mem_complement (by nlinarith [inv_pos.2 hr, hσ.1, hσ.2]) (fun k => ?_) t
      rw [Subsingleton.elim k 0, Fin.val_zero, Nat.cast_zero, zero_sub, norm_neg, norm_mul,
        norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith [hσ.2])]
      refine ne_of_lt ?_
      nlinarith [norm_nonneg p, hσ.1, hσ.2]
    have h5 : R⁻¹ * ((1 : ℕ) + 4 : ℝ) ≤ 1 := by
      rw [inv_mul_le_iff₀ hR, mul_one]
      exact le_trans (by norm_num) (le_max_right r⁻¹ 5)
    obtain ⟨g, hg⟩ := exists_eq_conj_endWord (n := 1) (l := none) (inv_pos.2 hR) h5
      (h := endPoint_mem_complement _ (inv_pos.2 hR) h5)
      (hz1.periodLoop_deform
        (F := fun x => circlePoint (-((1 - x.2 : ℝ) : ℂ) * p) ((1 - x.2) * r⁻¹ + x.2 * R) x.1)
        (by unfold circlePoint; fun_prop) (fun t σ => circlePoint_periodic _ _ t) hmem _ _ _
        (fun t => by simp [endPoint, circlePoint]; ring) (fun t => by simp [endPoint, circlePoint]))
    exact hconj _ _ g hg

end Canon.AxisPunctures

end
