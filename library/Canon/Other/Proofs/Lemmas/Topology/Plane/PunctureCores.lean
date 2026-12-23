import Canon.Other.Proofs.Lemmas.Topology.Plane.PunctureSides
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The class of a core with at most one end beyond it

A core of a band in the punctured plane with no end beyond it is null homotopic, and one with a
single end beyond it is, up to conjugation and inversion, the element of that end.

## Main results

* `Canon.AxisPunctures.eq_one_of_farEnds_eq_empty`;
* `Canon.AxisPunctures.exists_eq_conj_of_farEnds_eq_singleton`.
-/

noncomputable section

open Set Function Metric
open scoped Manifold
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon

open AxisPunctures

/-- A constant loop has the class one alone. -/
theorem IsLoopClass.eq_one_of_const {Y : Set ℂ} {y : Y} {z : FundamentalGroup Y y} {p : ℂ}
    {h : ∀ t : ℝ, (fun _ => p) t ∈ Y}
    (hz : IsLoopClass z (cls (periodLoop (fun _ => p) continuous_const (fun _ => rfl) h))) :
    z = 1 := by
  have e : periodLoop (fun _ : ℝ => p) continuous_const (fun _ => rfl) h = Path.refl _ :=
    Path.ext rfl
  rw [e, Path.Homotopic.Quotient.mk_refl] at hz
  obtain ⟨r, hr⟩ := hz
  rw [Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm,
    show FundamentalGroup.fromPath (Quotient.refl y) = 1 from rfl, inv_eq_one, or_self] at hr
  exact hr

namespace AxisPunctures

variable {n : ℕ} {b : ℝ × ℝ → ℂ}

/-- A class of an edge is one of every edge of the band. -/
theorem isLoopClass_edgeLoop_congr {Y : Set ℂ} {y : Y} {z : FundamentalGroup Y y}
    (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) {u v : ℝ} {h : ∀ t, b (t, u) ∈ Y} {h' : ∀ t, b (t, v) ∈ Y}
    (huv : ∀ t, ∀ w ∈ uIcc u v, b (t, w) ∈ Y) (hz : IsLoopClass z (cls (edgeLoop hb u h))) :
    IsLoopClass z (cls (edgeLoop hb v h')) :=
  hz.periodLoop_deform (F := fun x => b (x.1, AffineMap.lineMap u v x.2))
    (hb.contMDiff.continuous.comp
      (continuous_fst.prodMk (AffineMap.lineMap_continuous.comp continuous_snd)))
    (fun t s => hb.periodic t _)
    (fun t s hs => huv t _ (segment_eq_uIcc u v ▸ segment_eq_image_lineMap ℝ u v ▸
      ⟨s, hs, rfl⟩)) _ _ _ (fun t => by simp) fun t => by simp

theorem continuous_circlePoint (c : ℂ) (ρ : ℝ) : Continuous (circlePoint c ρ) := by
  unfold circlePoint; fun_prop

/-- In terms of a motion onto the core, a class of an edge is one of the image of the circle. -/
theorem isLoopClass_motion (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) (hn : range b ⊆ complement n)
    {h : ℂ ≃ₜ ℂ} (hor : (∀ t, h (circlePoint 0 1 t) = b (t, 0)) ∨
      ∀ t, h (circlePoint 0 1 (-t)) = b (t, 0))
    {y : complement n} {u : ℝ} {z : FundamentalGroup (complement n) y}
    (hz : IsLoopClass z (cls (edgeLoop hb u fun t => hn (mem_range_self (t, u)))))
    {hm : ∀ t, h (circlePoint 0 1 t) ∈ complement n} :
    IsLoopClass z (cls (periodLoop (fun t => h (circlePoint 0 1 t))
      (h.continuous.comp (continuous_circlePoint 0 1))
      (fun t => congrArg h (circlePoint_periodic 0 1 t)) hm)) := by
  have h0 := isLoopClass_edgeLoop_congr (v := 0) hb (h' := fun t => hn (mem_range_self (t, 0)))
    (fun t w _ => hn (mem_range_self (t, w))) hz
  rcases hor with hor | hor
  · exact h0.periodLoop_deform (F := fun x => b (x.1, 0))
      (hb.contMDiff.continuous.comp (continuous_fst.prodMk continuous_const))
      (fun t _ => hb.periodic t 0) (fun t _ _ => hn (mem_range_self (t, 0))) _ _ _
      (fun t => rfl) fun t => (hor t).symm
  · exact h0.periodLoop_neg.periodLoop_deform (F := fun x => b (-x.1, 0))
      (hb.contMDiff.continuous.comp (continuous_fst.neg.prodMk continuous_const))
      (fun t _ => by
        rw [neg_add, ← sub_eq_add_neg]
        exact Periodic.sub_eq (f := fun t => b (t, 0)) (fun t => hb.periodic t 0) _)
      (fun t _ _ => hn (mem_range_self (-t, 0))) _ _ _ (fun t => rfl)
      fun t => by rw [← hor (-t), neg_neg]

/-- If infinity is not beyond a core, the part beyond it and the core is the image of the closed
disc; else that of the complement of the open disc. -/
theorem exists_motion_farEnds (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) (hn : range b ⊆ complement n)
    (s : Bool) :
    ∃ Φ : ℝ → ℂ ≃ₜ ℂ, Continuous (fun p : ℝ × ℂ => Φ p.1 p.2) ∧ (∀ z, Φ 0 z = z) ∧
      ((∀ t, Φ 1 (circlePoint 0 1 t) = b (t, 0)) ∨
        ∀ t, Φ 1 (circlePoint 0 1 (-t)) = b (t, 0)) ∧
      ((none ∉ farEnds n b s ∧ ∀ (k : Fin n) (q : ℂ), Φ 1 q = ((k : ℕ) : ℂ) →
          ‖q‖ ≠ 1 ∧ (some k ∈ farEnds n b s ↔ ‖q‖ < 1)) ∨
        (none ∈ farEnds n b s ∧ (∃ R, ∀ z, R < ‖z‖ → Φ 1 z = z) ∧
          ∀ (k : Fin n) (q : ℂ), Φ 1 q = ((k : ℕ) : ℂ) →
            ‖q‖ ≠ 1 ∧ (some k ∈ farEnds n b s ↔ 1 < ‖q‖))) := by
  obtain ⟨Φ, hc, h0, ⟨R, hR⟩, hΦ, hor⟩ := exists_motion_core hb
  obtain ⟨s₀, hI, hO⟩ := exists_sideRegion_eq hb hΦ
  refine ⟨Φ, hc, h0, hor, ?_⟩
  have hoff : ∀ k : Fin n, ∀ q, Φ 1 q = ((k : ℕ) : ℂ) → ‖q‖ ≠ 1 := fun k q hq h => by
    obtain ⟨t, ht⟩ := hΦ.le (⟨q, by simpa using h, hq⟩ : ((k : ℕ) : ℂ) ∈ Φ 1 '' sphere 0 1)
    exact hn (mem_range_self (t, (0 : ℝ))) k ht
  have hnone : IsEndIn (sideRegion b (!s₀) ∩ complement n) (none : Option (Fin n)) :=
    isEndIn_none (R := max R 1) fun z hz => hO.symm ▸ ⟨z,
      by simpa using (le_max_right R 1).trans_lt hz, hR 1 z ((le_max_left R 1).trans_lt hz)⟩
  rcases Bool.eq_or_eq_not s s₀ with rfl | rfl
  · refine Or.inr ⟨(mem_farEnds hb hn).2 hnone, ⟨R, hR 1⟩, fun k q hk => ⟨hoff k q hk, ?_⟩⟩
    rw [some_mem_farEnds hb hn, hO, ← hk, (Φ 1).injective.mem_set_image]
    simp
  · refine Or.inl ⟨fun h => ?_, fun k q hk => ⟨hoff k q hk, ?_⟩⟩
    · rw [mem_farEnds hb hn, Bool.not_not] at h
      exact h.not_of_disjoint ((disjoint_sideRegion hb s₀).mono inter_subset_left
        inter_subset_left) hnone
    · rw [some_mem_farEnds hb hn, Bool.not_not, hI, ← hk, (Φ 1).injective.mem_set_image]
      simp

/-- A core with no end beyond it is null homotopic. -/
theorem eq_one_of_farEnds_eq_empty (hb : IsAnnularBand 𝓘(ℝ, ℂ) b)
    (hn : range b ⊆ complement n) {s : Bool} (hs : farEnds n b s = ∅) {u : ℝ}
    {y : complement n} {z : FundamentalGroup (complement n) y}
    (hz : IsLoopClass z (cls (edgeLoop hb u fun t => hn (mem_range_self (t, u))))) : z = 1 := by
  obtain ⟨Φ, -, -, hor, hcase⟩ := exists_motion_farEnds hb hn s
  obtain ⟨-, hdisc⟩ := hcase.resolve_right fun h => by simpa [hs] using h.1
  have hin : ∀ q ∈ closedBall (0 : ℂ) 1, Φ 1 q ∈ complement n := fun q hq k hk => by
    simpa [hs] using (hdisc k q hk).2.2 ((mem_closedBall_zero_iff.1 hq).lt_of_ne (hdisc k q hk).1)
  have hmem : ∀ t : ℝ, ∀ σ ∈ Icc (0 : ℝ) 1, Φ 1 ((1 - σ : ℝ) * circlePoint 0 1 t) ∈
      complement n := fun t σ hσ => hin _ (by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
      linarith [hσ.2]), show ‖circlePoint 0 1 t‖ = 1 by simpa using norm_circlePoint_sub 0 1 t]
    linarith [hσ.1])
  refine ((isLoopClass_motion hb hn hor hz
    (hm := fun t => by simpa using hmem t 0 ⟨le_rfl, zero_le_one⟩)).periodLoop_deform
    (F := fun x => Φ 1 ((1 - x.2 : ℝ) * circlePoint 0 1 x.1)) ?_
    (fun t σ => by rw [circlePoint_periodic]) hmem (c' := fun _ => Φ 1 0) continuous_const
    (fun _ => rfl) (fun _ => hin 0 (by simp)) (fun t => by simp)
    fun t => by simp).eq_one_of_const
  refine (Φ 1).continuous.comp ?_
  unfold circlePoint
  fun_prop

/-- The image of a small circle under a motion moves to the circle about the image of its
centre. -/
theorem exists_forall_deform_motion {Φ : ℝ → ℂ ≃ₜ ℂ}
    (hc : Continuous fun p : ℝ × ℂ => Φ p.1 p.2) (q : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε, 0 < ε ∧ ∀ r ∈ Ioc 0 ε, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t,
      Φ τ (circlePoint q r t) - Φ τ q ∈ ball (0 : ℂ) ρ \ {0} := by
  have hK : UniformContinuousOn (fun p : ℝ × ℂ => Φ p.1 p.2) (Icc 0 1 ×ˢ closedBall q 1) :=
    (isCompact_Icc.prod (isCompact_closedBall q 1)).uniformContinuousOn_of_continuous
      hc.continuousOn
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 hK ρ hρ
  refine ⟨min (δ / 2) 1, by positivity, fun r hr τ hτ t => ⟨?_, ?_⟩⟩
  · have hdist : dist (circlePoint q r t) q = r := by
      rw [dist_eq_norm, norm_circlePoint_sub, abs_of_pos hr.1]
    rw [mem_ball, dist_zero_right, ← dist_eq_norm]
    refine hd (τ, circlePoint q r t) ⟨hτ, ?_⟩ (τ, q) ⟨hτ, mem_closedBall_self zero_le_one⟩ ?_
    · rw [mem_closedBall, hdist]
      exact hr.2.trans (min_le_right _ _)
    · rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, hdist]
      linarith [hr.2, min_le_left (δ / 2) 1]
  · rw [mem_singleton_iff, sub_eq_zero, (Φ τ).injective.eq_iff, ← sub_eq_zero, ← norm_eq_zero,
      norm_circlePoint_sub, abs_eq_zero]
    exact hr.1.ne'

/-- A core with a single end beyond it is the element of the end, up to conjugation and
inversion. -/
theorem exists_eq_conj_of_farEnds_eq_singleton (hb : IsAnnularBand 𝓘(ℝ, ℂ) b)
    (hn : range b ⊆ complement n) {s : Bool} {l : Option (Fin n)} (hs : farEnds n b s = {l})
    {u : ℝ} {z : FundamentalGroup (complement n) (base n)}
    (hz : IsLoopClass z (cls (edgeLoop hb u fun t => hn (mem_range_self (t, u))))) :
    ∃ g, z = g * endWord l * g⁻¹ ∨ z = g * (endWord l)⁻¹ * g⁻¹ := by
  obtain ⟨Φ, hc, h0, hor, hcase⟩ := exists_motion_farEnds hb hn s
  have hcm : ∀ t, Φ 1 (circlePoint 0 1 t) ∈ complement n := fun t => by
    rcases hor with h | h
    · exact h t ▸ hn (mem_range_self _)
    · rw [← neg_neg t, h (-t)]; exact hn (mem_range_self _)
  have hz1 := isLoopClass_motion hb hn hor hz (hm := hcm)
  have hcont : ∀ (c : ℝ → ℂ) (ρ : ℝ → ℝ), Continuous c → Continuous ρ →
      Continuous fun x : ℝ × ℝ => Φ 1 (circlePoint (c x.2) (ρ x.2) x.1) := fun c ρ hc hρ => by
    refine (Φ 1).continuous.comp ?_
    unfold circlePoint
    fun_prop
  cases l with
  | none =>
    obtain ⟨-, ⟨R, hR⟩, hout⟩ := hcase.resolve_left fun h => h.1 (by rw [hs]; rfl)
    set R' := |R| + n + 5
    have hR' : (n : ℝ) + 4 < R' ∧ R < R' := ⟨by linarith [abs_nonneg R],
      by linarith [le_abs_self R, Nat.cast_nonneg (α := ℝ) n]⟩
    have hpos : 0 < R' := lt_trans (by positivity) hR'.1
    have hmem : ∀ t, ∀ σ ∈ Icc (0 : ℝ) 1,
        Φ 1 (circlePoint 0 ((1 - σ) + σ * R') t) ∈ complement n := fun t σ hσ k hk => by
      have h1 : ¬ circlePoint (0 : ℂ) ((1 - σ) + σ * R') t ∈ ball (0 : ℂ) 1 := by
        have hh := norm_circlePoint_sub 0 ((1 - σ) + σ * R') t
        rw [sub_zero] at hh
        rw [mem_ball_zero_iff, hh, not_lt]
        refine le_trans ?_ (le_abs_self _)
        nlinarith [hσ.1, hσ.2, Nat.cast_nonneg (α := ℝ) n]
      rw [mem_ball_zero_iff, not_lt] at h1
      simpa [hs] using (hout k _ hk).2.2 (h1.lt_of_ne' (hout k _ hk).1)
    have hend : ∀ t, Φ 1 (circlePoint 0 R' t) = endPoint (none : Option (Fin n)) R'⁻¹ t :=
      fun t => by
        rw [hR _ (by
          have hh := norm_circlePoint_sub 0 R' t
          rw [sub_zero, abs_of_pos hpos] at hh
          rw [hh]; exact hR'.2)]
        simp [circlePoint, endPoint]
    have hle : R'⁻¹ * ((n : ℝ) + 4) ≤ 1 := by
      rw [inv_mul_le_iff₀ hpos, mul_one]
      exact hR'.1.le
    have hem : ∀ t, endPoint (none : Option (Fin n)) R'⁻¹ t ∈ complement n := fun t =>
      endPoint_mem_complement _ (inv_pos.2 hpos) hle t
    exact exists_eq_conj_endWord (inv_pos.2 hpos) hle (h := hem) (hz1.periodLoop_deform
      (hcont (fun _ => 0) (fun σ => (1 - σ) + σ * R') continuous_const (by fun_prop))
      (fun t σ => by rw [circlePoint_periodic]) hmem _ _ _ (fun t => by simp)
      (fun t => by simpa using hend t))
  | some k =>
    obtain ⟨-, hdisc⟩ := hcase.resolve_right fun h => by simpa [hs] using h.1
    obtain ⟨q, hq⟩ := (Φ 1).surjective ((k : ℕ) : ℂ)
    -- the puncture is inside the disc, since it is beyond the core
    have hqb : q ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ((hdisc k q hq).2.1 (by rw [hs]; rfl))
    have hin : ∀ w ∈ closedBall (0 : ℂ) 1, w ≠ q → Φ 1 w ∈ complement n := fun w hw hwq m hm => by
      obtain rfl : m = k := by
        simpa [hs] using (hdisc m w hm).2.2
          ((mem_closedBall_zero_iff.1 hw).lt_of_ne (hdisc m w hm).1)
      exact hwq ((Φ 1).injective (hm.trans hq.symm))
    obtain ⟨ε₀, hε₀, hdef⟩ := exists_forall_deform_motion hc q (show (0 : ℝ) < 1 / 2 by norm_num)
    set ε := min ε₀ (min (1 - ‖q‖) ((n : ℝ) + 4)⁻¹)
    have hq1 : 0 < 1 - ‖q‖ := by simpa [mem_ball_zero_iff] using hqb
    have hε : 0 < ε := lt_min hε₀ (lt_min hq1 (by positivity))
    have hmem1 : ∀ t, ∀ σ ∈ Icc (0 : ℝ) 1,
        Φ 1 (circlePoint ((σ : ℂ) * q) ((1 - σ) + σ * ε) t) ∈ complement n := fun t σ hσ => by
      have hρ0 : 0 ≤ (1 - σ) + σ * ε := by nlinarith [hσ.1, hσ.2]
      have hnorm := norm_circlePoint_sub ((σ : ℂ) * q) ((1 - σ) + σ * ε) t
      rw [abs_of_nonneg hρ0] at hnorm
      refine hin _ ?_ fun h => ?_
      · rw [mem_closedBall_zero_iff]
        refine (norm_le_norm_add_norm_sub' _ ((σ : ℂ) * q)).trans ?_
        rw [hnorm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1]
        nlinarith [min_le_right ε₀ (min (1 - ‖q‖) ((n : ℝ) + 4)⁻¹),
          min_le_left (1 - ‖q‖) ((n : ℝ) + 4)⁻¹, hσ.1, hσ.2]
      · rw [h, show q - (σ : ℂ) * q = ((1 - σ : ℝ) : ℂ) * q by push_cast; ring, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (by linarith [hσ.2])] at hnorm
        rcases hσ.2.lt_or_eq with h' | h'
        · nlinarith [hσ.1]
        · subst h'; simp at hnorm; linarith
    have hk : ∀ w ∈ ball (0 : ℂ) (1 / 2) \ {0}, ((k : ℕ) : ℂ) + w ∈ complement n := by
      rintro w ⟨hw, hw0⟩ m hm
      have hwm : w = (((m : ℕ) : ℤ) - (k : ℕ) : ℤ) := by push_cast; linear_combination hm
      rw [mem_ball_zero_iff, hwm, Complex.norm_intCast] at hw
      have h1 : |((((m : ℕ) : ℤ) - (k : ℕ) : ℤ) : ℝ)| < 1 := hw.trans one_half_lt_one
      have h2 : |(((m : ℕ) : ℤ) - (k : ℕ))| < 1 := by exact_mod_cast h1
      rw [hwm, Int.abs_lt_one_iff.1 h2] at hw0
      simp at hw0
    have hmem2 : ∀ t, ∀ σ ∈ Icc (0 : ℝ) 1, ((k : ℕ) : ℂ) +
        (Φ (1 - σ) (circlePoint q ε t) - Φ (1 - σ) q) ∈ complement n := fun t σ hσ =>
      hk _ (hdef ε ⟨hε, min_le_left _ _⟩ (1 - σ)
        ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ t)
    have hεn : ε * ((n : ℝ) + 4) ≤ 1 :=
      mul_le_one_of_le_inv ((min_le_right _ _).trans (min_le_right _ _))
    have hz2 := hz1.periodLoop_deform
      (hcont (fun σ => (σ : ℂ) * q) (fun σ => (1 - σ) + σ * ε) (by fun_prop) (by fun_prop))
      (fun t σ => by rw [circlePoint_periodic]) hmem1 (c' := fun t => Φ 1 (circlePoint q ε t))
      ((Φ 1).continuous.comp (continuous_circlePoint q ε))
      (fun t => congrArg (Φ 1) (circlePoint_periodic q ε t))
      (fun t => by simpa using hmem1 t 1 ⟨zero_le_one, le_rfl⟩) (fun t => by simp)
      (fun t => by simp)
    refine exists_eq_conj_endWord (l := some k) hε hεn
      (h := endPoint_mem_complement _ hε hεn) (hz2.periodLoop_deform
      (F := fun x => ((k : ℕ) : ℂ) + (Φ (1 - x.2) (circlePoint q ε x.1) - Φ (1 - x.2) q)) ?_
      (fun t σ => by rw [circlePoint_periodic]) hmem2 _ _ _ (fun t => by simp [hq]) fun t => ?_)
    · have h2 : Continuous fun x : ℝ × ℝ => circlePoint q ε x.1 :=
        (continuous_circlePoint q ε).comp continuous_fst
      exact continuous_const.add
        ((hc.comp ((continuous_const.sub continuous_snd).prodMk h2)).sub
          (hc.comp ((continuous_const.sub continuous_snd).prodMk continuous_const)))
    · simp [h0, endPoint, circlePoint]

end AxisPunctures

end Canon

end
