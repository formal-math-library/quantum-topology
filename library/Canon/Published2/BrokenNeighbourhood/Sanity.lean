/-
Tests for `Canon.Published2.BrokenNeighbourhood`.
-/
import Canon.Published2.BrokenNeighbourhood
import Canon.Published2.BrokenTrajectory.Sanity
import Canon.Published2.Pregluing.Sanity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Tests for the neighbourhoods of broken trajectories

* A sequence of strips comes into every neighbourhood of a broken trajectory exactly when it
  converges to it in the sense of `Published2.BrokenTrajectory.ConvergesToBroken`.
* The trajectories of a gradient flow that break at a saddle point come into every neighbourhood of
  the broken trajectory; one of the two members alone does not.
* The neighbourhoods are ordered by `ε`, open for the uniform distance and unchanged by
  translations.
* Two values: the distance must be less than `ε`, and the time between the two members more than
  `1 / ε`.
-/

namespace Published2.BrokenNeighbourhoodSanity

open Published2.BrokenNeighbourhood Published2.BrokenTrajectory Published2.Pregluing Filter Set
  Topology

section General

variable {A X : Type*} [PseudoMetricSpace X] {ε ε' : ℝ} {u v w : A × ℝ → X}

/-- Smaller numbers give smaller neighbourhoods. -/
theorem neighbourhood_mono (h₀ : 0 < ε) (h : ε ≤ ε') :
    neighbourhood ε u v ⊆ neighbourhood ε' u v := by
  rintro w ⟨a, b, hab, δ, hδ, hw⟩
  exact ⟨a, b, (one_div_le_one_div_of_le h₀ h).trans_lt hab, δ, hδ.trans_le h, hw⟩

/-- The neighbourhoods are open for the uniform distance. -/
theorem exists_pos_forall_mem (hw : w ∈ neighbourhood ε u v) :
    ∃ η > 0, ∀ w' : A × ℝ → X, (∀ p, dist (w' p) (w p) ≤ η) → w' ∈ neighbourhood ε u v := by
  obtain ⟨a, b, hab, δ, hδ, hw⟩ := hw
  refine ⟨(ε - δ) / 2, by linarith, fun w' h => ⟨a, b, hab, (ε + δ) / 2, by linarith, fun p => ?_⟩⟩
  linarith [dist_triangle (w' p) (w p) (splice a b u v p), h p, hw p]

/-- A translation in time stays in the neighbourhood. -/
theorem translate_mem (hw : w ∈ neighbourhood ε u v) (c : ℝ) :
    (fun p => w (p.1, p.2 + c)) ∈ neighbourhood ε u v := by
  obtain ⟨a, b, hab, δ, hδ, hw⟩ := hw
  refine ⟨a - c, b - c, by linarith, δ, hδ, fun p => ?_⟩
  have := PregluingSanity.splice_add_add u v (a - c) (b - c) c p.2 p.1
  rw [sub_add_cancel, sub_add_cancel] at this
  exact this ▸ hw (p.1, p.2 + c)

/-- Sequences in the neighbourhoods: the distance to the splices goes to zero and the time between
the two members to infinity. -/
theorem eventually_mem_iff {w : ℕ → A × ℝ → X} :
    (∀ ε > 0, ∀ᶠ n in atTop, w n ∈ neighbourhood ε u v) ↔ ∃ a b δ : ℕ → ℝ,
      Tendsto (fun n => b n - a n) atTop atTop ∧ Tendsto δ atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ p, dist (w n p) (splice (a n) (b n) u v p) ≤ δ n := by
  classical
  constructor
  · intro h
    let P (n k : ℕ) : Prop := w n ∈ neighbourhood (1 / (k + 1 : ℝ)) u v
    let K (n : ℕ) : ℕ := Nat.findGreatest (P n) n
    have hK : Tendsto K atTop atTop := tendsto_atTop.2 fun k => by
      filter_upwards [h (1 / (k + 1 : ℝ)) (by positivity), eventually_ge_atTop k] with n h1 h2
      exact Nat.le_findGreatest h2 h1
    have hP : ∀ᶠ n in atTop, P n (K n) := by
      filter_upwards [h (1 / ((0 : ℕ) + 1 : ℝ)) (by positivity)] with n h1
      exact Nat.findGreatest_spec (P := P n) (Nat.zero_le n) h1
    have hex : ∀ n, ∃ abδ : ℝ × ℝ × ℝ, P n (K n) → (K n : ℝ) + 1 < abδ.2.1 - abδ.1 ∧
        abδ.2.2 < 1 / (K n + 1 : ℝ) ∧
          ∀ p, dist (w n p) (splice abδ.1 abδ.2.1 u v p) ≤ abδ.2.2 := by
      intro n
      by_cases hn : P n (K n)
      · obtain ⟨a, b, hab, δ, hδ, hw⟩ := hn
        exact ⟨(a, b, δ), fun _ => ⟨by simpa using hab, hδ, hw⟩⟩
      · exact ⟨0, fun h => absurd h hn⟩
    choose f hf using hex
    refine ⟨fun n => (f n).1, fun n => (f n).2.1, fun n => 1 / (K n + 1 : ℝ), ?_, ?_, ?_⟩
    · refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.comp hK)
      filter_upwards [hP] with n hn
      have := (hf n hn).1
      simp only [Function.comp_apply]
      linarith
    · exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hK
    · filter_upwards [hP] with n hn p
      exact ((hf n hn).2.2 p).trans (hf n hn).2.1.le
  · rintro ⟨a, b, δ, hab, hδ, hw⟩ ε hε
    filter_upwards [hab.eventually_gt_atTop (1 / ε), hδ.eventually_lt_const hε, hw] with n h1 h2 h3
    exact ⟨a n, b n, h1, δ n, h2, h3⟩

end General

section Convergence

/-- **The neighbourhoods give convergence to a broken trajectory.**  Let `u` and `v` be continuous
paths, not constant, `u` from `x` to `y` and `v` from `y` to `z`.  A sequence of paths comes into
every neighbourhood of `(u, v)` exactly when it converges to this broken trajectory. -/
theorem eventually_mem_iff_convergesToBroken {Y : Type*} [PseudoMetricSpace Y] {u v : ℝ → Y}
    {x y z : Y} (hu : Continuous u) (hu' : ∃ s t, u s ≠ u t) (hux : Tendsto u atBot (𝓝 x))
    (huy : Tendsto u atTop (𝓝 y)) (hv : Continuous v) (hv' : ∃ s t, v s ≠ v t)
    (hvy : Tendsto v atBot (𝓝 y)) (hvz : Tendsto v atTop (𝓝 z)) {w : ℕ → ℝ → Y} :
    (∀ ε > 0, ∀ᶠ n in atTop, (fun p : Unit × ℝ => w n p.2) ∈
        neighbourhood ε (fun p => u p.2) fun p => v p.2) ↔
      ConvergesToBroken (fun _ => univ) w ![x, y, z] ![u, v] := by
  have near {f : ℝ → Y} {q : Y} {ε : ℝ} (hε : 0 < ε) : (Tendsto f atTop (𝓝 q) →
      ∃ T, ∀ t, T ≤ t → dist (f t) q < ε) ∧ (Tendsto f atBot (𝓝 q) →
        ∃ T, ∀ t, t ≤ -T → dist (f t) q < ε) := by
    refine ⟨fun h => eventually_atTop.1 (Metric.tendsto_nhds.1 h ε hε), fun h => ?_⟩
    obtain ⟨T, hT⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 h ε hε)
    exact ⟨-T, by simpa using hT⟩
  constructor
  · intro h
    obtain ⟨a, b, δ, hab, hδ, hw⟩ := eventually_mem_iff.1 h
    have hw₀ : ∀ᶠ n in atTop, ∀ t, t ≤ (a n + b n) / 2 → dist (w n t) (u (t - a n)) ≤ δ n := by
      filter_upwards [hw] with n h t ht
      simpa [splice, ht] using h ((), t)
    have hw₁ : ∀ᶠ n in atTop, ∀ t, (a n + b n) / 2 < t → dist (w n t) (v (t - b n)) ≤ δ n := by
      filter_upwards [hw] with n h t ht
      simpa [splice, not_le.2 ht] using h ((), t)
    have hab' : ∀ C, ∀ᶠ n in atTop, C < b n - a n := fun C => hab.eventually_gt_atTop C
    refine ⟨fun _ => ordConnected_univ, Fin.forall_fin_two.2 ⟨⟨hu', hux, huy⟩, ⟨hv', hvy, hvz⟩⟩,
      ![a, b], ?_, fun _ _ => .of_forall fun _ => subset_univ _,
      Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      exact hab
    · refine ((hu.tendsto t).comp tendsto_snd).congr_dist (squeeze_zero' (.of_forall fun _ =>
        dist_nonneg) ?_ (hδ.comp tendsto_fst))
      filter_upwards [(hw₀.and (hab' (2 * (t + 1)))).prod_mk (eventually_lt_nhds (lt_add_one t))]
        with p hp
      have := hp.1.1 (p.2 + a p.1) (by linarith [hp.1.2, hp.2])
      rw [add_sub_cancel_right] at this
      rw [dist_comm]
      exact this
    · refine ((hv.tendsto t).comp tendsto_snd).congr_dist (squeeze_zero' (.of_forall fun _ =>
        dist_nonneg) ?_ (hδ.comp tendsto_fst))
      filter_upwards [(hw₁.and (hab' (2 * (1 - t)))).prod_mk (eventually_gt_nhds (sub_one_lt t))]
        with p hp
      have := hp.1.1 (p.2 + b p.1) (by linarith [hp.1.2, hp.2])
      rw [add_sub_cancel_right] at this
      rw [dist_comm]
      exact this
    · intro i U hU
      obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.1 hU
      have hδ' := hδ.eventually_lt_const (half_pos hε)
      have close {n : ℕ} {t : ℝ} {q r : Y} (h1 : dist (w n t) q ≤ δ n) (h2 : dist q r < ε / 2)
          (h3 : δ n < ε / 2) : dist (w n t) r < ε := by
        linarith [dist_triangle (w n t) q r]
      fin_cases i
      · obtain ⟨T, hT⟩ := (near (half_pos hε)).2 hux
        refine ⟨max T 0, ?_⟩
        filter_upwards [hw₀, hδ', hab' 0] with n h1 h2 h3 t _ _ h5
        have h6 : t ≤ a n - max T 0 := h5 0 le_rfl
        have h7 := le_max_left T 0
        have h8 := le_max_right T 0
        exact hU (close (h1 t (by linarith)) (hT _ (by linarith)) h2)
      · obtain ⟨T, hT⟩ := (near (half_pos hε)).1 huy
        obtain ⟨T', hT'⟩ := (near (half_pos hε)).2 hvy
        refine ⟨max T T', ?_⟩
        filter_upwards [hw₀, hw₁, hδ'] with n h0 h1 h2 t _ h4 h5
        have h6 : a n + max T T' ≤ t := h4 0 (by simp)
        have h6' : t ≤ b n - max T T' := h5 1 le_rfl
        have h7 := le_max_left T T'
        have h8 := le_max_right T T'
        obtain h | h := le_or_gt t ((a n + b n) / 2)
        · exact hU (close (h0 t h) (hT _ (by linarith)) h2)
        · exact hU (close (h1 t h) (hT' _ (by linarith)) h2)
      · obtain ⟨T, hT⟩ := (near (half_pos hε)).1 hvz
        refine ⟨max T 0, ?_⟩
        filter_upwards [hw₁, hδ', hab' 0] with n h1 h2 h3 t _ h5 _
        have h6 : b n + max T 0 ≤ t := h5 1 (by simp)
        have h7 := le_max_left T 0
        have h8 := le_max_right T 0
        exact hU (close (h1 t (by linarith)) (hT _ (by linarith)) h2)
  · rintro ⟨-, -, τ, hτ, -, hw, hn⟩ ε hε
    have hε' : 0 < ε / 4 := by linarith
    obtain ⟨A₀, hA₀⟩ := hn 0 _ (Metric.ball_mem_nhds x hε')
    obtain ⟨A₁, hA₁⟩ := hn 1 _ (Metric.ball_mem_nhds y hε')
    obtain ⟨A₂, hA₂⟩ := hn 2 _ (Metric.ball_mem_nhds z hε')
    obtain ⟨B₀, hB₀⟩ := (near hε').2 hux
    obtain ⟨B₁, hB₁⟩ := (near hε').1 huy
    obtain ⟨B₂, hB₂⟩ := (near hε').2 hvy
    obtain ⟨B₃, hB₃⟩ := (near hε').1 hvz
    obtain ⟨T, hT⟩ : ∃ T, A₀ ≤ T ∧ A₁ ≤ T ∧ A₂ ≤ T ∧ B₀ ≤ T ∧ B₁ ≤ T ∧ B₂ ≤ T ∧ B₃ ≤ T :=
      ⟨A₀ ⊔ A₁ ⊔ A₂ ⊔ B₀ ⊔ B₁ ⊔ B₂ ⊔ B₃, by simp⟩
    have unif {f : ℝ → Y} {σ : ℕ → ℝ} (h : ∀ t, Tendsto (fun p : ℕ × ℝ => w p.1 (p.2 + σ p.1))
        (atTop ×ˢ 𝓝 t) (𝓝 (f t))) :
        ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) T, dist (f t) (w n (t + σ n)) < ε / 2 :=
      Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        isCompact_Icc).1 (BrokenTrajectory.Sanity.tendsto_prod_nhds_iff.1
          h).2.tendstoLocallyUniformlyOn) (ε / 2) (half_pos hε)
    filter_upwards [hA₀, hA₁, hA₂, unif (hw 0), unif (hw 1),
      (hτ 0 1 (by simp)).eventually_gt_atTop (max (1 / ε) (2 * |T|))] with n h0 h1 h2 h3 h4 h5
    have h6 : 2 * T < τ 1 n - τ 0 n := by linarith [le_max_right (1 / ε) (2 * |T|), le_abs_self T]
    have h7 : 0 < τ 1 n - τ 0 n := by linarith [le_max_right (1 / ε) (2 * |T|), abs_nonneg T]
    have close {q r s : Y} (h : dist q s < ε / 4) (h' : dist r s < ε / 4) : dist q r ≤ ε / 2 := by
      linarith [dist_triangle_right q r s]
    refine ⟨τ 0 n, τ 1 n, (le_max_left _ _).trans_lt h5, ε / 2, half_lt_self hε, fun ⟨_, t⟩ => ?_⟩
    simp only [splice]
    split_ifs with ht
    · obtain h | h := lt_or_ge t (τ 0 n - T)
      · exact close (h0 t trivial (fun _ h => absurd h (Fin.not_lt_zero _)) (Fin.forall_fin_two.2
          ⟨fun _ => by linarith, fun _ => by linarith⟩)) (hB₀ _ (by linarith))
      obtain h' | h' := lt_or_ge (τ 0 n + T) t
      · refine close (h1 t trivial (Fin.forall_fin_two.2 ⟨fun _ => by linarith, fun h => ?_⟩)
          (Fin.forall_fin_two.2 ⟨fun h => ?_, fun _ => by linarith⟩)) (hB₁ _ (by linarith))
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · have := h3 (t - τ 0 n) ⟨by linarith, by linarith⟩
        rw [sub_add_cancel, dist_comm] at this
        exact this.le
    · obtain h | h := lt_or_ge (τ 1 n + T) t
      · exact close (h2 t trivial
          (Fin.forall_fin_two.2 ⟨fun _ => by linarith, fun _ => by linarith⟩)
          (Fin.forall_fin_two.2 ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩))
          (hB₃ _ (by linarith))
      obtain h' | h' := lt_or_ge t (τ 1 n - T)
      · refine close (h1 t trivial (Fin.forall_fin_two.2 ⟨fun _ => by linarith, fun h => ?_⟩)
          (Fin.forall_fin_two.2 ⟨fun h => ?_, fun _ => by linarith⟩)) (hB₂ _ (by linarith))
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · have := h4 (t - τ 1 n) ⟨by linarith, by linarith⟩
        rw [sub_add_cancel, dist_comm] at this
        exact this.le

/-- The same for strips and cylinders: a strip is a path of maps on the compact space `A`, with the
uniform distance. -/
theorem eventually_mem_iff_convergesToBroken_strip {A X : Type*} [TopologicalSpace A]
    [CompactSpace A] [PseudoMetricSpace X] {u v : ℝ → C(A, X)} {x y z : C(A, X)}
    (hu : Continuous u) (hu' : ∃ s t, u s ≠ u t) (hux : Tendsto u atBot (𝓝 x))
    (huy : Tendsto u atTop (𝓝 y)) (hv : Continuous v) (hv' : ∃ s t, v s ≠ v t)
    (hvy : Tendsto v atBot (𝓝 y)) (hvz : Tendsto v atTop (𝓝 z)) {w : ℕ → ℝ → C(A, X)} :
    (∀ ε > 0, ∀ᶠ n in atTop, (fun p : A × ℝ => w n p.2 p.1) ∈
        neighbourhood ε (fun p => u p.2 p.1) fun p => v p.2 p.1) ↔
      ConvergesToBroken (fun _ => univ) w ![x, y, z] ![u, v] := by
  rw [← eventually_mem_iff_convergesToBroken hu hu' hux huy hv hv' hvy hvz]
  refine forall₂_congr fun ε hε => eventually_congr (.of_forall fun n => ?_)
  refine exists₂_congr fun a b => and_congr_right fun _ => ?_
  have key (s : A) (t : ℝ) : splice a b (fun p : A × ℝ => u p.2 p.1) (fun p => v p.2 p.1) (s, t) =
      splice a b (fun p : Unit × ℝ => u p.2) (fun p => v p.2) ((), t) s := by
    simp only [splice]
    split_ifs <;> rfl
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨max δ 0, max_lt hδ hε, fun ⟨_, t⟩ =>
      (ContinuousMap.dist_le (le_max_right _ _)).2 fun s => ?_⟩
    rw [← key]
    exact (h (s, t)).trans (le_max_left _ _)
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun ⟨s, t⟩ => ?_⟩
    rw [key]
    exact (ContinuousMap.dist_apply_le_dist s).trans (h ((), t))

end Convergence

section Examples

open PregluingSanity Real

/-- The trajectories of the gradient flow that pass near the saddle point `(π, 0)` come into every
neighbourhood of the broken trajectory through this point. -/
theorem eventually_trajectory_mem {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, trajectory T ∈ neighbourhood ε first second := by
  have h : Tendsto (fun T : ℝ => 2 * exp (-T)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero).const_mul 2
  filter_upwards [h.eventually_lt_const hε, eventually_gt_atTop (1 / ε), eventually_ge_atTop 0]
    with T h1 h2 h3
  exact ⟨-T, T, by linarith, _, h1, fun p => (dist_comm _ _).trans_le (dist_splice_le T p)⟩

/-- The first member of the broken trajectory, which stops at the saddle point, is in no small
neighbourhood. -/
theorem first_notMem : first ∉ neighbourhood 1 first second := by
  rintro ⟨a, b, hab, δ, hδ, h⟩
  have h1 : Tendsto kink atTop (𝓝 π) := by
    have h2 : Tendsto (fun t : ℝ => 2 * exp (-t)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_atTop_nhds_zero).const_mul 2
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) h2)
    rw [dist_comm, dist_eq]
    exact abs_pi_sub_kink_le t
  have h3 : ∀ᶠ t in atTop, 1 < kink (t - b) :=
    (h1.comp (tendsto_atTop_add_const_right _ (-b) tendsto_id)).eventually_const_lt
      (by linarith [pi_gt_three])
  obtain ⟨t, h4, h5⟩ := (h3.and (eventually_gt_atTop ((a + b) / 2))).exists
  have h6 := (le_max_right _ _).trans (h ((), t))
  simp only [first, second, splice, not_le.2 h5, if_false, dist_zero_left, norm_eq_abs] at h6
  linarith [le_abs_self (kink (t - b))]

/-- The distance must be less than `ε`. -/
theorem const_mem_iff {ε c : ℝ} :
    (fun _ => c : Unit × ℝ → ℝ) ∈ neighbourhood ε (fun _ => 0) (fun _ => 0) ↔ |c| < ε := by
  constructor
  · rintro ⟨a, b, -, δ, hδ, h⟩
    have := h ((), 0)
    simp only [splice, ite_self, dist_zero_right, norm_eq_abs] at this
    linarith
  · intro h
    exact ⟨0, 1 / ε + 1, by linarith, |c|, h, fun p => by simp [splice]⟩

/-- The time between the two members must be more than `1 / ε`: the two peaks of a map that is near
the splice of two maps with one peak each are the two times. -/
theorem peaks_mem_iff {ε L : ℝ} (hε : 0 < ε) (hε' : ε ≤ 2) (hL : 0 < L) :
    (fun p => if p.2 = 0 ∨ p.2 = L then 2 else 0 : Unit × ℝ → ℝ) ∈ neighbourhood ε
      (fun p => if p.2 = 0 then 2 else 0) (fun p => if p.2 = 0 then 2 else 0) ↔ 1 / ε < L := by
  constructor
  · rintro ⟨a, b, hab, δ, hδ, h⟩
    have hab' : a < b := by linarith [one_div_pos.2 hε]
    have peak {t : ℝ} (ht : t = a ∨ t = b) : t = 0 ∨ t = L := by
      by_contra! h'
      have h1 := h ((), t)
      have h2 : splice a b (fun p : Unit × ℝ => if p.2 = 0 then (2 : ℝ) else 0)
          (fun p => if p.2 = 0 then 2 else 0) ((), t) = 2 := by
        rcases ht with rfl | rfl
        · simp [splice, show t ≤ (t + b) / 2 by linarith]
        · simp [splice, show ¬ t ≤ (a + t) / 2 by linarith]
      rw [h2] at h1
      simp [h'] at h1
      linarith
    rcases peak (.inl rfl) with rfl | rfl <;> rcases peak (.inr rfl) with rfl | rfl <;> linarith
  · intro h
    refine ⟨0, L, by simpa using h, 0, hε, fun ⟨_, t⟩ => ?_⟩
    simp only [splice, zero_add, sub_zero, sub_eq_zero]
    split_ifs with h1 h2 h3 h3 h3 <;> simp <;> grind

end Examples

end Published2.BrokenNeighbourhoodSanity
