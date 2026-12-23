import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Shear
import Canon.Other.Proofs.QuantumInvariant.StringNet.Graph
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# A coordinate along the picture of a chain

A function of the plane, increasing on every horizontal line, that increases along the polygon of
the picture of a chain of two vertices and along that of a turn. With the height it gives an
embedding of the square in which both polygons are graphs of functions over one interval of the
real axis.
-/

open Set Function Topology

noncomputable section

namespace Canon.StringNet

/-- The height above the middle line. -/
def levelShift (y : ℝ) : ℝ := max (y - 1 / 2) 0

/-- The factor by which a horizontal line is compressed. -/
def levelWidth (y : ℝ) : ℝ := 1 + 2 * max 0 (min y (1 / 2))

/-- The abscissa from the middle, sheared to the left above the middle line. -/
def shearedRe (z : ℂ) : ℝ := z.re - 1 / 2 - 6 / 5 * levelShift z.im

/-- The sheared abscissa with the part left of `-1/10` compressed above the middle line. -/
def bentRe (z : ℂ) : ℝ :=
  max (shearedRe z) (-(1 / 10) + (shearedRe z + 1 / 10) / (1 + 4 * levelShift z.im))

/-- The identity of `[-1/6, 1/6]`, of slope `1/32` outside. -/
def tame (x : ℝ) : ℝ := x / 32 + 31 / 32 * max (-(1 / 6)) (min x (1 / 6))

/-- The coordinate along the picture of a chain. -/
def chainCoord (z : ℂ) : ℝ := tame (bentRe z / levelWidth z.im)

theorem levelShift_nonneg (y : ℝ) : 0 ≤ levelShift y := le_max_right _ _

theorem one_le_levelWidth (y : ℝ) : 1 ≤ levelWidth y := by
  have := le_max_left (0 : ℝ) (min y (1 / 2))
  unfold levelWidth
  linarith

theorem continuous_chainCoord : Continuous chainCoord := by
  have h1 : ∀ y, (1 + 4 * levelShift y) ≠ 0 := fun y => by linarith [levelShift_nonneg y]
  have h2 : ∀ y, levelWidth y ≠ 0 := fun y => by linarith [one_le_levelWidth y]
  have c1 : Continuous fun z : ℂ => levelShift z.im := by unfold levelShift; fun_prop
  have c2 : Continuous fun z : ℂ => levelWidth z.im := by unfold levelWidth; fun_prop
  have c3 : Continuous shearedRe := by unfold shearedRe; fun_prop
  have c4 : Continuous bentRe := by
    unfold bentRe
    exact c3.max (continuous_const.add ((c3.add continuous_const).div
      (continuous_const.add (continuous_const.mul c1)) fun z => h1 _))
  have c5 : Continuous tame := by unfold tame; fun_prop
  exact c5.comp (c4.div c2 fun z => h2 _)

theorem strictMono_tame : StrictMono tame := fun a b h => by
  have := max_le_max (le_refl (-(1 / 6) : ℝ)) (min_le_min h.le (le_refl (1 / 6 : ℝ)))
  unfold tame
  linarith

/-- The coordinate increases on horizontal lines. -/
theorem chainCoord_lt {z w : ℂ} (hi : z.im = w.im) (hr : z.re < w.re) :
    chainCoord z < chainCoord w := by
  refine strictMono_tame ?_
  rw [hi]
  refine div_lt_div_of_pos_right ?_ (by linarith [one_le_levelWidth w.im])
  have hs : shearedRe z < shearedRe w := by unfold shearedRe; rw [hi]; linarith
  refine max_lt_max hs ?_
  rw [hi]
  have : 0 < 1 + 4 * levelShift w.im := by linarith [levelShift_nonneg w.im]
  gcongr

/-- The coordinate below the middle line. -/
theorem chainCoord_low {z : ℂ} (h0 : 0 ≤ z.im) (h : z.im ≤ 1 / 2) :
    chainCoord z = tame ((z.re - 1 / 2) / (1 + 2 * z.im)) := by
  have h1 : levelShift z.im = 0 := max_eq_right (by linarith)
  simp only [chainCoord, bentRe, shearedRe, levelWidth, h1, min_eq_left h, max_eq_right h0]
  simp

/-- The coordinate above the middle line where it is compressed. -/
theorem chainCoord_left {z : ℂ} (h : 1 / 2 ≤ z.im)
    (hx : z.re - 1 / 2 - 6 / 5 * (z.im - 1 / 2) ≤ -(1 / 10)) :
    chainCoord z = tame ((-(1 / 10) + (z.re - 1 / 2 - 6 / 5 * (z.im - 1 / 2) + 1 / 10) /
      (1 + 4 * (z.im - 1 / 2))) / 2) := by
  have h1 : levelShift z.im = z.im - 1 / 2 := max_eq_left (by linarith)
  have h2 : levelWidth z.im = 2 := by
    rw [levelWidth, min_eq_right h, max_eq_right (by norm_num)]; norm_num
  unfold chainCoord bentRe shearedRe
  rw [h1, h2, max_eq_right]
  set x := z.re - 1 / 2 - 6 / 5 * (z.im - 1 / 2)
  have hd : 1 ≤ 1 + 4 * (z.im - 1 / 2) := by linarith
  have := div_le_self (show 0 ≤ -(x + 1 / 10) by linarith) hd
  rw [neg_div] at this
  linarith

/-- The coordinate above the middle line where it is only sheared. -/
theorem chainCoord_right {z : ℂ} (h : 1 / 2 ≤ z.im)
    (hx : -(1 / 10) ≤ z.re - 1 / 2 - 6 / 5 * (z.im - 1 / 2)) :
    chainCoord z = tame ((z.re - 1 / 2 - 6 / 5 * (z.im - 1 / 2)) / 2) := by
  have h1 : levelShift z.im = z.im - 1 / 2 := max_eq_left (by linarith)
  have h2 : levelWidth z.im = 2 := by
    rw [levelWidth, min_eq_right h, max_eq_right (by norm_num)]; norm_num
  unfold chainCoord bentRe shearedRe
  rw [h1, h2, max_eq_left]
  set x := z.re - 1 / 2 - 6 / 5 * (z.im - 1 / 2)
  have := div_le_self (show 0 ≤ x + 1 / 10 by linarith)
    (show (1 : ℝ) ≤ 1 + 4 * (z.im - 1 / 2) by linarith)
  linarith

/-- The point of parameter `t` between two points. -/
def between (p q : ℂ) (t : ℝ) : ℂ := (1 - t : ℝ) * p + (t : ℝ) * q

theorem re_between (p q : ℂ) (t : ℝ) : (between p q t).re = (1 - t) * p.re + t * q.re := by
  simp [between]

theorem im_between (p q : ℂ) (t : ℝ) : (between p q t).im = (1 - t) * p.im + t * q.im := by
  simp [between]

/-- The corners of the picture of a chain, from left to right. -/
def chainNode : ℕ → ℂ
  | 0 => ⟨1 / 3, 0⟩
  | 1 => ⟨1 / 5, 1 / 2⟩
  | 2 => ⟨1 / 3, 3 / 4⟩
  | 3 => ⟨1 / 2, 13 / 16⟩
  | 4 => ⟨2 / 3, 3 / 4⟩
  | 5 => ⟨2 / 5, 1 / 2⟩
  | 6 => ⟨1 / 2, 1 / 4⟩
  | 7 => ⟨3 / 5, 1 / 2⟩
  | 8 => ⟨23 / 30, 5 / 8⟩
  | 9 => ⟨4 / 5, 1 / 2⟩
  | _ => ⟨2 / 3, 0⟩

/-- The corners of the picture of a turn, from left to right. -/
def turnNode : ℕ → ℂ
  | 0 => ⟨1 / 3, 0⟩
  | 1 => ⟨1 / 2, 1 / 4⟩
  | _ => ⟨2 / 3, 0⟩

/-- Monotonicity on a segment below the middle line, by its slope. -/
theorem strictMonoOn_low {p q : ℂ} (hp : p.im ∈ Icc (0 : ℝ) (1 / 2))
    (hq : q.im ∈ Icc (0 : ℝ) (1 / 2))
    (h : (p.re - 1 / 2) * (1 + 2 * q.im) < (q.re - 1 / 2) * (1 + 2 * p.im)) :
    StrictMonoOn (fun t => chainCoord (between p q t)) (Icc 0 1) := by
  intro a ⟨ha0, ha1⟩ b ⟨hb0, hb1⟩ hab
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨hq0, hq1⟩ := hq
  dsimp only
  rw [chainCoord_low, chainCoord_low]
  · refine strictMono_tame ?_
    simp only [re_between, im_between]
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith [mul_lt_mul_of_pos_left h (sub_pos.2 hab)]
  all_goals simp only [im_between]; nlinarith

/-- Monotonicity on a compressed segment above the middle line, by its slope. -/
theorem strictMonoOn_left {p q : ℂ} (hp : 1 / 2 ≤ p.im) (hq : 1 / 2 ≤ q.im)
    (hpx : p.re - 1 / 2 - 6 / 5 * (p.im - 1 / 2) ≤ -(1 / 10))
    (hqx : q.re - 1 / 2 - 6 / 5 * (q.im - 1 / 2) ≤ -(1 / 10))
    (h : (p.re - 1 / 2 - 6 / 5 * (p.im - 1 / 2) + 1 / 10) * (1 + 4 * (q.im - 1 / 2)) <
      (q.re - 1 / 2 - 6 / 5 * (q.im - 1 / 2) + 1 / 10) * (1 + 4 * (p.im - 1 / 2))) :
    StrictMonoOn (fun t => chainCoord (between p q t)) (Icc 0 1) := by
  intro a ⟨ha0, ha1⟩ b ⟨hb0, hb1⟩ hab
  dsimp only
  rw [chainCoord_left, chainCoord_left]
  · refine strictMono_tame (div_lt_div_of_pos_right (add_lt_add_right ?_ _) two_pos)
    simp only [re_between, im_between]
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith [mul_lt_mul_of_pos_left h (sub_pos.2 hab)]
  all_goals simp only [re_between, im_between]; nlinarith

/-- Monotonicity on a sheared segment above the middle line, by its slope. -/
theorem strictMonoOn_right {p q : ℂ} (hp : 1 / 2 ≤ p.im) (hq : 1 / 2 ≤ q.im)
    (hpx : -(1 / 10) ≤ p.re - 1 / 2 - 6 / 5 * (p.im - 1 / 2))
    (hqx : -(1 / 10) ≤ q.re - 1 / 2 - 6 / 5 * (q.im - 1 / 2))
    (h : p.re - 6 / 5 * p.im < q.re - 6 / 5 * q.im) :
    StrictMonoOn (fun t => chainCoord (between p q t)) (Icc 0 1) := by
  intro a ⟨ha0, ha1⟩ b ⟨hb0, hb1⟩ hab
  dsimp only
  rw [chainCoord_right, chainCoord_right]
  · refine strictMono_tame (div_lt_div_of_pos_right ?_ two_pos)
    simp only [re_between, im_between]
    nlinarith [mul_lt_mul_of_pos_left h (sub_pos.2 hab)]
  all_goals simp only [re_between, im_between]; nlinarith

/-- The coordinate increases along the polygon of a chain. -/
theorem strictMonoOn_chainCoord_chainNode {i : ℕ} (hi : i < 10) :
    StrictMonoOn (fun t => chainCoord (between (chainNode i) (chainNode (i + 1)) t))
      (Icc 0 1) := by
  interval_cases i <;> simp only [chainNode]
  · apply strictMonoOn_low <;> norm_num
  · apply strictMonoOn_left <;> norm_num
  · apply strictMonoOn_left <;> norm_num
  · apply strictMonoOn_left <;> norm_num
  · apply strictMonoOn_left <;> norm_num
  · apply strictMonoOn_low <;> norm_num
  · apply strictMonoOn_low <;> norm_num
  · apply strictMonoOn_right <;> norm_num
  · apply strictMonoOn_right <;> norm_num
  · apply strictMonoOn_low <;> norm_num

/-- The coordinate increases along the polygon of a turn. -/
theorem strictMonoOn_chainCoord_turnNode {i : ℕ} (hi : i < 2) :
    StrictMonoOn (fun t => chainCoord (between (turnNode i) (turnNode (i + 1)) t))
      (Icc 0 1) := by
  interval_cases i <;> simp only [turnNode] <;> apply strictMonoOn_low <;> norm_num

/-- The coordinates of the ends and vertices of the chain and of the ends of the turn. -/
theorem chainCoord_nodes : chainCoord (chainNode 0) = -(1 / 6) ∧
    chainCoord (chainNode 3) = -(1 / 9) ∧ chainCoord (chainNode 8) = 7 / 120 ∧
    chainCoord (chainNode 10) = 1 / 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [chainNode, chainCoord_low] <;> norm_num [tame]
  · rw [chainNode, chainCoord_left] <;> norm_num [tame]
  · rw [chainNode, chainCoord_right] <;> norm_num [tame]
  · rw [chainNode, chainCoord_low] <;> norm_num [tame]

/-- A path through the first `n + 1` of given points, from one to the next in unit time. -/
def polyline (N : ℕ → ℂ) : ℕ → ℝ → ℂ
  | 0 => fun _ => N 0
  | n + 1 => fun τ => polyline N n τ +
      ((max 0 (min (τ - n) 1) : ℝ) : ℂ) * (N (n + 1) - N n)

theorem continuous_polyline (N : ℕ → ℂ) : ∀ n, Continuous (polyline N n)
  | 0 => continuous_const
  | n + 1 => by
    have := continuous_polyline N n
    simp only [polyline]
    fun_prop

theorem polyline_of_ge (N : ℕ → ℂ) : ∀ (n : ℕ) (τ : ℝ), (n : ℝ) ≤ τ → polyline N n τ = N n
  | 0, _, _ => rfl
  | n + 1, τ, h => by
    push_cast at h
    simp only [polyline, polyline_of_ge N n τ (by linarith), min_eq_right (show 1 ≤ τ - n by
      linarith), max_eq_right zero_le_one]
    simp

theorem polyline_between (N : ℕ → ℂ) : ∀ (n i : ℕ), i < n → ∀ t ∈ Icc (0 : ℝ) 1,
    polyline N n ((i : ℝ) + t) = between (N i) (N (i + 1)) t
  | 0, i, h, _, _ => absurd h i.not_lt_zero
  | n + 1, i, h, t, ht => by
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 h) with rfl | h'
    · simp only [polyline]
      rw [polyline_of_ge N i ((i : ℝ) + t) (by linarith [ht.1]), add_sub_cancel_left,
        min_eq_left ht.2, max_eq_right ht.1, between]
      push_cast
      ring
    · have h2 : (i : ℝ) + 1 ≤ n := by exact_mod_cast h'
      simp only [polyline, polyline_between N n i h' t ht,
        max_eq_left ((min_le_left _ _).trans (show (i : ℝ) + t - n ≤ 0 by linarith [ht.2]))]
      simp

/-- A polygon along which the coordinate increases is the graph of the height over it. -/
theorem exists_profile (N : ℕ → ℂ) (n : ℕ) (h0 : (N 0).im = 0) (hn : (N n).im = 0)
    (hc0 : chainCoord (N 0) = -(1 / 6)) (hcn : chainCoord (N n) = 1 / 6)
    (him : ∀ i ≤ n, (N i).im ∈ Icc (0 : ℝ) 1)
    (hmono : ∀ i < n, StrictMonoOn (fun t => chainCoord (between (N i) (N (i + 1)) t))
      (Icc 0 1)) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, 1 / 6 ≤ |x| → f x = 0) ∧
      (∀ i < n, ∀ t ∈ Icc (0 : ℝ) 1, f (chainCoord (between (N i) (N (i + 1)) t)) =
        (between (N i) (N (i + 1)) t).im) ∧
      ∀ x ∈ Icc (-(1 / 6) : ℝ) (1 / 6), ∃ i < n, ∃ t ∈ Icc (0 : ℝ) 1,
        chainCoord (between (N i) (N (i + 1)) t) = x := by
  have hseg : ∀ i < n, ∀ t ∈ Icc (i : ℝ) (i + 1),
      polyline N n t = between (N i) (N (i + 1)) (t - i) := fun i hi t ht => by
    rw [← polyline_between N n i hi (t - i) ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      add_sub_cancel]
  have hq : ∀ m ≤ n, StrictMonoOn (fun τ => chainCoord (polyline N n τ)) (Icc 0 (m : ℝ)) := by
    intro m hm
    induction m with
    | zero => simp [StrictMonoOn]
    | succ m ih =>
      push_cast
      rw [← Icc_union_Icc_eq_Icc (b := (m : ℝ)) (Nat.cast_nonneg m) (le_add_of_nonneg_right
        zero_le_one)]
      refine StrictMonoOn.union (ih (Nat.le_of_succ_le hm)) (fun a ha b hb hab => ?_)
        (isGreatest_Icc (Nat.cast_nonneg m)) (isLeast_Icc (le_add_of_nonneg_right zero_le_one))
      simp only [hseg m hm a ha, hseg m hm b hb]
      exact hmono m hm ⟨by linarith [ha.1], by linarith [ha.2]⟩
        ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ, Q = fun τ => chainCoord (polyline N n (max 0 (min τ n))) +
      (τ - max 0 (min τ n)) := ⟨_, rfl⟩
  have hQc : Continuous Q := by
    rw [hQ]
    exact ((continuous_chainCoord.comp ((continuous_polyline N n).comp
      (continuous_const.max (continuous_id.min continuous_const))))).add (by fun_prop)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcl : ∀ τ : ℝ, max 0 (min τ n) ∈ Icc (0 : ℝ) n := fun τ =>
    ⟨le_max_left _ _, max_le hn0 (min_le_right _ _)⟩
  have hQm : StrictMono Q := fun a b hab => by
    rw [hQ]
    dsimp only
    have h1 : max 0 (min a (n : ℝ)) ≤ max 0 (min b (n : ℝ)) :=
      max_le_max le_rfl (min_le_min hab.le le_rfl)
    have h2 : max 0 (min b (n : ℝ)) - max 0 (min a (n : ℝ)) ≤ b - a := by
      rcases max_cases 0 (min b (n : ℝ)) with ⟨hb, hb''⟩ | ⟨hb, hb''⟩ <;>
        rcases max_cases 0 (min a (n : ℝ)) with ⟨ha, ha''⟩ | ⟨ha, ha''⟩ <;>
          rcases min_cases a (n : ℝ) with ⟨ha', ha₃⟩ | ⟨ha', ha₃⟩ <;>
            rcases min_cases b (n : ℝ) with ⟨hb', hb₃⟩ | ⟨hb', hb₃⟩ <;> linarith
    rcases h1.eq_or_lt with he | hlt
    · rw [he]; linarith
    · have := hq n le_rfl (hcl a) (hcl b) hlt
      dsimp only at this
      linarith
  have hQe : ∀ τ ∈ Icc (0 : ℝ) n, Q τ = chainCoord (polyline N n τ) := fun τ hτ => by
    simp [hQ, min_eq_left hτ.2, max_eq_right hτ.1]
  have hN0 : polyline N n 0 = N 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rfl
    · simpa [between] using hseg 0 h 0 ⟨by simp, by simp⟩
  have hQ0 : Q 0 = -(1 / 6) := by rw [hQe 0 ⟨le_rfl, hn0⟩, hN0, hc0]
  have hQn : Q n = 1 / 6 := by rw [hQe _ ⟨hn0, le_rfl⟩, polyline_of_ge N n n le_rfl, hcn]
  have hsurj : Surjective Q := by
    refine hQc.surjective ?_ ?_
    · refine Filter.tendsto_atTop_mono' _ ?_
        (Filter.tendsto_atTop_add_const_right _ (1 / 6 - (n : ℝ)) Filter.tendsto_id)
      filter_upwards [Filter.eventually_ge_atTop (n : ℝ)] with τ hτ
      rw [hQ]
      simp only [min_eq_right hτ, max_eq_right hn0, id]
      rw [polyline_of_ge N n n le_rfl, hcn]
      linarith
    · refine Filter.tendsto_atBot_mono' _ ?_
        (Filter.tendsto_atBot_add_const_right _ (-(1 / 6) : ℝ) Filter.tendsto_id)
      filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with τ hτ
      rw [hQ]
      simp only [min_eq_left (hτ.trans hn0), max_eq_left hτ, id]
      rw [hN0, hc0]
      linarith
  let e := (hQm.orderIsoOfSurjective Q hsurj).toHomeomorph
  have hsym : ∀ τ, e.symm (Q τ) = τ := fun τ => e.symm_apply_apply τ
  have key : ∀ i < n, ∀ t ∈ Icc (0 : ℝ) 1,
      Q (i + t) = chainCoord (between (N i) (N (i + 1)) t) := fun i hi t ht => by
    have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    rw [hQe _ ⟨add_nonneg (Nat.cast_nonneg i) ht.1, by linarith [ht.2]⟩,
      polyline_between N n i hi t ht]
  have cover : ∀ τ ∈ Icc (0 : ℝ) n, 0 < n → ∃ i < n, ∃ t ∈ Icc (0 : ℝ) 1, τ = i + t := by
    intro τ hτ hpos
    rcases lt_or_ge ⌊τ⌋₊ n with h | h
    · exact ⟨⌊τ⌋₊, h, τ - ⌊τ⌋₊, ⟨by linarith [Nat.floor_le hτ.1],
        by linarith [Nat.lt_floor_add_one τ]⟩, by ring⟩
    · have : τ = n := le_antisymm hτ.2 ((Nat.cast_le.2 h).trans (Nat.floor_le hτ.1))
      exact ⟨n - 1, by omega, 1, ⟨zero_le_one, le_rfl⟩, by
        rw [this, Nat.cast_sub (show 1 ≤ n by omega)]; push_cast; ring⟩
  have hpos : 0 < n := Nat.pos_of_ne_zero fun h => by
    rw [h, hc0] at hcn; norm_num at hcn
  refine ⟨fun x => (polyline N n (max 0 (min (e.symm x) n))).im, ?_, fun x => ?_,
    fun x hx => ?_, fun i hi t ht => ?_, fun x hx => ?_⟩
  · exact Complex.continuous_im.comp ((continuous_polyline N n).comp
      (continuous_const.max (e.symm.continuous.min continuous_const)))
  · obtain ⟨i, hi, t, ht, he⟩ := cover _ (hcl (e.symm x)) hpos
    dsimp only
    rw [he, polyline_between N n i hi t ht, im_between]
    obtain ⟨a1, a2⟩ := him i hi.le
    obtain ⟨b1, b2⟩ := him (i + 1) hi
    constructor <;> nlinarith [ht.1, ht.2]
  · obtain ⟨τ, rfl⟩ := hsurj x
    dsimp only
    rw [hsym]
    rcases le_abs.1 hx with h | h
    · rw [min_eq_right (hQm.le_iff_le.1 (hQn ▸ h)), max_eq_right hn0,
        polyline_of_ge N n n le_rfl, hn]
    · have : τ ≤ 0 := hQm.le_iff_le.1 (hQ0 ▸ le_neg.1 h)
      rw [min_eq_left (this.trans hn0), max_eq_left this, hN0, h0]
  · dsimp only
    rw [← key i hi t ht, hsym]
    have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    rw [min_eq_left (by linarith [ht.2]), max_eq_right (add_nonneg (Nat.cast_nonneg i) ht.1),
      polyline_between N n i hi t ht]
  · obtain ⟨τ, rfl⟩ := hsurj x
    obtain ⟨i, hi, t, ht, rfl⟩ := cover τ
      ⟨hQm.le_iff_le.1 (hQ0.symm ▸ hx.1), hQm.le_iff_le.1 (hQn.symm ▸ hx.2)⟩ hpos
    exact ⟨i, hi, t, ht, (key i hi t ht).symm⟩

/-- The square carried into the plane by the coordinate and the height, flattened by `ε`, with the
bottom side bent up outside the interval between the ends. -/
def chainSquare (ε : ℝ) (z : ℂ) : ℂ :=
  ⟨chainCoord z, ε * (z.im + max 0 (|chainCoord z| - 1 / 6))⟩

theorem continuous_chainSquare (ε : ℝ) : Continuous (chainSquare ε) := by
  have h : chainSquare ε = fun z : ℂ => (chainCoord z : ℂ) +
      ((ε * (z.im + max 0 (|chainCoord z| - 1 / 6)) : ℝ) : ℂ) * Complex.I := by
    funext z; apply Complex.ext <;> simp [chainSquare]
  have := continuous_chainCoord
  rw [h]
  fun_prop

theorem chainSquare_injective {ε : ℝ} (hε : 0 < ε) : Injective (chainSquare ε) := by
  intro z w h
  simp only [chainSquare, Complex.ext_iff] at h
  have him : z.im = w.im := by
    have := mul_left_cancel₀ hε.ne' h.2
    rw [h.1] at this
    linarith
  rcases lt_trichotomy z.re w.re with hr | hr | hr
  · exact absurd h.1 (chainCoord_lt him hr).ne
  · exact Complex.ext hr him
  · exact absurd h.1.symm (chainCoord_lt him.symm hr).ne

theorem isPlaneOrientationPreservingAt_chainSquare {ε : ℝ} (hε : 0 < ε) (p : ℂ) :
    IsPlaneOrientationPreservingAt (chainSquare ε) p := by
  let X : ℝ → ℂ → ℝ := fun t z => (1 - t) * z.re + t * chainCoord z
  have hX : Continuous fun x : ℝ × ℂ => X x.1 x.2 := by
    have := continuous_chainCoord
    fun_prop
  refine isPlaneOrientationPreservingAt_of_isotopy (fun t z => (X t z : ℂ) +
    (((1 - t + t * ε) * (z.im + t * max 0 (|X t z| - 1 / 6)) : ℝ) : ℂ) * Complex.I)
    (by fun_prop) ?_ ?_ ?_ p
  · intro t ⟨ht0, ht1⟩ z w h
    simp [Complex.ext_iff] at h
    have hf : 0 < 1 - t + t * ε := by nlinarith [mul_nonneg ht0 hε.le]
    have him : z.im = w.im := by
      have h2 := h.2
      rw [h.1] at h2
      rcases h2 with h2 | h2
      · linarith
      · linarith
    rcases lt_trichotomy z.re w.re with hr | hr | hr
    · exact absurd h.1 (ne_of_lt (by
        rcases eq_or_lt_of_le ht1 with rfl | h1
        · simpa [X] using chainCoord_lt him hr
        · have := chainCoord_lt him hr
          simp only [X]
          nlinarith))
    · exact Complex.ext hr him
    · exact absurd h.1.symm (ne_of_lt (by
        rcases eq_or_lt_of_le ht1 with rfl | h1
        · simpa [X] using chainCoord_lt him.symm hr
        · have := chainCoord_lt him.symm hr
          simp only [X]
          nlinarith))
  · funext z; apply Complex.ext <;> simp [X]
  · funext z; apply Complex.ext <;> simp [X, chainSquare]

/-- The flattened square lies in a narrow box. -/
theorem chainSquare_mem {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ unitSquare) :
    |(chainSquare ε z).re| ≤ 1 / 5 ∧ (chainSquare ε z).im ∈ Icc 0 (2 * ε) := by
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := hz
  have hs : levelShift z.im ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨levelShift_nonneg _, max_le (by linarith) (by norm_num)⟩
  have hb : bentRe z ∈ Icc (-(11 / 10) : ℝ) (1 / 2) := by
    have h1 : shearedRe z ∈ Icc (-(11 / 10) : ℝ) (1 / 2) := by
      unfold shearedRe; constructor <;> linarith [hs.1, hs.2]
    refine ⟨h1.1.trans (le_max_left _ _), max_le h1.2 ?_⟩
    rcases le_total 0 (shearedRe z + 1 / 10) with h | h
    · have := div_le_self h (show (1 : ℝ) ≤ 1 + 4 * levelShift z.im by linarith [hs.1])
      linarith [h1.2]
    · have := div_nonpos_of_nonpos_of_nonneg h
        (show (0 : ℝ) ≤ 1 + 4 * levelShift z.im by linarith [hs.1])
      linarith
  have hc : |chainCoord z| ≤ 1 / 5 := by
    have hw := one_le_levelWidth z.im
    have hl : -(11 / 10) ≤ bentRe z / levelWidth z.im := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [hb.1]
    have hu : bentRe z / levelWidth z.im ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [hb.2]
    rw [chainCoord, abs_le, tame]
    set m := max (-(1 / 6) : ℝ) (min (bentRe z / levelWidth z.im) (1 / 6))
    have hm1 : -(1 / 6) ≤ m := le_max_left _ _
    have hm2 : m ≤ 1 / 6 := max_le (by norm_num) (min_le_right _ _)
    constructor <;> linarith
  refine ⟨hc, ?_, ?_⟩
  · exact mul_nonneg hε.le (add_nonneg hy0 (le_max_left _ _))
  · have : max 0 (|chainCoord z| - 1 / 6) ≤ 1 := max_le zero_le_one (by linarith)
    show ε * _ ≤ _
    nlinarith

/-- A point of the real axis in the flattened square is between the ends. -/
theorem abs_chainCoord_le_of_im_eq_zero {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ unitSquare)
    (h : (chainSquare ε z).im = 0) : z.im = 0 ∧ |(chainSquare ε z).re| ≤ 1 / 6 := by
  have h' := (mul_eq_zero.1 h).resolve_left hε.ne'
  have := hz.2.1
  have := le_max_left (0 : ℝ) (|chainCoord z| - 1 / 6)
  have := le_max_right (0 : ℝ) (|chainCoord z| - 1 / 6)
  exact ⟨by linarith, show |chainCoord z| ≤ 1 / 6 by linarith⟩

end Canon.StringNet
