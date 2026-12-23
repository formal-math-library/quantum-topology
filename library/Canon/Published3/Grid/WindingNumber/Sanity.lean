import Canon.Lemmas.Grid.AlexanderIntegral
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Topology.PuncturedPlaneLoop
import Canon.Published3.Grid.WindingNumber
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Tests for the winding numbers in a grid diagram

The winding numbers are those of the picture of the diagram: seen from a lattice point, a curve that
draws a component turns by `2π` times its winding number. They vanish outside the diagram, they can
also be counted on vertical rays, and they give the Alexander function. Their values are computed in
a diagram of the trefoil and in the two smallest diagrams of the unknot.
-/

namespace Published3.GridWindingNumberSanity

open Finset Published3.Grid _root_.Grid

variable {n : ℕ} {G : Diagram n} {c : G.Component}

/-- The winding number as a sum over the columns to the left. -/
theorem windingNumber_eq_sum (i j : ℕ) : windingNumber G c i j = ∑ k ∈ G.columns c,
    if (k : ℕ) < i then (if j ≤ G.X k then 1 else 0) - (if j ≤ G.O k then 1 else 0) else 0 := by
  rw [windingNumber, natCast_card_filter, natCast_card_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> omega

/-- A sum over the `O`s of the component as a sum over the rows. -/
theorem sum_O (f : Fin n → Fin n → ℤ) : ∑ k ∈ G.columns c, f k (G.O k) =
    ∑ r, if G.comp (G.O.symm r) = c then f (G.O.symm r) r else 0 := by
  rw [Diagram.columns, sum_filter,
    ← Equiv.sum_comp G.O fun r => if G.comp (G.O.symm r) = c then f (G.O.symm r) r else 0]
  simp only [Equiv.symm_apply_apply]

/-- A sum over the `X`s of the component as a sum over the rows. -/
theorem sum_X (f : Fin n → Fin n → ℤ) : ∑ k ∈ G.columns c, f k (G.X k) =
    ∑ r, if G.comp (G.O.symm r) = c then f (G.X.symm r) r else 0 := by
  rw [Diagram.columns, sum_filter,
    ← Equiv.sum_comp G.X fun r => if G.comp (G.O.symm r) = c then f (G.X.symm r) r else 0]
  simp only [← G.comp_X_symm, Equiv.symm_apply_apply]

/-- The winding number from the markings above and to the right of the point. -/
theorem sum_upperRight (i j : ℕ) : ∑ k ∈ G.columns c,
    ((if i ≤ k ∧ j ≤ G.X k then (1 : ℤ) else 0) - (if i ≤ k ∧ j ≤ G.O k then 1 else 0)) =
      -windingNumber G c i j := by
  have h : ∑ k ∈ G.columns c, ((if j ≤ G.X k then (1 : ℤ) else 0) - if j ≤ G.O k then 1 else 0) =
      0 := by
    rw [sum_sub_distrib, sum_X fun _ r => if j ≤ r then 1 else 0,
      sum_O fun _ r => if j ≤ r then 1 else 0, sub_self]
  rw [windingNumber_eq_sum, eq_neg_iff_add_eq_zero, ← sum_add_distrib, ← h]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> omega

/-- The winding number from the markings below and to the left of the point. -/
theorem sum_lowerLeft (i j : ℕ) : ∑ k ∈ G.columns c,
    ((if (k : ℕ) < i ∧ G.X k < j then (1 : ℤ) else 0) -
      (if (k : ℕ) < i ∧ G.O k < j then 1 else 0)) = -windingNumber G c i j := by
  rw [windingNumber_eq_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> omega

/-- Law. The winding number can be counted on the ray from the point downwards: the number of the
horizontal segments that cross it from the left to the right less the number of the other ones. -/
theorem windingNumber_eq_rows (i j : ℕ) : windingNumber G c i j =
    (#{r | G.comp (G.O.symm r) = c ∧ r < j ∧ G.O.symm r < i ∧ i ≤ G.X.symm r} : ℤ) -
      #{r | G.comp (G.O.symm r) = c ∧ r < j ∧ G.X.symm r < i ∧ i ≤ G.O.symm r} := by
  have h := sum_lowerLeft (G := G) (c := c) i j
  rw [sum_sub_distrib, sum_X fun k r => if (k : ℕ) < i ∧ r < j then 1 else 0,
    sum_O fun k r => if (k : ℕ) < i ∧ r < j then 1 else 0, ← sum_sub_distrib] at h
  rw [← neg_inj, ← h, natCast_card_filter, natCast_card_filter, ← sum_sub_distrib,
    ← sum_neg_distrib]
  refine sum_congr rfl fun r _ => ?_
  by_cases hc : G.comp (G.O.symm r) = c
  · simp only [hc, true_and, if_true]
    split_ifs <;> omega
  · simp [hc]

/-- Law. The winding numbers outside the diagram vanish. -/
theorem windingNumber_eq_zero {i j : ℕ} (h : i = 0 ∨ n ≤ i ∨ j = 0 ∨ n ≤ j) :
    windingNumber G c i j = 0 := by
  rw [← neg_eq_zero]
  by_cases hi : i = 0 ∨ j = 0
  · rw [← sum_lowerLeft]
    refine sum_eq_zero fun k _ => ?_
    split_ifs <;> omega
  · rw [← sum_upperRight]
    refine sum_eq_zero fun k _ => ?_
    split_ifs <;> omega

/-- The pairs of a point of a grid state and a marking of the component. -/
theorem symPairCount_state (x : State n) :
    symPairCount (statePointsB x) (markPoints G.X (G.columns c)) -
      symPairCount (statePointsB x) (markPoints G.O (G.columns c)) = -2 * stateWinding G c x := by
  rw [symPairCount, symPairCount, pairCount_statePoints_markPoints,
    pairCount_statePoints_markPoints, pairCount_markPoints_statePoints,
    pairCount_markPoints_statePoints, sum_comm (s := G.columns c), sum_comm (s := G.columns c),
    stateWinding, mul_sum, add_sub_add_comm, ← sum_sub_distrib, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h := sum_upperRight (G := G) (c := c) i (x i)
  have h' := sum_lowerLeft (G := G) (c := c) i (x i)
  simp only [Fin.le_def, Fin.lt_def] at h h' ⊢
  rw [← sum_sub_distrib, ← sum_sub_distrib, h, h']
  ring

/-- The pairs of a marking of any kind and a marking of the component. -/
theorem symPairCount_marks (σ : Equiv.Perm (Fin n)) :
    symPairCount (markPoints σ univ) (markPoints G.X (G.columns c)) -
      symPairCount (markPoints σ univ) (markPoints G.O (G.columns c)) =
      -∑ k : Fin n, (windingNumber G c (k + 1) (σ k + 1) + windingNumber G c k (σ k)) := by
  rw [symPairCount, symPairCount, pairCount_markPoints_markPoints,
    pairCount_markPoints_markPoints, pairCount_markPoints_markPoints,
    pairCount_markPoints_markPoints, sum_comm (s := G.columns c), sum_comm (s := G.columns c),
    add_sub_add_comm, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h := sum_upperRight (G := G) (c := c) (i + 1) (σ i + 1)
  have h' := sum_lowerLeft (G := G) (c := c) i (σ i)
  simp only [Fin.lt_def, Nat.succ_le_iff] at h h' ⊢
  rw [← sum_sub_distrib, ← sum_sub_distrib, h, h']
  ring

/-- The winding numbers change at the corners of the link. -/
theorem windingNumber_corners (k : Fin n) (j : ℕ) : windingNumber G c (k + 1) (j + 1) +
    windingNumber G c k j - windingNumber G c (k + 1) j - windingNumber G c k (j + 1) =
      if G.comp k = c then (if G.O k = j then 1 else 0) - (if G.X k = j then 1 else 0) else 0 := by
  rw [windingNumber_eq_sum, windingNumber_eq_sum, windingNumber_eq_sum, windingNumber_eq_sum,
    ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine (sum_congr rfl fun l _ => ?_).trans ((sum_ite_eq (G.columns c) k fun l : Fin n =>
    ((if G.O l = j then 1 else 0) - (if G.X l = j then 1 else 0) : ℤ)).trans ?_)
  · simp only [Fin.ext_iff]
    split_ifs <;> omega
  · simp only [G.mem_columns]

/-- Law. **The Alexander function from the winding numbers**: it is minus the sum of the winding
numbers about the points of the grid state, plus an eighth of the sum of those about the corners of
the squares with a marking, minus half of one less than the number of the columns. -/
theorem alexander_eq (x : State n) : G.alexander x c = -stateWinding G c x +
    (∑ k : Fin n, ∑ a : Fin 2, ∑ b : Fin 2, (windingNumber G c (k + a) (G.O k + b) +
      windingNumber G c (k + a) (G.X k + b)) : ℤ) / 8 - ((G.numO c : ℚ) - 1) / 2 := by
  have h : ∑ k : Fin n, ∑ a : Fin 2, ∑ b : Fin 2, (windingNumber G c (k + a) (G.O k + b) +
      windingNumber G c (k + a) (G.X k + b)) =
      2 * (∑ k : Fin n, (windingNumber G c (k + 1) (G.X k + 1) + windingNumber G c k (G.X k)) +
        ∑ k : Fin n, (windingNumber G c (k + 1) (G.O k + 1) + windingNumber G c k (G.O k))) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have h1 := windingNumber_corners (G := G) (c := c) k (G.O k)
    have h2 := windingNumber_corners (G := G) (c := c) k (G.X k)
    have h3 : (G.X k : ℕ) ≠ G.O k := fun h => G.O_ne_X k (Fin.ext h.symm)
    rw [if_pos rfl, if_neg h3] at h1
    rw [if_pos rfl, if_neg h3.symm] at h2
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero]
    split_ifs at h1 h2 <;> linarith
  rw [Diagram.alexander, symPairCount_state, symPairCount_marks, symPairCount_marks, h,
    Rat.mkRat_eq_div]
  push_cast
  ring

/-- While a direction with the continuous angle `θ` stays off the negative real axis, its angle and
its principal argument change by the same amount. -/
theorem sub_eq_arg_sub_arg {θ : ℝ → ℝ} (hθ : Continuous θ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, Complex.exp (θ t * Complex.I) ∈ Complex.slitPlane) :
    θ b - θ a =
      (Complex.exp (θ b * Complex.I)).arg - (Complex.exp (θ a * Complex.I)).arg := by
  have : PreconnectedSpace (Set.Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have hc : Continuous fun t : Set.Icc a b =>
      ((θ t - (Complex.exp (θ t * Complex.I)).arg : ℝ) : ℂ) * Complex.I := by
    refine (Complex.continuous_ofReal.comp (Continuous.sub (by fun_prop) ?_)).mul continuous_const
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact (Complex.continuousAt_arg (h t t.2)).comp
      (f := fun t : Set.Icc a b => Complex.exp (θ t * Complex.I)) (by fun_prop)
  have key := Complex.eq_of_continuous_of_forall_exists_int_mul hc (fun t => by
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (Complex.norm_mul_exp_arg_mul_I
      (Complex.exp (θ t * Complex.I)) |>.symm.trans
        (by rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul]))
    refine ⟨m, ?_⟩
    push_cast
    linear_combination hm) ⟨b, Set.right_mem_Icc.2 hab⟩ ⟨a, Set.left_mem_Icc.2 hab⟩
  have key' := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero key)
  dsimp only at key'
  linarith

/-- The same on a part of the curve that stays to the left: there the opposite direction is off the
negative real axis. -/
theorem sub_eq_arg_neg_sub_arg_neg {θ : ℝ → ℝ} (hθ : Continuous θ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, -Complex.exp (θ t * Complex.I) ∈ Complex.slitPlane) :
    θ b - θ a =
      (-Complex.exp (θ b * Complex.I)).arg - (-Complex.exp (θ a * Complex.I)).arg := by
  have he : ∀ t, Complex.exp ((θ t + Real.pi : ℝ) * Complex.I) = -Complex.exp (θ t * Complex.I) :=
    fun t => by rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have := sub_eq_arg_sub_arg (θ := fun t => θ t + Real.pi) (by fun_prop) hab
    fun t ht => by rw [he]; exact h t ht
  rw [he, he] at this
  linarith

/-- The columns of the component of the column `k` are met one after the other along the link. -/
theorem sum_columns_comp (G : Diagram n) (k : Fin n) (f : Fin n → ℤ) :
    ∑ l ∈ G.columns (G.comp k), f l =
      ∑ q ∈ range (Function.minimalPeriod G.next k), f ((G.next ^ q) k) := by
  have hper : Function.IsPeriodicPt G.next (orderOf G.next) k := by
    simp [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  refine (sum_bij (fun q _ => (G.next ^ q) k) (fun q _ => ?_) (fun q hq q' hq' h => ?_)
    (fun l hl => ?_) fun _ _ => rfl).symm
  · exact G.mem_columns.2 (G.comp_eq_comp_iff.2 (Equiv.Perm.SameCycle.symm ⟨q, by simp⟩))
  · rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow] at h
    exact Function.iterate_injOn_Iio_minimalPeriod (mem_range.1 hq) (mem_range.1 hq') h
  · obtain ⟨q, rfl⟩ := (G.comp_eq_comp_iff.1 (G.mem_columns.1 hl)).symm.exists_nat_pow_eq
    refine ⟨q % Function.minimalPeriod G.next k,
      mem_range.2 (Nat.mod_lt _ (hper.minimalPeriod_pos (orderOf_pos _))), ?_⟩
    rw [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.coe_pow]

/-- A half-integer is no integer. -/
theorem half_ne (a b : ℕ) : (a : ℝ) + 1 / 2 ≠ b := by
  intro h
  have : (2 * a + 1 : ℝ) = 2 * b := by linarith
  exact absurd (by exact_mod_cast this : 2 * a + 1 = 2 * b) (by omega)

/-- The winding number is that of the picture. Let `γ` be a curve that draws the component of the
column `k`, and let `θ` be a continuous angle of the curve seen from the lattice point `(i, j)`.
Over one period the angle grows by `2π` times the winding number. -/
theorem angle_sub_angle (G : Diagram n) (k : Fin n) (i j : ℕ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : G.IsGridCurve k γ) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (h : ∀ t, ∃ r > 0, γ t 0 = i + r * Real.cos (θ t) ∧ γ t 1 = j + r * Real.sin (θ t)) :
    θ (2 * Real.pi) - θ 0 = 2 * Real.pi * windingNumber G (G.comp k) i j := by
  set e := Real.pi / Function.minimalPeriod G.next k with he
  have hper : Function.IsPeriodicPt G.next (orderOf G.next) k := by
    simp [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  have hp : 0 < Function.minimalPeriod G.next k := hper.minimalPeriod_pos (orderOf_pos _)
  have he0 : 0 < e := by positivity
  set A : ℝ → ℝ := fun t => (Complex.exp (θ t * Complex.I)).arg with hA
  have hre : ∀ t, (Complex.exp (θ t * Complex.I)).re = Real.cos (θ t) :=
    fun t => Complex.exp_ofReal_mul_I_re _
  have him : ∀ t, (Complex.exp (θ t * Complex.I)).im = Real.sin (θ t) :=
    fun t => Complex.exp_ofReal_mul_I_im _
  have hneg : ∀ (t : ℝ) (a : Fin n), γ t 1 = (a : ℕ) + 1 / 2 →
      (-Complex.exp (θ t * Complex.I)).arg =
        A t + Real.pi - 2 * Real.pi * (if j ≤ a then 1 else 0) := by
    intro t a ha
    obtain ⟨r, hr, -, hy⟩ := h t
    rw [ha] at hy
    split_ifs with hja
    · have : ((j : ℕ) : ℝ) ≤ (a : ℕ) := by exact_mod_cast hja
      rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by rw [him]; nlinarith)]
      ring
    · have : ((a : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast not_le.1 hja
      rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (by rw [him]; nlinarith)]
      ring
  -- one vertical and one horizontal segment
  have hstep : ∀ q : ℕ, θ ((2 * q + 2) * e) - θ (2 * q * e) = A ((2 * q + 2) * e) - A (2 * q * e) +
      2 * Real.pi * ((if (G.next ^ q) k < i then
        ((if j ≤ G.X ((G.next ^ q) k) then 1 else 0) -
          (if j ≤ G.O ((G.next ^ q) k) then 1 else 0) : ℤ) else 0 : ℤ) : ℝ) := by
    intro q
    obtain ⟨hv, -, hh, -⟩ := hγ q
    have h0 := hγ.apply_even q
    have h1 := hγ.apply_odd q
    simp only [Int.cast_natCast, zpow_natCast] at hv hh h0 h1
    rw [← he] at hv hh h0 h1
    set l := (G.next ^ q) k
    have hH : θ ((2 * q + 2) * e) - θ ((2 * q + 1) * e) =
        A ((2 * q + 2) * e) - A ((2 * q + 1) * e) := by
      refine sub_eq_arg_sub_arg hθ (by gcongr; norm_num) fun t ht => ?_
      obtain ⟨r, hr, -, hy⟩ := h t
      rw [hh t ht] at hy
      refine Complex.mem_slitPlane_iff.2 (.inr fun hs => half_ne (G.O l) j ?_)
      rw [him] at hs
      rw [hy, hs]
      ring
    have hV : θ ((2 * q + 1) * e) - θ (2 * q * e) = A ((2 * q + 1) * e) - A (2 * q * e) +
        2 * Real.pi * ((if l < i then
        ((if j ≤ G.X l then 1 else 0) - (if j ≤ G.O l then 1 else 0) : ℤ) else 0 : ℤ) : ℝ) := by
      have hle : 2 * q * e ≤ (2 * q + 1) * e := by gcongr; linarith
      by_cases hli : l < i
      · have : ((l : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hli
        rw [if_pos hli]
        rw [sub_eq_arg_neg_sub_arg_neg hθ hle fun t ht => ?_, hneg _ _ h0.2, hneg _ _ h1.2]
        · push_cast
          ring
        · obtain ⟨r, hr, hx, -⟩ := h t
          rw [hv t ht] at hx
          refine Complex.mem_slitPlane_iff.2 (.inl ?_)
          rw [Complex.neg_re, hre]
          nlinarith
      · have : ((i : ℕ) : ℝ) ≤ (l : ℕ) := by exact_mod_cast not_lt.1 hli
        rw [if_neg hli, sub_eq_arg_sub_arg hθ hle fun t ht => ?_, Int.cast_zero, mul_zero, add_zero]
        obtain ⟨r, hr, hx, -⟩ := h t
        rw [hv t ht] at hx
        refine Complex.mem_slitPlane_iff.2 (.inl ?_)
        rw [hre]
        nlinarith
    linarith
  -- the whole period
  have hall : ∀ m : ℕ, θ (2 * m * e) - θ 0 = A (2 * m * e) - A 0 +
      2 * Real.pi * ((∑ q ∈ range m, if (G.next ^ q) k < i then
        ((if j ≤ G.X ((G.next ^ q) k) then 1 else 0) -
          (if j ≤ G.O ((G.next ^ q) k) then 1 else 0) : ℤ) else 0 : ℤ) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have := hstep m
      rw [sum_range_succ, Int.cast_add, mul_add]
      have hm : 2 * ((m + 1 : ℕ) : ℝ) * e = (2 * m + 2) * e := by push_cast; ring
      rw [hm]
      linarith
  have hend : 2 * (Function.minimalPeriod G.next k : ℝ) * e = 2 * Real.pi := by
    rw [he]
    field_simp
  have hA0 : A (2 * Real.pi) = A 0 := by
    have hA' : ∀ t, A t = (((γ t 0 - i : ℝ) : ℂ) + ((γ t 1 - j : ℝ) : ℂ) * Complex.I).arg := by
      intro t
      obtain ⟨r, hr, hx, hy⟩ := h t
      change (Complex.exp (θ t * Complex.I)).arg = _
      rw [hx, hy, ← Complex.arg_real_mul (Complex.exp _) hr, Complex.exp_mul_I]
      congr 1
      push_cast
      ring
    have h0 := hγ.apply_even 0
    have h1 := hγ.apply_even (Function.minimalPeriod G.next k)
    rw [Int.cast_zero, mul_zero, zero_mul, zpow_zero, Equiv.Perm.one_apply] at h0
    rw [Int.cast_natCast, ← he, hend, zpow_natCast, Equiv.Perm.coe_pow,
      Function.iterate_minimalPeriod] at h1
    rw [hA', hA', h0.1, h0.2, h1.1, h1.2]
  rw [← hend, hall, hend, hA0, sub_self, zero_add, windingNumber_eq_sum, sum_columns_comp]

/-- A continuous curve that draws a component of the diagram misses the lattice point `(i, j)` and
has a continuous angle as seen from there. -/
theorem exists_angle (G : Diagram n) (k : Fin n) (i j : ℕ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : G.IsGridCurve k γ) (hc : Continuous γ) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      ∀ t, ∃ r > 0, γ t 0 = i + r * Real.cos (θ t) ∧ γ t 1 = j + r * Real.sin (θ t) := by
  have hper : Function.IsPeriodicPt G.next (orderOf G.next) k := by
    simp [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  have hp : 0 < Function.minimalPeriod G.next k := hper.minimalPeriod_pos (orderOf_pos _)
  have he : 0 < Real.pi / Function.minimalPeriod G.next k := by positivity
  set z : ℝ → ℂ := fun t => ((γ t 0 - i : ℝ) : ℂ) + ((γ t 1 - j : ℝ) : ℂ) * Complex.I with hz
  have hz0 : ∀ t, z t ∈ ({0}ᶜ : Set ℂ) := by
    intro t h0
    have hre : γ t 0 - i = 0 := by simpa [hz] using congrArg Complex.re h0
    have him : γ t 1 - j = 0 := by simpa [hz] using congrArg Complex.im h0
    obtain ⟨m, hm, -⟩ := existsUnique_zsmul_near_of_pos he t
    rw [zsmul_eq_mul, zsmul_eq_mul, Int.cast_add, Int.cast_one] at hm
    obtain ⟨q, rfl | rfl⟩ := m.even_or_odd'
    · push_cast at hm
      refine half_ne ((G.next ^ q) k) i ?_
      rw [← (hγ q).1 t ⟨hm.1, hm.2.le⟩]
      linarith
    · push_cast at hm
      refine half_ne (G.O ((G.next ^ q) k)) j ?_
      rw [← (hγ q).2.2.1 t ⟨hm.1, by convert hm.2.le using 2; ring⟩]
      linarith
  have hzc : Continuous z := by fun_prop
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨z, hzc⟩ (a₀ := 0) (e₀ := Complex.log (z 0)) (Complex.exp_log (hz0 0)) hz0
  refine ⟨fun t => (F t).im, by fun_prop, fun t => ⟨Real.exp (F t).re, Real.exp_pos _, ?_⟩⟩
  have hFt : Complex.exp (F t) = z t := congrFun hF t
  constructor
  · rw [← Complex.exp_re, hFt]
    simp [hz]
  · rw [← Complex.exp_im, hFt]
    simp [hz]

/-- Value. The smallest diagram of the unknot runs counterclockwise around its middle if its `O`s
stand on the diagonal, and clockwise if its `X`s do. -/
theorem windingNumber_unknot :
    (∀ c, windingNumber (⟨1, Equiv.swap 0 1, by decide⟩ : Diagram 2) c 1 1 = 1) ∧
      ∀ c, windingNumber (⟨Equiv.swap 0 1, 1, by decide⟩ : Diagram 2) c 1 1 = -1 := by
  decide

/-- The diagram of the trefoil in which the `O`s stand on the diagonal. -/
def trefoil : Diagram 5 := ⟨1, finRotate 5 ^ 2, by decide⟩

/-- Value. The winding numbers of the trefoil about the lattice points, from the bottom row to the
top row. -/
theorem windingNumber_trefoil : (fun j i : Fin 6 => windingNumber trefoil (trefoil.comp 0) i j) =
    ![![0, 0, 0, 0, 0, 0], ![0, 1, 1, 1, 0, 0], ![0, 1, 2, 2, 1, 0], ![0, 0, 1, 2, 1, 0],
      ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 0, 0]] := by
  decide

end Published3.GridWindingNumberSanity
