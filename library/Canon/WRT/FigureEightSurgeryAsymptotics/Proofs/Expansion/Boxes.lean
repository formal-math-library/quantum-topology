import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Expansion.BoxTerm

/-!
# The double sum as three sums over boxes

The summation points of high real rate lie over the box around `[0, π/2]²` or over one of its two
translates by `π`; there the terms are values of the continued summand at the centres of the cells
of level `r`, up to a constant of modulus at most one.  All other terms are small.

## Main definitions

* `WRT.FigureEightAsymptotics.boxCells`: the cells with centre over the box and high real rate.

## Main results

* `WRT.FigureEightAsymptotics.exists_isBigO_latticeSum_sub`: the decomposition of the double sum.
-/

noncomputable section

open Complex Finset Filter Set Asymptotics Hyperbolic VolumeConjecture.Expansion
open scoped Real Topology

namespace WRT.FigureEightAsymptotics

variable {p : ℤ} {ρ θ ς : ℝ}

/-! ### Lobachevsky's function over the boxes -/

/-- The largest value of Lobachevsky's function. -/
theorem lobachevsky_le_max (x : ℝ) : lobachevsky x ≤ lobachevsky (π / 6) := by
  have hp : Function.Periodic lobachevsky π := lobachevsky_add_pi
  obtain ⟨y, hy, hxy⟩ := hp.exists_mem_Ico₀ Real.pi_pos x
  rw [hxy]
  rcases le_total y (π / 2) with h | h
  · exact lobachevsky_le_pi_div_six hy.1 h
  · have h1 := lobachevsky_pi_sub y
    linarith [lobachevsky_nonneg (show 0 ≤ π - y by linarith [hy.2]) (by linarith),
      lobachevsky_nonneg (show 0 ≤ π / 6 by positivity) (by linarith [Real.pi_pos])]

/-- Within `ρ` of the origin it is at most its value at `ρ`. -/
theorem lobachevsky_le_of_le {x : ℝ} (hρ : ρ ∈ Ioo 0 (π / 8)) (h₀ : -ρ ≤ x) (h₁ : x ≤ ρ) :
    lobachevsky x ≤ lobachevsky ρ := by
  have hρ6 : ρ ≤ π / 6 := by linarith [hρ.2, Real.pi_pos]
  rcases le_total 0 x with h | h
  · exact monotoneOn_lobachevsky ⟨h, h₁.trans hρ6⟩ ⟨hρ.1.le, hρ6⟩ h₁
  · have := lobachevsky_nonneg (show 0 ≤ -x by linarith) (by linarith [hρ.2])
    rw [lobachevsky_neg] at this
    linarith [lobachevsky_nonneg hρ.1.le (by linarith [hρ.2, Real.pi_pos])]

/-- Left of the origin it is not positive. -/
theorem lobachevsky_nonpos {x : ℝ} (h₀ : -(π / 2) ≤ x) (h₁ : x ≤ 0) : lobachevsky x ≤ 0 := by
  have := lobachevsky_nonneg (show 0 ≤ -x by linarith) (by linarith)
  rw [lobachevsky_neg] at this
  linarith

/-- Around `π / 2` it is at most its value at `ρ`. -/
theorem lobachevsky_le_of_pi_div_two_sub_le {x : ℝ} (hρ : ρ ∈ Ioo 0 (π / 8))
    (h₀ : π / 2 - ρ ≤ x) (h₁ : x ≤ π) : lobachevsky x ≤ lobachevsky ρ := by
  have hπ := Real.pi_pos
  rcases le_total x (π / 2) with h | h
  · have hρ6 : π / 6 ≤ π / 2 - ρ := by linarith [hρ.2]
    refine (antitoneOn_lobachevsky ⟨hρ6, by linarith [hρ.1]⟩ ⟨hρ6.trans h₀, h⟩ h₀).trans ?_
    have h2 := lobachevsky_two_mul ρ
    have h3 := lobachevsky_nonneg (show 0 ≤ 2 * ρ by linarith [hρ.1]) (by linarith [hρ.2])
    rw [show ρ + π / 2 = π - (π / 2 - ρ) by ring, lobachevsky_pi_sub] at h2
    linarith
  · have := lobachevsky_nonneg (show 0 ≤ π - x by linarith) (by linarith)
    rw [lobachevsky_pi_sub] at this
    linarith [lobachevsky_nonneg hρ.1.le (by linarith [hρ.2])]

/-- Over the real axis the envelope bounds twice Lobachevsky's function. -/
theorem two_mul_lobachevsky_le_envelope {x : ℝ} (h₀ : -(π / 8) ≤ x) :
    2 * lobachevsky x ≤ envelope x 0 := by
  rcases le_or_gt 0 x with h | h
  · rw [envelope_of_nonneg h, height_zero_right]
  · have hb := (lobachevsky_bounds (neg_pos.2 h) (by linarith [Real.pi_lt_four])).1
    have h3 : 0 ≤ (-x) ^ 5 / 900 - (-x) ^ 7 / 4200 := by
      have h5 : 0 ≤ (-x) ^ 5 := pow_nonneg (by linarith) 5
      have h1 : (-x) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith [Real.pi_lt_four])
      nlinarith [mul_le_mul_of_nonneg_left h1 h5]
    have h4 : 0 ≤ (-x) ^ 3 := pow_nonneg (by linarith) 3
    rw [envelope, abs_of_neg h, max_eq_left (by linarith), height_zero_right, Real.sinh_zero,
      zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg h,
      ← neg_neg x, lobachevsky_neg, neg_neg x]
    linarith

/-- Over a point of the box of high real rate the sum of the coordinates is less than `π`. -/
theorem add_lt_pi_of_le_realRate {x : ℝ × ℝ} (hρ : ρ ∈ Ioo 0 (π / 8))
    (hcorner : 4 * lobachevsky ρ < θ) (hx : x ∈ box ρ) (hθ : θ ≤ realRate x) :
    x.1 + x.2 < π := by
  by_contra h
  obtain ⟨⟨-, h1⟩, -, h2⟩ := hx
  have h1' : π / 2 - ρ ≤ x.1 := by linarith
  have h2' : π / 2 - ρ ≤ x.2 := by linarith
  have hπ := Real.pi_pos
  rw [realRate, envelope_of_nonneg (by linarith [hρ.2]), envelope_of_nonneg (by linarith [hρ.2]),
    height_zero_right, height_zero_right] at hθ
  linarith [lobachevsky_le_of_pi_div_two_sub_le hρ h1' (by linarith [hρ.2]),
    lobachevsky_le_of_pi_div_two_sub_le hρ h2' (by linarith [hρ.2])]

/-- Two angles `s`, `t` with `s + t ≤ 2 π - 2 d` lie over the box or over its translates by
`π - d`, unless one of the four translates has a small rate. -/
theorem mem_translates_or_rate_lt (hρ : ρ ∈ Ioo 0 (π / 8))
    (houtside : ∀ a ∈ Icc (π / 2 + ρ) (π - ρ),
      2 * lobachevsky a + 2 * lobachevsky (π / 6) < θ)
    (hcorner : 4 * lobachevsky ρ < θ) {s t d : ℝ} (hd : d ∈ Ioo 0 ρ)
    (hs : d ≤ s) (ht : d ≤ t) (hst : s + t ≤ 2 * π - 2 * d) :
    (s ≤ π / 2 + ρ ∧ t ≤ π / 2 + ρ) ∨
      ((s - π + d ∈ Icc (-ρ) (π / 2 + ρ) ∧ π / 2 + ρ < s) ∧ t ≤ π / 2 + ρ) ∨
      (s ≤ π / 2 + ρ ∧ (t - π + d ∈ Icc (-ρ) (π / 2 + ρ) ∧ π / 2 + ρ < t)) ∨
      ∃ s' t', (s' = s ∨ s' = s - π + d) ∧ (t' = t ∨ t' = t - π + d) ∧
        2 * lobachevsky s' + 2 * lobachevsky t' < θ := by
  have h0 := lobachevsky_nonneg hρ.1.le (by linarith [hρ.2, Real.pi_pos])
  have key : ∀ u v : ℝ, d ≤ u → d ≤ v → u + v ≤ 2 * π - 2 * d →
      u ≤ π / 2 + ρ ∨ (u - π + d ∈ Icc (-ρ) (π / 2 + ρ) ∧ π / 2 + ρ < u) ∨
      ∃ u', (u' = u ∨ u' = u - π + d) ∧ 2 * lobachevsky u' + 2 * lobachevsky v < θ := by
    intro u v hu hv huv
    have hout : ∀ a ∈ Icc (π / 2 + ρ) (π - ρ), 2 * lobachevsky a + 2 * lobachevsky v < θ :=
      fun a ha => by linarith [houtside a ha, lobachevsky_le_max v]
    rcases le_or_gt u (π / 2 + ρ) with h1 | h1
    · exact Or.inl h1
    rcases le_or_gt u (π - ρ) with h2 | h2
    · exact Or.inr (Or.inr ⟨u, Or.inl rfl, hout u ⟨h1.le, h2⟩⟩)
    rcases le_or_gt (u - π + d) (π / 2 + ρ) with h3 | h3
    · exact Or.inr (Or.inl ⟨⟨by linarith [hd.1], h3⟩, h1⟩)
    rcases le_or_gt (u - π + d) (π - ρ) with h4 | h4
    · exact Or.inr (Or.inr ⟨_, Or.inr rfl, hout _ ⟨h3.le, h4⟩⟩)
    refine Or.inr (Or.inr ⟨_, Or.inr rfl, ?_⟩)
    have h5 : lobachevsky (u - π + d) ≤ 0 := by
      rw [show u - π + d = u - 2 * π + d + π by ring, lobachevsky_add_pi]
      exact lobachevsky_nonpos (by linarith [hρ.2, Real.pi_pos]) (by linarith [hd.1])
    linarith [lobachevsky_le_of_le (x := v) hρ (by linarith [hd.1, hρ.1])
      (by linarith [hd.1, hρ.1])]
  rcases key s t hs ht hst with h | h | ⟨s', h, hlt⟩
  rotate_left 2
  · exact Or.inr (Or.inr (Or.inr ⟨s', t, h, Or.inl rfl, hlt⟩))
  all_goals rcases key t s ht hs (by linarith) with h' | h' | ⟨t', h', hlt⟩
  · exact Or.inl ⟨h, h'⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h, h'⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨s, t', Or.inl rfl, h', by linarith⟩))
  · exact Or.inr (Or.inl ⟨h, h'⟩)
  · refine Or.inr (Or.inr (Or.inr ⟨_, _, Or.inr rfl, Or.inr rfl, ?_⟩))
    have hsum : s - π + d + (t - π + d) ≤ 0 := by linarith
    rcases le_total (s - π + d) 0 with hs0 | hs0
    · linarith [lobachevsky_nonpos (by linarith [hρ.2, h.1.1]) hs0,
        lobachevsky_le_of_le (x := t - π + d) hρ h'.1.1 (by linarith [h.1.1])]
    · linarith [lobachevsky_nonpos (x := t - π + d) (by linarith [hρ.2, h'.1.1]) (by linarith),
        lobachevsky_le_of_le (x := s - π + d) hρ h.1.1 (by linarith [h'.1.1])]
  · exact Or.inr (Or.inr (Or.inr ⟨s, t', Or.inl rfl, h', by linarith⟩))

/-! ### The cells and their terms -/

open scoped Classical in
/-- The cells of level `r` with centre over the box and real rate at least `θ`. -/
def boxCells (ρ θ : ℝ) (r : ℕ) : Finset (Fin 2 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(r : ℤ)) r).filter fun k =>
    scale (cellCenter r k) ∈ box ρ ∧ θ ≤ realRate (scale (cellCenter r k))

/-- The scaled centre of a cell. -/
theorem scale_cellCenter (r : ℕ) (k : Fin 2 → ℤ) :
    scale (cellCenter r k) =
      (π * (2 * (k 0 : ℝ) + 1) / r, π * (2 * (k 1 : ℝ) + 1) / r) := by
  ext <;> simp [scale, cellCenter] <;> ring

/-- The bound of the index of a cell with centre over the box. -/
theorem abs_index_le {r : ℕ} (hr : 0 < r) (hρ : ρ ∈ Ioo 0 (π / 8)) {n : ℤ}
    (h : π * (2 * (n : ℝ) + 1) / r ∈ Icc (-ρ) (π / 2 + ρ)) :
    -(r : ℝ) / 8 < 2 * n + 1 ∧ 2 * (n : ℝ) + 1 < 5 * r / 8 := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hπ := Real.pi_pos
  rw [Set.mem_Icc, le_div_iff₀ hr', div_le_iff₀ hr'] at h
  constructor
  · refine lt_of_mul_lt_mul_left (a := π) ?_ hπ.le
    nlinarith [mul_lt_mul_of_pos_right hρ.2 hr']
  · refine lt_of_mul_lt_mul_left (a := π) ?_ hπ.le
    nlinarith [mul_lt_mul_of_pos_right hρ.2 hr']

/-- The bounds of the indices of a cell with centre over the box. -/
theorem index_bounds {r : ℕ} (hr : 0 < r) (hρ : ρ ∈ Ioo 0 (π / 8)) {k : Fin 2 → ℤ}
    (h : scale (cellCenter r k) ∈ box ρ) (i : Fin 2) :
    -(r : ℝ) / 8 < 2 * (k i : ℝ) + 1 ∧ 2 * (k i : ℝ) + 1 < 5 * r / 8 := by
  rw [scale_cellCenter] at h
  fin_cases i
  exacts [abs_index_le hr hρ h.1, abs_index_le hr hρ h.2]

/-- The membership in the cells of high real rate. -/
theorem mem_boxCells {r : ℕ} (hr : 0 < r) (hρ : ρ ∈ Ioo 0 (π / 8)) {k : Fin 2 → ℤ} :
    k ∈ boxCells ρ θ r ↔
      scale (cellCenter r k) ∈ box ρ ∧ θ ≤ realRate (scale (cellCenter r k)) := by
  simp only [boxCells, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  have hi := index_bounds hr hρ h.1 i
  constructor
  · exact_mod_cast (show ((-(r : ℤ) : ℤ) : ℝ) ≤ k i by push_cast; linarith [hi.1])
  · exact_mod_cast (show (k i : ℝ) ≤ ((r : ℤ) : ℝ) by push_cast; linarith [hi.2])

/-- The terms are bounded by the inverse products of sines. -/
theorem norm_latticeTerm_le (p : ℤ) (r a b : ℕ) :
    ‖latticeTerm p r a b‖ ≤ |(sineProduct r a)⁻¹| * |(sineProduct r b)⁻¹| := by
  rw [latticeTerm,
    show (π : ℂ) * I * ((b : ℂ) - a) / 2 = ((π * ((b : ℝ) - a) / 2 : ℝ) : ℂ) * I by
      push_cast; ring,
    show (π : ℂ) * I * p * ((b : ℂ) - a) ^ 2 / (4 * r) =
      ((π * p * ((b : ℝ) - a) ^ 2 / (4 * r) : ℝ) : ℂ) * I by push_cast; ring]
  simp only [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_inv]
  rw [← mul_inv, ← abs_mul]
  exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq (one_div _)

/-! ### The decomposition -/

/-- The double sum as a sum over pairs. -/
theorem latticeSum_eq_sum (p : ℤ) (r : ℕ) :
    latticeSum p r = ∑ x ∈ (range r ×ˢ range r).filter (fun x => x.1 + x.2 + 2 ≤ r),
      latticeTerm p r x.1 x.2 := by
  rw [latticeSum, Finset.sum_sigma']
  refine sum_nbij' (fun x => (x.1, x.2)) (fun x => ⟨x.1, x.2⟩) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  all_goals intro x hx
  all_goals simp only [mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_product] at hx ⊢
  all_goals omega

/-- A cell over the box has its indices below half the level. -/
theorem two_mul_add_lt {r : ℕ} (hr : 0 < r) (hρ : ρ ∈ Ioo 0 (π / 8))
    (hcorner : 4 * lobachevsky ρ < θ) {k : Fin 2 → ℤ} (hk : k ∈ boxCells ρ θ r) :
    2 * (k 0 + k 1 + 1) < r := by
  obtain ⟨h1, h2⟩ := (mem_boxCells hr hρ).1 hk
  have h := add_lt_pi_of_le_realRate hρ hcorner h1 h2
  simp only [scale_cellCenter] at h
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rw [← add_div, div_lt_iff₀ hr', ← mul_add] at h
  have := lt_of_mul_lt_mul_left h Real.pi_pos.le
  exact_mod_cast (show 2 * ((k 0 : ℝ) + k 1 + 1) < r by linarith)

/-- A sum over cells as the sum over the pairs that land in them, when the other cells carry no
term. -/
theorem sum_eq_sum_pairs {T : Finset (Fin 2 → ℤ)} {S : Finset (ℕ × ℕ)}
    {F : (Fin 2 → ℤ) → ℂ} {f : ℕ × ℕ → ℂ} (e₀ e₁ : ℤ)
    (h0 : ∀ k ∈ T, (∀ x ∈ S, k 0 + e₀ = x.1 → k 1 + e₁ ≠ x.2) → F k = 0)
    (h1 : ∀ k ∈ T, ∀ x ∈ S, k 0 + e₀ = x.1 → k 1 + e₁ = x.2 → F k = f x) :
    ∑ k ∈ T, F k = ∑ x ∈ S, if (![x.1 - e₀, x.2 - e₁] : Fin 2 → ℤ) ∈ T then f x else 0 := by
  set g : ℕ × ℕ → Fin 2 → ℤ := fun x => ![x.1 - e₀, x.2 - e₁]
  have hg : ∀ x ∈ S.filter (fun x => g x ∈ T), g x ∈ T := fun x hx => (Finset.mem_filter.1 hx).2
  rw [← Finset.sum_filter, ← Finset.sum_subset (Finset.image_subset_iff.2 hg) fun k hk hk' =>
    h0 k hk fun x hx e0 e1 => hk' (Finset.mem_image.2 ?_), Finset.sum_image]
  · refine Finset.sum_congr rfl fun x hx => h1 _ (hg x hx) x (Finset.mem_filter.1 hx).1 ?_ ?_ <;>
      simp [g]
  · rintro x - y - h
    have e0 : (x.1 : ℤ) - e₀ = y.1 - e₀ := congrFun h 0
    have e1 : (x.2 : ℤ) - e₁ = y.2 - e₁ := congrFun h 1
    exact Prod.ext (by omega) (by omega)
  · have he : g x = k := by
      funext i
      fin_cases i <;> simp [g] <;> omega
    exact ⟨x, Finset.mem_filter.2 ⟨hx, he ▸ hk⟩, he⟩

/-- The terms outside the three sums are small. -/
theorem eventually_norm_latticeTerm_le (p : ℤ) (hρ : ρ ∈ Ioo 0 (π / 8))
    (houtside : ∀ a ∈ Icc (π / 2 + ρ) (π - ρ),
      2 * lobachevsky a + 2 * lobachevsky (π / 6) < θ)
    (hcorner : 4 * lobachevsky ρ < θ) (hς : θ < ς) :
    ∀ᶠ m : ℕ in atTop, ∀ a b : ℕ, a + b + 2 ≤ 2 * m + 1 →
      (![(a : ℤ), b] : Fin 2 → ℤ) ∉ boxCells ρ θ (2 * m + 1) →
      (![(a : ℤ) - m, b] : Fin 2 → ℤ) ∉ boxCells ρ θ (2 * m + 1) →
      (![(a : ℤ), b - m] : Fin 2 → ℤ) ∉ boxCells ρ θ (2 * m + 1) →
      ‖latticeTerm p (2 * m + 1) a b‖ ≤
        Real.exp ((2 * m + 1 : ℕ) / (4 * π) * ς) := by
  set η := (ς - θ) / 3 with hη
  have hη0 : 0 < η := by linarith
  have hodd : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ 2 * m + 1 by omega) tendsto_id
  have hd : Tendsto (fun m : ℕ => π / ((2 * m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := π)).div_atTop tendsto_natCast_atTop_atTop).comp hodd
  filter_upwards [hodd.eventually (eventually_abs_inv_sineProduct_le (ε := η) hη0),
    hd.eventually_lt_const hρ.1, hd.eventually_lt_const (show 0 < η / (8 * Real.log 2) by
      positivity), eventually_ge_atTop 16] with m hQ hdρ hdη hm a b hab n0 n1 n2
  set r := 2 * m + 1 with hr
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hr' : (r : ℝ) = 2 * m + 1 := by rw [hr]; push_cast; rfl
  set d := π / (r : ℝ) with hdd
  have hd0 : 0 < d := by positivity
  -- the angles and their translates
  have hang : ∀ c : ℕ, π * (2 * ((c : ℤ) : ℝ) + 1) / r = π * (2 * (c : ℝ) + 1) / r ∧
      π * (2 * (((c : ℤ) - m : ℤ) : ℝ) + 1) / r = π * (2 * (c : ℝ) + 1) / r - π + d := fun c => by
    refine ⟨by simp, ?_⟩
    push_cast
    rw [hdd]
    field_simp
    rw [hr']
    ring
  set s := π * (2 * (a : ℝ) + 1) / r with hs
  set t := π * (2 * (b : ℝ) + 1) / r with ht
  have hlow : ∀ c : ℕ, d ≤ π * (2 * (c : ℝ) + 1) / r := fun c => by
    rw [hdd]
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_right Real.pi_pos.le (by linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]))
      hr0.le
  have hst : s + t ≤ 2 * π - 2 * d := by
    have : (a : ℝ) + b + 2 ≤ r := by exact_mod_cast hab
    rw [hs, ht, hdd, ← add_div, div_le_iff₀ hr0]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left this Real.pi_pos.le]
  have hbox : ∀ k : Fin 2 → ℤ, k ∉ boxCells ρ θ r →
      scale (cellCenter r k) ∈ box ρ → 2 * lobachevsky (scale (cellCenter r k)).1 +
        2 * lobachevsky (scale (cellCenter r k)).2 < θ := fun k hk hb => by
    have h1 := two_mul_lobachevsky_le_envelope (x := (scale (cellCenter r k)).1)
      (by linarith [hb.1.1, hρ.2])
    have h2 := two_mul_lobachevsky_le_envelope (x := (scale (cellCenter r k)).2)
      (by linarith [hb.2.1, hρ.2])
    have h3 : realRate (scale (cellCenter r k)) < θ :=
      not_le.1 fun h => hk ((mem_boxCells (by omega) hρ).2 ⟨hb, h⟩)
    rw [realRate] at h3
    linarith
  obtain ⟨s', t', hs', ht', hlt⟩ : ∃ s' t', (s' = s ∨ s' = s - π + d) ∧
      (t' = t ∨ t' = t - π + d) ∧ 2 * lobachevsky s' + 2 * lobachevsky t' < θ := by
    rcases mem_translates_or_rate_lt hρ houtside hcorner ⟨hd0, hdρ⟩ (hlow a) (hlow b) hst with
      ⟨h1, h2⟩ | ⟨⟨h1, -⟩, h2⟩ | ⟨h1, h2, -⟩ | h
    · refine ⟨s, t, Or.inl rfl, Or.inl rfl, ?_⟩
      have := hbox _ n0
      simp only [scale_cellCenter, Matrix.cons_val_zero, Matrix.cons_val_one, (hang _).1] at this
      exact this ⟨⟨by linarith [hlow a, hρ.1], h1⟩, by linarith [hlow b, hρ.1], h2⟩
    · refine ⟨_, t, Or.inr rfl, Or.inl rfl, ?_⟩
      have := hbox _ n1
      simp only [scale_cellCenter, Matrix.cons_val_zero, Matrix.cons_val_one, (hang _).1,
        (hang _).2] at this
      exact this ⟨h1, by linarith [hlow b, hρ.1], h2⟩
    · refine ⟨s, _, Or.inl rfl, Or.inr rfl, ?_⟩
      have := hbox _ n2
      simp only [scale_cellCenter, Matrix.cons_val_zero, Matrix.cons_val_one, (hang _).1,
        (hang _).2] at this
      exact this ⟨⟨by linarith [hlow a, hρ.1], h1⟩, h2⟩
    · exact h
  -- moving the argument of the bound costs `2 d log 2`
  have hmove : ∀ (c : ℕ) (x : ℝ), (x = π * (2 * (c : ℝ) + 1) / r ∨
      x = π * (2 * (c : ℝ) + 1) / r - π + d) →
      lobachevsky (2 * π * c / r) ≤ lobachevsky x + 2 * d * Real.log 2 := fun c x hx => by
    have he : 2 * π * c / r = π * (2 * (c : ℝ) + 1) / r - d := by rw [hdd]; ring
    have hl : 0 ≤ d * Real.log 2 := by positivity
    rcases hx with rfl | rfl
    · have h := neg_mul_log_two_le_lobachevsky_add_sub (2 * π * c / r) hd0.le
      rw [show 2 * π * c / r + d = π * (2 * (c : ℝ) + 1) / r by rw [he]; ring] at h
      linarith
    · have h := neg_mul_log_two_le_lobachevsky_add_sub (2 * π * c / r - π) (h := 2 * d)
        (by positivity)
      rw [show 2 * π * c / r - π + 2 * d = π * (2 * (c : ℝ) + 1) / r - π + d by rw [he]; ring]
        at h
      have h' := lobachevsky_add_pi (2 * π * c / r - π)
      rw [sub_add_cancel] at h'
      linarith
  have hl : 8 * d * Real.log 2 ≤ η := by
    rw [lt_div_iff₀ (by positivity)] at hdη
    linarith
  refine (norm_latticeTerm_le p r a b).trans ((mul_le_mul (hQ ⟨m, hr⟩ a (by omega))
    (hQ ⟨m, hr⟩ b (by omega)) (abs_nonneg _) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, ← mul_add]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [hmove a s' hs', hmove b t' ht']

/-- **The double sum is the sum of the three sums over boxes, up to smaller terms.** -/
theorem exists_isBigO_latticeSum_sub (hρ : ρ ∈ Ioo 0 (π / 8))
    (houtside : ∀ a ∈ Icc (π / 2 + ρ) (π - ρ),
      2 * lobachevsky a + 2 * lobachevsky (π / 6) < θ)
    (hcorner : 4 * lobachevsky ρ < θ) (hς : θ < ς) (k l k' l' : ℤ) :
    ∃ c c' : ℕ → ℂ, (∀ r, ‖c r‖ ≤ 1) ∧ (∀ r, ‖c' r‖ ≤ 1) ∧
      (fun r : ℕ => latticeSum p r -
        ((∑ j ∈ boxCells ρ θ r, boxSummand p r 0 0 0 (complexPoint (cellCenter r j) 0)) +
          c r * (∑ j ∈ boxCells ρ θ r, boxSummand p r π
            (-(p * π / 2) + 2 * π + 4 * π * k, p * π / 2 + 4 * π * l) (-π, 0)
            (complexPoint (cellCenter r j) 0)) +
          c' r * (∑ j ∈ boxCells ρ θ r, boxSummand p r (-π)
            (p * π / 2 + 4 * π * k', -(p * π / 2) + 2 * π + 4 * π * l') (0, -π)
            (complexPoint (cellCenter r j) 0))))
        =O[atTop ⊓ 𝓟 (Set.ofPred fun r : ℕ => Odd r)]
          fun r : ℕ => Real.exp ((r : ℝ) / (4 * π) * ς) := by
  classical
  refine ⟨fun r => translateConst p r 1 l, fun r => translateConst p r (-1) k',
    fun r => (norm_translateConst p r _ _).trans_le (by norm_num),
    fun r => (norm_translateConst p r _ _).trans_le (by norm_num), ?_⟩
  obtain ⟨ς', hς', hς''⟩ := exists_between hς
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((eventually_norm_latticeTerm_le p hρ houtside hcorner hς').and (eventually_ge_atTop 16))
  have hpoly := (((isBigO_pow_mul_exp_neg (show 0 < (ς - ς') / (4 * π) by
    exact div_pos (by linarith) (by positivity)) 2 0).mono
      (inf_le_left (b := 𝓟 (Set.ofPred fun r : ℕ => Odd r)))).mul
        (isBigO_refl (fun r : ℕ => Real.exp ((r : ℝ) / (4 * π) * ς))
          (atTop ⊓ 𝓟 (Set.ofPred fun r : ℕ => Odd r))))
  refine (IsBigO.of_bound 1 ?_).trans (hpoly.congr_right fun r => by simp)
  filter_upwards [mem_inf_of_right (mem_principal_self _),
    (eventually_ge_atTop (2 * M + 1)).filter_mono inf_le_left] with r hodd hrM
  obtain ⟨m, rfl⟩ := (hodd : Odd r)
  obtain ⟨hsmall, hm⟩ := hM m (by omega)
  have hr32 : 32 ≤ 2 * m + 1 := by omega
  set S := (range (2 * m + 1) ×ˢ range (2 * m + 1)).filter
    fun x => x.1 + x.2 + 2 ≤ 2 * m + 1 with hS
  set T := boxCells ρ θ (2 * m + 1) with hT
  have hmem : ∀ x : ℕ × ℕ, x ∈ S ↔ x.1 + x.2 + 2 ≤ 2 * m + 1 := fun x => by
    simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hidx : ∀ j ∈ T, ∀ i, -((2 * m + 1 : ℕ) : ℤ) < 8 * (2 * j i + 1) ∧
      8 * (2 * j i + 1) < 5 * ((2 * m + 1 : ℕ) : ℤ) := fun j hj i => by
    have hi := index_bounds (by omega) hρ ((mem_boxCells (by omega) hρ).1 hj).1 i
    constructor
    · exact_mod_cast (show -((2 * m + 1 : ℕ) : ℝ) < 8 * (2 * (j i : ℝ) + 1) by linarith [hi.1])
    · exact_mod_cast (show 8 * (2 * (j i : ℝ) + 1) < 5 * ((2 * m + 1 : ℕ) : ℝ) by
        linarith [hi.2])
  have hzero : ∀ (e₀ e₁ : ℤ) (j : Fin 2 → ℤ), j ∈ T → e₀ + e₁ ≤ m →
      0 ≤ j 0 + e₀ → 0 ≤ j 1 + e₁ → ∃ x ∈ S, j 0 + e₀ = (x.1 : ℤ) ∧ j 1 + e₁ = (x.2 : ℤ) :=
    fun e₀ e₁ j hj he h0 h1 => by
      have := two_mul_add_lt (by omega) hρ hcorner hj
      refine ⟨((j 0 + e₀).toNat, (j 1 + e₁).toNat), (hmem _).2 ?_, ?_, ?_⟩ <;> push_cast at * <;>
        omega
  obtain ⟨hM1, hM2⟩ : (2 * m + 1) < 8 * collarSteps (2 * m + 1) ∧
      8 * collarSteps (2 * m + 1) ≤ 2 * m + 9 := by unfold collarSteps; omega
  have hpair : ∀ (j : Fin 2 → ℤ) (u v : ℤ), j 0 = u → j 1 = v → j = ![u, v] :=
    fun j u v h0 h1 => funext fun i => by fin_cases i <;> simp [h0, h1]
  -- a cell without a pair has a negative untranslated index
  have hzero' : ∀ {c : ℝ} {κ h : ℝ × ℝ} (j : Fin 2 → ℤ), j ∈ T →
      (j 0 < 0 ∧ h.1 = 0 ∨ j 1 < 0 ∧ h.2 = 0) →
      boxSummand p (2 * m + 1) c κ h (complexPoint (cellCenter (2 * m + 1) j) 0) = 0 := by
    intro c κ h j hj hneg
    have := (hidx j hj 0).1
    have := (hidx j hj 1).1
    refine boxSummand_eq_zero_of_neg ?_
    rcases hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2, by omega⟩
    · exact Or.inr ⟨h1, h2, by omega⟩
  have hmain : ∑ j ∈ T, boxSummand p (2 * m + 1) 0 0 0
        (complexPoint (cellCenter (2 * m + 1) j) 0) =
      ∑ x ∈ S, if (![(x.1 : ℤ) - 0, x.2 - 0] : Fin 2 → ℤ) ∈ T then
        latticeTerm p (2 * m + 1) x.1 x.2 else 0 := by
    refine sum_eq_sum_pairs 0 0 (fun j hj hno => ?_) fun j hj x _ e0 e1 => ?_
    · refine hzero' j hj ?_
      by_contra h
      simp only [Prod.fst_zero, Prod.snd_zero, and_true, not_or, not_lt] at h
      obtain ⟨x, hx, e0, e1⟩ := hzero 0 0 j hj (by omega) (by omega) (by omega)
      exact hno x hx e0 e1
    · have := hidx j hj 0
      have := hidx j hj 1
      rw [hpair j x.1 x.2 (by omega) (by omega),
        ← latticeTerm_eq_boxSummand hr32 (by omega) (by omega)]
  have hfst : translateConst p (2 * m + 1) 1 l * (∑ j ∈ T, boxSummand p (2 * m + 1) π
        (-(p * π / 2) + 2 * π + 4 * π * k, p * π / 2 + 4 * π * l) (-π, 0)
        (complexPoint (cellCenter (2 * m + 1) j) 0)) =
      ∑ x ∈ S, if (![(x.1 : ℤ) - m, x.2 - 0] : Fin 2 → ℤ) ∈ T then
        latticeTerm p (2 * m + 1) x.1 x.2 else 0 := by
    rw [Finset.mul_sum]
    refine sum_eq_sum_pairs (m : ℤ) 0 (fun j hj hno => ?_) fun j hj x _ e0 e1 => ?_
    · refine mul_eq_zero_of_right _ (hzero' j hj ?_)
      by_contra h
      simp only [and_true, not_or, not_lt] at h
      have := (hidx j hj 0).1
      obtain ⟨x, hx, e0, e1⟩ := hzero m 0 j hj (by omega) (by omega) (by omega)
      exact hno x hx e0 e1
    · have := hidx j hj 0
      have := hidx j hj 1
      rw [hpair j ((x.1 : ℤ) - m) x.2 (by omega) (by omega),
        ← latticeTerm_eq_boxSummand_left (p := p) hm (by omega) (by omega) (by omega) k l]
  have hsnd : translateConst p (2 * m + 1) (-1) k' * (∑ j ∈ T, boxSummand p (2 * m + 1) (-π)
        (p * π / 2 + 4 * π * k', -(p * π / 2) + 2 * π + 4 * π * l') (0, -π)
        (complexPoint (cellCenter (2 * m + 1) j) 0)) =
      ∑ x ∈ S, if (![(x.1 : ℤ) - 0, x.2 - m] : Fin 2 → ℤ) ∈ T then
        latticeTerm p (2 * m + 1) x.1 x.2 else 0 := by
    rw [Finset.mul_sum]
    refine sum_eq_sum_pairs 0 (m : ℤ) (fun j hj hno => ?_) fun j hj x _ e0 e1 => ?_
    · refine mul_eq_zero_of_right _ (hzero' j hj ?_)
      by_contra h
      simp only [and_true, not_or, not_lt] at h
      have := (hidx j hj 1).1
      obtain ⟨x, hx, e0, e1⟩ := hzero 0 m j hj (by omega) (by omega) (by omega)
      exact hno x hx e0 e1
    · have := hidx j hj 0
      have := hidx j hj 1
      rw [hpair j x.1 ((x.2 : ℤ) - m) (by omega) (by omega),
        ← latticeTerm_eq_boxSummand_right (p := p) hm (by omega) (by omega) (by omega) k' l']
  rw [hmain, hfst, hsnd, latticeSum_eq_sum, ← hS, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, one_mul]
  refine (norm_sum_le_of_le (n := fun _ => Real.exp ((2 * m + 1 : ℕ) / (4 * π) * ς')) _
    fun x hx => ?_).trans ?_
  · simp only [sub_zero]
    have hno : ∀ u v : Fin 2 → ℤ, u ∈ T → v ∈ T → v 0 + m ≠ u 0 ∧ v 1 + m ≠ u 1 :=
      fun u v hu hv => by
        have := hidx u hu 0
        have := hidx u hu 1
        have := hidx v hv 0
        have := hidx v hv 1
        push_cast at *
        constructor <;> omega
    have h01 : (![(x.1 : ℤ), x.2] : Fin 2 → ℤ) ∈ T → (![(x.1 : ℤ) - m, x.2] : Fin 2 → ℤ) ∉ T :=
      fun hu hv => (hno _ _ hu hv).1 (sub_add_cancel _ _)
    have h02 : (![(x.1 : ℤ), x.2] : Fin 2 → ℤ) ∈ T → (![(x.1 : ℤ), x.2 - m] : Fin 2 → ℤ) ∉ T :=
      fun hu hv => (hno _ _ hu hv).2 (sub_add_cancel _ _)
    have h21 : (![(x.1 : ℤ), x.2 - m] : Fin 2 → ℤ) ∈ T →
        (![(x.1 : ℤ) - m, x.2] : Fin 2 → ℤ) ∉ T :=
      fun hu hv => (hno _ _ hu hv).1 (sub_add_cancel _ _)
    split_ifs with h0 h1 h2 h2 h1 h2 h2
    · exact absurd h1 (h01 h0)
    · exact absurd h1 (h01 h0)
    · exact absurd h2 (h02 h0)
    · simp only [sub_self, add_zero, norm_zero]; positivity
    · exact absurd h1 (h21 h2)
    · simp only [sub_self, zero_add, add_zero, norm_zero]; positivity
    · simp only [sub_self, zero_add, norm_zero]; positivity
    · simpa using hsmall x.1 x.2 ((hmem x).1 hx) h0 h1 h2
  · rw [Finset.sum_const, nsmul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hcard : (S.card : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [sq])
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul hcard (le_of_eq ?_) (Real.exp_pos _).le (by positivity)
    congr 1
    ring

end WRT.FigureEightAsymptotics

end
