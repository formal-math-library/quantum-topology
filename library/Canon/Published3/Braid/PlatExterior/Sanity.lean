import Canon.Published3.Braid.PlatExterior
import Canon.Lemmas.Braid.StrandRigid

/-!
# Tests for the exterior of a plat

The homeomorphism of a braid ends a motion of the plane along the strands of the braid, words
compose, and the half twist of a generator turns clockwise. The exterior of the straight plat is
computed, and the exterior of the plat closure of a word is carried, by a homeomorphism of space
that keeps the height, to the complement of a tube around the drawn braid and its arcs.
-/

namespace Published3.PlatExteriorSanity

open Braid Braid.Straighten

noncomputable section

variable {n : ℕ}

/-! ### The homeomorphism of a braid -/

/-- **The motion**: there is a continuous family of homeomorphisms of the plane from the identity
to that of the braid along which the point `k` follows the strand that starts at `k`. -/
theorem exists_motion (w : List (Fin (n - 1) × Bool)) :
    ∃ F : ℝ → ℂ ≃ₜ ℂ, Continuous (fun x : ℝ × ℂ => F x.1 x.2) ∧ F 0 = Homeomorph.refl ℂ ∧
      F 1 = braidHomeo w ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin n,
        !₂[(F s (k : ℕ)).re, (F s (k : ℕ)).im, 1 - s] ∈ geometricBraid w := by
  refine ⟨fun s =>
    { toFun := wordMap w (w.length * s)
      invFun := wordInv w (w.length * s)
      left_inv := wordInv_wordMap w _
      right_inv := wordMap_wordInv w _
      continuous_toFun := (continuous_wordMap_prod w).comp (.prodMk_right _)
      continuous_invFun := (continuous_wordInv_prod w).comp (.prodMk_right _) }, ?_, ?_, ?_, ?_⟩
  · exact (continuous_wordMap_prod w).comp
      ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  · refine Homeomorph.ext fun p => ?_
    exact wordMap_of_nonpos w (by simp) p
  · refine Homeomorph.ext fun p => ?_
    change wordMap w (w.length * 1) p = wordMap w w.length p
    rw [mul_one]
  · intro s hs k
    refine ⟨k, s, hs.1, hs.2, ?_⟩
    rw [← wordMap_natCast]
    rfl

/-- The empty word induces the identity. -/
theorem braidHomeo_nil : braidHomeo (n := n) [] = Homeomorph.refl ℂ :=
  rfl

/-- Words compose, the first one acting first. -/
theorem braidHomeo_append (u v : List (Fin (n - 1) × Bool)) (p : ℂ) :
    braidHomeo (u ++ v) p = braidHomeo v (braidHomeo u p) := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih =>
    have h : ∀ w : List (Fin (n - 1) × Bool), braidHomeo (a :: w) p =
        braidHomeo w (letterMap a 1 p) := fun w => wordMap_cons_length a w p
    rw [List.cons_append, h, h, ih]

/-- The two generators of a letter undo each other. -/
theorem braidHomeo_cancel (i : Fin (n - 1)) (b : Bool) (p : ℂ) :
    braidHomeo [(i, b), (i, !b)] p = p := by
  have h : ∀ (c : Bool) (q : ℂ), braidHomeo [(i, c)] q = letterMap (i, c) 1 q :=
    fun c q => wordMap_cons_length (i, c) [] q
  have h2 := braidHomeo_append [(i, b)] [(i, !b)] p
  rw [List.singleton_append] at h2
  rw [h2, h, h]
  have hb : turnAngle (!b) 1 = -turnAngle b 1 := by
    cases b <;> simp [turnAngle]
  rw [letterMap, letterMap, hb]
  exact twist_neg_twist _ _ p

/-- The points `0, …, n - 1` are permuted as the strands of the braid are. -/
theorem braidHomeo_natCast (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    braidHomeo w (k : ℕ) = ((strandPerm w k : Fin n) : ℕ) := by
  change wordMap w w.length _ = _
  rw [wordMap_natCast, strand_length]

/-- **Clockwise**: in the ring where the half twist of a generator dies out the angle has gone down
to a quarter turn at the distance `3 / 4` from the centre, and it is clockwise. -/
theorem braidHomeo_of_norm_eq (i : Fin (n - 1)) {u : ℂ} (hu : ‖u‖ = 3 / 4) :
    braidHomeo [(i, true)] ((i : ℕ) + 1 / 2 + u) = (i : ℕ) + 1 / 2 - Complex.I * u := by
  have h1 : braidHomeo [(i, true)] ((i : ℕ) + 1 / 2 + u) =
      letterMap (i, true) 1 ((i : ℕ) + 1 / 2 + u) := wordMap_cons_length (i, true) [] _
  have hcut : cutoff (3 / 4) = 1 / 2 := by norm_num [cutoff]
  have h2 : (((-Real.pi * (1 / 2) : ℝ) : ℂ) * Complex.I) = -(Real.pi / 2 * Complex.I) := by
    push_cast; ring
  rw [h1, letterMap, centre, twist, add_sub_cancel_left, hu, hcut,
    turnAngle_true_of_one_le le_rfl, h2, Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
    Complex.inv_I]
  ring

/-! ### The exterior of the straight plat -/

/-- The vector to a point from the axis of the closed strand `i`, the segment over
`m + 2 i + 1 / 2` between the levels `-1` and `1`, read in the plane of the picture with the height
taken absolutely. -/
def fromAxis (m i : ℕ) (q : ℂ × ℝ) : ℂ :=
  ⟨q.1.re - (m + 2 * i + 1 / 2), max 0 (|q.2| - 1)⟩

/-- The distance of two points of space. -/
theorem dist_eq_sqrt (q p : ℂ × ℝ) : dist (WithLp.toLp 2 q) (WithLp.toLp 2 p) =
    Real.sqrt ((q.1.re - p.1.re) ^ 2 + (q.2 - p.2) ^ 2 + (q.1.im - p.1.im) ^ 2) := by
  rw [WithLp.prod_dist_eq_of_L2]
  change Real.sqrt (dist q.1 p.1 ^ 2 + dist q.2 p.2 ^ 2) = _
  rw [Complex.dist_eq, Real.dist_eq, sq_abs, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im]
  congr 1
  ring

/-- The square of the distance from the axis. -/
theorem norm_fromAxis_sq (m i : ℕ) (q : ℂ × ℝ) : ‖fromAxis m i q‖ ^ 2 =
    (q.1.re - (m + 2 * i + 1 / 2)) ^ 2 + max 0 (|q.2| - 1) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, fromAxis]
  ring

/-- The closed strand consists of the points of the picture at distance `1 / 2` from the axis. -/
theorem mem_closed_iff (m i : ℕ) (p : ℂ × ℝ) :
    (p.1.re - (m + 2 * i + 1 / 2)) ^ 2 + max 0 (|p.2| - 1) ^ 2 = (1 / 2) ^ 2 ↔
      ‖fromAxis m i p‖ = 1 / 2 := by
  rw [← norm_fromAxis_sq, sq_eq_sq₀ (norm_nonneg _) (by norm_num)]

/-- A closed strand has a point at the distance that the coordinates give. -/
theorem exists_dist_eq (m : ℕ) {r : ℕ} (i : Fin r) (q : ℂ × ℝ) :
    ∃ p ∈ straightPlat m r, dist (WithLp.toLp 2 q) (WithLp.toLp 2 p) =
      Real.sqrt ((‖fromAxis m i q‖ - 1 / 2) ^ 2 + q.1.im ^ 2) := by
  set ρ := ‖fromAxis m i q‖ with hρ
  have hρ2 := norm_fromAxis_sq m i q
  rw [← hρ] at hρ2
  rcases eq_or_lt_of_le (norm_nonneg (fromAxis m i q)) with h0 | h0
  · -- on the axis
    have h1 : ρ = 0 := h0.symm
    have h2 : fromAxis m i q = 0 := norm_eq_zero.1 h1
    have h3 : q.1.re = m + 2 * i + 1 / 2 := by
      have := congrArg Complex.re h2
      simp only [fromAxis, Complex.zero_re] at this
      linarith
    have h4 : max 0 (|q.2| - 1) = 0 := by
      have := congrArg Complex.im h2
      simpa only [fromAxis, Complex.zero_im] using this
    refine ⟨(((m + 2 * i + 1 : ℝ) : ℂ), q.2), Or.inr ⟨i, Complex.ofReal_im _, ?_⟩, ?_⟩
    · simp only [Complex.ofReal_re, h4]
      ring
    · rw [dist_eq_sqrt, h1, h3]
      simp only [Complex.ofReal_re, Complex.ofReal_im]
      congr 1
      ring
  · have hρ0 : 0 < ρ := h0
    set a := q.1.re - (m + 2 * i + 1 / 2) with ha
    set v := max 0 (|q.2| - 1) with hv
    have hv0 : 0 ≤ v := le_max_left _ _
    -- the height of the nearest point
    obtain ⟨y, hy1, hy2⟩ : ∃ y : ℝ, max 0 (|y| - 1) = v / (2 * ρ) ∧
        (q.2 - y) ^ 2 = (v - v / (2 * ρ)) ^ 2 := by
      rcases le_or_gt |q.2| 1 with h | h
      · have h1 : v = 0 := max_eq_left (by linarith)
        exact ⟨q.2, by rw [← hv, h1]; simp, by rw [h1]; simp⟩
      · have h1 : v = |q.2| - 1 := max_eq_right (by linarith)
        have h2 : 0 ≤ v / (2 * ρ) := by positivity
        rcases abs_cases q.2 with ⟨h3, -⟩ | ⟨h3, -⟩
        · refine ⟨1 + v / (2 * ρ), ?_, ?_⟩
          · rw [abs_of_nonneg (by linarith), add_sub_cancel_left, max_eq_right h2]
          · rw [show q.2 = v + 1 by linarith]
            ring
        · refine ⟨-(1 + v / (2 * ρ)), ?_, ?_⟩
          · rw [abs_neg, abs_of_nonneg (by linarith), add_sub_cancel_left, max_eq_right h2]
          · rw [show q.2 = -(v + 1) by linarith]
            ring
    refine ⟨(((m + 2 * i + 1 / 2 + a / (2 * ρ) : ℝ) : ℂ), y), Or.inr ⟨i, Complex.ofReal_im _, ?_⟩,
      ?_⟩
    · rw [Complex.ofReal_re, hy1, add_sub_cancel_left, div_pow, div_pow, ← add_div, ← hρ2]
      field_simp
    · rw [dist_eq_sqrt, hy2, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
        show q.1.re - (m + 2 * i + 1 / 2 + a / (2 * ρ)) = a - a / (2 * ρ) by rw [ha]; ring]
      congr 2
      have h1 : (a - a / (2 * ρ)) ^ 2 + (v - v / (2 * ρ)) ^ 2 =
          (a ^ 2 + v ^ 2) * (1 - 1 / (2 * ρ)) ^ 2 := by ring
      rw [h1, ← hρ2]
      field_simp

/-- **The exterior of the straight plat** in coordinates. -/
theorem mem_straightExterior_iff {m r : ℕ} {q : ℂ × ℝ} : q ∈ straightExterior m r ↔
    (∀ k : Fin m, 1 / 8 ≤ ‖q.1 - (k : ℕ)‖) ∧
      ∀ i : Fin r, 1 / 8 ≤ Real.sqrt ((‖fromAxis m i q‖ - 1 / 2) ^ 2 + q.1.im ^ 2) := by
  constructor
  · intro h
    refine ⟨fun k => ?_, fun i => ?_⟩
    · have h1 := h ((k : ℕ), q.2) (Or.inl ⟨k, rfl⟩)
      rw [WithLp.prod_dist_eq_of_L2] at h1
      change _ ≤ Real.sqrt (dist q.1 (k : ℕ) ^ 2 + dist q.2 q.2 ^ 2) at h1
      rwa [dist_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq dist_nonneg,
        Complex.dist_eq] at h1
    · obtain ⟨p, hp, hd⟩ := exists_dist_eq m i q
      rw [← hd]
      exact h p hp
  · rintro ⟨h1, h2⟩ p (⟨k, hk⟩ | ⟨i, hi, hp⟩)
    · refine (h1 k).trans ?_
      rw [WithLp.prod_dist_eq_of_L2]
      refine Real.le_sqrt_of_sq_le ?_
      change _ ≤ dist q.1 p.1 ^ 2 + dist q.2 p.2 ^ 2
      rw [hk, Complex.dist_eq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · refine (h2 i).trans ?_
      rw [dist_eq_sqrt, hi, sub_zero]
      refine Real.sqrt_le_sqrt (add_le_add_left ?_ _)
      rw [mem_closed_iff] at hp
      have h3 : (‖fromAxis m i q‖ - 1 / 2) ^ 2 ≤ ‖fromAxis m i q - fromAxis m i p‖ ^ 2 := by
        rw [← hp, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
      refine h3.trans ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h4 : |max 0 (|q.2| - 1) - max 0 (|p.2| - 1)| ≤ |q.2 - p.2| := by
        refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), sub_sub_sub_cancel_right]
        exact abs_abs_sub_abs_le _ _
      have h5 := sq_le_sq.2 h4
      simp only [fromAxis, Complex.sub_re, Complex.sub_im]
      nlinarith

/-- Between the levels `-1` and `1` the tube consists of round cylinders over all places. -/
theorem mem_straightExterior_iff_of_abs_le {m r : ℕ} {q : ℂ × ℝ} (hq : |q.2| ≤ 1) :
    q ∈ straightExterior m r ↔ ∀ k : Fin (m + 2 * r), 1 / 8 ≤ ‖q.1 - (k : ℕ)‖ := by
  have key : ∀ i : ℕ, 1 / 8 ≤ Real.sqrt ((‖fromAxis m i q‖ - 1 / 2) ^ 2 + q.1.im ^ 2) ↔
      1 / 8 ≤ ‖q.1 - (m + 2 * i : ℕ)‖ ∧ 1 / 8 ≤ ‖q.1 - (m + 2 * i + 1 : ℕ)‖ := by
    intro i
    have h1 : ‖fromAxis m i q‖ = |q.1.re - (m + 2 * i + 1 / 2)| := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_fromAxis_sq, max_eq_left (by linarith),
        zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    have h2 : ∀ x : ℕ, 1 / 8 ≤ ‖q.1 - x‖ ↔ (1 / 8) ^ 2 ≤ (q.1.re - x) ^ 2 + q.1.im ^ 2 := by
      intro x
      rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    rw [h2, h2, Real.le_sqrt' (by norm_num), h1]
    push_cast
    rcases abs_cases (q.1.re - (m + 2 * i + 1 / 2)) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;>
      constructor
    · intro h3
      constructor <;> nlinarith
    · rintro ⟨-, h3⟩
      nlinarith
    · intro h3
      constructor <;> nlinarith
    · rintro ⟨h3, -⟩
      nlinarith
  rw [mem_straightExterior_iff]
  constructor
  · rintro ⟨h1, h2⟩ k
    rcases lt_or_ge k.val m with hk | hk
    · exact h1 ⟨k, hk⟩
    · have h3 := (key ((k - m) / 2)).1 (h2 ⟨(k - m) / 2, by have := k.isLt; omega⟩)
      rcases Nat.even_or_odd' (k - m) with ⟨j, hj | hj⟩
      · rw [show k.val = m + 2 * ((k - m) / 2) by omega]
        exact h3.1
      · rw [show k.val = m + 2 * ((k - m) / 2) + 1 by omega]
        exact h3.2
  · intro h
    refine ⟨fun k => h ⟨k, by omega⟩, fun i => (key i).2 ⟨?_, ?_⟩⟩
    · exact h ⟨m + 2 * i, by omega⟩
    · exact h ⟨m + 2 * i + 1, by omega⟩

/-- The motion of the plane along a braid carries the complement of the discs of radius `1 / 8`
about the places to that of the discs about the strands. -/
theorem forall_le_norm_wordMap_iff (w : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ) :
    (∀ k : Fin n, 1 / 8 ≤ ‖wordMap w s p - strand w k s‖) ↔
      ∀ k : Fin n, 1 / 8 ≤ ‖p - (k : ℕ)‖ := by
  refine forall_congr' fun k => ?_
  rw [← not_lt, ← not_lt, not_iff_not]
  constructor
  · intro h
    set z := Complex.exp (-((turnSum w k s : ℂ) * Complex.I)) * (wordMap w s p - strand w k s)
    have hz : ‖z‖ = ‖wordMap w s p - strand w k s‖ := by
      rw [norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h1 := wordMap_natCast_add w k s (z := z) (by rw [hz]; exact h.le)
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul,
      add_sub_cancel] at h1
    have h2 := congrArg (wordInv w s) h1
    rw [wordInv_wordMap, wordInv_wordMap] at h2
    rw [← h2, add_sub_cancel_left, hz]
    exact h
  · intro h
    have h1 := wordMap_natCast_add w k s h.le
    rw [add_sub_cancel] at h1
    rw [h1, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact h

/-- The homeomorphism of a braid preserves the exterior between the levels `-1` and `1`, so that the
two halves of the exterior of a plat fit together at the level `0`. -/
theorem symm_mem_straightExterior_iff {m r : ℕ} (w : List (Fin (m + 2 * r - 1) × Bool)) {q : ℂ × ℝ}
    (hq : |q.2| ≤ 1) :
    ((braidHomeo w).symm q.1, q.2) ∈ straightExterior m r ↔ q ∈ straightExterior m r := by
  have h : wordMap w w.length ((braidHomeo w).symm q.1) = q.1 :=
    (braidHomeo w).apply_symm_apply q.1
  rw [mem_straightExterior_iff_of_abs_le (q := ((braidHomeo w).symm q.1, q.2)) hq,
    mem_straightExterior_iff_of_abs_le hq, ← forall_le_norm_wordMap_iff w w.length, h]
  simp only [strand_length]
  exact (strandPerm w).forall_congr_right (q := fun k => 1 / 8 ≤ ‖q.1 - (k.val : ℂ)‖)

/-- **The drawn plat**: a homeomorphism of space that keeps the heights carries the exterior of
the plat closure of `w` to the complement of a tube about the geometric braid of `w`, drawn between
the heights `0` and `1`, and of the tube about the arcs and open strands below and above it. -/
theorem exists_homeomorph_drawn (m r : ℕ) (w : List (Fin (m + 2 * r - 1) × Bool)) :
    ∃ Ψ : ℂ × ℝ ≃ₜ ℂ × ℝ, (∀ q, (Ψ q).2 = q.2) ∧ ∀ q, q ∈ platExterior m r w ↔
      (q.2 ∉ Set.Ioo (0 : ℝ) 1 → Ψ q ∈ straightExterior m r) ∧
      (q.2 ∈ Set.Icc (0 : ℝ) 1 → ∀ p : ℂ, !₂[p.re, p.im, q.2] ∈ geometricBraid w →
        1 / 8 ≤ ‖(Ψ q).1 - p‖) := by
  let d : ℝ → ℝ := fun h => w.length * (1 - max 0 h)
  have hd : Continuous d := by fun_prop
  let Ψ : ℂ × ℝ ≃ₜ ℂ × ℝ :=
    { toFun := fun q => (wordMap w (d q.2) ((braidHomeo w).symm q.1), q.2)
      invFun := fun q => (braidHomeo w (wordInv w (d q.2) q.1), q.2)
      left_inv := fun q => Prod.ext (by
        simp only [wordInv_wordMap, Homeomorph.apply_symm_apply]) rfl
      right_inv := fun q => Prod.ext (by
        simp only [wordMap_wordInv, Homeomorph.symm_apply_apply]) rfl
      continuous_toFun := ((continuous_wordMap_prod w).comp ((hd.comp continuous_snd).prodMk
        ((braidHomeo w).symm.continuous.comp continuous_fst))).prodMk continuous_snd
      continuous_invFun := ((braidHomeo w).continuous.comp ((continuous_wordInv_prod w).comp
        ((hd.comp continuous_snd).prodMk continuous_fst))).prodMk continuous_snd }
  refine ⟨Ψ, fun q => rfl, fun q => ?_⟩
  set x := (braidHomeo w).symm q.1 with hx
  have hwx : wordMap w w.length x = q.1 := (braidHomeo w).apply_symm_apply q.1
  -- below the braid nothing moves
  have hlow : q.2 ≤ 0 → Ψ q = q := fun h => by
    change (wordMap w (w.length * (1 - max 0 q.2)) x, q.2) = q
    rw [max_eq_left h, sub_zero, mul_one, hwx]
  -- above the braid the homeomorphism of the braid is undone
  have hhigh : 1 ≤ q.2 → Ψ q = (x, q.2) := fun h => by
    change (wordMap w (w.length * (1 - max 0 q.2)) x, q.2) = _
    rw [wordMap_of_nonpos]
    rw [max_eq_right (zero_le_one.trans h)]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
  -- the tube about the strands
  have hmid : q.2 ∈ Set.Icc (0 : ℝ) 1 → ((∀ p : ℂ, !₂[p.re, p.im, q.2] ∈ geometricBraid w →
      1 / 8 ≤ ‖(Ψ q).1 - p‖) ↔ (x, q.2) ∈ straightExterior m r) := fun h => by
    rw [mem_straightExterior_iff_of_abs_le (q := (x, q.2)) (abs_le.2 ⟨by linarith [h.1], h.2⟩),
      ← forall_le_norm_wordMap_iff w (d q.2) x]
    have hdq : d q.2 = w.length * (1 - q.2) := by
      change (w.length : ℝ) * (1 - max 0 q.2) = _
      rw [max_eq_right h.1]
    constructor
    · intro H k
      refine H _ ⟨k, 1 - q.2, by linarith [h.2], by linarith [h.1], ?_⟩
      rw [hdq, sub_sub_cancel]
    · rintro H p ⟨k, s, -, -, hp⟩
      have h0 := congrArg (fun v => v 0) hp
      have h1 := congrArg (fun v => v 1) hp
      have h2 := congrArg (fun v => v 2) hp
      simp at h0 h1 h2
      have h3 : p = strand w k (d q.2) := by
        rw [hdq, h2, sub_sub_cancel]
        exact Complex.ext h0 h1
      rw [h3]
      exact H k
  rcases lt_trichotomy q.2 0 with h | h | h
  · have h1 : q.2 ∉ Set.Icc (0 : ℝ) 1 := fun h' => absurd h'.1 (not_le.2 h)
    have h2 : q.2 ∉ Set.Ioo (0 : ℝ) 1 := fun h' => absurd h'.1 (not_lt.2 h.le)
    rw [hlow h.le]
    exact ⟨fun H => ⟨fun _ => H.1 h.le, fun h' => absurd h' h1⟩,
      fun H => ⟨fun _ => H.1 h2, fun h' => absurd h' (not_lt.2 h.le)⟩⟩
  · have h1 : q.2 ∈ Set.Icc (0 : ℝ) 1 := by rw [h]; simp
    have h2 : q.2 ∉ Set.Ioo (0 : ℝ) 1 := by rw [h]; simp
    have h3 := (hmid h1).trans (symm_mem_straightExterior_iff w (by rw [h]; simp))
    exact ⟨fun H => ⟨fun _ => by rw [hlow h.le]; exact H.1 h.le, fun _ => h3.2 (H.1 h.le)⟩,
      fun H => ⟨fun _ => h3.1 (H.2 h1), fun h' => absurd h h'.ne'⟩⟩
  · have h1 : ¬ q.2 ≤ 0 := not_le.2 h
    refine ⟨fun H => ⟨fun h2 => ?_, fun h2 => (hmid h2).2 (H.2 h)⟩,
      fun H => ⟨fun h2 => absurd h2 h1, fun _ => ?_⟩⟩
    · rw [hhigh (not_lt.1 fun h3 => h2 ⟨h, h3⟩)]
      exact H.2 h
    · rcases le_or_gt q.2 1 with h2 | h2
      · exact (hmid ⟨h.le, h2⟩).1 (H.2 ⟨h.le, h2⟩)
      · have h3 := H.1 fun h3 => absurd h3.2 (not_lt.2 h2.le)
        rwa [hhigh h2.le] at h3

/-! ### Further tests -/

/-- The exterior of the plat closure of the trivial braid is that of the straight plat. -/
theorem platExterior_nil (m r : ℕ) : platExterior m r [] = straightExterior m r := by
  ext q
  exact ⟨fun h => (le_or_gt q.2 0).elim h.1 h.2, fun h => ⟨fun _ => h, fun _ => h⟩⟩

/-- Up to the level `0` the braid is not seen. -/
theorem mem_platExterior_iff_of_nonpos {m r : ℕ} {w : List (Fin (m + 2 * r - 1) × Bool)}
    {q : ℂ × ℝ} (hq : q.2 ≤ 0) : q ∈ platExterior m r w ↔ q ∈ straightExterior m r :=
  ⟨fun h => h.1 hq, fun h => ⟨fun _ => h, fun h' => absurd h' (not_lt.2 hq)⟩⟩

/-- **One crossing**: let the strand over `0` be open and cross the strand over `1`, which is joined
at both ends to that over `2`. Above the braid the arc that starts at `1` is pulled clockwise
about `1 / 2`, so it passes through the point over `1 / 2 - 3 i / 4` and not through the one over
`1 / 2 + 3 i / 4` at the same height. -/
theorem platExterior_generator :
    (1 / 2 - 3 / 4 * Complex.I, 1 + √3 / 4) ∉ platExterior 1 1 [(0, true)] ∧
      (1 / 2 + 3 / 4 * Complex.I, 1 + √3 / 4) ∈ platExterior 1 1 [(0, true)] := by
  have h3 : (0 : ℝ) < 1 + √3 / 4 := by positivity
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hval : ∀ p u : ℂ, ‖u‖ = 3 / 4 → p = 1 / 2 - Complex.I * u →
      (braidHomeo (n := 1 + 2 * 1) [(0, true)]).symm p = 1 / 2 + u := fun p u hu hp => by
    rw [Homeomorph.symm_apply_eq, hp]
    have h1 := braidHomeo_of_norm_eq (n := 1 + 2 * 1) 0 hu
    simpa using h1.symm
  constructor
  · intro h
    have h1 := h.2 h3
    rw [hval _ (3 / 4) (by norm_num) (by ring)] at h1
    have h4 := h1 (1 / 2 + 3 / 4, 1 + √3 / 4) (Or.inr ⟨0, by norm_num, ?_⟩)
    · rw [dist_self] at h4
      norm_num at h4
    · rw [abs_of_pos h3, add_sub_cancel_left, max_eq_right (by positivity), div_pow, hsq]
      norm_num
  · refine ⟨fun h => absurd h (not_le.2 h3), fun _ => ?_⟩
    rw [hval _ (-(3 / 4)) (by norm_num) (by ring)]
    refine mem_straightExterior_iff.2 ⟨fun k => ?_, fun i => ?_⟩
    · norm_num
    · refine Real.le_sqrt_of_sq_le ?_
      have h5 : 7 / 4 ≤ ‖fromAxis 1 i (1 / 2 + -(3 / 4), 1 + √3 / 4)‖ := by
        refine le_trans ?_ (Complex.abs_re_le_norm _)
        norm_num [fromAxis]
      nlinarith [sq_nonneg ((1 / 2 + -(3 / 4) : ℂ).im)]

/-- The exterior is closed. -/
theorem isClosed_platExterior (m r : ℕ) (w : List (Fin (m + 2 * r - 1) × Bool)) :
    IsClosed (platExterior m r w) := by
  have h : IsClosed (straightExterior m r) := by
    have h1 : straightExterior m r = ⋂ p ∈ straightPlat m r,
        {q : ℂ × ℝ | 1 / 8 ≤ dist (WithLp.toLp 2 q) (WithLp.toLp 2 p)} := by
      ext q
      simp [straightExterior]
    rw [h1]
    exact isClosed_biInter fun p _ => isClosed_le continuous_const
      ((WithLp.prod_continuous_toLp 2 ℂ ℝ).dist continuous_const)
  have h2 : platExterior m r w = ({q | q.2 ≤ 0} ∩ straightExterior m r) ∪ ({q | 0 ≤ q.2} ∩
      (fun q : ℂ × ℝ => ((braidHomeo w).symm q.1, q.2)) ⁻¹' straightExterior m r) := by
    ext q
    constructor
    · intro hq
      rcases le_or_gt q.2 0 with h0 | h0
      · exact Or.inl ⟨h0, hq.1 h0⟩
      · exact Or.inr ⟨h0.le, hq.2 h0⟩
    · rintro (⟨h0, hq⟩ | ⟨h0, hq⟩)
      · exact ⟨fun _ => hq, fun h' => absurd h' (not_lt.2 h0)⟩
      · refine ⟨fun h' => ?_, fun _ => hq⟩
        have h3 : q.2 = 0 := le_antisymm h' h0
        exact (symm_mem_straightExterior_iff w (by rw [h3]; simp)).1 hq
  rw [h2]
  exact ((isClosed_le continuous_snd continuous_const).inter h).union
    ((isClosed_le continuous_const continuous_snd).inter (h.preimage
      (((braidHomeo w).symm.continuous.comp continuous_fst).prodMk continuous_snd)))

end

end Published3.PlatExteriorSanity
