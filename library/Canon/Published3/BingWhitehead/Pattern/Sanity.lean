import Canon.Lemmas.Links3.BingWhitehead.EllipticModel
import Canon.Lemmas.Links3.BingWhitehead.Isotopy
import Canon.Published3.BingWhitehead.Pattern
import Canon.Published3.DiscEmbedding.BingPattern

/-!
# The patterns of a Bing–Whitehead decomposition: tests

The components of the Bing double and the Whitehead doubles are embedded solid tori in the interior
of `S¹ × D²` that do not go around the circle.  The two components of the Bing double are disjoint,
each goes around a rectangle which the other one crosses twice, and each misses a meridian disc.
The Whitehead doubles have four strands at the clasp and two parallel strands on the opposite side,
and the two signs are mirror images.  The cores of the tori are isotopic to the curves
`Knot.bingPattern` and `Knot.whiteheadClasp`.  The ramified doubles consist of disjoint copies.  A
homeomorphism of the solid torus carries the tubes of ellipses, which are the ramified doubles of
`TopologicalFour.IsBingDouble` and `TopologicalFour.IsWhiteheadDouble`, to those of this file.
-/

noncomputable section

namespace Published3.BingWhitehead

open Metric Real

/-! ### The Bing double -/

/-- The components of the Bing double are solid tori that are closed in `S¹ × D²`, and the angle on
the circle is a real function on each of them: they do not go around the circle. -/
theorem bingTorus_isSolidTorus (j : Fin 2) :
    ∃ (e : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1)
      (f : Circle × closedBall (0 : ℂ) 1 → ℝ), Topology.IsClosedEmbedding e ∧
      Set.range e = bingTorus j ∧ Continuous f ∧ ∀ x, (e x).1 = Circle.exp (f x) :=
  exists_isClosedEmbedding_bingTorus j

/-- The two components of the Bing double are disjoint. -/
theorem bingTorus_disjoint : Disjoint (bingTorus 0) (bingTorus 1) :=
  disjoint_bingTorus

/-- The components of the Bing double are contained in the interior of the solid torus. -/
theorem bingTorus_interior {j : Fin 2} {x : Circle × closedBall (0 : ℂ) 1} (hx : x ∈ bingTorus j) :
    ‖(x.2 : ℂ)‖ < 1 := by
  obtain ⟨t, -, h⟩ := hx
  simpa using norm_lt_of_mem_ring h

/-- The first component contains the four sides of a rectangle in the plane where the coordinate of
the disc is real. -/
theorem bingTorus_rectangle {t p : ℝ} (h : |t - 1 / 4| ≤ 5 / 16) (hp : |p| ≤ 1 / 4)
    (hs : |t - 1 / 4| = 5 / 16 ∨ |p| = 1 / 4) {x : Circle × closedBall (0 : ℂ) 1}
    (h1 : x.1 = Circle.exp (2 * π * t)) (h2 : (x.2 : ℂ) = p) : x ∈ bingTorus 0 := by
  refine ⟨t, h1, ?_⟩
  have h3 : max |p| (4 * (|t - 1 / 4| - 1 / 4)) = 1 / 4 := by
    refine le_antisymm (max_le hp (by linarith)) (hs.elim (fun h => ?_) fun h => ?_)
    · exact le_max_of_le_right (by linarith)
    · exact le_max_of_le_left h.ge
  rw [mem_ring]
  simp only [level, h2, Fin.val_zero, pow_zero, one_mul, Complex.ofReal_re, Complex.ofReal_im,
    Nat.cast_zero, zero_div, add_zero, h3]
  norm_num

/-- The second component crosses the rectangle of the first one in two discs. -/
theorem bingTorus_clasp {t p : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2))
    {x : Circle × closedBall (0 : ℂ) 1} (h1 : x.1 = Circle.exp (2 * π * t)) (h2 : (x.2 : ℂ) = p) :
    x ∈ bingTorus 1 ↔
      (4 * t - 1 / 4) ^ 2 + p ^ 2 ≤ (1 / 16) ^ 2 ∨ (4 * t - 7 / 4) ^ 2 + p ^ 2 ≤ (1 / 16) ^ 2 := by
  have h0 : ∀ s : ℝ, ((-Complex.I) ^ ((1 : Fin 2) : ℕ) * x.2, s) ∈
      ring (1 / 4 + (1 : Fin 2) / 2) (1 / 4) ↔
      (max 0 (4 * (|s - 3 / 4| - 1 / 4)) - 1 / 4) ^ 2 + p ^ 2 ≤ (1 / 16) ^ 2 := fun s => by
    rw [mem_ring, h2]
    norm_num [level]
  obtain ⟨ht0, ht1⟩ := ht
  constructor
  · rintro ⟨s, h3, h4⟩
    obtain ⟨n, rfl⟩ := exp_eq_exp_iff.1 (h3.symm.trans h1)
    have h5 := abs_sub_le_of_mem_ring h4
    norm_num [abs_le] at h5
    have h6 : n = 0 ∨ n = 1 := by
      have h7 : (n : ℝ) < 2 := by linarith
      have h8 : (-1 : ℝ) < n := by linarith
      norm_cast at h7 h8
      omega
    rw [h0] at h4
    rcases h6 with rfl | rfl
    · rw [Int.cast_zero, add_zero, abs_of_nonpos (by linarith), max_eq_right (by linarith)] at h4
      exact Or.inr (by linarith)
    · rw [Int.cast_one, abs_of_nonneg (by linarith), max_eq_right (by linarith)] at h4
      exact Or.inl (by linarith)
  · rintro (h | h)
    · refine ⟨t + 1, ?_, (h0 _).2 ?_⟩
      · rw [h1]
        exact exp_eq_exp_iff.2 ⟨-1, by push_cast; ring⟩
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
        linarith
    · refine ⟨t, h1, (h0 _).2 ?_⟩
      rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      linarith

/-- The half turn of the circle with the quarter turn of the disc exchanges the two components. -/
theorem bingTorus_symmetry {x y : Circle × closedBall (0 : ℂ) 1} (h1 : (y.1 : ℂ) = -x.1)
    (h2 : (y.2 : ℂ) = Complex.I * x.2) : y ∈ bingTorus 1 ↔ x ∈ bingTorus 0 := by
  have h3 : ∀ t : ℝ, ((-Complex.I) ^ ((1 : Fin 2) : ℕ) * y.2, t + 1 / 2) ∈
      ring (1 / 4 + (1 : Fin 2) / 2) (1 / 4) ↔
      ((-Complex.I) ^ ((0 : Fin 2) : ℕ) * x.2, t) ∈
      ring (1 / 4 + (0 : Fin 2) / 2) (1 / 4) := fun t => by
    have h4 : -Complex.I * y.2 = x.2 := by
      rw [h2, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    simp only [mem_ring, level, Fin.val_one, Fin.val_zero, pow_one, pow_zero, one_mul, h4,
      Nat.cast_one, Nat.cast_zero, zero_div, add_zero, add_sub_add_right_eq_sub]
  constructor
  · rintro ⟨t, h4, h5⟩
    refine ⟨t - 1 / 2, Circle.ext ?_, (h3 _).1 (by rwa [sub_add_cancel])⟩
    rw [← neg_inj, ← h1, ← exp_add_half, sub_add_cancel, h4]
  · rintro ⟨t, h4, h5⟩
    exact ⟨t + 1 / 2, Circle.ext (by rw [h1, h4, exp_add_half]), (h3 t).2 h5⟩

/-- The first component misses a meridian disc of the solid torus. -/
theorem bingTorus_misses {x : Circle × closedBall (0 : ℂ) 1} (hx : (x.1 : ℂ) = -Complex.I) :
    x ∉ bingTorus 0 := by
  rintro ⟨t, h1, h2⟩
  have h3 : x.1 = Circle.exp (2 * π * (1 / 4 + 1 / 2)) := Circle.ext (by
    rw [hx, exp_add_half, exp_quarter_turn])
  obtain ⟨n, rfl⟩ := exp_eq_exp_iff.1 (h1.symm.trans h3)
  have h4 := abs_sub_le_of_mem_ring h2
  norm_num [abs_le] at h4
  have h5 : n < 0 := by
    have : (n : ℝ) < 0 := by linarith
    exact_mod_cast this
  have h6 : -1 < n := by
    have : (-1 : ℝ) < n := by linarith
    exact_mod_cast this
  omega

/-- The cores of the two components of the Bing double are isotopic, as a link in the solid torus,
to the two curves of `Knot.bingPattern`. -/
theorem bingTorus_isotopy :
    ∃ (e : Fin 2 → Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1)
      (H : Set.Icc (0 : ℝ) 1 × Fin 2 × Circle → Circle × ℂ),
      (∀ j, Topology.IsClosedEmbedding (e j) ∧ Set.range (e j) = bingTorus j) ∧
      Continuous H ∧ (∀ u, Function.Injective fun p => H (u, p)) ∧
      (∀ j s, H (0, j, Circle.exp s) =
        (Circle.exp (Knot.bingPattern j s).1, (Knot.bingPattern j s).2)) ∧
      ∀ j z, H (1, j, z) = ((e j (z, 0)).1, ((e j (z, 0)).2 : ℂ)) :=
  exists_isotopy_bingPattern

/-! ### The Whitehead doubles -/

/-- The Whitehead doubles are solid tori that are closed in `S¹ × D²`, and the angle on the circle
is a real function on each of them: their winding number is zero. -/
theorem whiteheadTorus_isSolidTorus (b : Bool) :
    ∃ (e : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1)
      (f : Circle × closedBall (0 : ℂ) 1 → ℝ), Topology.IsClosedEmbedding e ∧
      Set.range e = whiteheadTorus b ∧ Continuous f ∧ ∀ x, (e x).1 = Circle.exp (f x) :=
  exists_isClosedEmbedding_whiteheadTorus b

/-- The Whitehead doubles are contained in the interior of the solid torus. -/
theorem whiteheadTorus_interior {b : Bool} {x : Circle × closedBall (0 : ℂ) 1}
    (hx : x ∈ whiteheadTorus b) : ‖(x.2 : ℂ)‖ < 1 := by
  obtain ⟨t, -, h⟩ := hx
  simpa using norm_lt_of_mem_ring h

/-- Half way around the circle the double consists of two parallel strands. They lie on the first
diagonal of the disc for the positive clasp and on the second one for the negative clasp. -/
theorem whiteheadTorus_half (b : Bool) {x : Circle × closedBall (0 : ℂ) 1} (hx : (x.1 : ℂ) = -1) :
    x ∈ whiteheadTorus b ↔
      ‖(x.2 : ℂ) - Circle.exp (if b then π / 4 else -(π / 4)) / 4‖ ≤ 1 / 16 ∨
        ‖(x.2 : ℂ) + Circle.exp (if b then π / 4 else -(π / 4)) / 4‖ ≤ 1 / 16 := by
  have h1 : (Circle.exp (if b then π / 4 else -(π / 4)) : ℂ) =
      (Circle.exp ((if b then -1 else 1) * (π / 2 * (1 / 2))) : ℂ)⁻¹ := by
    rw [← Circle.coe_inv, ← Circle.exp_neg]
    congr 2
    cases b <;> simp <;> ring
  have h2 : x ∈ whiteheadTorus b ↔
      ((Circle.exp ((if b then -1 else 1) * (π / 2 * (1 / 2))) : ℂ) * x.2, 1 / 2) ∈
        ring (1 / 2) (1 / 2) := by
    have h3 : x.1 = Circle.exp (2 * π * (1 / 2)) := Circle.ext (by
      have h := exp_add_half 0
      rw [zero_add, mul_zero, Circle.exp_zero, Circle.coe_one] at h
      rw [hx, h])
    refine ⟨?_, fun h => ⟨1 / 2, h3, h⟩⟩
    rintro ⟨t, h4, h5⟩
    obtain ⟨n, rfl⟩ := exp_eq_exp_iff.1 (h4.symm.trans h3)
    have h6 := abs_sub_le_of_mem_ring h5
    rw [add_sub_cancel_left] at h6
    have h7 : |n| < 1 := by
      have : |(n : ℝ)| < 1 := by linarith
      exact_mod_cast this
    rw [Int.abs_lt_one_iff.1 h7, Int.cast_zero, add_zero] at h5
    exact h5
  have h3 : ∀ v : ℂ, level (1 / 2) (1 / 2) v.re (1 / 2) = |v.re| := fun v => by
    rw [level, sub_self, abs_zero]
    exact max_eq_left (by linarith [abs_nonneg v.re])
  rw [h2, mem_ring, h3, section_iff, h1, norm_sub_inv_div (Circle.norm_coe _),
    norm_add_inv_div (Circle.norm_coe _)]

/-- At the clasp there are four strands. -/
theorem whiteheadTorus_clasp (b : Bool) {x : Circle × closedBall (0 : ℂ) 1} (hx : x.1 = 1) {k : ℕ}
    (h : (x.2 : ℂ) = Complex.I ^ k / 4) : x ∈ whiteheadTorus b := by
  have h1 : ∀ (r : ℕ) (ε t : ℝ), |ε| = 1 → |t - 1 / 2| = 1 / 2 →
      (((ε * Complex.I ^ (2 * r) / 4 : ℂ)), t) ∈ ring (1 / 2) (1 / 2) := fun r ε t hε ht => by
    have h2 : (ε * Complex.I ^ (2 * r) / 4 : ℂ) = ((ε * (-1) ^ r / 4 : ℝ) : ℂ) := by
      rw [pow_mul, Complex.I_sq]
      push_cast
      rfl
    rw [mem_ring, h2, Complex.ofReal_re, Complex.ofReal_im, level, ht, sub_self, mul_zero, abs_div,
      abs_mul, abs_pow, hε]
    norm_num
  rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
  · refine ⟨0, by rw [hx, mul_zero, Circle.exp_zero], ?_⟩
    rw [mul_zero, mul_zero, Circle.exp_zero, Circle.coe_one, one_mul, h]
    simpa using h1 r 1 0 (by simp) (by norm_num [abs_of_neg])
  · refine ⟨1, by rw [hx, mul_one, Circle.exp_two_pi], ?_⟩
    have h3 := exp_quarter b 1 (Or.inl rfl)
    rw [Int.cast_one] at h3
    rcases h3 with h3 | h3 <;> rw [h3, h]
    · have h4 := h1 (r + 1) 1 1 (by simp) (by norm_num [abs_of_pos])
      convert h4 using 2
      push_cast
      ring
    · have h4 := h1 (r + 1) (-1) 1 (by simp) (by norm_num [abs_of_pos])
      convert h4 using 2
      push_cast
      ring

/-- The Whitehead doubles with the two signs are mirror images of each other. -/
theorem whiteheadTorus_mirror (b : Bool) {x y : Circle × closedBall (0 : ℂ) 1} (h1 : y.1 = x.1)
    (h2 : (y.2 : ℂ) = (starRingEnd ℂ) x.2) : y ∈ whiteheadTorus (!b) ↔ x ∈ whiteheadTorus b := by
  refine exists_congr fun t => and_congr (by rw [h1]) ?_
  have h3 : (Circle.exp ((if (!b) = true then -1 else 1) * (π / 2 * t)) : ℂ) =
      (starRingEnd ℂ) (Circle.exp ((if b then -1 else 1) * (π / 2 * t))) := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
    cases b <;> simp
  rw [h2, h3, ← map_mul, mem_ring, mem_ring]
  simp only [Complex.conj_re, Complex.conj_im, neg_sq]

/-- The core of a Whitehead double is isotopic to the curve `Knot.whiteheadClasp` with the clasp of
the same sign. -/
theorem whiteheadTorus_isotopy (b : Bool) :
    ∃ (e : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1)
      (H : Set.Icc (0 : ℝ) 1 × Circle → Circle × ℂ),
      (Topology.IsClosedEmbedding e ∧ Set.range e = whiteheadTorus b) ∧
      Continuous H ∧ (∀ u, Function.Injective fun z => H (u, z)) ∧
      (∀ s, H (0, Circle.exp s) =
        (Circle.exp (Knot.whiteheadClasp b s).1, (Knot.whiteheadClasp b s).2)) ∧
      ∀ z, H (1, z) = ((e (z, 0)).1, ((e (z, 0)).2 : ℂ)) :=
  exists_isotopy_whiteheadClasp b

/-! ### The ramified doubles -/

/-- The components of the ramified Bing double are disjoint. -/
theorem ramifiedBing_disjoint (n : ℕ) :
    Pairwise fun i j => Disjoint (ramifiedBing n i) (ramifiedBing n j) :=
  pairwise_disjoint_ramifiedBing n

/-- The components of the ramified Bing double are embedded solid tori that do not go around the
circle. -/
theorem ramifiedBing_isSolidTorus {n : ℕ} (i : Fin n × Fin 2) :
    ∃ (e : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1)
      (f : Circle × closedBall (0 : ℂ) 1 → ℝ), Topology.IsClosedEmbedding e ∧
      Set.range e = ramifiedBing n i ∧ Continuous f ∧ ∀ x, (e x).1 = Circle.exp (f x) :=
  exists_isClosedEmbedding_parallelCopy i.1 (exists_isClosedEmbedding_bingTorus i.2)

/-- The simple ramified Bing double is the Bing double of the solid torus of half the radius. -/
theorem ramifiedBing_one (j : Fin 2) {x y : Circle × closedBall (0 : ℂ) 1} (h1 : y.1 = x.1)
    (h2 : (y.2 : ℂ) = x.2 / 2) : y ∈ ramifiedBing 1 (0, j) ↔ x ∈ bingTorus j := by
  have h3 : y = copyMap 1 0 x := Prod.ext h1 (Subtype.ext (by rw [h2, copyMap_snd]; simp))
  rw [h3, ramifiedBing, parallelCopy_eq, (isClosedEmbedding_copyMap 0).injective.mem_set_image]

/-- With two parallel copies there are two tori on each side of the plane `Re w = 0`. -/
theorem ramifiedBing_two {j : Fin 2} {x : Circle × closedBall (0 : ℂ) 1} :
    (x ∈ ramifiedBing 2 (0, j) → (x.2 : ℂ).re < 0) ∧
      (x ∈ ramifiedBing 2 (1, j) → 0 < (x.2 : ℂ).re) := by
  constructor
  · rintro ⟨y, -, -, h⟩
    have h1 := (abs_le.1 ((Complex.abs_re_le_norm (y.2 : ℂ)).trans
      (mem_closedBall_zero_iff.1 y.2.2))).2
    have h2 : (x.2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * y.2 := by
      rw [h]
      push_cast
      norm_num
      ring
    rw [h2, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    linarith
  · rintro ⟨y, -, -, h⟩
    have h1 := (abs_le.1 ((Complex.abs_re_le_norm (y.2 : ℂ)).trans
      (mem_closedBall_zero_iff.1 y.2.2))).1
    have h2 : (x.2 : ℂ) = ((1 / 2 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * y.2 := by
      rw [h]
      push_cast
      norm_num
      ring
    rw [h2, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    linarith

/-- The components of a ramified Whitehead double are disjoint. -/
theorem ramifiedWhitehead_disjoint {n : ℕ} (σ : Fin n → Bool) :
    Pairwise fun i j => Disjoint (ramifiedWhitehead σ i) (ramifiedWhitehead σ j) :=
  pairwise_disjoint_ramifiedWhitehead σ

/-- The components of a ramified Whitehead double are embedded solid tori of winding number zero. -/
theorem ramifiedWhitehead_isSolidTorus {n : ℕ} (σ : Fin n → Bool) (j : Fin n) :
    ∃ (e : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1)
      (f : Circle × closedBall (0 : ℂ) 1 → ℝ), Topology.IsClosedEmbedding e ∧
      Set.range e = ramifiedWhitehead σ j ∧ Continuous f ∧ ∀ x, (e x).1 = Circle.exp (f x) :=
  exists_isClosedEmbedding_parallelCopy j (exists_isClosedEmbedding_whiteheadTorus (σ j))

/-- The simple ramified Whitehead doubles are the Whitehead doubles of the solid torus of half the
radius. -/
theorem ramifiedWhitehead_one (σ : Fin 1 → Bool) {x y : Circle × closedBall (0 : ℂ) 1}
    (h1 : y.1 = x.1) (h2 : (y.2 : ℂ) = x.2 / 2) :
    y ∈ ramifiedWhitehead σ 0 ↔ x ∈ whiteheadTorus (σ 0) := by
  have h3 : y = copyMap 1 0 x := Prod.ext h1 (Subtype.ext (by rw [h2, copyMap_snd]; simp))
  rw [h3, ramifiedWhitehead, parallelCopy_eq, (isClosedEmbedding_copyMap 0).injective.mem_set_image]

/-! ### The models with ellipses -/

/-- A homeomorphism of the solid torus carries the components of the ramified Bing double that is
made of tubes of ellipses to those made of tubes of rectangles. -/
theorem ramifiedBing_ellipses (n : ℕ) :
    ∃ F : Circle × closedBall (0 : ℂ) 1 ≃ₜ Circle × closedBall (0 : ℂ) 1, ∀ i b,
      F '' Set.range (ramifiedBingTorus n i b) = ramifiedBing n (i, b) :=
  exists_homeomorph_ramifiedBing n

/-- The Bing doubles in a solid torus `T` are the images of the ramified Bing doubles. -/
theorem isBingDouble_ramifiedBing {X : Type*} [TopologicalSpace X] {T S : Set X} :
    TopologicalFour.IsBingDouble T S ↔
      ∃ (n : ℕ) (e : Circle × closedBall (0 : ℂ) 1 → X), n ≠ 0 ∧ Topology.IsEmbedding e ∧
        Set.range e = T ∧ S = e '' ⋃ i, ramifiedBing n i :=
  isBingDouble_iff

/-- The Whitehead doubles in a solid torus `T` are the images of the ramified Whitehead doubles. -/
theorem isWhiteheadDouble_ramifiedWhitehead {X : Type*} [TopologicalSpace X] {T S : Set X} :
    TopologicalFour.IsWhiteheadDouble T S ↔
      ∃ (n : ℕ) (σ : Fin n → Bool) (e : Circle × closedBall (0 : ℂ) 1 → X), n ≠ 0 ∧
        Topology.IsEmbedding e ∧ Set.range e = T ∧ S = e '' ⋃ j, ramifiedWhitehead σ j :=
  isWhiteheadDouble_iff

end Published3.BingWhitehead

end
