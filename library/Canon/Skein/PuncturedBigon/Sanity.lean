/-
Tests for the punctured bigon.
-/
import Canon.Skein.PuncturedBigon
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tests for the punctured bigon

The bigon in the coordinates of the page is the punctured bigon with no puncture, and the
bigon without its centre is one with one puncture; every number of punctures occurs.  The
closed disc, the bigon counted with one puncture, the bigon without a point of its boundary
circle, and a punctured bigon with its two edges exchanged all fail.  The number of punctures
is the number of points of the open disc that are missing, the two edges are the two open arcs
into which the removed points `(0, -1)` and `(0, 1)` cut the unit circle, and the closure of a
punctured bigon is the closed disc, so that punctures are points and not holes.
-/

namespace Skein.IsPuncturedBigonSanity

open Metric Set

/-! ### The plane in coordinates -/

/-- The norm of a point of the plane in its two coordinates. -/
theorem norm_eq_sqrt (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

/-- The closed unit disc in coordinates. -/
theorem norm_le_one_iff (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ≤ 1 ↔ p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
  rw [norm_eq_sqrt, Real.sqrt_le_left zero_le_one, one_pow]

/-- The open unit disc in coordinates. -/
theorem norm_lt_one_iff (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ < 1 ↔ p 0 ^ 2 + p 1 ^ 2 < 1 := by
  rw [norm_eq_sqrt, Real.sqrt_lt' one_pos, one_pow]

/-- The unit circle in coordinates. -/
theorem norm_eq_one_iff (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ = 1 ↔ p 0 ^ 2 + p 1 ^ 2 = 1 := by
  rw [norm_eq_sqrt, Real.sqrt_eq_one]

/-- A point of the plane is given by its two coordinates. -/
theorem eq_mk_iff (p : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    p = !₂[a, b] ↔ p 0 = a ∧ p 1 = b := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [h0, h1]

/-! ### Examples -/

/-- The bigon of the page, the disc `x² + y² ≤ 1` without the points `(0, -1)` and `(0, 1)`,
is the punctured bigon with no puncture; its edges are the halves `x < 0` and `0 < x` of the
circle `x² + y² = 1`. -/
theorem isPuncturedBigon_zero :
    IsPuncturedBigon 0
      {p | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ ¬(p 0 = 0 ∧ p 1 = -1) ∧ ¬(p 0 = 0 ∧ p 1 = 1)}
      {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 0 < 0} {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ 0 < p 0} := by
  refine ⟨⟨∅, rfl, by simp, ?_⟩, ?_, ?_⟩
  · ext p
    simp [norm_le_one_iff, eq_mk_iff]
  · ext p
    simp [norm_eq_one_iff]
  · ext p
    simp [norm_eq_one_iff]

/-- The bigon without its centre is a punctured bigon with one puncture. -/
theorem isPuncturedBigon_one :
    IsPuncturedBigon 1
      {p | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ ¬(p 0 = 0 ∧ p 1 = -1) ∧ ¬(p 0 = 0 ∧ p 1 = 1) ∧
        ¬(p 0 = 0 ∧ p 1 = 0)}
      {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 0 < 0} {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ 0 < p 0} := by
  refine ⟨⟨{!₂[0, 0]}, rfl, by simp [norm_lt_one_iff], ?_⟩, ?_, ?_⟩
  · ext p
    simp [norm_le_one_iff, eq_mk_iff]
  · ext p
    simp [norm_eq_one_iff]
  · ext p
    simp [norm_eq_one_iff]

/-- For every `n` the bigon without the `n` points `(1 / (k + 2), 0)`, `k < n`, of its
horizontal diameter is a punctured bigon with `n` punctures. -/
theorem isPuncturedBigon_diameter (n : ℕ) :
    IsPuncturedBigon n
      {p | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ ¬(p 0 = 0 ∧ p 1 = -1) ∧ ¬(p 0 = 0 ∧ p 1 = 1) ∧
        ∀ k : Fin n, ¬(p 0 = 1 / ((k : ℝ) + 2) ∧ p 1 = 0)}
      {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 0 < 0} {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ 0 < p 0} := by
  have hinj : Function.Injective
      fun k : Fin n => (!₂[1 / ((k : ℝ) + 2), 0] : EuclideanSpace ℝ (Fin 2)) := by
    intro k l h
    have h0 := ((eq_mk_iff _ _ _).1 h).1
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hl : (0 : ℝ) < (l : ℝ) + 2 := by positivity
    simp only [Matrix.cons_val_zero] at h0
    rw [div_eq_div_iff hk.ne' hl.ne'] at h0
    have : (k : ℝ) = l := by linarith
    exact Fin.ext (by exact_mod_cast this)
  refine ⟨⟨Finset.univ.image fun k : Fin n =>
      (!₂[1 / ((k : ℝ) + 2), 0] : EuclideanSpace ℝ (Fin 2)), ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro p hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
    rw [norm_lt_one_iff]
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      linarith
    have h1 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk
    have h2 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  · ext p
    have hmem : p ∉ Finset.univ.image (fun k : Fin n =>
        (!₂[1 / ((k : ℝ) + 2), 0] : EuclideanSpace ℝ (Fin 2))) ↔
        ∀ k : Fin n, ¬(p 0 = 1 / ((k : ℝ) + 2) ∧ p 1 = 0) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact forall_congr' fun k => by rw [eq_comm, eq_mk_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨(norm_le_one_iff p).2 h1, fun h => h2 ((eq_mk_iff _ _ _).1 h),
        fun h => h3 ((eq_mk_iff _ _ _).1 h), hmem.2 h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨(norm_le_one_iff p).1 h1, fun h => h2 ((eq_mk_iff _ _ _).2 h),
        fun h => h3 ((eq_mk_iff _ _ _).2 h), hmem.1 h4⟩
  · ext p
    simp [norm_eq_one_iff]
  · ext p
    simp [norm_eq_one_iff]

/-! ### The punctures -/

/-- The two removed points of the circle have norm `1`. -/
theorem norm_vertex (b : ℝ) (hb : b ^ 2 = 1) :
    ‖(!₂[0, b] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [norm_eq_one_iff]
  simpa using hb

/-- A punctured bigon is the closed unit disc without the two points `(0, -1)`, `(0, 1)` and
without a set of `n` points of the open unit disc. -/
theorem exists_punctures {n : ℕ} {X eL eR : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPuncturedBigon n X eL eR) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n ∧
      (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ball 0 1 ∧
      X = (closedBall 0 1 \ {!₂[0, -1], !₂[0, 1]}) \ P := by
  obtain ⟨⟨P, hcard, hP, rfl⟩, -, -⟩ := h
  refine ⟨P, hcard, fun p hp => by simpa using hP p hp, ?_⟩
  ext p
  simp only [mem_ofPred_eq, mem_sdiff, mem_closedBall, dist_zero_right, mem_insert_iff,
    mem_singleton_iff, not_or, Finset.mem_coe]
  tauto

/-- With no puncture, the punctured bigon is the bigon: the closed unit disc without the two
points `(0, -1)` and `(0, 1)`, with the two open halves of the unit circle as its edges. -/
theorem isPuncturedBigon_zero_iff {X eL eR : Set (EuclideanSpace ℝ (Fin 2))} :
    IsPuncturedBigon 0 X eL eR ↔
      X = closedBall 0 1 \ {!₂[0, -1], !₂[0, 1]} ∧ eL = sphere 0 1 ∩ {p | p 0 < 0} ∧
        eR = sphere 0 1 ∩ {p | 0 < p 0} := by
  have hL : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {p | p 0 < 0} =
      {p | ‖p‖ = 1 ∧ p 0 < 0} := by
    ext p
    simp
  have hR : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {p | 0 < p 0} =
      {p | ‖p‖ = 1 ∧ 0 < p 0} := by
    ext p
    simp
  rw [hL, hR]
  constructor
  · intro h
    obtain ⟨P, hcard, -, hX⟩ := exists_punctures h
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    exact ⟨by simpa using hX, h.2⟩
  · rintro ⟨rfl, h2⟩
    refine ⟨⟨∅, rfl, by simp, ?_⟩, h2⟩
    ext p
    simp only [mem_sdiff, mem_closedBall, dist_zero_right, mem_insert_iff, mem_singleton_iff,
      not_or, mem_ofPred_eq, Finset.notMem_empty, not_false_eq_true, and_true]

/-- The points of the open disc missing from a punctured bigon with `n` punctures are `n` in
number. -/
theorem ncard_ball_diff {n : ℕ} {X eL eR : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPuncturedBigon n X eL eR) : (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ X).ncard = n := by
  obtain ⟨P, hcard, hP, rfl⟩ := exists_punctures h
  have hset : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \
      ((closedBall 0 1 \ {!₂[0, -1], !₂[0, 1]}) \ P) = P := by
    ext p
    constructor
    · rintro ⟨hp, hnot⟩
      by_contra hpP
      refine hnot ⟨⟨ball_subset_closedBall hp, ?_⟩, hpP⟩
      rintro (rfl | rfl)
      · rw [mem_ball, dist_zero_right, norm_vertex _ (by norm_num)] at hp
        exact lt_irrefl _ hp
      · rw [mem_ball, dist_zero_right, norm_vertex _ (by norm_num)] at hp
        exact lt_irrefl _ hp
    · intro hp
      exact ⟨hP hp, fun hx => hx.2 hp⟩
  rw [hset, ncard_coe_finset, hcard]

/-- The number of punctures is determined by the surface. -/
theorem card_unique {n m : ℕ} {X eL eR eL' eR' : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPuncturedBigon n X eL eR) (h' : IsPuncturedBigon m X eL' eR') : n = m := by
  rw [← ncard_ball_diff h, ← ncard_ball_diff h']

/-- The points of the unit circle missing from a punctured bigon are `(0, -1)` and `(0, 1)`:
no point of the boundary circle is a puncture. -/
theorem sphere_diff {n : ℕ} {X eL eR : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPuncturedBigon n X eL eR) :
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 \ X = {!₂[0, -1], !₂[0, 1]} := by
  obtain ⟨P, -, hP, rfl⟩ := exists_punctures h
  ext p
  constructor
  · rintro ⟨hp, hnot⟩
    by_contra hpv
    refine hnot ⟨⟨sphere_subset_closedBall hp, hpv⟩, fun hpP => ?_⟩
    have h1 := hP hpP
    rw [mem_ball] at h1
    rw [mem_sphere] at hp
    exact h1.ne hp
  · intro hp
    refine ⟨?_, fun hx => hx.1.2 hp⟩
    rcases hp with rfl | rfl
    · rw [mem_sphere, dist_zero_right, norm_vertex _ (by norm_num)]
    · rw [mem_sphere, dist_zero_right, norm_vertex _ (by norm_num)]

/-- A punctured bigon lies in the closed unit disc and misses the points `(0, -1)` and
`(0, 1)`. -/
theorem subset_closedBall_diff {n : ℕ} {X eL eR : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPuncturedBigon n X eL eR) : X ⊆ closedBall 0 1 \ {!₂[0, -1], !₂[0, 1]} := by
  obtain ⟨P, -, -, rfl⟩ := exists_punctures h
  exact sdiff_subset

/-- The closure of a punctured bigon is the closed unit disc: the punctures and the two removed
points of the circle are points and not holes. -/
theorem closure_eq {n : ℕ} {X eL eR : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPuncturedBigon n X eL eR) : closure X = closedBall 0 1 := by
  obtain ⟨P, -, -, rfl⟩ := exists_punctures h
  refine subset_antisymm (closure_minimal (sdiff_subset.trans sdiff_subset) isClosed_closedBall)
    ?_
  have hfin : (({!₂[0, -1], !₂[0, 1]} : Set (EuclideanSpace ℝ (Fin 2))) ∪ P).Finite :=
    ((finite_singleton _).insert _).union P.finite_toSet
  have hne : ∀ x : EuclideanSpace ℝ (Fin 2), (nhdsWithin x {x}ᶜ).NeBot :=
    fun x => Module.punctured_nhds_neBot ℝ _ x
  have hdense : Dense (univ \ (({!₂[0, -1], !₂[0, 1]} : Set (EuclideanSpace ℝ (Fin 2))) ∪ P)) :=
    dense_univ.sdiff_finite hfin
  have hb : closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ⊆
      closure ((closedBall 0 1 \ {!₂[0, -1], !₂[0, 1]}) \
        (P : Set (EuclideanSpace ℝ (Fin 2)))) := by
    refine closure_minimal ((hdense.open_subset_closure_inter isOpen_ball).trans
      (closure_mono ?_)) isClosed_closure
    rintro p ⟨hp, -, hnot⟩
    exact ⟨⟨ball_subset_closedBall hp, fun hv => hnot (Or.inl hv)⟩, fun hP => hnot (Or.inr hP)⟩
  intro p hp
  rw [← closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero] at hp
  exact hb hp

/-- A punctured bigon is not compact: the points `(0, -1)` and `(0, 1)` are missing. -/
theorem not_isCompact {n : ℕ} {X eL eR : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPuncturedBigon n X eL eR) : ¬IsCompact X := by
  intro hc
  have h1 : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ closure X := by
    rw [closure_eq h, mem_closedBall, dist_zero_right, norm_vertex _ (by norm_num)]
  rw [hc.isClosed.closure_eq] at h1
  exact (subset_closedBall_diff h h1).2 (Or.inr rfl)

/-- The part of a punctured bigon in the open disc, its interior as a surface, is an open
subset of the plane. -/
theorem isOpen_inter_ball {n : ℕ} {X eL eR : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPuncturedBigon n X eL eR) : IsOpen (X ∩ ball 0 1) := by
  obtain ⟨P, -, -, rfl⟩ := exists_punctures h
  have hset : ((closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {!₂[0, -1], !₂[0, 1]}) \ P) ∩
      ball 0 1 = ball 0 1 \ P := by
    ext p
    constructor
    · rintro ⟨⟨-, hP⟩, hp⟩
      exact ⟨hp, hP⟩
    · rintro ⟨hp, hP⟩
      refine ⟨⟨⟨ball_subset_closedBall hp, ?_⟩, hP⟩, hp⟩
      rintro (rfl | rfl)
      · rw [mem_ball, dist_zero_right, norm_vertex _ (by norm_num)] at hp
        exact lt_irrefl _ hp
      · rw [mem_ball, dist_zero_right, norm_vertex _ (by norm_num)] at hp
        exact lt_irrefl _ hp
  rw [hset]
  exact isOpen_ball.sdiff P.finite_toSet.isClosed

/-! ### The edges -/

/-- The point `(-1, 0)` lies on the left edge. -/
theorem left_mem {n : ℕ} {X eL eR : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPuncturedBigon n X eL eR) : (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ eL := by
  rw [h.2.1]
  exact ⟨by rw [norm_eq_one_iff]; simp, by simp⟩

/-- The point `(1, 0)` lies on the right edge. -/
theorem right_mem {n : ℕ} {X eL eR : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPuncturedBigon n X eL eR) : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ eR := by
  rw [h.2.2]
  exact ⟨by rw [norm_eq_one_iff]; simp, by simp⟩

/-- The two edges are disjoint. -/
theorem disjoint_left_right {n : ℕ} {X eL eR : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPuncturedBigon n X eL eR) : Disjoint eL eR := by
  rw [h.2.1, h.2.2, Set.disjoint_left]
  rintro p ⟨-, h1⟩ ⟨-, h2⟩
  exact lt_asymm h1 h2

/-- The two edges make up the part of the unit circle that lies in the punctured bigon. -/
theorem left_union_right {n : ℕ} {X eL eR : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPuncturedBigon n X eL eR) : eL ∪ eR = X ∩ sphere 0 1 := by
  have hsph := sphere_diff h
  rw [h.2.1, h.2.2]
  ext p
  constructor
  · intro hp
    have h1 : ‖p‖ = 1 ∧ p 0 ≠ 0 := by
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2.ne⟩
      · exact ⟨h1, h2.ne'⟩
    have hs : p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_sphere, dist_zero_right, h1.1]
    refine ⟨?_, hs⟩
    by_contra hX
    have hv : p ∈ ({!₂[0, -1], !₂[0, 1]} : Set (EuclideanSpace ℝ (Fin 2))) := hsph ▸ ⟨hs, hX⟩
    rcases hv with rfl | rfl <;> simp at h1
  · rintro ⟨hX, hs⟩
    have h1 : ‖p‖ = 1 := by rwa [mem_sphere, dist_zero_right] at hs
    have h0 : p 0 ≠ 0 := by
      intro h0
      have h2 := (norm_eq_one_iff p).1 h1
      rw [h0] at h2
      have h3 : p 1 = 1 ∨ p 1 = -1 := by
        have h4 : (p 1 - 1) * (p 1 + 1) = 0 := by nlinarith
        rcases mul_eq_zero.1 h4 with h5 | h5
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      have hv : p ∈ ({!₂[0, -1], !₂[0, 1]} : Set (EuclideanSpace ℝ (Fin 2))) := by
        rcases h3 with h3 | h3
        · exact Or.inr ((eq_mk_iff _ _ _).2 ⟨h0, h3⟩)
        · exact Or.inl ((eq_mk_iff _ _ _).2 ⟨h0, h3⟩)
      exact (subset_closedBall_diff h hX).2 hv
    rcases lt_or_gt_of_ne h0 with h0 | h0
    · exact Or.inl ⟨h1, h0⟩
    · exact Or.inr ⟨h1, h0⟩

/-- The two edges lie in the punctured bigon. -/
theorem left_subset {n : ℕ} {X eL eR : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPuncturedBigon n X eL eR) : eL ⊆ X := fun _ hp =>
  ((left_union_right h).subset (Or.inl hp)).1

/-- The right edge lies in the punctured bigon. -/
theorem right_subset {n : ℕ} {X eL eR : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPuncturedBigon n X eL eR) : eR ⊆ X := fun _ hp =>
  ((left_union_right h).subset (Or.inr hp)).1

/-- The left edge is an open arc: the graph `x = -√(1 - y²)` over `-1 < y < 1`. -/
theorem left_eq_image {n : ℕ} {X eL eR : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPuncturedBigon n X eL eR) :
    eL = (fun y : ℝ => (!₂[-√(1 - y ^ 2), y] : EuclideanSpace ℝ (Fin 2))) '' Ioo (-1) 1 := by
  rw [h.2.1]
  ext p
  constructor
  · rintro ⟨h1, h0⟩
    have h2 := (norm_eq_one_iff p).1 h1
    have hy : p 1 ^ 2 < 1 := by nlinarith
    refine ⟨p 1, abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hy), ?_⟩
    symm
    rw [eq_mk_iff]
    refine ⟨?_, rfl⟩
    have h3 : 1 - p 1 ^ 2 = (-p 0) ^ 2 := by linarith
    rw [h3, Real.sqrt_sq (by linarith), neg_neg]
  · rintro ⟨y, hy, rfl⟩
    have hy2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    refine ⟨?_, ?_⟩
    · rw [norm_eq_one_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
      rw [Real.sq_sqrt hy2.le]
      ring
    · simpa using Real.sqrt_pos.2 hy2

/-- The right edge is an open arc: the graph `x = √(1 - y²)` over `-1 < y < 1`. -/
theorem right_eq_image {n : ℕ} {X eL eR : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPuncturedBigon n X eL eR) :
    eR = (fun y : ℝ => (!₂[√(1 - y ^ 2), y] : EuclideanSpace ℝ (Fin 2))) '' Ioo (-1) 1 := by
  rw [h.2.2]
  ext p
  constructor
  · rintro ⟨h1, h0⟩
    have h2 := (norm_eq_one_iff p).1 h1
    have hy : p 1 ^ 2 < 1 := by nlinarith
    refine ⟨p 1, abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hy), ?_⟩
    symm
    rw [eq_mk_iff]
    refine ⟨?_, rfl⟩
    have h3 : 1 - p 1 ^ 2 = p 0 ^ 2 := by linarith
    rw [h3, Real.sqrt_sq h0.le]
  · rintro ⟨y, hy, rfl⟩
    have hy2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    refine ⟨?_, ?_⟩
    · rw [norm_eq_one_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.sq_sqrt hy2.le]
      ring
    · simpa using Real.sqrt_pos.2 hy2

/-- The left edge is connected. -/
theorem isConnected_left {n : ℕ} {X eL eR : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPuncturedBigon n X eL eR) : IsConnected eL := by
  rw [left_eq_image h]
  exact (isConnected_Ioo (by norm_num)).image _ (by fun_prop : Continuous _).continuousOn

/-- The right edge is connected. -/
theorem isConnected_right {n : ℕ} {X eL eR : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPuncturedBigon n X eL eR) : IsConnected eR := by
  rw [right_eq_image h]
  exact (isConnected_Ioo (by norm_num)).image _ (by fun_prop : Continuous _).continuousOn

/-! ### What is not a punctured bigon -/

/-- The closed unit disc is not a punctured bigon, whatever the number of punctures: the points
`(0, -1)` and `(0, 1)` have to go. -/
theorem not_isPuncturedBigon_closedBall (n : ℕ) (eL eR : Set (EuclideanSpace ℝ (Fin 2))) :
    ¬IsPuncturedBigon n (closedBall 0 1) eL eR := by
  intro h
  have hmem : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_vertex _ (by norm_num)]
  exact (subset_closedBall_diff h hmem).2 (Or.inr rfl)

/-- The bigon is not a punctured bigon with one puncture. -/
theorem not_isPuncturedBigon_one_bigon (eL eR : Set (EuclideanSpace ℝ (Fin 2))) :
    ¬IsPuncturedBigon 1 (closedBall 0 1 \ {!₂[0, -1], !₂[0, 1]}) eL eR := fun h =>
  one_ne_zero (card_unique h ((isPuncturedBigon_zero_iff (eL := sphere 0 1 ∩ {p | p 0 < 0})
    (eR := sphere 0 1 ∩ {p | 0 < p 0})).2 ⟨rfl, rfl, rfl⟩))

/-- The bigon without the point `(1, 0)` of its boundary circle is not a punctured bigon,
whatever the number of punctures: a puncture is a point of the open disc. -/
theorem not_isPuncturedBigon_boundary_point (n : ℕ)
    (eL eR : Set (EuclideanSpace ℝ (Fin 2))) :
    ¬IsPuncturedBigon n (closedBall 0 1 \ {!₂[0, -1], !₂[0, 1], !₂[1, 0]}) eL eR := by
  intro h
  have h1 := right_subset h (right_mem h)
  exact h1.2 (Or.inr (Or.inr rfl))

/-- Left and right cannot be exchanged. -/
theorem not_isPuncturedBigon_swap {n : ℕ} {X eL eR : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPuncturedBigon n X eL eR) : ¬IsPuncturedBigon n X eR eL := fun h' =>
  Set.disjoint_left.1 (disjoint_left_right h) (left_mem h) (left_mem h')

end Skein.IsPuncturedBigonSanity
