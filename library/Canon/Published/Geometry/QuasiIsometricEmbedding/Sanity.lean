/-
Tests for quasi-isometric embeddings.
-/
import Canon.Geometry.Hyperbolic.Mostow
import Canon.Hyperbolic.GeometricLimit
import Canon.Published.Geometry.QuasiIsometricEmbedding
import Mathlib

/-!
# Tests for quasi-isometric embeddings

* With constants `1` and `0` they are the isometric embeddings; with additive constant `0` they are
  the maps that are Lipschitz and antilipschitz.
* Rounding down, from the line to the integers, is a `(1, 1)`-quasi-isometric embedding, which is
  neither injective nor continuous. It is not an `(L, C)`-quasi-isometric embedding if `C < 1`.
* The homothety with ratio `r > 0` is an `(L, 0)`-quasi-isometric embedding of the line exactly if
  `L⁻¹ ≤ r ≤ L`.
* A constant map of the line and the map `x ↦ x²` are no quasi-isometric embeddings: the first
  shrinks large distances too much and the second stretches them too much.
* The composition of an `(L, C)`- and an `(L', C')`-quasi-isometric embedding is an
  `(L' L, L' C + C')`-quasi-isometric embedding, and the constants may be raised.
* Every map between bounded spaces is a quasi-isometric embedding.
* The pseudo-isometries of `IsPseudoIsometry` are the Lipschitz quasi-isometric embeddings, and the
  quasi-isometries of `Hyperbolic.IsQuasiIsometry` are quasi-isometric embeddings.
-/

namespace Published.Geometry

namespace QuasiIsometricEmbeddingSanity

open scoped NNReal

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- Property. The `(1, 0)`-quasi-isometric embeddings are the isometric embeddings. -/
theorem isQuasiIsometricEmbeddingWith_one_zero_iff {f : X → Y} :
    IsQuasiIsometricEmbeddingWith 1 0 f ↔ Isometry f := by
  refine ⟨fun h => Isometry.of_dist_eq fun x y => le_antisymm ?_ ?_,
    fun h => ⟨le_rfl, le_rfl, fun x y => ?_, fun x y => ?_⟩⟩
  · simpa using h.dist_le x y
  · simpa using h.le_dist x y
  · simp [h.dist_eq]
  · simp [h.dist_eq]

/-- Property. The quasi-isometric embeddings with additive constant zero are the maps that are
Lipschitz and antilipschitz with the given multiplicative constant. -/
theorem isQuasiIsometricEmbeddingWith_zero_iff {L : ℝ≥0} (hL : 1 ≤ L) {f : X → Y} :
    IsQuasiIsometricEmbeddingWith (L : ℝ) 0 f ↔ LipschitzWith L f ∧ AntilipschitzWith L f := by
  have hL' : (0 : ℝ) < L := zero_lt_one.trans_le (by exact_mod_cast hL)
  refine ⟨fun h => ⟨LipschitzWith.of_dist_le_mul fun x y => ?_,
    AntilipschitzWith.of_le_mul_dist fun x y => ?_⟩,
    fun h => ⟨by exact_mod_cast hL, le_rfl, fun x y => ?_, fun x y => ?_⟩⟩
  · simpa using h.dist_le x y
  · have := h.le_dist x y
    rwa [sub_zero, inv_mul_le_iff₀ hL'] at this
  · rw [sub_zero, inv_mul_le_iff₀ hL']
    exact h.2.le_mul_dist x y
  · simpa using h.1.dist_le_mul x y

/-- Example. Rounding down is a `(1, 1)`-quasi-isometric embedding of the line in the integers. -/
theorem isQuasiIsometricEmbeddingWith_floor :
    IsQuasiIsometricEmbeddingWith 1 1 (fun x : ℝ => ⌊x⌋) := by
  have key (x y : ℝ) : |(x - y) - (⌊x⌋ - ⌊y⌋ : ℝ)| ≤ 1 := by
    have h1 := Int.floor_le x
    have h2 := Int.lt_floor_add_one x
    have h3 := Int.floor_le y
    have h4 := Int.lt_floor_add_one y
    rw [abs_le]
    constructor <;> linarith
  refine ⟨le_rfl, zero_le_one, fun x y => ?_, fun x y => ?_⟩
  · rw [Int.dist_eq, Real.dist_eq, inv_one, one_mul]
    linarith [key x y, abs_sub_abs_le_abs_sub (x - y) (⌊x⌋ - ⌊y⌋ : ℝ)]
  · rw [Int.dist_eq, Real.dist_eq, one_mul]
    have := abs_sub_abs_le_abs_sub (⌊x⌋ - ⌊y⌋ : ℝ) (x - y)
    rw [abs_sub_comm (⌊x⌋ - ⌊y⌋ : ℝ)] at this
    linarith [key x y]

/-- Example. A quasi-isometric embedding need not be injective: rounding down is not. -/
theorem not_injective_floor : ¬ Function.Injective (fun x : ℝ => ⌊x⌋) := by
  intro h
  have : (0 : ℝ) = 1 / 2 := h (by norm_num)
  norm_num at this

/-- Example. A quasi-isometric embedding need not be continuous: rounding down is not. -/
theorem not_continuous_floor : ¬ Continuous (fun x : ℝ => ⌊x⌋) := by
  intro h
  have := (PreconnectedSpace.constant inferInstance h : ⌊(0 : ℝ)⌋ = ⌊(1 : ℝ)⌋)
  norm_num at this

/-- Non-example. Rounding down is not a quasi-isometric embedding with an additive constant less
than one, whatever the multiplicative constant. -/
theorem not_isQuasiIsometricEmbeddingWith_floor {L C : ℝ} (hC : C < 1) :
    ¬ IsQuasiIsometricEmbeddingWith L C (fun x : ℝ => ⌊x⌋) := by
  intro h
  have hL : 0 < L := zero_lt_one.trans_le h.one_le
  have hε : 0 < min 1 ((1 - C) / (2 * L)) := lt_min one_pos (by apply div_pos <;> linarith)
  have := h.dist_le 0 (-min 1 ((1 - C) / (2 * L)))
  have hf : ⌊-min 1 ((1 - C) / (2 * L))⌋ = -1 := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith [min_le_left 1 ((1 - C) / (2 * L))]
  rw [hf, Int.floor_zero, Int.dist_eq, Real.dist_eq, zero_sub, neg_neg, abs_of_pos hε] at this
  have h2 : L * min 1 ((1 - C) / (2 * L)) ≤ L * ((1 - C) / (2 * L)) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le
  have h3 : L * ((1 - C) / (2 * L)) = (1 - C) / 2 := by field_simp
  norm_num at this
  linarith

/-- Value. The homothety with ratio `r > 0` is an `(L, 0)`-quasi-isometric embedding of the line
exactly if `L⁻¹ ≤ r ≤ L`. -/
theorem isQuasiIsometricEmbeddingWith_mul_iff {L r : ℝ} (hL : 1 ≤ L) (hr : 0 < r) :
    IsQuasiIsometricEmbeddingWith L 0 (fun x : ℝ => r * x) ↔ L⁻¹ ≤ r ∧ r ≤ L := by
  have hd (x y : ℝ) : dist (r * x) (r * y) = r * dist x y := by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hr]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨hL, le_rfl, fun x y => ?_, fun x y => ?_⟩⟩
  · have := h.le_dist 1 0
    rw [hd] at this
    simpa using this
  · have := h.dist_le 1 0
    rw [hd] at this
    simpa using this
  · rw [hd, sub_zero]
    exact mul_le_mul_of_nonneg_right h.1 dist_nonneg
  · rw [hd, add_zero]
    exact mul_le_mul_of_nonneg_right h.2 dist_nonneg

/-- Non-example. A constant map of the line is no quasi-isometric embedding. -/
theorem not_isQuasiIsometricEmbeddingWith_const (L C y : ℝ) :
    ¬ IsQuasiIsometricEmbeddingWith L C (fun _ : ℝ => y) := by
  intro h
  have hL : 0 < L := zero_lt_one.trans_le h.one_le
  have := h.le_dist (L * (C + 1)) 0
  have h0 : 0 ≤ L * (C + 1) := mul_nonneg hL.le (by linarith [h.nonneg])
  rw [dist_self, Real.dist_eq, sub_zero, abs_of_nonneg h0, inv_mul_cancel_left₀ hL.ne'] at this
  linarith

/-- Non-example. The additive constant is never negative, not even for the empty space. -/
theorem not_isQuasiIsometricEmbeddingWith_empty :
    ¬ IsQuasiIsometricEmbeddingWith 1 (-1) (id : Empty → Empty) :=
  fun h => by linarith [h.nonneg]

/-- Non-example. The map `x ↦ x²` is no quasi-isometric embedding of the line. -/
theorem not_isQuasiIsometricEmbeddingWith_sq (L C : ℝ) :
    ¬ IsQuasiIsometricEmbeddingWith L C (fun x : ℝ => x ^ 2) := by
  intro h
  have hL := h.one_le
  have hC := h.nonneg
  have := h.dist_le (L + C + 1) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero, zero_pow two_ne_zero, sub_zero,
    abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by linarith)] at this
  nlinarith

/-- Property. The composition of quasi-isometric embeddings is one, with multiplicative constant
the product of theirs. -/
theorem comp {L C L' C' : ℝ} {f : X → Y} {g : Y → Z}
    (hg : IsQuasiIsometricEmbeddingWith L' C' g) (hf : IsQuasiIsometricEmbeddingWith L C f) :
    IsQuasiIsometricEmbeddingWith (L' * L) (L' * C + C') (g ∘ f) := by
  have hL := hf.one_le
  have hL' := hg.one_le
  have hC := hf.nonneg
  have hC' := hg.nonneg
  refine ⟨one_le_mul_of_one_le_of_one_le hL' hL, by positivity, fun x y => ?_, fun x y => ?_⟩
  · have h1 := hg.le_dist (f x) (f y)
    have h2 := mul_le_mul_of_nonneg_left (hf.le_dist x y) (inv_nonneg.2 (zero_le_one.trans hL'))
    have h3 : L'⁻¹ * C ≤ L' * C :=
      mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ hL').trans hL') hC
    rw [mul_sub, ← mul_assoc, ← mul_inv] at h2
    simp only [Function.comp_apply]
    linarith
  · have h1 := hg.dist_le (f x) (f y)
    have h2 := mul_le_mul_of_nonneg_left (hf.dist_le x y) (zero_le_one.trans hL')
    simp only [Function.comp_apply]
    linarith

/-- Property. The two constants of a quasi-isometric embedding may be raised. -/
theorem mono {L C L' C' : ℝ} {f : X → Y}
    (hf : IsQuasiIsometricEmbeddingWith L C f) (hL : L ≤ L') (hC : C ≤ C') :
    IsQuasiIsometricEmbeddingWith L' C' f := by
  have h1 := hf.one_le
  refine ⟨h1.trans hL, hf.nonneg.trans hC, fun x y => ?_, fun x y => ?_⟩
  · have h2 := mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le h1) hL)
      (dist_nonneg (x := x) (y := y))
    linarith [hf.le_dist x y]
  · have h2 := mul_le_mul_of_nonneg_right hL (dist_nonneg (x := x) (y := y))
    linarith [hf.dist_le x y]

/-- Example. Rounding down is a quasi-isometric embedding. -/
theorem isQuasiIsometricEmbedding_floor : IsQuasiIsometricEmbedding (fun x : ℝ => ⌊x⌋) :=
  ⟨1, 1, isQuasiIsometricEmbeddingWith_floor⟩

/-- Example. Every map between bounded spaces is a quasi-isometric embedding. -/
theorem isQuasiIsometricEmbedding_of_boundedSpace [BoundedSpace X] [BoundedSpace Y] (f : X → Y) :
    IsQuasiIsometricEmbedding f := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 (Bornology.IsBounded.all (Set.univ : Set X))
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 (Bornology.IsBounded.all (Set.univ : Set Y))
  refine ⟨1, max 0 (max C D), le_rfl, le_max_left _ _, fun x y => ?_, fun x y => ?_⟩
  · have h1 := hC (Set.mem_univ x) (Set.mem_univ y)
    have h2 := (le_max_left C D).trans (le_max_right 0 _)
    rw [inv_one, one_mul]
    linarith [dist_nonneg (x := f x) (y := f y)]
  · have h1 := hD (Set.mem_univ (f x)) (Set.mem_univ (f y))
    have h2 := (le_max_right C D).trans (le_max_right 0 _)
    linarith [dist_nonneg (x := x) (y := y)]

/-- Non-example. Neither a constant map of the line nor the map `x ↦ x²` is a quasi-isometric
embedding. -/
theorem not_isQuasiIsometricEmbedding (y : ℝ) :
    ¬ IsQuasiIsometricEmbedding (fun _ : ℝ => y) ∧
      ¬ IsQuasiIsometricEmbedding (fun x : ℝ => x ^ 2) :=
  ⟨fun ⟨L, C, h⟩ => not_isQuasiIsometricEmbeddingWith_const L C y h,
    fun ⟨L, C, h⟩ => not_isQuasiIsometricEmbeddingWith_sq L C h⟩

/-- Property. The composition of quasi-isometric embeddings is one. -/
theorem isQuasiIsometricEmbedding_comp {f : X → Y} {g : Y → Z} :
    IsQuasiIsometricEmbedding g → IsQuasiIsometricEmbedding f → IsQuasiIsometricEmbedding (g ∘ f) :=
  fun ⟨_, _, hg⟩ ⟨_, _, hf⟩ => ⟨_, _, comp hg hf⟩

/-- Comparison. A pseudo-isometry is a quasi-isometric embedding that is Lipschitz. -/
theorem isPseudoIsometry_iff {f : X → Y} : IsPseudoIsometry f ↔
    (∃ K, LipschitzWith K f) ∧ IsQuasiIsometricEmbedding f := by
  constructor
  · rintro ⟨c₁, c₂, h0, h⟩
    refine ⟨⟨⟨c₁, h0.le⟩, LipschitzWith.of_dist_le_mul fun x y => (h x y).2⟩,
      max 1 c₁, max 0 c₂, le_max_left _ _, le_max_left _ _, fun x y => ?_, fun x y => ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right (inv_anti₀ h0 (le_max_right 1 c₁))
        (dist_nonneg (x := x) (y := y))
      linarith [(h x y).1, le_max_right 0 c₂]
    · have h1 := mul_le_mul_of_nonneg_right (le_max_right 1 c₁) (dist_nonneg (x := x) (y := y))
      linarith [(h x y).2, le_max_left 0 c₂]
  · rintro ⟨⟨K, hK⟩, L, C, h⟩
    have hL := zero_lt_one.trans_le h.one_le
    refine ⟨max L K, C, hL.trans_le (le_max_left _ _), fun x y => ⟨?_, ?_⟩⟩
    · have h1 := mul_le_mul_of_nonneg_right (inv_anti₀ hL (le_max_left L K))
        (dist_nonneg (x := x) (y := y))
      linarith [h.le_dist x y]
    · exact (hK.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

/-- Comparison. A `(K, c)`-quasi-isometry is a `(K, c)`-quasi-isometric embedding. -/
theorem of_isQuasiIsometry {K c : ℝ} (hK : 1 < K) (hc : 0 < c) {f : X → Y}
    (hf : Hyperbolic.IsQuasiIsometry K c f) : IsQuasiIsometricEmbeddingWith K c f := by
  refine ⟨hK.le, hc.le, fun x y => ?_, fun x y => ?_⟩ <;> obtain rfl | h := eq_or_ne x y
  · simpa using hc.le
  · exact (hf.1.2 x y h).1
  · simpa using hc.le
  · exact (hf.1.2 x y h).2

end QuasiIsometricEmbeddingSanity

end Published.Geometry
