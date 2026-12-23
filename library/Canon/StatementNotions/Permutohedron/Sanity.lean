/-
Tests for permutohedra.
-/
import Canon.Lemmas.StatementNotions.FlowCategory.Compact
import Canon.Lemmas.StatementNotions.FlowCategory.Facets
import Canon.StatementNotions.Permutohedron
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.Group.Int.Sum
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Tests for permutohedra

The permutohedron on all coordinates is the convex hull of the points whose coordinates are the
numbers `1, …, n` in some order. In small dimensions it is a point, a segment and a hexagon. Its
facets are products of permutohedra, one for every proper non-empty set of coordinates, and every
vertex lies in exactly one facet for each number of coordinates.
-/

namespace StatementNotions.PermutohedronSanity

open Finset

/-- The sum of the numbers `1, …, k` is at most the sum of `k` different positive integers. -/
theorem triangle_le_sum (s : Finset ℤ) (h : ∀ x ∈ s, 1 ≤ x) :
    (s.card * (s.card + 1) / 2 : ℝ) ≤ ((∑ x ∈ s, x : ℤ) : ℝ) := by
  have h₁ := sum_range_le_sum h
  have h₂ : ((∑ n ∈ range s.card, (1 + n : ℤ) : ℤ) : ℝ) = s.card * (s.card + 1) / 2 := by
    generalize s.card = k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Int.cast_add, ih]
      push_cast
      ring
  rw [← h₂]
  exact_mod_cast h₁

/-- The point whose coordinates are `1, …, n` in the order of a permutation. -/
def vertex {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  (σ.symm i : ℕ) + 1

/-- The points whose coordinates are `1, …, n` in some order lie in the permutohedron. -/
theorem vertex_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    vertex σ ∈ permutohedron (univ : Finset (Fin n)) := by
  refine ⟨fun i hi => absurd (mem_univ i) hi, ?_, fun T _ => ?_⟩
  · unfold vertex
    rw [Equiv.sum_comp σ.symm (fun i : Fin n => ((i : ℕ) : ℝ) + 1), card_univ, Fintype.card_fin,
      Fin.sum_univ_eq_sum_range (fun i => (i : ℝ) + 1)]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih (Equiv.refl _)]
      push_cast
      ring
  · have h := triangle_le_sum (T.image fun i => ((σ.symm i : ℕ) : ℤ) + 1) (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      omega)
    have hinj : Function.Injective fun i => ((σ.symm i : ℕ) : ℤ) + 1 := fun i j e =>
      σ.symm.injective (Fin.ext (by simpa using e))
    rw [card_image_of_injective _ hinj, sum_image fun i _ j _ e => hinj e] at h
    refine h.trans (le_of_eq ?_)
    push_cast
    rfl

/-- Summation by parts: if the partial sums of `g` are not negative and the total is zero, then the
sum of the products with the terms of an antitone sequence is not negative. -/
theorem sum_mul_nonneg_of_antitone {n : ℕ} {f g : ℕ → ℝ} (hf : ∀ i, i + 1 < n → f (i + 1) ≤ f i)
    (hg : ∀ k ≤ n, 0 ≤ ∑ i ∈ range k, g i) (h : ∑ i ∈ range n, g i = 0) :
    0 ≤ ∑ i ∈ range n, f i * g i := by
  have h₁ := sum_range_by_parts f g n
  simp only [smul_eq_mul, h, mul_zero, zero_sub] at h₁
  rw [h₁, ← sum_neg_distrib]
  refine sum_nonneg fun i hi => ?_
  have hi' : i + 1 < n := by
    have := mem_range.mp hi
    omega
  rw [← neg_mul]
  exact mul_nonneg (by linarith [hf i hi']) (hg (i + 1) hi'.le)

/-- The sum of the first `k` terms of a sequence, as a sum over part of `Fin n`. -/
theorem sum_lt {n k : ℕ} (hk : k ≤ n) (g : ℕ → ℝ) :
    ∑ j ∈ {j : Fin n | (j : ℕ) < k}, g j = ∑ j ∈ range k, g j := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun j => if j < k then g j else 0), ← sum_filter]
  refine sum_congr (ext fun j => ?_) fun _ _ => rfl
  rw [mem_filter, mem_range, mem_range]
  omega

/-- The sum of the numbers `1, …, k`. -/
theorem sum_range_add_one (k : ℕ) : ∑ j ∈ range k, ((j : ℝ) + 1) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- Summation by parts for families on `Fin n`. -/
theorem sum_mul_nonneg {n : ℕ} {c a : Fin n → ℝ} (hc : Antitone c)
    (ha : ∀ k ≤ n, 0 ≤ ∑ j ∈ {j : Fin n | (j : ℕ) < k}, a j) (h : ∑ j, a j = 0) :
    0 ≤ ∑ j, c j * a j := by
  let f (j : ℕ) : ℝ := if h : j < n then c ⟨j, h⟩ else 0
  let g (j : ℕ) : ℝ := if h : j < n then a ⟨j, h⟩ else 0
  have hf (j : Fin n) : f j = c j := dif_pos j.2
  have hg (j : Fin n) : g j = a j := dif_pos j.2
  have h₁ : ∑ j, c j * a j = ∑ j ∈ range n, f j * g j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => f j * g j)]
    exact sum_congr rfl fun j _ => by rw [hf, hg]
  rw [h₁]
  refine sum_mul_nonneg_of_antitone (fun i hi => ?_) (fun k hk => ?_) ?_
  · exact (hf ⟨i + 1, hi⟩).trans_le ((hc (Fin.mk_le_mk.mpr (Nat.le_succ i))).trans_eq
      (hf ⟨i, by omega⟩).symm)
  · rw [← sum_lt hk, sum_congr rfl fun j _ => hg j]
    exact ha k hk
  · rw [← Fin.sum_univ_eq_sum_range, sum_congr rfl fun j _ => hg j, h]

/-- **The permutohedron is the convex hull of the `n!` points whose coordinates are the numbers
`1, …, n` in some order.** -/
theorem permutohedron_univ_eq_convexHull (n : ℕ) :
    permutohedron (univ : Finset (Fin n)) = convexHull ℝ (Set.range vertex) := by
  refine Set.Subset.antisymm (fun x hx => ?_)
    (convexHull_min (Set.range_subset_iff.mpr vertex_mem) (convex_permutohedron _))
  by_contra hx'
  obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((Set.finite_range (vertex (n := n))).isClosed_convexHull ℝ) hx'
  have hf (y : Fin n → ℝ) : f y = ∑ i, f (Pi.single i 1) * y i := by
    conv_lhs => rw [← univ_sum_single y]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    have : (Pi.single i (y i) : Fin n → ℝ) = y i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  let τ : Equiv.Perm (Fin n) := Tuple.sort fun i => -f (Pi.single i 1)
  have hτ : Antitone fun j => f (Pi.single (τ j) 1) := fun i j hij =>
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -f (Pi.single i 1)) hij)
  have hv (j : Fin n) : vertex τ (τ j) = (j : ℕ) + 1 := by
    rw [vertex, Equiv.symm_apply_apply]
  have key : 0 ≤ ∑ j, f (Pi.single (τ j) 1) * (x (τ j) - vertex τ (τ j)) := by
    refine sum_mul_nonneg hτ (fun k hk => ?_) ?_
    · have h₁ := hx.2.2 _ (subset_univ
        (({j : Fin n | (j : ℕ) < k} : Finset (Fin n)).map τ.toEmbedding))
      have h₂ : (({j : Fin n | (j : ℕ) < k} : Finset (Fin n)).card : ℝ) = k := by
        rw [card_eq_sum_ones, Nat.cast_sum, sum_lt hk (fun _ => ((1 : ℕ) : ℝ))]
        simp
      rw [sum_map, card_map, h₂] at h₁
      rw [sum_sub_distrib, sub_nonneg, sum_congr rfl fun j _ => hv j,
        sum_lt hk (fun j => (j : ℝ) + 1), sum_range_add_one]
      exact h₁
    · rw [sum_sub_distrib, Equiv.sum_comp τ, Equiv.sum_comp τ, hx.2.1, (vertex_mem τ).2.1, sub_self]
  have h₁ : u < f (vertex τ) := hu _ (subset_convexHull ℝ _ ⟨τ, rfl⟩)
  have h₂ : f x - f (vertex τ) = ∑ j, f (Pi.single (τ j) 1) * (x (τ j) - vertex τ (τ j)) := by
    rw [hf x, hf (vertex τ), ← sum_sub_distrib, ← Equiv.sum_comp τ]
    exact sum_congr rfl fun i _ => (mul_sub _ _ _).symm
  linarith

/-- The permutohedron on one coordinate is a point. -/
theorem permutohedron_singleton {ι : Type*} [DecidableEq ι] (i : ι) :
    permutohedron {i} = {(Pi.single i 1 : ι → ℝ)} := by
  ext x
  constructor
  · rintro ⟨h₀, h₁, -⟩
    rw [sum_singleton, card_singleton] at h₁
    funext j
    by_cases hj : j = i
    · subst hj
      rw [h₁, Pi.single_eq_same]
      norm_num
    · rw [h₀ j (by rwa [mem_singleton]), Pi.single_eq_of_ne hj]
  · rintro rfl
    refine ⟨fun j hj => Pi.single_eq_of_ne (by rwa [mem_singleton] at hj) _, ?_, fun T hT => ?_⟩
    · rw [sum_singleton, Pi.single_eq_same, card_singleton]
      norm_num
    · rcases subset_singleton_iff.mp hT with rfl | rfl
      · simp
      · rw [sum_singleton, Pi.single_eq_same, card_singleton]
        norm_num

/-- The permutohedron on two coordinates is the segment from `(1, 2)` to `(2, 1)`. -/
theorem permutohedron_fin_two : permutohedron (univ : Finset (Fin 2)) =
    segment ℝ ![(1 : ℝ), 2] ![2, 1] := by
  refine Set.Subset.antisymm (fun x hx => ?_) ((convex_permutohedron _).segment_subset ?_ ?_)
  · have h := hx.2.1
    have h₀ := hx.2.2 {0} (subset_univ _)
    have h₁ := hx.2.2 {1} (subset_univ _)
    rw [card_univ, Fintype.card_fin, Fin.sum_univ_two] at h
    rw [card_singleton, sum_singleton] at h₀ h₁
    norm_num at h h₀ h₁
    refine ⟨2 - x 0, x 0 - 1, by linarith, by linarith, by ring, funext fun i => ?_⟩
    fin_cases i
    · simp
      ring
    · simp
      linarith
  · convert vertex_mem (Equiv.refl (Fin 2)) using 1
    funext i
    fin_cases i <;> norm_num [vertex]
  · convert vertex_mem (Equiv.swap (0 : Fin 2) 1) using 1
    funext i
    fin_cases i <;> norm_num [vertex]

/-- A point of the plane `x + y + z = 6` with coordinates that are at least `1` lies outside the
hexagon if two coordinates add up to less than `3`. -/
theorem notMem_permutohedron_fin_three :
    (![1, 1, 4] : Fin 3 → ℝ) ∉ permutohedron (univ : Finset (Fin 3)) := by
  intro h
  have := h.2.2 {0, 1} (subset_univ _)
  rw [card_pair (by decide), sum_pair (by decide)] at this
  norm_num at this

/-- **The facets of the permutohedron** are products: the part of the permutohedron on `S` where the
coordinates in a subset `T` add up to `1 + 2 + ⋯ + |T|` consists of the points whose coordinates in
`T` form a point of the permutohedron on `T` and whose other coordinates, lowered by the number of
elements of `T`, form a point of the permutohedron on the rest of `S`. -/
theorem mem_facet_iff {ι : Type*} [DecidableEq ι] {S T : Finset ι} (hT : T ⊆ S) (x : ι → ℝ) :
    (x ∈ permutohedron S ∧ ∑ i ∈ T, x i = T.card * (T.card + 1) / 2) ↔
      (∀ i ∉ S, x i = 0) ∧ (fun i => if i ∈ T then x i else 0) ∈ permutohedron T ∧
        (fun i => if i ∈ S \ T then x i - T.card else 0) ∈ permutohedron (S \ T) := by
  have hd : Disjoint (S \ T) T := sdiff_disjoint
  have hS : S \ T ∪ T = S := sdiff_union_of_subset hT
  have h := mem_permutohedron_union_iff (x := x) hd
  rw [hS] at h
  constructor
  · intro hx
    refine ⟨hx.1.1, ?_⟩
    obtain ⟨p, hp, q, hq, rfl⟩ := h.mp hx
    constructor
    · convert hq using 1
      funext i
      by_cases hi : i ∈ T
      · rw [if_pos hi]
        exact if_neg fun hi' => (mem_sdiff.mp hi').2 hi
      · rw [if_neg hi, hq.1 i hi]
    · convert hp using 1
      funext i
      by_cases hi : i ∈ S \ T
      · rw [if_pos hi, glue, if_pos hi, add_sub_cancel_right]
      · rw [if_neg hi, hp.1 i hi]
  · rintro ⟨h₀, hq, hp⟩
    refine h.mpr ⟨_, hp, _, hq, funext fun i => ?_⟩
    unfold glue
    beta_reduce
    by_cases hi : i ∈ S \ T
    · rw [if_pos hi, if_pos hi, sub_add_cancel]
    · rw [if_neg hi]
      by_cases hi' : i ∈ T
      · rw [if_pos hi']
      · rw [if_neg hi', h₀ i fun hi'' => hi (mem_sdiff.mpr ⟨hi'', hi'⟩)]

/-- Facets of two different sets of coordinates with the same number of elements are disjoint. -/
theorem facet_disjoint {ι : Type*} [DecidableEq ι] {S T U : Finset ι} (hT : T ⊆ S) (hU : U ⊆ S)
    (h : T.card = U.card) (hne : T ≠ U) :
    Disjoint {x ∈ permutohedron S | ∑ i ∈ T, x i = T.card * (T.card + 1) / 2}
      {x ∈ permutohedron S | ∑ i ∈ U, x i = U.card * (U.card + 1) / 2} :=
  Set.disjoint_left.mpr fun _ hx hx' => hne (eq_of_mem_facets hx.1 hT hU h hx.2 hx'.2)

/-- **The permutohedron is simple**: the vertex `v_σ` lies in the facets of the sets
`{σ(1), …, σ(k)}` and in no others. -/
theorem vertex_mem_facet_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)) :
    ∑ i ∈ T, vertex σ i = T.card * (T.card + 1) / 2 ↔
      T = ({j : Fin n | (j : ℕ) < T.card} : Finset (Fin n)).map σ.toEmbedding := by
  have hT : T.card ≤ n := (card_le_univ T).trans_eq (Fintype.card_fin n)
  let U (k : ℕ) : Finset (Fin n) := ({j : Fin n | (j : ℕ) < k} : Finset (Fin n)).map σ.toEmbedding
  have hU : (U T.card).card = T.card := by
    rw [card_map, card_eq_sum_ones, ← Nat.cast_inj (R := ℝ), Nat.cast_sum,
      sum_lt hT fun _ => ((1 : ℕ) : ℝ)]
    simp
  have hsum : ∑ i ∈ U T.card, vertex σ i = T.card * (T.card + 1) / 2 := by
    rw [sum_map, ← sum_range_add_one, ← sum_lt hT fun j => (j : ℝ) + 1]
    exact sum_congr rfl fun j _ => congrArg (fun i : Fin n => ((i : ℕ) : ℝ) + 1)
      (σ.symm_apply_apply j)
  refine ⟨fun h => eq_of_mem_facets (vertex_mem σ) (subset_univ _) (subset_univ _) hU.symm h
    (by rw [hU]; exact hsum), fun h => ?_⟩
  conv_lhs => rw [h]
  exact hsum

end StatementNotions.PermutohedronSanity
