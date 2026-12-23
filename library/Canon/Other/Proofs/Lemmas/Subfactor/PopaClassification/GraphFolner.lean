import Canon.Other.Proofs.Subfactor.PointedGraph
import Mathlib.Algebra.BigOperators.Field

/-!
# Følner sets of a graph whose norm is the eigenvalue of a positive vector

Let `v` be a positive vector with `A v = d v` on a bipartite graph of norm `d`. The kernel
`A x y v x v y` is symmetric and has the row sums `d (v x) ^ 2`. As the norm is `d`, some finitely
supported vector nearly attains it in the quadratic form, so by the co-area inequality some finite
set keeps almost all of its flow. Its vertices of one colour are then Følner for two steps.

## Main results

* `Canon.Subfactor.PointedGraph.exists_folner`

## See more

S. Popa, *Classification of amenable subfactors of type II*, Acta Math. 172 (1994).
-/

noncomputable section

open Finset
open scoped ENNReal

namespace Canon.Subfactor

universe u

/-- The layer cake inequality: if a kernel is at most `c` times a weight on all squares over
nonempty subsets, then so is its integral of `min (p x) (p y)` against the integral of `p`. -/
theorem sum_mul_min_le {X : Type*} (U : Finset X) (W : X → X → ℝ) (m : X → ℝ) {c : ℝ}
    (h : ∀ L ⊆ U, L.Nonempty → ∑ x ∈ L, ∑ y ∈ L, W x y ≤ c * ∑ x ∈ L, m x) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) :
    ∑ x ∈ U, ∑ y ∈ U, W x y * min (p x) (p y) ≤ c * ∑ x ∈ U, m x * p x := by
  classical
  induction hn : #{x ∈ U | 0 < p x} using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    set F := U.filter fun x => 0 < p x with hF
    have hout : ∀ x ∈ U, x ∉ F → p x = 0 := fun x hx hxF =>
      le_antisymm (not_lt.1 fun h0 => hxF (mem_filter.2 ⟨hx, h0⟩)) (hp x)
    rcases F.eq_empty_or_nonempty with hF0 | hF0
    · have h0 : ∀ x ∈ U, p x = 0 := fun x hx => hout x hx (hF0 ▸ notMem_empty x)
      rw [sum_eq_zero fun x hx => sum_eq_zero fun y hy => by simp [h0 x hx, h0 y hy],
        sum_eq_zero (f := fun x => m x * p x) fun x hx => by simp [h0 x hx], mul_zero]
    · obtain ⟨x₀, hx₀, hmin⟩ := F.exists_min_image p hF0
      set a := p x₀
      set p' : X → ℝ := fun x => max (p x - a) 0 with hp'
      have ha : 0 < a := (mem_filter.1 hx₀).2
      have hlt : #{x ∈ U | 0 < p' x} < n := by
        rw [← hn]
        refine card_lt_card (ssubset_iff_of_subset ?_ |>.2 ⟨x₀, hx₀, by simp [hp', a]⟩)
        intro x hx
        simp only [mem_filter, hp', lt_max_iff, lt_irrefl, or_false] at hx
        exact mem_filter.2 ⟨hx.1, by linarith⟩
      have hmin' : ∀ x ∈ U, ∀ y ∈ U,
          min (p x) (p y) = min (p' x) (p' y) + if x ∈ F ∧ y ∈ F then a else 0 := by
        intro x hx y hy
        by_cases h1 : x ∈ F <;> by_cases h2 : y ∈ F
        · have e1 : p' x = p x - a := max_eq_left (sub_nonneg.2 (hmin x h1))
          have e2 : p' y = p y - a := max_eq_left (sub_nonneg.2 (hmin y h2))
          rw [if_pos ⟨h1, h2⟩, e1, e2, min_sub_sub_right, sub_add_cancel]
        · simp [hp', h2, hout y hy h2, ha.le, hp x]
        · simp [hp', h1, hout x hx h1, ha.le, hp y]
        · simp [hp', h1, hout x hx h1, ha.le, hout y hy h2]
      have hmass : ∀ x ∈ U, p x = p' x + if x ∈ F then a else 0 := by
        intro x hx
        by_cases h1 : x ∈ F
        · simp [hp', h1, max_eq_left (sub_nonneg.2 (hmin x h1))]
        · simp [hp', h1, hout x hx h1, ha.le]
      have hFU : F ⊆ U := filter_subset _ _
      calc ∑ x ∈ U, ∑ y ∈ U, W x y * min (p x) (p y)
          = ∑ x ∈ U, ∑ y ∈ U, W x y * min (p' x) (p' y) +
              ∑ x ∈ U, ∑ y ∈ U, W x y * if x ∈ F ∧ y ∈ F then a else 0 := by
            simp only [← sum_add_distrib, ← mul_add]
            exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [hmin' x hx y hy]
        _ ≤ c * ∑ x ∈ U, m x * p' x + c * ∑ x ∈ U, m x * if x ∈ F then a else 0 := by
            refine add_le_add (ih _ hlt p' (fun x => le_max_right _ _) rfl) ?_
            simp only [mul_ite, mul_zero, ite_and, sum_ite_irrel, sum_const_zero, ← sum_filter,
              filter_mem_eq_inter, inter_eq_right.2 hFU, ← sum_mul]
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (h F hFU hF0) ha.le
        _ = c * ∑ x ∈ U, m x * p x := by
            rw [← mul_add, ← sum_add_distrib]
            exact congrArg _ (sum_congr rfl fun x hx => by rw [hmass x hx, mul_add])

/-- If a nonnegative function almost attains the bound `d` of a symmetric kernel, then some
finite set keeps almost all of its flow. -/
theorem exists_sum_lt_sum_sum {X : Type*} (U : Finset X) (W : X → X → ℝ) (m h : X → ℝ)
    {d ε η : ℝ} (hW : ∀ x y, 0 ≤ W x y) (hsymm : ∀ x y, W x y = W y x) (hm : ∀ x, 0 ≤ m x)
    (hrow : ∀ x ∈ U, ∑ y ∈ U, W x y ≤ d * m x) (hηd : η ≤ d)
    (hε : 0 ≤ ε) (hη : 2 * d * η ≤ ε ^ 2)
    (hQ : (d - η) * ∑ x ∈ U, m x * h x ^ 2 < ∑ x ∈ U, ∑ y ∈ U, W x y * (h x * h y)) :
    ∃ L ⊆ U, L.Nonempty ∧ (d - ε) * ∑ x ∈ L, m x < ∑ x ∈ L, ∑ y ∈ L, W x y := by
  by_contra! hno
  set p : X → ℝ := fun x => h x ^ 2 with hp
  set n := ∑ x ∈ U, m x * p x
  set Amin := ∑ x ∈ U, ∑ y ∈ U, W x y * min (p x) (p y)
  set Amax := ∑ x ∈ U, ∑ y ∈ U, W x y * max (p x) (p y)
  have hA : Amin ≤ (d - ε) * n := sum_mul_min_le U W m hno p fun x => sq_nonneg _
  have hd' : ∑ x ∈ U, ∑ y ∈ U, W x y * p x ≤ d * n := by
    rw [mul_sum]
    exact sum_le_sum fun x hx => by
      rw [← sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hrow x hx) (sq_nonneg _)
  have hd'' : ∑ x ∈ U, ∑ y ∈ U, W x y * p y ≤ d * n := by
    rw [sum_comm]
    simpa only [fun x y => hsymm y x] using hd'
  have hsum : Amin + Amax ≤ 2 * d * n := by
    have : Amin + Amax = ∑ x ∈ U, ∑ y ∈ U, W x y * p x + ∑ x ∈ U, ∑ y ∈ U, W x y * p y := by
      simp only [Amin, Amax, ← sum_add_distrib, ← mul_add, min_add_max]
    linarith
  have hcs : (∑ x ∈ U, ∑ y ∈ U, W x y * (h x * h y)) ^ 2 ≤ Amin * Amax := by
    simp only [Amin, Amax, ← sum_product']
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun i _ => mul_nonneg (hW _ _) (le_min (sq_nonneg _) (sq_nonneg _)))
      (fun i _ => mul_nonneg (hW _ _) (le_max_of_le_left (sq_nonneg _))) fun i _ => le_of_eq ?_
    rw [mul_mul_mul_comm, min_mul_max, hp]
    ring
  have hA0 : 0 ≤ Amin := sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (hW x y) (le_min (sq_nonneg _) (sq_nonneg _))
  have hn : 0 ≤ n := sum_nonneg fun x _ => mul_nonneg (hm x) (sq_nonneg _)
  have h2 : ((d - η) * n) ^ 2 < (∑ x ∈ U, ∑ y ∈ U, W x y * (h x * h y)) ^ 2 :=
    pow_lt_pow_left₀ hQ (mul_nonneg (sub_nonneg.2 hηd) hn) two_ne_zero
  have h3 : 0 ≤ (d + ε) * n - Amin := by nlinarith [mul_nonneg hε hn]
  nlinarith [mul_le_mul_of_nonneg_left hsum hA0, mul_nonneg (sq_nonneg n) (sub_nonneg.2 hη),
    mul_nonneg (sub_nonneg.2 hA) h3, mul_nonneg (sq_nonneg n) (sq_nonneg η)]

namespace PointedGraph

/-- On a bipartite graph of norm at least `d` some finitely supported vector has a quadratic
form near `d` times the square of its length. -/
theorem exists_quadratic_lt (G : PointedGraph.{u}) {d η : ℝ} (hη : 0 < η) (hηd : η < d)
    (col : G.V → Bool) (hcol : ∀ x y, G.mult x y ≠ 0 → col x ≠ col y)
    (hfin : ∀ x, {y | G.mult x y ≠ 0}.Finite) (hnorm : ENNReal.ofReal d ≤ G.graphNorm) :
    ∃ (U : Finset G.V) (w : G.V → ℝ),
      (d - η) * ∑ x ∈ U, w x ^ 2 < ∑ x ∈ U, ∑ y ∈ U, (G.mult x y : ℝ) * (w x * w y) := by
  classical
  have hd : 0 < d := hη.trans hηd
  set r := d * (1 - η / (2 * d)) with hr
  have hr0 : 0 < r := mul_pos hd (by rw [sub_pos, div_lt_one (by positivity)]; linarith)
  have hrd : r < d := by
    have : 0 < η / (2 * d) := by positivity
    rw [hr]; nlinarith
  obtain ⟨f, hf⟩ := lt_iSup_iff.1 (((ENNReal.ofReal_lt_ofReal_iff hd).2 hrd).trans_le hnorm)
  obtain ⟨hf1, hf⟩ := lt_iSup_iff.1 hf
  set U : Finset G.V := f.support ∪ f.support.biUnion fun x => (hfin x).toFinset
  have hsupp : f.support ⊆ U := subset_union_left
  have hadj : ∀ z, G.adjApply f z = ∑ y ∈ U, (G.mult z y : ℝ) * f y := fun z =>
    sum_subset hsupp fun y _ hy => by simp [Finsupp.notMem_support_iff.1 hy]
  have hA : ∀ z ∉ U, G.adjApply f z = 0 := fun z hz => sum_eq_zero fun y hy => by
    have h0 : G.mult y z = 0 := by_contra fun h => hz (mem_union_right _
      (mem_biUnion.2 ⟨y, hy, (hfin y).mem_toFinset.2 h⟩))
    simp [G.mult_comm z y, h0]
  set n := ∑ x ∈ U, f x ^ 2
  set a := ∑ x ∈ U, G.adjApply f x ^ 2
  have hn1 : n ≤ 1 := le_trans (le_of_eq (sum_subset hsupp fun y _ hy => by
    simp [Finsupp.notMem_support_iff.1 hy]).symm) hf1
  rw [tsum_eq_sum (s := U) fun z hz => by simp [hA z hz],
    ← ENNReal.ofReal_sum_of_nonneg fun z _ => sq_nonneg _,
    ENNReal.ofReal_rpow_of_nonneg (sum_nonneg fun z _ => sq_nonneg _) (by norm_num),
    ← Real.sqrt_eq_rpow] at hf
  have hra : r ^ 2 < a :=
    (Real.lt_sqrt hr0.le).1 ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0.le).1 hf)
  set g : G.V → ℝ := fun x => G.adjApply f x / d
  set σ : G.V → ℝ := fun x => if col x then 1 else -1
  set q : (G.V → ℝ) → ℝ := fun w => ∑ x ∈ U, ∑ y ∈ U, (G.mult x y : ℝ) * (w x * w y) with hq
  by_contra! hno
  have hle : ∀ w : G.V → ℝ, q w ≤ (d - η) * ∑ x ∈ U, w x ^ 2 := fun w => hno U w
  have h1 := hle fun x => f x + g x
  have h2 := hle fun x => σ x * (f x - g x)
  have hflip : q (fun x => σ x * (f x - g x)) = -q fun x => f x - g x := by
    simp only [hq, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : G.mult x y = 0
    · simp [h]
    · have := hcol x y h
      simp only [σ]
      cases hx : col x <;> cases hy : col y <;> simp_all <;> ring
  have hsq : ∀ x, (σ x * (f x - g x)) ^ 2 = (f x - g x) ^ 2 := fun x => by
    simp only [σ]; split <;> ring
  have hpol : q (fun x => f x + g x) - q (fun x => f x - g x) = 4 * a / d := by
    have e : ∑ x ∈ U, ∑ y ∈ U, (G.mult x y : ℝ) * (f x * g y) =
        ∑ x ∈ U, ∑ y ∈ U, (G.mult x y : ℝ) * (g x * f y) := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [G.mult_comm y x]; ring
    have e' : ∑ x ∈ U, ∑ y ∈ U, (G.mult x y : ℝ) * (g x * f y) = a / d := by
      rw [sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_congr rfl fun y _ => show (G.mult x y : ℝ) * (g x * f y) =
        (G.mult x y : ℝ) * f y * g x by ring, ← sum_mul, ← hadj x]
      ring
    calc q (fun x => f x + g x) - q (fun x => f x - g x)
        = 2 * ∑ x ∈ U, ∑ y ∈ U, (G.mult x y : ℝ) * (f x * g y) +
          2 * ∑ x ∈ U, ∑ y ∈ U, (G.mult x y : ℝ) * (g x * f y) := by
          simp only [hq, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
      _ = _ := by rw [e, e']; ring
  have hnorms : ∑ x ∈ U, (f x + g x) ^ 2 + ∑ x ∈ U, (σ x * (f x - g x)) ^ 2 =
      2 * n + 2 * (a / d ^ 2) := by
    simp only [hsq, n, a, mul_sum, sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by simp only [g]; ring
  have h3 : 4 * a / d ≤ (d - η) * (2 * n + 2 * (a / d ^ 2)) := by
    rw [← hnorms, mul_add, ← hpol]; linarith
  have h4 : a * (d + η) ≤ (d - η) * d ^ 2 * n := by
    field_simp at h3
    nlinarith
  have h5 : (d - η) * d ^ 2 ≤ r ^ 2 * (d + η) := by
    have e : r = d - η / 2 := by rw [hr]; field_simp
    rw [e]
    nlinarith [mul_pos (mul_pos hη hη) (sub_pos.2 hηd), mul_pos hη (mul_pos hd hd)]
  nlinarith [mul_le_mul_of_nonneg_left hn1 (mul_nonneg (sub_nonneg.2 hηd.le) (sq_nonneg d)),
    mul_lt_mul_of_pos_right hra (add_pos hd hη)]

/-- Amenability of a graph as Følner's condition: if a positive vector `v` is an eigenvector for
the norm `d`, then some nonempty finite set of vertices of the colour of the base point gains
little mass `v ^ 2` from all vertices two steps away. -/
theorem exists_folner (G : PointedGraph.{u}) (v : G.V → ℝ) (d : ℝ) (hd : 0 < d)
    (col : G.V → Bool) (hcol : ∀ x y, G.mult x y ≠ 0 → col x ≠ col y) (hv : ∀ x, 0 < v x)
    (hfin : ∀ x, {y | G.mult x y ≠ 0}.Finite)
    (heig : ∀ x, ∑' y, (G.mult x y : ℝ) * v y = d * v x)
    (hnorm : G.graphNorm = ENNReal.ofReal d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K K' : Finset G.V, K.Nonempty ∧ K ⊆ K' ∧ (∀ x ∈ K', col x = col G.base) ∧
      (∀ x ∈ K, ∀ y z, G.mult x y ≠ 0 → G.mult y z ≠ 0 → z ∈ K') ∧
      ∑ x ∈ K', v x ^ 2 ≤ (1 + δ) * ∑ x ∈ K, v x ^ 2 := by
  classical
  set W : G.V → G.V → ℝ := fun x y => (G.mult x y : ℝ) * (v x * v y) with hWdef
  have hW : ∀ x y, 0 ≤ W x y := fun x y =>
    mul_nonneg (Nat.cast_nonneg _) (mul_pos (hv x) (hv y)).le
  have hsymm : ∀ x y, W x y = W y x := fun x y => by
    simp only [hWdef, G.mult_comm x y, mul_comm (v x)]
  have hrow : ∀ (S : Finset G.V) x, ∑ y ∈ S, W x y ≤ d * v x ^ 2 := fun S x => by
    have hs : Summable fun y => (G.mult x y : ℝ) * v y :=
      summable_of_ne_finset_zero (s := (hfin x).toFinset) fun y hy => by
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hy
        simp [hy]
    calc ∑ y ∈ S, W x y = v x * ∑ y ∈ S, (G.mult x y : ℝ) * v y := by
          rw [mul_sum]; exact sum_congr rfl fun y _ => by simp only [hWdef]; ring
      _ ≤ v x * (d * v x) := mul_le_mul_of_nonneg_left ((hs.sum_le_tsum S fun y _ =>
          mul_nonneg (Nat.cast_nonneg _) (hv y).le).trans_eq (heig x)) (hv x).le
      _ = _ := by ring
  -- a vertex next to a set receives from it at least its mass over `d`
  have hmass : ∀ Y Z : Finset G.V, (∀ z ∈ Z, ∃ y ∈ Y, G.mult y z ≠ 0) →
      ∑ z ∈ Z, v z ^ 2 ≤ d * ∑ y ∈ Y, ∑ z ∈ Z, W y z := fun Y Z hZ => by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun z hz => ?_
    obtain ⟨y, hy, hyz⟩ := hZ z hz
    have h1 : (1 : ℝ) ≤ G.mult y z := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hyz
    have h2 := hrow {z} y
    simp only [sum_singleton, hWdef] at h2
    have h3 : v z ≤ d * v y := by nlinarith [hv y, hv z, mul_pos (hv y) (hv z)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun y => W y z) (fun y _ => hW y z) hy) hd.le)
    simp only [hWdef]
    nlinarith [mul_le_mul_of_nonneg_left h3 (hv z).le,
      mul_le_mul_of_nonneg_left h1 (mul_pos hd (mul_pos (hv y) (hv z))).le]
  set ε := min (d / 2) (δ / (4 * d * (1 + d ^ 2)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε2 : ε ≤ d / 2 := min_le_left _ _
  set η := ε ^ 2 / (2 * d) with hη
  have hη0 : 0 < η := by positivity
  have hηd : η < d := by rw [hη, div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨U, w, hUw⟩ := G.exists_quadratic_lt hη0 hηd col hcol hfin hnorm.ge
  obtain ⟨L, -, hLne, hL⟩ := exists_sum_lt_sum_sum U W (fun x => v x ^ 2) (fun x => w x / v x)
    hW hsymm (fun x => sq_nonneg _) (fun x _ => hrow U x) hηd.le hε.le
    (le_of_eq (by rw [hη]; field_simp)) (by
      convert hUw using 1
      · congr 1
        exact sum_congr rfl fun x _ => by field_simp [(hv x).ne']
      · exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
          simp only [hWdef]; field_simp [(hv x).ne', (hv y).ne'])
  set mL := ∑ x ∈ L, v x ^ 2
  have hmL : 0 < mL := sum_pos (fun x _ => pow_pos (hv x) 2) hLne
  -- what leaves `L` from a part of it
  have hbd : ∀ S ⊆ L, ∀ O : Finset G.V, Disjoint L O →
      ∑ x ∈ S, ∑ y ∈ O, W x y ≤ ε * mL := fun S hS O hO => by
    have h1 : ∀ x ∈ L, ∑ y ∈ O, W x y ≤ d * v x ^ 2 - ∑ y ∈ L, W x y := fun x _ => by
      have := hrow (L ∪ O) x
      rw [sum_union hO] at this
      linarith
    have h2 := (sum_le_sum_of_subset_of_nonneg hS fun x _ _ =>
      sum_nonneg fun y _ => hW x y).trans (sum_le_sum h1)
    rw [sum_sub_distrib, ← mul_sum] at h2
    linarith [hL]
  set K := L.filter fun x => col x = col G.base with hK
  set Y := K.biUnion fun x => (hfin x).toFinset
  set K' := K ∪ Y.biUnion fun y => (hfin y).toFinset with hK'
  have hY : ∀ y ∈ Y, ∃ x ∈ K, G.mult x y ≠ 0 := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := mem_biUnion.1 hy
    exact ⟨x, hx, (hfin x).mem_toFinset.1 hxy⟩
  have hK'col : ∀ z ∈ K', col z = col G.base := fun z hz => by
    rcases mem_union.1 hz with hz | hz
    · exact (mem_filter.1 hz).2
    · obtain ⟨y, hy, hyz⟩ := mem_biUnion.1 hz
      obtain ⟨x, hx, hxy⟩ := hY y hy
      have h1 := hcol x y hxy
      have h2 := hcol y z ((hfin y).mem_toFinset.1 hyz)
      have h3 := (mem_filter.1 hx).2
      cases hb : col G.base <;> simp_all
  -- both colours carry comparable mass
  have hhalf : mL ≤ 4 * ∑ x ∈ K, v x ^ 2 := by
    set R := L.filter fun x => ¬ col x = col G.base
    have hsplit : ∀ x ∈ R, ∑ y ∈ L, W x y = ∑ y ∈ K, W x y := fun x hx => by
      refine (sum_subset (filter_subset _ _) fun y hy hyK => ?_).symm
      have h1 := (mem_filter.1 hx).2
      have h2 : ¬ col y = col G.base := fun h => hyK (mem_filter.2 ⟨hy, h⟩)
      have h0 : G.mult x y = 0 := by_contra fun h => hcol x y h (by
        revert h1 h2; cases col x <;> cases col y <;> cases col G.base <;> simp)
      simp [hWdef, h0]
    have h1 : ∑ x ∈ R, (d * v x ^ 2 - ∑ y ∈ L, W x y) ≤ ∑ x ∈ L, (d * v x ^ 2 - ∑ y ∈ L, W x y) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => sub_nonneg.2 (hrow L x)
    simp only [sum_sub_distrib, ← mul_sum] at h1
    rw [sum_congr rfl hsplit, sum_comm] at h1
    have h2 : ∑ y ∈ K, ∑ x ∈ R, W x y ≤ d * ∑ y ∈ K, v y ^ 2 := by
      rw [mul_sum]
      exact sum_le_sum fun y _ => (sum_congr rfl fun x _ => hsymm x y).trans_le (hrow R y)
    have h3 : mL = ∑ x ∈ K, v x ^ 2 + ∑ x ∈ R, v x ^ 2 :=
      (sum_filter_add_sum_filter_not L _ _).symm
    nlinarith [hL]
  have hKne : K.Nonempty := by
    rcases K.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty, mul_zero] at hhalf; linarith
    · exact h
  refine ⟨K, K', hKne, subset_union_left, hK'col, fun x hx y z hxy hyz => mem_union_right _
    (mem_biUnion.2 ⟨y, mem_biUnion.2 ⟨x, hx, (hfin x).mem_toFinset.2 hxy⟩,
      (hfin y).mem_toFinset.2 hyz⟩), ?_⟩
  set Z := K' \ K
  have hZL : Disjoint L Z := disjoint_right.2 fun z hz hzL =>
    (mem_sdiff.1 hz).2 (mem_filter.2 ⟨hzL, hK'col z (mem_sdiff.1 hz).1⟩)
  have hZ : ∑ z ∈ Z, v z ^ 2 ≤ d * ∑ y ∈ Y, ∑ z ∈ Z, W y z := hmass Y Z fun z hz => by
    obtain ⟨y, hy, hyz⟩ := mem_biUnion.1
      ((mem_union.1 (mem_sdiff.1 hz).1).resolve_left (mem_sdiff.1 hz).2)
    exact ⟨y, hy, (hfin y).mem_toFinset.1 hyz⟩
  have hY' : ∑ y ∈ Y.filter (· ∉ L), v y ^ 2 ≤ d * (ε * mL) :=
    (hmass K _ fun y hy => hY y (mem_filter.1 hy).1).trans (mul_le_mul_of_nonneg_left
      (hbd K (filter_subset _ _) _ (disjoint_right.2 fun y hy => (mem_filter.1 hy).2)) hd.le)
  have hYZ : ∑ y ∈ Y, ∑ z ∈ Z, W y z ≤ (1 + d ^ 2) * (ε * mL) := by
    rw [← sum_filter_add_sum_filter_not Y (· ∈ L)]
    have h1 := hbd (Y.filter (· ∈ L)) (fun y hy => (mem_filter.1 hy).2) Z hZL
    have h2 : ∑ y ∈ Y.filter (· ∉ L), ∑ z ∈ Z, W y z ≤ d * (d * (ε * mL)) :=
      (sum_le_sum fun y _ => hrow Z y).trans (by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hY' hd.le)
    linarith
  have hεδ : d * (1 + d ^ 2) * ε * 4 ≤ δ := by
    have h := min_le_right (d / 2) (δ / (4 * d * (1 + d ^ 2)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  rw [← sum_sdiff (subset_union_left : K ⊆ K')]
  change ∑ z ∈ Z, v z ^ 2 + _ ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hYZ hd.le,
    mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ d * (1 + d ^ 2) * ε),
    mul_le_mul_of_nonneg_right hεδ (sum_nonneg fun x (_ : x ∈ K) => sq_nonneg (v x))]

end PointedGraph

end Canon.Subfactor

end
