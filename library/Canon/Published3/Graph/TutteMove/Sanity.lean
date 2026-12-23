/-
Tests for the moves of the Tutte plane.
-/
import Canon.Lemmas.Graph.RankDeletionContraction
import Canon.Lemmas.Graph.TutteSum
import Canon.Published3.Graph.TutteMove
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Tests for `Published3.TutteMove`

* The moves keep the hyperbola `(x - 1) (y - 1) = q`, and exchanging the two coordinates exchanges
  the two kinds of moves.
* The coordinates as quotients of two sums.
* **Thickening**: the value of the Tutte polynomial of the thickening of a graph at a point is a
  multiple of the value for the graph at the point to which the move leads.
* Moves between rational points, and a pair of points that no move joins.
-/

namespace Published3

open Finset Graph

variable {K : Type*} [Field K]

/-- **The hyperbola**: a move keeps the product `(x - 1) (y - 1)`. -/
theorem TutteMove.mul_eq_mul {p q : K × K} (h : TutteMove p q) :
    (q.1 - 1) * (q.2 - 1) = (p.1 - 1) * (p.2 - 1) := by
  cases h with
  | thicken k a b h =>
    dsimp only
    rw [← geom_sum_mul, add_sub_cancel_left]
    field_simp
  | stretch k a b h =>
    dsimp only
    rw [← geom_sum_mul, add_sub_cancel_left]
    field_simp

/-- **Duality**: exchanging the two coordinates exchanges thickening and stretching. -/
theorem TutteMove.swap {p q : K × K} (h : TutteMove p q) : TutteMove p.swap q.swap := by
  cases h with
  | thicken k a b h => exact .stretch k b a h
  | stretch k a b h => exact .thicken k b a h

/-- The first coordinate of the `(k + 1)`-thickening as a quotient of two sums. -/
theorem TutteMove.thicken_succ (k : ℕ) (a b : K) (h : ∑ i ∈ range (k + 1), b ^ i ≠ 0) :
    TutteMove (a, b)
      ((a + ∑ i ∈ range k, b ^ (i + 1)) / ∑ i ∈ range (k + 1), b ^ i, b ^ (k + 1)) := by
  have h1 : a + ∑ i ∈ range k, b ^ (i + 1) = ∑ i ∈ range (k + 1), b ^ i + (a - 1) := by
    rw [sum_range_succ']
    ring
  rw [h1, ← one_add_div h]
  exact .thicken (k + 1) a b h

/-- The point `(2, 3)` goes to `(5 / 4, 9)` by doubling the edges, and to `(4, 5 / 3)` by dividing
them into two. -/
theorem tutteMove_two_three :
    TutteMove ((2, 3) : ℚ × ℚ) (5 / 4, 9) ∧ TutteMove ((2, 3) : ℚ × ℚ) (4, 5 / 3) := by
  have h1 := TutteMove.thicken 2 (2 : ℚ) 3 (by norm_num [sum_range_succ])
  have h2 := TutteMove.stretch 2 (2 : ℚ) 3 (by norm_num [sum_range_succ])
  norm_num [sum_range_succ] at h1 h2
  exact ⟨h1, h2⟩

/-- No move leads from `(2, 3)` to a point outside its hyperbola. -/
theorem not_tutteMove_of_ne {p : ℚ × ℚ} (h : (p.1 - 1) * (p.2 - 1) ≠ 2) : ¬ TutteMove (2, 3) p :=
  fun hp => h (hp.mul_eq_mul.trans (by norm_num))

/-! ### Thickening a graph -/

/-- The **`k`-thickening** of the multigraph `G`: each edge `e` is replaced by `k` parallel edges
`(e, i)` with the ends of `e`, or removed when `k = 0`. -/
def thickening {α β : Type*} (k : ℕ) (G : Graph α β) : Graph α (β × Fin k) where
  vertexSet := V(G)
  IsLink e := G.IsLink e.1
  isLink_symm _ _ := ⟨fun _ _ h => h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h h' := G.eq_or_eq_of_isLink_of_isLink h h'
  left_mem_of_isLink _ _ _ h := h.left_mem

/-- The sum over the nonempty subsets of a set of `k` elements. -/
theorem sum_nonempty_pow {R : Type*} [CommRing R] (k : ℕ) (y : R) :
    ∑ S : Finset (Fin k) with S.Nonempty, y ^ (S.card - 1) = ∑ i ∈ range k, (1 + y) ^ i := by
  have h := congrArg (Polynomial.aeval y) (Polynomial.geom_sum_X_comp_X_add_one_eq_sum (R := R) k)
  simp only [Polynomial.aeval_comp, map_sum, map_pow, map_add, Polynomial.aeval_X, map_one,
    map_mul, map_natCast] at h
  have h1 := sum_powerset_apply_card (fun m => if m = 0 then (0 : R) else y ^ (m - 1))
    (x := (univ : Finset (Fin k)))
  rw [powerset_univ, sum_range_succ'] at h1
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.succ_ne_zero, if_false, if_true,
    Nat.add_sub_cancel, mul_zero, add_zero] at h1
  rw [add_comm 1 y, h, ← h1, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rw [if_pos hS, if_neg (card_ne_zero.2 hS)]

/-- The sum over the sets of edges of the thickening with given image. -/
theorem sum_image_eq {β R : Type*} [Fintype β] [DecidableEq β] [CommRing R] (k : ℕ) (y : R)
    (B : Finset β) : ∑ A : Finset (β × Fin k) with A.image Prod.fst = B, y ^ (A.card - B.card) =
      (∑ i ∈ range k, (1 + y) ^ i) ^ B.card := by
  have h1 : ∏ e : β, ∑ S ∈ (if e ∈ B then ({S | S.Nonempty} : Finset (Finset (Fin k))) else {∅}),
      (if e ∈ B then y ^ (S.card - 1) else 1) = (∑ i ∈ range k, (1 + y) ^ i) ^ B.card := by
    have h2 : ∀ e : β, ∑ S ∈ (if e ∈ B then ({S | S.Nonempty} : Finset (Finset (Fin k))) else {∅}),
        (if e ∈ B then y ^ (S.card - 1) else 1) =
          if e ∈ B then ∑ i ∈ range k, (1 + y) ^ i else 1 := fun e => by
      split_ifs
      exacts [sum_nonempty_pow k y, by simp]
    simp only [h2, prod_ite_mem, univ_inter, prod_const]
  rw [← h1, prod_univ_sum]
  refine sum_bij' (fun A _ e => ({i | (e, i) ∈ A} : Finset (Fin k)))
    (fun p _ => ({x | x.2 ∈ p x.1} : Finset (β × Fin k))) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_filter_univ] at hA
    refine Fintype.mem_piFinset.2 fun e => ?_
    have h3 : ({i | (e, i) ∈ A} : Finset (Fin k)).Nonempty ↔ e ∈ B := by
      rw [← hA, filter_nonempty_iff]
      simp
    split_ifs with he
    · exact (mem_filter_univ _).2 (h3.2 he)
    · exact mem_singleton.2 (not_nonempty_iff_eq_empty.1 fun h => he (h3.1 h))
  · intro p hp
    rw [mem_filter_univ]
    ext e
    have h3 := Fintype.mem_piFinset.1 hp e
    have h4 : (p e).Nonempty ↔ e ∈ B := by
      split_ifs at h3 with he
      · simpa [he] using h3
      · simp [he, mem_singleton.1 h3]
    rw [← h4]
    simp [Finset.Nonempty]
  · intro A hA
    ext x
    simp
  · intro p hp
    ext e i
    simp
  · intro A hA
    rw [mem_filter_univ] at hA
    rw [prod_ite_mem, univ_inter, prod_pow_eq_pow_sum, card_eq_sum_card_image Prod.fst A, hA,
      card_eq_sum_ones B, ← sum_tsub_distrib]
    · congr 1
      refine sum_congr rfl fun e _ => congrArg (· - 1) ?_
      refine card_nbij' Prod.snd (fun i => (e, i)) ?_ (by simp [Set.MapsTo]) ?_
        (by simp [Set.RightInvOn, Set.LeftInvOn])
      all_goals
        rintro ⟨_, i⟩ h
        obtain ⟨hi, rfl⟩ := mem_filter.1 (mem_coe.1 h)
      exacts [(mem_filter_univ _).2 hi, rfl]
    · intro e he
      rw [← hA, mem_image] at he
      obtain ⟨a, ha, rfl⟩ := he
      exact card_pos.2 ⟨a, by simp [ha]⟩

/-- The rank of a set of edges of the thickening is the rank of its image. -/
theorem rank_thickening {α β : Type*} (k : ℕ) (G : Graph α β) (A : Set (β × Fin k)) :
    (thickening k G).rank A = G.rank (Prod.fst '' A) := by
  have h : ∀ u v : V(G), (∃ e ∈ A, G.IsLink e.1 u v) ↔ ∃ e ∈ Prod.fst '' A, G.IsLink e u v := by
    simp
  unfold Graph.rank
  simp only [← h]
  rfl

/-- **Thickening**: the value at `(a, b)` of the Tutte polynomial of the thickening is a multiple of
the value of the Tutte polynomial at the point to which the move leads. -/
theorem aeval_tuttePolynomial_thickening {α β : Type*} [Fintype β] (G : Graph α β)
    (hV : V(G).Finite) (hE : E(G) = Set.univ) (k : ℕ) (a b : K) (h : ∑ i ∈ range k, b ^ i ≠ 0) :
    MvPolynomial.aeval ![a, b] (thickening k G).tuttePolynomialB =
      (∑ i ∈ range k, b ^ i) ^ G.rank Set.univ *
        MvPolynomial.aeval ![1 + (a - 1) / ∑ i ∈ range k, b ^ i, b ^ k] G.tuttePolynomialB := by
  classical
  have hk : Nonempty (Fin k) := by
    rcases k with - | k
    exacts [absurd (sum_range_zero _) h, inferInstance]
  have hE' : E(thickening k G) = Set.univ :=
    Set.eq_univ_of_forall fun e => exists_isLink_of_mem_edgeSet (hE ▸ Set.mem_univ e.1)
  have hr : (thickening k G).rank Set.univ = G.rank Set.univ := by
    rw [rank_thickening, Set.image_univ, Prod.fst_surjective.range_eq]
  have hB : ∀ B : Finset β, G.rank (B : Set β) ≤ B.card := fun B => by
    have := G.rank_le_ncard_edgeSet_inter hV (hE ▸ Set.finite_univ) (B : Set β)
    rwa [hE, Set.univ_inter, Set.ncard_coe_finset] at this
  rw [tuttePolynomial_eq_sum_univ G hV hE, tuttePolynomial_eq_sum_univ (thickening k G) hV hE',
    ← sum_fiberwise univ (fun A => A.image Prod.fst), map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun B _ => ?_
  have hA : ∀ A : Finset (β × Fin k), A.image Prod.fst = B →
      MvPolynomial.aeval ![a, b] ((MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^
        ((thickening k G).rank Set.univ - (thickening k G).rank (A : Set (β × Fin k))) *
          (MvPolynomial.X 1 - 1) ^ (thickening k G).nullity (A : Set (β × Fin k))) =
        (a - 1) ^ (G.rank Set.univ - G.rank (B : Set β)) * (b - 1) ^ (B.card - G.rank (B : Set β)) *
          (b - 1) ^ (A.card - B.card) := by
    rintro A rfl
    have hcard := card_image_le (s := A) (f := Prod.fst)
    have hA := hB (A.image Prod.fst)
    rw [coe_image] at hA
    simp only [Graph.nullity, hr, hE', rank_thickening, Set.univ_inter, Set.ncard_coe_finset,
      map_mul, map_pow, map_sub, MvPolynomial.aeval_X, map_one, Matrix.cons_val_zero,
      Matrix.cons_val_one,
      coe_image]
    rw [mul_assoc, ← pow_add]
    congr 2
    omega
  rw [map_sum, sum_congr rfl fun A hA' => hA A (mem_filter.1 hA').2, ← mul_sum, sum_image_eq,
    add_sub_cancel]
  simp only [Graph.nullity, hE, Set.univ_inter, Set.ncard_coe_finset, map_mul,
      map_pow, map_sub, MvPolynomial.aeval_X, map_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_sub_cancel_left, div_pow, ← geom_sum_mul, mul_pow]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le
    (G.rank_le_rank_of_subset hV (Set.subset_univ (B : Set β)))
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (hB B)
  rw [hm, hn, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, pow_add, pow_add]
  field_simp

end Published3
