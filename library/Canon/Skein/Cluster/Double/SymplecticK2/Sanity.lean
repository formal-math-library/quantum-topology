import Canon.Lemmas.Cluster.CoordinateDegree
import Canon.Skein.Cluster.Double.Basic
import Canon.Skein.Cluster.Double.K2Class.Sanity
import Canon.Skein.Cluster.Double.SymplecticK2

/-!
# Tests for the element `W` of the symplectic double of a feed

* The degree forms `a ∧ b ↦ v(a) v'(b) - v'(a) v(b)` on the exterior square, built from the
  degrees in the single variables `B_i` and `X_i`, recover the feed from the element: the form of
  `(B_i, B_j)`, `i ≠ j`, takes the value `-ε̃_ij` on it, the form of `(B_i, X_j)` the value `-d_i`
  for `i = j` and `0` otherwise, and the forms of `(X_i, X_j)` vanish on it.
* So the element determines `ε̃` and `d`, and it has infinite order when some `d_i` is not zero.
* Twice the element is `-∑ ε̃_ij · (B_i ∧ B_j) - 2 ∑ d_i · (B_i ∧ X_i)`, the first sum over all
  ordered pairs, and the element is given by the positive parts of the `ε̃_ij`.
* The elements of the feeds of types `A₁`, `A₂` and `B₂`.
* The homomorphism `d log ∧ d log` to the Kähler 2-forms of the field of rational functions
  carries the element to `-(1/2) ∑ ε̃_ij d log B_i ∧ d log B_j - ∑ d_i d log B_i ∧ d log X_i`.
-/

namespace ClusterAlgebra.FeedDoubleK2ElementSanity

open MvPolynomial TensorProduct

section General

variable {I : Type*} [DecidableEq I]

/-- The value of the degree form of the variables `(u, v)` on a wedge of two coordinates. -/
theorem wedgeDegree_coordinates (u v a b : I ⊕ I) :
    wedgeDegree u v (exteriorPower.ιMulti ℤ 2 ![torusCoordinate a, torusCoordinate b]) =
      (if a = u then 1 else 0) * (if b = v then 1 else 0) -
        (if a = v then 1 else 0) * (if b = u then 1 else 0) := by
  rw [wedgeDegree_ιMulti, FeedK2ClassSanity.coordinateDegree_torusCoordinate,
    FeedK2ClassSanity.coordinateDegree_torusCoordinate,
    FeedK2ClassSanity.coordinateDegree_torusCoordinate,
    FeedK2ClassSanity.coordinateDegree_torusCoordinate]

/-- The value of a degree form on the term of the pair `(a, b)`. -/
theorem wedgeDegree_feedDoubleK2Term (ε : Matrix I I ℤ) (d : I → ℤ) (u v : I ⊕ I) (a b : I) :
    wedgeDegree u v (feedDoubleK2Term ε d a b) =
      (d a * ε a b) * ((if Sum.inl a = u then 1 else 0) * (if Sum.inl b = v then 1 else 0) -
        (if Sum.inl a = v then 1 else 0) * (if Sum.inl b = u then 1 else 0)) := by
  rw [feedDoubleK2Term, map_smul, wedgeDegree_coordinates, smul_eq_mul]

omit [DecidableEq I] in
/-- The term of a pair `(i, i)` vanishes. -/
theorem feedDoubleK2Term_self (ε : Matrix I I ℤ) (d : I → ℤ) (i : I) :
    feedDoubleK2Term ε d i i = 0 := by
  rw [feedDoubleK2Term, AlternatingMap.map_eq_zero_of_eq _ _ (i := (0 : Fin 2)) (j := 1) rfl
    (by decide), smul_zero]

variable [Fintype I]

/-- The element recovers the matrix `ε̃`: the degree form of `(B_i, B_j)`, `i ≠ j`, takes the
value `-ε̃_ij = -d_i ε_ij` on it. -/
theorem wedgeDegree_inl_inl_feedDoubleK2Element (ε : Matrix I I ℤ) (d : I → ℤ)
    (skew : ∀ i j, d j * ε j i = -(d i * ε i j)) {i j : I} (hij : i ≠ j) :
    wedgeDegree (Sum.inl i) (Sum.inl j) (feedDoubleK2Element ε d skew) = -(d i * ε i j) := by
  have h2 : ∀ a : I, wedgeDegree (Sum.inl i : I ⊕ I) (Sum.inl j) (d a • exteriorPower.ιMulti ℤ 2
      ![torusCoordinate (Sum.inl a), torusCoordinate (Sum.inr a)]) = 0 := by
    intro a
    rw [map_smul, wedgeDegree_coordinates]
    simp
  rw [feedDoubleK2Element, map_sub, map_neg, map_sum, map_sum,
    Finset.sum_eq_zero (fun a _ => h2 a), sub_zero, Finset.sum_eq_single s(i, j)]
  · rw [Sym2.lift_mk, wedgeDegree_feedDoubleK2Term, if_pos rfl, if_pos rfl,
      if_neg (fun h => hij (Sum.inl_injective h)), if_neg (fun h => hij (Sum.inl_injective h).symm)]
    ring
  · intro s _ hs
    induction s using Sym2.ind with
    | _ a b =>
      rw [Sym2.lift_mk, wedgeDegree_feedDoubleK2Term]
      have h1 : ¬ (a = i ∧ b = j) := fun h => hs (by rw [h.1, h.2])
      have h2 : ¬ (a = j ∧ b = i) := fun h => hs (by rw [h.1, h.2, Sym2.eq_swap])
      have e1 : (if (Sum.inl a : I ⊕ I) = Sum.inl i then (1 : ℤ) else 0) *
          (if (Sum.inl b : I ⊕ I) = Sum.inl j then 1 else 0) = 0 := by
        by_cases ha : a = i
        · rw [if_neg (fun hb => h1 ⟨ha, Sum.inl_injective hb⟩), mul_zero]
        · rw [if_neg (fun h => ha (Sum.inl_injective h)), zero_mul]
      have e2 : (if (Sum.inl a : I ⊕ I) = Sum.inl j then (1 : ℤ) else 0) *
          (if (Sum.inl b : I ⊕ I) = Sum.inl i then 1 else 0) = 0 := by
        by_cases ha : a = j
        · rw [if_neg (fun hb => h2 ⟨ha, Sum.inl_injective hb⟩), mul_zero]
        · rw [if_neg (fun h => ha (Sum.inl_injective h)), zero_mul]
      rw [e1, e2, sub_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hij⟩) h

/-- The element recovers the multipliers `d`: the degree form of `(B_i, X_j)` takes the value
`-d_i` on it when `i = j`, and `0` otherwise. -/
theorem wedgeDegree_inl_inr_feedDoubleK2Element (ε : Matrix I I ℤ) (d : I → ℤ)
    (skew : ∀ i j, d j * ε j i = -(d i * ε i j)) (i j : I) :
    wedgeDegree (Sum.inl i) (Sum.inr j) (feedDoubleK2Element ε d skew) =
      if i = j then -d i else 0 := by
  have h1 : ∀ s : Sym2 I, wedgeDegree (Sum.inl i : I ⊕ I) (Sum.inr j)
      (Sym2.lift ⟨feedDoubleK2Term ε d, feedDoubleK2Term_comm skew⟩ s) = 0 := by
    intro s
    induction s using Sym2.ind with
    | _ a b =>
      rw [Sym2.lift_mk, wedgeDegree_feedDoubleK2Term]
      simp
  have h2 : ∀ a : I, wedgeDegree (Sum.inl i : I ⊕ I) (Sum.inr j) (d a •
      exteriorPower.ιMulti ℤ 2 ![torusCoordinate (Sum.inl a), torusCoordinate (Sum.inr a)]) =
        if a = i ∧ a = j then d a else 0 := by
    intro a
    rw [map_smul, wedgeDegree_coordinates]
    by_cases hi : a = i <;> by_cases hj : a = j <;> simp [hi, hj]
  rw [feedDoubleK2Element, map_sub, map_neg, map_sum, map_sum,
    Finset.sum_eq_zero (fun s _ => h1 s), neg_zero, zero_sub,
    Finset.sum_congr rfl (fun a _ => h2 a)]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Finset.sum_eq_single i]
    · rw [if_pos ⟨rfl, rfl⟩]
    · intro a _ ha
      rw [if_neg (fun h => ha h.1)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hij, Finset.sum_eq_zero, neg_zero]
    intro a _
    rw [if_neg (fun h => hij (h.1.symm.trans h.2))]

/-- The degree forms of the pairs `(X_i, X_j)` vanish on the element: no wedge of two of the
coordinates `X` occurs in it. -/
theorem wedgeDegree_inr_inr_feedDoubleK2Element (ε : Matrix I I ℤ) (d : I → ℤ)
    (skew : ∀ i j, d j * ε j i = -(d i * ε i j)) (i j : I) :
    wedgeDegree (Sum.inr i) (Sum.inr j) (feedDoubleK2Element ε d skew) = 0 := by
  have h1 : ∀ s : Sym2 I, wedgeDegree (Sum.inr i : I ⊕ I) (Sum.inr j)
      (Sym2.lift ⟨feedDoubleK2Term ε d, feedDoubleK2Term_comm skew⟩ s) = 0 := by
    intro s
    induction s using Sym2.ind with
    | _ a b =>
      rw [Sym2.lift_mk, wedgeDegree_feedDoubleK2Term]
      simp
  have h2 : ∀ a : I, wedgeDegree (Sum.inr i : I ⊕ I) (Sum.inr j) (d a • exteriorPower.ιMulti ℤ 2
      ![torusCoordinate (Sum.inl a), torusCoordinate (Sum.inr a)]) = 0 := by
    intro a
    rw [map_smul, wedgeDegree_coordinates]
    simp
  rw [feedDoubleK2Element, map_sub, map_neg, map_sum, map_sum,
    Finset.sum_eq_zero (fun s _ => h1 s), Finset.sum_eq_zero (fun a _ => h2 a), neg_zero,
    sub_zero]

/-- The element determines the multipliers `d` and the skew-symmetric matrix `ε̃` of the feed. -/
theorem feedDoubleK2Element_injective (ε ε' : Matrix I I ℤ) (d d' : I → ℤ)
    (skew : ∀ i j, d j * ε j i = -(d i * ε i j)) (skew' : ∀ i j, d' j * ε' j i = -(d' i * ε' i j))
    (h : feedDoubleK2Element ε d skew = feedDoubleK2Element ε' d' skew') :
    d = d' ∧ ∀ i j, d i * ε i j = d' i * ε' i j := by
  refine ⟨funext fun i => ?_, fun i j => ?_⟩
  · have h1 := congrArg (wedgeDegree (Sum.inl i : I ⊕ I) (Sum.inr i)) h
    rw [wedgeDegree_inl_inr_feedDoubleK2Element, wedgeDegree_inl_inr_feedDoubleK2Element,
      if_pos rfl, if_pos rfl] at h1
    exact neg_injective h1
  · by_cases hij : i = j
    · subst hij
      have h1 := skew i i
      have h2 := skew' i i
      omega
    · have h1 := congrArg (wedgeDegree (Sum.inl i : I ⊕ I) (Sum.inl j)) h
      rw [wedgeDegree_inl_inl_feedDoubleK2Element ε d skew hij,
        wedgeDegree_inl_inl_feedDoubleK2Element ε' d' skew' hij] at h1
      exact neg_injective h1

/-- The element has infinite order as soon as one multiplier `d_i` is not zero; for a feed all
the `d_i` are positive. -/
theorem zsmul_feedDoubleK2Element_ne_zero (ε : Matrix I I ℤ) (d : I → ℤ)
    (skew : ∀ i j, d j * ε j i = -(d i * ε i j)) {i : I} (hd : d i ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    n • feedDoubleK2Element ε d skew ≠ 0 := by
  intro h
  have h1 := congrArg (wedgeDegree (Sum.inl i : I ⊕ I) (Sum.inr i)) h
  rw [map_smul, wedgeDegree_inl_inr_feedDoubleK2Element, if_pos rfl, map_zero, smul_eq_mul,
    mul_neg, neg_eq_zero] at h1
  exact (mul_ne_zero hn hd) h1

/-- Twice the element is `-∑ ε̃_ij · (B_i ∧ B_j) - 2 ∑ d_i · (B_i ∧ X_i)` with the first sum over
all ordered pairs `(i, j)`: the element stands for the source's expression with the factor
`1/2`. -/
theorem two_nsmul_feedDoubleK2Element (ε : Matrix I I ℤ) (d : I → ℤ)
    (skew : ∀ i j, d j * ε j i = -(d i * ε i j)) :
    2 • feedDoubleK2Element ε d skew = -(∑ i, ∑ j, feedDoubleK2Term ε d i j) -
      2 • ∑ i, d i • exteriorPower.ιMulti ℤ 2
        ![torusCoordinate (Sum.inl i), torusCoordinate (Sum.inr i)] := by
  have key : ∑ i, ∑ j, feedDoubleK2Term ε d i j =
      2 • ∑ s ∈ Finset.univ.filter (fun s : Sym2 I => ¬ s.IsDiag),
        Sym2.lift ⟨feedDoubleK2Term ε d, feedDoubleK2Term_comm skew⟩ s := by
    rw [FeedK2ClassSanity.sum_sum_eq_sum_sym2 (feedDoubleK2Term ε d)
      (fun s => 2 • Sym2.lift ⟨feedDoubleK2Term ε d, feedDoubleK2Term_comm skew⟩ s)
      (fun i j _ => by rw [Sym2.lift_mk, ← feedDoubleK2Term_comm skew i j, two_smul]),
      Finset.sum_eq_zero (fun i _ => feedDoubleK2Term_self ε d i), add_zero, Finset.smul_sum]
  rw [key, feedDoubleK2Element, smul_sub, smul_neg]

/-- The element is given by the positive parts of the `ε̃_ij`, summed over all ordered pairs:
of the two orderings of a pair this keeps the one with the positive coefficient. -/
theorem feedDoubleK2Element_eq_sum_max (ε : Matrix I I ℤ) (d : I → ℤ)
    (skew : ∀ i j, d j * ε j i = -(d i * ε i j)) :
    feedDoubleK2Element ε d skew =
      -(∑ i, ∑ j, max (d i * ε i j) 0 • exteriorPower.ιMulti ℤ 2
        ![torusCoordinate (Sum.inl i : I ⊕ I), torusCoordinate (Sum.inl j)]) -
      ∑ i, d i • exteriorPower.ιMulti ℤ 2
        ![torusCoordinate (Sum.inl i), torusCoordinate (Sum.inr i)] := by
  have key : ∑ i, ∑ j, max (d i * ε i j) 0 • exteriorPower.ιMulti ℤ 2
        ![torusCoordinate (Sum.inl i : I ⊕ I), torusCoordinate (Sum.inl j)] =
      ∑ s ∈ Finset.univ.filter (fun s : Sym2 I => ¬ s.IsDiag),
        Sym2.lift ⟨feedDoubleK2Term ε d, feedDoubleK2Term_comm skew⟩ s := by
    rw [FeedK2ClassSanity.sum_sum_eq_sum_sym2 _
      (fun s => Sym2.lift ⟨feedDoubleK2Term ε d, feedDoubleK2Term_comm skew⟩ s)]
    · have hz : ∀ i : I, max (d i * ε i i) 0 • exteriorPower.ιMulti ℤ 2
          ![torusCoordinate (Sum.inl i : I ⊕ I), torusCoordinate (Sum.inl i)] = 0 := by
        intro i
        rw [AlternatingMap.map_eq_zero_of_eq _ _ (i := (0 : Fin 2)) (j := 1) rfl (by decide),
          smul_zero]
      rw [Finset.sum_congr rfl (fun i _ => hz i), Finset.sum_const_zero, add_zero]
    · intro i j _
      have h : ![torusCoordinate (Sum.inl j : I ⊕ I), torusCoordinate (Sum.inl i)] =
          ![torusCoordinate (Sum.inl i), torusCoordinate (Sum.inl j)] ∘
            Equiv.swap (0 : Fin 2) 1 := by
        funext k
        fin_cases k <;> rfl
      show feedDoubleK2Term ε d i j = _
      rw [feedDoubleK2Term, skew i j, h,
        AlternatingMap.map_swap _ _ (by decide : (0 : Fin 2) ≠ 1), smul_neg, ← neg_smul,
        ← add_smul]
      congr 1
      rcases le_total (d i * ε i j) 0 with h0 | h0
      · rw [max_eq_right h0, max_eq_left (by omega)]
        ring
      · rw [max_eq_left h0, max_eq_right (by omega)]
        ring
  rw [key]
  rfl

end General

section Examples

/-- For one index the element is `-d_0 · (B_0 ∧ X_0)`. -/
theorem feedDoubleK2Element_fin_one (ε : Matrix (Fin 1) (Fin 1) ℤ) (d : Fin 1 → ℤ)
    (skew : ∀ i j, d j * ε j i = -(d i * ε i j)) :
    feedDoubleK2Element ε d skew = -(d 0 • exteriorPower.ιMulti ℤ 2
      ![torusCoordinate (Sum.inl 0 : Fin 1 ⊕ Fin 1), torusCoordinate (Sum.inr 0)]) := by
  have h : (Finset.univ.filter fun s : Sym2 (Fin 1) => ¬ s.IsDiag) = ∅ := by decide
  rw [feedDoubleK2Element, h, Finset.sum_empty, neg_zero, zero_sub, Fin.sum_univ_one]

/-- For two indices the element is
`-ε̃_01 · (B_0 ∧ B_1) - (d_0 · (B_0 ∧ X_0) + d_1 · (B_1 ∧ X_1))`. -/
theorem feedDoubleK2Element_fin_two (ε : Matrix (Fin 2) (Fin 2) ℤ) (d : Fin 2 → ℤ)
    (skew : ∀ i j, d j * ε j i = -(d i * ε i j)) :
    feedDoubleK2Element ε d skew =
      -((d 0 * ε 0 1) • exteriorPower.ιMulti ℤ 2
        ![torusCoordinate (Sum.inl 0 : Fin 2 ⊕ Fin 2), torusCoordinate (Sum.inl 1)]) -
      (d 0 • exteriorPower.ιMulti ℤ 2
          ![torusCoordinate (Sum.inl 0 : Fin 2 ⊕ Fin 2), torusCoordinate (Sum.inr 0)] +
        d 1 • exteriorPower.ιMulti ℤ 2
          ![torusCoordinate (Sum.inl 1 : Fin 2 ⊕ Fin 2), torusCoordinate (Sum.inr 1)]) := by
  have h : (Finset.univ.filter fun s : Sym2 (Fin 2) => ¬ s.IsDiag) = {s(0, 1)} := by decide
  unfold feedDoubleK2Element
  rw [h, Finset.sum_singleton, Fin.sum_univ_two]
  rfl

/-- The zero matrix, with `d = 1`, gives the skew-symmetric `ε̃ = 0`. -/
theorem skew_a1 : ∀ i j : Fin 1, (fun _ : Fin 1 => (1 : ℤ)) j *
    (!![0] : Matrix (Fin 1) (Fin 1) ℤ) j i =
      -((fun _ : Fin 1 => (1 : ℤ)) i * (!![0] : Matrix (Fin 1) (Fin 1) ℤ) i j) := by
  decide

/-- The feed of type `A₁`: one index, `ε = 0` and `d = 1`. Its element is `-(B ∧ X)`. -/
theorem feedDoubleK2Element_a1 :
    feedDoubleK2Element !![0] (fun _ => 1) skew_a1 =
      -exteriorPower.ιMulti ℤ 2
        ![torusCoordinate (Sum.inl 0 : Fin 1 ⊕ Fin 1), torusCoordinate (Sum.inr 0)] := by
  rw [feedDoubleK2Element_fin_one, one_smul]

/-- The matrix of the feed of type `A₂`, with `d = (1, 1)`, is skew-symmetric. -/
theorem skew_a2 : ∀ i j : Fin 2, (fun _ : Fin 2 => (1 : ℤ)) j *
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) j i =
      -((fun _ : Fin 2 => (1 : ℤ)) i * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
  decide

/-- With `d = (2, 1)` the matrix `ε = (0, 1; -2, 0)` of the feed of type `B₂` gives the
skew-symmetric `ε̃ = (0, 2; -2, 0)`, although `ε` is not skew-symmetric. -/
theorem skew_b2 : ∀ i j : Fin 2, (![2, 1] : Fin 2 → ℤ) j *
    (!![0, 1; -2, 0] : Matrix (Fin 2) (Fin 2) ℤ) j i =
      -((![2, 1] : Fin 2 → ℤ) i * (!![0, 1; -2, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
  decide

/-- The feed of type `A₂`: `ε = (0, 1; -1, 0)` and `d = (1, 1)`. Its element is
`-(B_0 ∧ B_1) - (B_0 ∧ X_0 + B_1 ∧ X_1)`. -/
theorem feedDoubleK2Element_a2 :
    feedDoubleK2Element !![0, 1; -1, 0] (fun _ => 1) skew_a2 =
      -exteriorPower.ιMulti ℤ 2
        ![torusCoordinate (Sum.inl 0 : Fin 2 ⊕ Fin 2), torusCoordinate (Sum.inl 1)] -
      (exteriorPower.ιMulti ℤ 2
          ![torusCoordinate (Sum.inl 0 : Fin 2 ⊕ Fin 2), torusCoordinate (Sum.inr 0)] +
        exteriorPower.ιMulti ℤ 2
          ![torusCoordinate (Sum.inl 1 : Fin 2 ⊕ Fin 2), torusCoordinate (Sum.inr 1)]) := by
  rw [feedDoubleK2Element_fin_two]
  simp

/-- The feed of type `B₂`: `ε = (0, 1; -2, 0)` and `d = (2, 1)`. Its element is
`-2 · (B_0 ∧ B_1) - (2 · (B_0 ∧ X_0) + B_1 ∧ X_1)`: the coefficients are `ε̃_01 = d_0 ε_01 = 2`,
not `ε_01 = 1`, and the multipliers `d_0 = 2`, `d_1 = 1`. -/
theorem feedDoubleK2Element_b2 :
    feedDoubleK2Element !![0, 1; -2, 0] ![2, 1] skew_b2 =
      -((2 : ℤ) • exteriorPower.ιMulti ℤ 2
        ![torusCoordinate (Sum.inl 0 : Fin 2 ⊕ Fin 2), torusCoordinate (Sum.inl 1)]) -
      ((2 : ℤ) • exteriorPower.ιMulti ℤ 2
          ![torusCoordinate (Sum.inl 0 : Fin 2 ⊕ Fin 2), torusCoordinate (Sum.inr 0)] +
        exteriorPower.ιMulti ℤ 2
          ![torusCoordinate (Sum.inl 1 : Fin 2 ⊕ Fin 2), torusCoordinate (Sum.inr 1)]) := by
  rw [feedDoubleK2Element_fin_two]
  simp

/-- The values of the degree forms on the element of the feed of type `B₂`: `-ε̃_01 = -2` on
`(B_0, B_1)`, `-d_0 = -2` on `(B_0, X_0)`, `-d_1 = -1` on `(B_1, X_1)`, and `0` on `(B_0, X_1)`
and on `(X_0, X_1)`. -/
theorem wedgeDegree_feedDoubleK2Element_b2 :
    wedgeDegree (Sum.inl 0) (Sum.inl 1)
        (feedDoubleK2Element !![0, 1; -2, 0] ![2, 1] skew_b2) = -2 ∧
      wedgeDegree (Sum.inl 0) (Sum.inr 0)
        (feedDoubleK2Element !![0, 1; -2, 0] ![2, 1] skew_b2) = -2 ∧
      wedgeDegree (Sum.inl 1) (Sum.inr 1)
        (feedDoubleK2Element !![0, 1; -2, 0] ![2, 1] skew_b2) = -1 ∧
      wedgeDegree (Sum.inl 0) (Sum.inr 1)
        (feedDoubleK2Element !![0, 1; -2, 0] ![2, 1] skew_b2) = 0 ∧
      wedgeDegree (Sum.inr 0) (Sum.inr 1)
        (feedDoubleK2Element !![0, 1; -2, 0] ![2, 1] skew_b2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [wedgeDegree_inl_inl_feedDoubleK2Element _ _ _ (by decide)]
    simp
  · rw [wedgeDegree_inl_inr_feedDoubleK2Element]
    simp
  · rw [wedgeDegree_inl_inr_feedDoubleK2Element]
    simp
  · rw [wedgeDegree_inl_inr_feedDoubleK2Element]
    simp
  · rw [wedgeDegree_inr_inr_feedDoubleK2Element]

/-- Reversing the feed of type `A₂`, `ε ↦ -ε`, changes the element. -/
theorem feedDoubleK2Element_a2_ne_opposite :
    feedDoubleK2Element !![0, 1; -1, 0] (fun _ => 1) skew_a2 ≠
      feedDoubleK2Element !![0, -1; 1, 0] (fun _ => 1) (by decide) := by
  intro h
  have h1 := (feedDoubleK2Element_injective _ _ _ _ _ _ h).2 0 1
  simp at h1

end Examples

section DLog

/-- The wedge of two vectors of a vector space over `K`, in its exterior square over `K`, as an
alternating map over `ℤ`. -/
noncomputable def intWedge (K M : Type*) [Field K] [AddCommGroup M] [Module K M] :
    M [⋀^Fin 2]→ₗ[ℤ] ⋀[K]^2 M where
  toFun v := exteriorPower.ιMulti K 2 v
  map_update_add' v i x y := (exteriorPower.ιMulti K 2).map_update_add v i x y
  map_update_smul' v i c x := by
    rw [← Int.cast_smul_eq_zsmul K c x, ← Int.cast_smul_eq_zsmul K c]
    exact (exteriorPower.ιMulti K 2).map_update_smul v i (c : K) x
  map_eq_zero_of_eq' v _ _ h hij := (exteriorPower.ιMulti K 2).map_eq_zero_of_eq v h hij

/-- The homomorphism `d log ∧ d log` from the exterior square of the multiplicative group of the
field of rational functions to its Kähler 2-forms over `ℚ`: it sends `f ∧ g` to
`d log f ∧ d log g`, where `d log f = f⁻¹ df`. -/
noncomputable def dlogWedge (σ : Type*) :
    ⋀[ℤ]^2 (Additive (FractionRing (MvPolynomial σ ℚ))ˣ) →ₗ[ℤ]
      ⋀[FractionRing (MvPolynomial σ ℚ)]^2 Ω[FractionRing (MvPolynomial σ ℚ)⁄ℚ] :=
  exteriorPower.alternatingMapLinearEquiv
    ((intWedge (FractionRing (MvPolynomial σ ℚ)) Ω[FractionRing (MvPolynomial σ ℚ)⁄ℚ]).compLinearMap
      (KaehlerDifferential.dlog ℚ (FractionRing (MvPolynomial σ ℚ))).toIntLinearMap)

theorem dlogWedge_ιMulti {σ : Type*} (a b : Additive (FractionRing (MvPolynomial σ ℚ))ˣ) :
    dlogWedge σ (exteriorPower.ιMulti ℤ 2 ![a, b]) =
      exteriorPower.ιMulti (FractionRing (MvPolynomial σ ℚ)) 2
        ![KaehlerDifferential.dlog ℚ _ a, KaehlerDifferential.dlog ℚ _ b] := by
  rw [dlogWedge, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply]
  show exteriorPower.ιMulti (FractionRing (MvPolynomial σ ℚ)) 2 _ = _
  congr 1
  funext k
  fin_cases k <;> rfl

/-- In a vector space over a field of characteristic zero, `2 y = -s - 2 t` gives
`y = -(1/2) s - t`. -/
theorem eq_neg_half_smul_sub {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    {y s t : M} (h : 2 • y = -s - 2 • t) : y = -((2 : K)⁻¹ • s) - t := by
  refine smul_right_injective M (two_ne_zero (α := K)) ?_
  simp only [smul_sub, smul_neg, smul_inv_smul₀ (two_ne_zero (α := K))]
  rw [two_smul, two_smul, ← two_nsmul, ← two_nsmul]
  exact h

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- The homomorphism `d log ∧ d log` carries twice the element to
`-∑ ε̃_ij d log B_i ∧ d log B_j - 2 ∑ d_i d log B_i ∧ d log X_i`, the first sum over all ordered
pairs. -/
theorem two_nsmul_dlogWedge_feedDoubleK2Element (ε : Matrix I I ℤ) (d : I → ℤ)
    (skew : ∀ i j, d j * ε j i = -(d i * ε i j)) :
    2 • dlogWedge (I ⊕ I) (feedDoubleK2Element ε d skew) =
      -(∑ i, ∑ j, (d i * ε i j) •
        exteriorPower.ιMulti (FractionRing (MvPolynomial (I ⊕ I) ℚ)) 2
          ![KaehlerDifferential.dlog ℚ _ (torusCoordinate (Sum.inl i)),
            KaehlerDifferential.dlog ℚ _ (torusCoordinate (Sum.inl j))]) -
      2 • ∑ i, d i • exteriorPower.ιMulti (FractionRing (MvPolynomial (I ⊕ I) ℚ)) 2
        ![KaehlerDifferential.dlog ℚ _ (torusCoordinate (Sum.inl i)),
          KaehlerDifferential.dlog ℚ _ (torusCoordinate (Sum.inr i))] := by
  have h2 := congrArg (fun x => dlogWedge (I ⊕ I) x) (two_nsmul_feedDoubleK2Element ε d skew)
  simp only [map_nsmul, map_sub, map_neg, map_sum, map_zsmul, feedDoubleK2Term,
    dlogWedge_ιMulti] at h2
  exact h2

/-- The homomorphism `d log ∧ d log` carries the element to the 2-form
`-(1/2) ∑ ε̃_ij d log B_i ∧ d log B_j - ∑ d_i d log B_i ∧ d log X_i` of the source, the first sum
over all ordered pairs; in the 2-forms, a vector space over the field of rational functions, the
halving is unambiguous. -/
theorem dlogWedge_feedDoubleK2Element (ε : Matrix I I ℤ) (d : I → ℤ)
    (skew : ∀ i j, d j * ε j i = -(d i * ε i j)) :
    dlogWedge (I ⊕ I) (feedDoubleK2Element ε d skew) =
      -((2 : FractionRing (MvPolynomial (I ⊕ I) ℚ))⁻¹ • ∑ i, ∑ j, (d i * ε i j) •
        exteriorPower.ιMulti (FractionRing (MvPolynomial (I ⊕ I) ℚ)) 2
          ![KaehlerDifferential.dlog ℚ _ (torusCoordinate (Sum.inl i)),
            KaehlerDifferential.dlog ℚ _ (torusCoordinate (Sum.inl j))]) -
      ∑ i, d i • exteriorPower.ιMulti (FractionRing (MvPolynomial (I ⊕ I) ℚ)) 2
        ![KaehlerDifferential.dlog ℚ _ (torusCoordinate (Sum.inl i)),
          KaehlerDifferential.dlog ℚ _ (torusCoordinate (Sum.inr i))] :=
  eq_neg_half_smul_sub (two_nsmul_dlogWedge_feedDoubleK2Element ε d skew)

end DLog

end ClusterAlgebra.FeedDoubleK2ElementSanity
