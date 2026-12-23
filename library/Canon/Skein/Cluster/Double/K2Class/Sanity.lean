import Canon.Lemmas.Cluster.CoordinateDegree
import Canon.Skein.Cluster.Double.K2Class

/-!
# Tests for the K₂-class of a feed A-torus

* The degree forms `a ∧ b ↦ v_i(a) v_j(b) - v_j(a) v_i(b)` on the exterior square, built from the
  degrees `v_i` in the single variables, recover the matrix `ε̃` from the class: the form of
  `i ≠ j` takes the value `ε̃_ij` on it. So the class vanishes only when `ε̃` does.
* Twice the class is the sum of `ε̃_ij · (A_i ∧ A_j)` over all ordered pairs, and the class is the
  sum of the terms with the positive parts of the `ε̃_ij` over all ordered pairs.
* For two indices the class is `ε̃_01 · (A_0 ∧ A_1)`: this is `A_0 ∧ A_1`, an element of infinite
  order, for the feed of type `A₂`, and twice that for the feed of type `B₂`.
-/

namespace ClusterAlgebra.FeedK2ClassSanity

open MvPolynomial

section General

variable {I : Type*} [DecidableEq I]

/-- The degree in the variable `i` of the coordinate `A_j` is `1` if `j = i` and `0` otherwise. -/
theorem coordinateDegree_torusCoordinate (i j : I) :
    coordinateDegree i (torusCoordinate j) = if j = i then 1 else 0 :=
  coordinateDegree_of_val_eq i j _ rfl

/-- The value of the degree form of `(i, j)` on the term of the pair `(a, b)`. -/
theorem wedgeDegree_feedK2Term (ε : Matrix I I ℤ) (d : I → ℤ) (i j a b : I) :
    wedgeDegree i j (feedK2Term ε d a b) =
      (d a * ε a b) * ((if a = i then 1 else 0) * (if b = j then 1 else 0) -
        (if a = j then 1 else 0) * (if b = i then 1 else 0)) := by
  rw [feedK2Term, map_smul, wedgeDegree_ιMulti, coordinateDegree_torusCoordinate,
    coordinateDegree_torusCoordinate, coordinateDegree_torusCoordinate,
    coordinateDegree_torusCoordinate, smul_eq_mul]

omit [DecidableEq I] in
/-- The term of a pair `(i, i)` vanishes. -/
theorem feedK2Term_self (ε : Matrix I I ℤ) (d : I → ℤ) (i : I) : feedK2Term ε d i i = 0 := by
  rw [feedK2Term, AlternatingMap.map_eq_zero_of_eq _ _ (i := (0 : Fin 2)) (j := 1) rfl
    (by decide), smul_zero]

variable [Fintype I] (ε : Matrix I I ℤ) (d : I → ℤ)
  (skew : ∀ i j, d j * ε j i = -(d i * ε i j))

/-- The class recovers the matrix `ε̃`: the degree form of `i ≠ j` takes the value
`ε̃_ij = d_i ε_ij` on it. -/
theorem wedgeDegree_feedK2Class {i j : I} (hij : i ≠ j) :
    wedgeDegree i j (feedK2Class ε d skew) = d i * ε i j := by
  rw [feedK2Class, map_sum, Finset.sum_eq_single s(i, j)]
  · rw [Sym2.lift_mk, wedgeDegree_feedK2Term, if_pos rfl, if_pos rfl, if_neg hij,
      if_neg hij.symm]
    ring
  · intro s _ hs
    induction s using Sym2.ind with
    | _ a b =>
      rw [Sym2.lift_mk, wedgeDegree_feedK2Term]
      have h1 : ¬ (a = i ∧ b = j) := fun h => hs (by rw [h.1, h.2])
      have h2 : ¬ (a = j ∧ b = i) := fun h => hs (by rw [h.1, h.2, Sym2.eq_swap])
      have e1 : (if a = i then (1 : ℤ) else 0) * (if b = j then 1 else 0) = 0 := by
        by_cases ha : a = i
        · rw [if_neg (fun hb => h1 ⟨ha, hb⟩), mul_zero]
        · rw [if_neg ha, zero_mul]
      have e2 : (if a = j then (1 : ℤ) else 0) * (if b = i then 1 else 0) = 0 := by
        by_cases ha : a = j
        · rw [if_neg (fun hb => h2 ⟨ha, hb⟩), mul_zero]
        · rw [if_neg ha, zero_mul]
      rw [e1, e2, sub_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hij⟩) h

/-- The class vanishes exactly when the matrix `ε̃` does. -/
theorem feedK2Class_eq_zero_iff : feedK2Class ε d skew = 0 ↔ ∀ i j, d i * ε i j = 0 := by
  constructor
  · intro h i j
    by_cases hij : i = j
    · subst hij
      have := skew i i
      omega
    · rw [← wedgeDegree_feedK2Class ε d skew hij, h, map_zero]
  · intro h
    refine Finset.sum_eq_zero fun s _ => ?_
    induction s using Sym2.ind with
    | _ a b =>
      show feedK2Term ε d a b = 0
      rw [feedK2Term, h, zero_smul]

/-- A sum over all ordered pairs is the sum over the unordered pairs of distinct elements of the
two terms of each pair, plus the sum of the diagonal terms. -/
theorem sum_sum_eq_sum_sym2 {M : Type*} [AddCommMonoid M] (f : I → I → M) (g : Sym2 I → M)
    (hg : ∀ i j, i ≠ j → g s(i, j) = f i j + f j i) :
    ∑ i, ∑ j, f i j =
      ∑ s ∈ Finset.univ.filter (fun s : Sym2 I => ¬ s.IsDiag), g s + ∑ i, f i i := by
  rw [← Finset.sum_product', ← Finset.diag_union_offDiag (Finset.univ : Finset I),
    Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag, add_comm]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : I × I => s(p.1, p.2))
    (t := Finset.univ.filter (fun s : Sym2 I => ¬ s.IsDiag))
    (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_offDiag.1 hp).2.2⟩)]
  refine Finset.sum_congr rfl fun s hs => ?_
  induction s using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa using (Finset.mem_filter.1 hs).2
    have hfib : (Finset.univ : Finset I).offDiag.filter
        (fun p : I × I => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨-, h⟩
        exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair (by simpa using fun h _ => hab h), hg a b hab]

/-- Twice the class is the sum of `ε̃_ij · (A_i ∧ A_j)` over all ordered pairs `(i, j)`. -/
theorem two_nsmul_feedK2Class :
    2 • feedK2Class ε d skew = ∑ i, ∑ j, feedK2Term ε d i j := by
  rw [sum_sum_eq_sum_sym2 (feedK2Term ε d)
    (fun s => 2 • Sym2.lift ⟨feedK2Term ε d, feedK2Term_comm skew⟩ s)
    (fun i j _ => by rw [Sym2.lift_mk, ← feedK2Term_comm skew i j, two_smul]),
    Finset.sum_eq_zero (fun i _ => feedK2Term_self ε d i), add_zero, feedK2Class,
    Finset.smul_sum]

/-- The class is the sum over all ordered pairs of the terms with the positive parts of the
`ε̃_ij` as coefficients. -/
theorem feedK2Class_eq_sum_max :
    feedK2Class ε d skew = ∑ i, ∑ j, max (d i * ε i j) 0 •
      exteriorPower.ιMulti ℤ 2 ![torusCoordinate i, torusCoordinate j] := by
  rw [sum_sum_eq_sum_sym2 _ (fun s => Sym2.lift ⟨feedK2Term ε d, feedK2Term_comm skew⟩ s)]
  · rw [feedK2Class, Finset.sum_eq_zero (s := Finset.univ), add_zero]
    intro i _
    rw [AlternatingMap.map_eq_zero_of_eq _ _ (i := (0 : Fin 2)) (j := 1) rfl (by decide),
      smul_zero]
  · intro i j _
    have h : ![torusCoordinate j, torusCoordinate i] =
        ![torusCoordinate i, torusCoordinate j] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext k
      fin_cases k <;> rfl
    show feedK2Term ε d i j = _
    rw [feedK2Term, skew i j, h,
      AlternatingMap.map_swap _ _ (by decide : (0 : Fin 2) ≠ 1), smul_neg, ← neg_smul,
      ← add_smul]
    congr 1
    rcases le_total (d i * ε i j) 0 with h0 | h0
    · rw [max_eq_right h0, max_eq_left (by omega)]
      ring
    · rw [max_eq_left h0, max_eq_right (by omega)]
      ring

end General

section TwoIndices

/-- For two indices the class is the single term `ε̃_01 · (A_0 ∧ A_1)`. -/
theorem feedK2Class_fin_two (ε : Matrix (Fin 2) (Fin 2) ℤ) (d : Fin 2 → ℤ)
    (skew : ∀ i j, d j * ε j i = -(d i * ε i j)) :
    feedK2Class ε d skew = (d 0 * ε 0 1) •
      exteriorPower.ιMulti ℤ 2 ![torusCoordinate (0 : Fin 2), torusCoordinate 1] := by
  have h : (Finset.univ.filter fun s : Sym2 (Fin 2) => ¬ s.IsDiag) = {s(0, 1)} := by decide
  rw [feedK2Class, h, Finset.sum_singleton, Sym2.lift_mk]
  rfl

/-- The matrix of the feed of type `A₂`, with `d = (1, 1)`, is skew-symmetric. -/
theorem skew_a2 : ∀ i j : Fin 2, (fun _ : Fin 2 => (1 : ℤ)) j *
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) j i =
      -((fun _ : Fin 2 => (1 : ℤ)) i * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
  decide

/-- The feed of type `A₂`: `ε = (0, 1; -1, 0)` and `d = (1, 1)`. Its class is `A_0 ∧ A_1`. -/
theorem feedK2Class_a2 :
    feedK2Class !![0, 1; -1, 0] (fun _ => 1) skew_a2 =
      exteriorPower.ιMulti ℤ 2 ![torusCoordinate (0 : Fin 2), torusCoordinate 1] := by
  rw [feedK2Class_fin_two]
  simp

/-- The class of the feed of type `A₂` has infinite order: `A_0 ∧ A_1` is not a torsion element
of the exterior square. -/
theorem zsmul_feedK2Class_a2_ne_zero {n : ℤ} (hn : n ≠ 0) :
    n • feedK2Class !![0, 1; -1, 0] (fun _ => 1) skew_a2 ≠ 0 := by
  intro h
  have h1 := congrArg (wedgeDegree (0 : Fin 2) 1) h
  rw [map_smul, wedgeDegree_feedK2Class _ _ _ (by decide), map_zero] at h1
  simp at h1
  exact hn h1

/-- With `d = (2, 1)` the matrix `ε = (0, 1; -2, 0)` of the feed of type `B₂` gives the
skew-symmetric `ε̃ = (0, 2; -2, 0)`, although `ε` is not skew-symmetric. -/
theorem skew_b2 : ∀ i j : Fin 2, (![2, 1] : Fin 2 → ℤ) j *
    (!![0, 1; -2, 0] : Matrix (Fin 2) (Fin 2) ℤ) j i =
      -((![2, 1] : Fin 2 → ℤ) i * (!![0, 1; -2, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
  decide

/-- The feed of type `B₂`: `ε = (0, 1; -2, 0)` and `d = (2, 1)`. Its class is
`2 · (A_0 ∧ A_1)`: the coefficient is `ε̃_01 = d_0 ε_01 = 2`, not `ε_01 = 1`. -/
theorem feedK2Class_b2 :
    feedK2Class !![0, 1; -2, 0] ![2, 1] skew_b2 =
      (2 : ℤ) • exteriorPower.ιMulti ℤ 2 ![torusCoordinate (0 : Fin 2), torusCoordinate 1] := by
  rw [feedK2Class_fin_two]
  simp

end TwoIndices

end ClusterAlgebra.FeedK2ClassSanity
