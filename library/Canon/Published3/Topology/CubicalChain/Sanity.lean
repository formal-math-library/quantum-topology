import Canon.Published3.Topology.CubicalChain
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Tests for cubical chains

The boundary of a boundary is zero. The boundary of an edge is its end less its start, and the
boundary of a square is the sum of its four edges, oriented one after the other.
-/

namespace Published3.CubicalChainTest

open ElementaryCube Finsupp

variable {d : ℕ}

theorem boundary_single (Q : ElementaryCube d) (n : ℤ) :
    boundary (single Q n) = n • ∑ i ∈ Q.directions,
      (-1 : ℤ) ^ (Q.directions.filter (· < i)).card •
        (single (Q.face i 1) 1 - single (Q.face i 0) 1) :=
  linearCombination_single ..

/-- Value: a vertex has no boundary. -/
theorem boundary_vertex (v : Fin d → ℤ) (n : ℤ) : boundary (single ⟨v, ∅⟩ n) = 0 := by
  rw [boundary_single]
  exact smul_zero n

/-- Value: the boundary of an edge is its upper end less its lower end. -/
theorem boundary_edge (v : Fin d → ℤ) (i : Fin d) :
    boundary (single ⟨v, {i}⟩ 1) = single ⟨v + Pi.single i 1, ∅⟩ 1 - single ⟨v, ∅⟩ 1 := by
  simp [boundary_single, face, Finset.filter_singleton]

/-- Value: the boundary of the unit square is made of the right and the lower edge with coefficient
`1` and of the left and the upper edge with coefficient `-1`. -/
theorem boundary_square (v : Fin 2 → ℤ) :
    boundary (single ⟨v, {0, 1}⟩ 1) = single ⟨v + Pi.single 0 1, {1}⟩ 1 - single ⟨v, {1}⟩ 1 -
      single ⟨v + Pi.single 1 1, {0}⟩ 1 + single ⟨v, {0}⟩ 1 := by
  have h0 : (({0, 1} : Finset (Fin 2)).filter (· < 0)).card = 0 := by decide
  have h1 : (({0, 1} : Finset (Fin 2)).filter (· < 1)).card = 1 := by decide
  have e0 : ({0, 1} : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : ({0, 1} : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [boundary_single, Finset.sum_pair (by decide), h0, h1]
  simp only [face, e0, e1, Pi.single_zero, add_zero]
  module

theorem sign_mul_sign {D : Finset (Fin d)} {i j : Fin d} (hi : i ∈ D) (hij : i < j) :
    (-1 : ℤ) ^ (D.filter (· < i)).card * (-1) ^ ((D.erase i).filter (· < j)).card =
      -((-1) ^ (D.filter (· < j)).card * (-1) ^ ((D.erase j).filter (· < i)).card) := by
  have h1 : (D.erase j).filter (· < i) = D.filter (· < i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨(h.2.trans hij).ne, h.1⟩, h.2⟩⟩
  have h2 : (D.erase i).filter (· < j) = (D.filter (· < j)).erase i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have h3 := Finset.card_erase_add_one (s := D.filter (· < j)) (Finset.mem_filter.2 ⟨hi, hij⟩)
  rw [h1, h2, ← h3, pow_succ]
  ring

theorem face_face (Q : ElementaryCube d) (i j : Fin d) (t u : ℤ) :
    (Q.face i t).face j u = (Q.face j u).face i t := by
  simp only [face, Finset.erase_right_comm (a := i) (b := j), add_right_comm]

/-- Property: the boundary of a boundary is zero. -/
theorem boundary_boundary (c : ElementaryCube d →₀ ℤ) : boundary (boundary c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | single Q n =>
    let T := fun i j : Fin d => single ((Q.face i 1).face j 1) (1 : ℤ) -
      single ((Q.face i 1).face j 0) 1 - single ((Q.face i 0).face j 1) 1 +
        single ((Q.face i 0).face j 0) 1
    let F := fun i j : Fin d => ((-1 : ℤ) ^ (Q.directions.filter (· < i)).card *
      (-1) ^ ((Q.directions.erase i).filter (· < j)).card) • T i j
    have hF : ∀ i ∈ Q.directions, ∀ j ∈ Q.directions, i < j → F i j = -F j i := by
      intro i hi j hj hij
      have hT : T i j = T j i := by
        simp only [T, face_face Q j i]
        abel
      simp only [F]
      rw [sign_mul_sign hi hij, neg_smul, hT]
    have h0 : boundary (boundary (single Q n)) =
        n • ∑ i ∈ Q.directions, ∑ j ∈ Q.directions.erase i, F i j := by
      rw [boundary_single, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd : ∀ t, (Q.face i t).directions = Q.directions.erase i := fun _ => rfl
      rw [map_smul, map_sub, boundary_single, boundary_single, one_smul, one_smul]
      simp only [hd]
      rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [F, T, mul_smul, ← smul_sub]
      congr 2
      abel
    have h1 : ∑ i ∈ Q.directions, ∑ j ∈ Q.directions.erase i, F i j =
        -∑ i ∈ Q.directions, ∑ j ∈ Q.directions.erase i, F i j := by
      conv_lhs => rw [Finset.sum_comm' (t' := Q.directions) (s' := fun i => Q.directions.erase i)
        (fun i j => by simp only [Finset.mem_erase]; tauto)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
      rcases lt_or_gt_of_ne hji with h | h
      · exact hF j hj i hi h
      · rw [hF i hi j hj h, neg_neg]
    rw [h0, self_eq_neg.1 h1, smul_zero]

theorem add_single_ne (v : Fin d → ℤ) (i j : Fin d) : v ≠ v + Pi.single i 1 + Pi.single j 1 := by
  intro h
  have := congrFun h i
  rcases eq_or_ne i j with rfl | hij
  · simp at this
    omega
  · simp [Pi.single_eq_of_ne hij] at this

/-- Value: between a lattice point and the next one in some direction, the oriented edge is the
elementary cube with these two ends. -/
theorem orientedEdge_add_single (v : Fin d → ℤ) (i : Fin d) :
    orientedEdge v (v + Pi.single i 1) = single ⟨v, {i}⟩ 1 := by
  classical
  rw [orientedEdge, Finset.sum_eq_single i]
  · simp [add_single_ne]
  · intro j _ hj
    rw [if_neg, if_neg (add_single_ne v i j), sub_zero]
    intro h
    have := congrFun (add_left_cancel h) i
    simp [Pi.single_eq_of_ne hj.symm] at this
  · simp

/-- Property: the edge in the opposite direction is the negative. -/
theorem orientedEdge_swap (a b : Fin d → ℤ) : orientedEdge b a = -orientedEdge a b := by
  simp [orientedEdge]

/-- Value: between points at a distance there is no edge. -/
theorem orientedEdge_self (a : Fin d → ℤ) : orientedEdge a a = 0 := by
  simp [orientedEdge]

/-- Property: the boundary of an oriented edge is its end less its start. -/
theorem boundary_orientedEdge (a b : Fin d → ℤ)
    (h : ∃ i, b = a + Pi.single i 1 ∨ a = b + Pi.single i 1) :
    boundary (orientedEdge a b) = single ⟨b, ∅⟩ 1 - single ⟨a, ∅⟩ 1 := by
  obtain ⟨i, rfl | rfl⟩ := h
  · rw [orientedEdge_add_single, boundary_edge]
  · rw [orientedEdge_swap, orientedEdge_add_single, map_neg, boundary_edge, neg_sub]

/-- Property: the boundary of a unit square of `ℝᵈ`, spanned by the directions `i < j`, runs once
around it: first in the direction `i`, then in the direction `j`, then back. -/
theorem boundary_square_eq_orientedEdge (v : Fin d → ℤ) {i j : Fin d} (hij : i < j) :
    boundary (single ⟨v, {i, j}⟩ 1) =
      orientedEdge v (v + Pi.single i 1) +
        orientedEdge (v + Pi.single i 1) (v + Pi.single i 1 + Pi.single j 1) +
        orientedEdge (v + Pi.single i 1 + Pi.single j 1) (v + Pi.single j 1) +
        orientedEdge (v + Pi.single j 1) v := by
  have h0 : (({i, j} : Finset (Fin d)).filter (· < i)) = ∅ := by
    ext k; simp; rintro (rfl | rfl); exacts [le_rfl, hij.le]
  have h1 : (({i, j} : Finset (Fin d)).filter (· < j)) = {i} := by
    ext k; simp; constructor
    · rintro ⟨rfl | rfl, h⟩; exacts [rfl, (lt_irrefl _ h).elim]
    · rintro rfl; exact ⟨Or.inl rfl, hij⟩
  have e0 : ({i, j} : Finset (Fin d)).erase i = {j} := by
    rw [Finset.erase_insert]; simp [hij.ne]
  have e1 : ({i, j} : Finset (Fin d)).erase j = {i} := by
    rw [Finset.pair_comm, Finset.erase_insert]; simp [hij.ne']
  rw [orientedEdge_swap v, orientedEdge_swap (v + Pi.single j 1), add_right_comm v (Pi.single i 1),
    orientedEdge_add_single, orientedEdge_add_single, add_right_comm v (Pi.single j 1),
    orientedEdge_add_single, orientedEdge_add_single, boundary_single,
    Finset.sum_pair hij.ne, h0, h1]
  simp only [face, e0, e1, Pi.single_zero, add_zero, Finset.card_empty, Finset.card_singleton]
  module

end Published3.CubicalChainTest
