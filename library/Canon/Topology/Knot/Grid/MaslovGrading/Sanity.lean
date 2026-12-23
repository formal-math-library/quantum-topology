import Canon.Topology.Knot.Grid.MaslovGrading
import Canon.Lemmas.Topology.GridPairCount
import Canon.Grid.Grading
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Grid.MaslovSanity

open GridDiagram

variable {n : ℕ}

/-- The Maslov grading is an integer: it is the cast of `Grid.maslov`, which is written with the
four unsymmetrised counts `I(x, x) - I(x, O) - I(O, x) + I(O, O) + 1`. -/
theorem maslovGrading_eq_maslov (G : GridDiagram n) (x : Equiv.Perm (Fin n)) :
    maslovGrading G x = (maslov G x : ℚ) := by
  rw [maslovGrading, maslov, countJ, countJ, countJ]
  push_cast
  ring

/-- The Maslov grading as a count of pairs of columns. -/
theorem maslovGrading_eq_card (G : GridDiagram n) (x : Equiv.Perm (Fin n)) :
    maslovGrading G x =
      ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ x p.1 < x p.2).card : ℚ) -
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2 ∧ x p.1 ≤ G.O p.2).card -
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.O p.1 < x p.2).card +
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.O p.1 < G.O p.2).card + 1 := by
  rw [maslovGrading, countJ, countJ, countJ, countI_statePoints_statePoints,
    countI_statePoints_oPoints, countI_oPoints_statePoints, countI_oPoints_oPoints]
  ring

/-- On the `2 × 2` diagram of the unknot the state on the diagonal, at the lower left corners
of the marked squares, has Maslov grading `-1`. -/
theorem maslovGrading_diagonalTwo_one : maslovGrading diagonalTwo 1 = -1 := by
  rw [maslovGrading, countJ, countJ, countJ, countI_statePoints_one_two,
    countI_statePoints_one_oPoints_diagonalTwo, countI_oPoints_diagonalTwo_statePoints_one,
    countI_oPoints_oPoints_diagonalTwo]
  norm_num

/-- On the `2 × 2` diagram of the unknot the other state has Maslov grading `0`: the two
generators of the grid complex of the unknot lie in gradings `0` and `-1`. -/
theorem maslovGrading_diagonalTwo_swap : maslovGrading diagonalTwo (Equiv.swap 0 1) = 0 := by
  rw [maslovGrading, countJ, countJ, countJ, countI_statePoints_swap_two,
    countI_statePoints_swap_oPoints_diagonalTwo, countI_oPoints_diagonalTwo_statePoints_swap,
    countI_oPoints_oPoints_diagonalTwo]
  norm_num

/-- The grading does not depend on the `X`-markings. -/
theorem maslovGrading_congr_O (G H : GridDiagram n) (h : G.O = H.O) (x : Equiv.Perm (Fin n)) :
    maslovGrading G x = maslovGrading H x := by
  rw [maslovGrading, maslovGrading, oPoints, oPoints, h]

/-- The state at the lower left corners of the squares marked `O` has Maslov grading `1 - n`. -/
theorem maslovGrading_lowerLeft (G : GridDiagram n) : maslovGrading G G.O = 1 - n := by
  rw [maslovGrading_eq_card]
  have h : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2 ∧ G.O p.1 ≤ G.O p.2).card =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.O p.1 < G.O p.2).card + n := by
    have hsplit : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2 ∧ G.O p.1 ≤ G.O p.2) =
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.O p.1 < G.O p.2) ∪
          Finset.univ.image fun i : Fin n => (i, i) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        rcases h1.lt_or_eq with h1 | rfl
        · exact Or.inl ⟨h1, lt_of_le_of_ne h2 fun h3 => h1.ne (G.O.injective h3)⟩
        · exact Or.inr ⟨i, rfl, rfl⟩
      · rintro (⟨h1, h2⟩ | ⟨k, rfl, rfl⟩)
        · exact ⟨h1.le, h2.le⟩
        · exact ⟨le_rfl, le_rfl⟩
    rw [hsplit, Finset.card_union_of_disjoint, Finset.card_image_of_injective _
      (fun i j h => (Prod.mk.inj h).1), Finset.card_univ, Fintype.card_fin]
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h2
    obtain ⟨k, rfl, rfl⟩ := h2
    exact lt_irrefl _ h1.1
  rw [h]
  push_cast
  ring

/-- The state at the upper left corners of the squares marked `O`, read on the torus, has Maslov
grading `0`: this is the normalisation of the grading. -/
theorem maslovGrading_upperLeft {m : ℕ} (G : GridDiagram (m + 1)) :
    maslovGrading G (G.O.trans (finRotate (m + 1))) = 0 := by
  rw [maslovGrading_eq_card, Finset.natCast_card_filter, Finset.natCast_card_filter,
    Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have key : ∀ p : Fin (m + 1) × Fin (m + 1),
      ((if p.1 < p.2 ∧ (G.O.trans (finRotate (m + 1))) p.1 < (G.O.trans (finRotate (m + 1))) p.2
          then (1 : ℚ) else 0) -
        (if p.1 ≤ p.2 ∧ (G.O.trans (finRotate (m + 1))) p.1 ≤ G.O p.2 then (1 : ℚ) else 0) -
        (if p.1 < p.2 ∧ G.O p.1 < (G.O.trans (finRotate (m + 1))) p.2 then (1 : ℚ) else 0) +
        (if p.1 < p.2 ∧ G.O p.1 < G.O p.2 then (1 : ℚ) else 0)) =
      if p = (G.O.symm (Fin.last m), G.O.symm (Fin.last m)) then -1 else 0 := by
    rintro ⟨i, j⟩
    have hx : ∀ k : Fin (m + 1),
        ((G.O k : ℕ) = m ∧ ((finRotate (m + 1)) (G.O k) : ℕ) = 0) ∨
          ((G.O k : ℕ) < m ∧ ((finRotate (m + 1)) (G.O k) : ℕ) = (G.O k : ℕ) + 1) := fun k => by
      rw [coe_finRotate]
      by_cases h : G.O k = Fin.last m
      · exact Or.inl ⟨by rw [h, Fin.val_last], by rw [if_pos h]⟩
      · exact Or.inr ⟨Fin.val_lt_last h, by rw [if_neg h]⟩
    have hinj : (G.O i : ℕ) = (G.O j : ℕ) ↔ (i : ℕ) = (j : ℕ) := by
      rw [← Fin.ext_iff, ← Fin.ext_iff, G.O.injective.eq_iff]
    have hlast : ∀ k : Fin (m + 1), k = G.O.symm (Fin.last m) ↔ (G.O k : ℕ) = m := fun k => by
      rw [Equiv.eq_symm_apply, Fin.ext_iff, Fin.val_last]
    simp only [Equiv.trans_apply, Fin.lt_def, Fin.le_def, Prod.mk.injEq, hlast]
    rcases hx i with ⟨ha, hxi⟩ | ⟨ha, hxi⟩ <;> rcases hx j with ⟨hb, hxj⟩ | ⟨hb, hxj⟩ <;>
      split_ifs <;> first | (norm_num; done) | omega
  rw [Finset.sum_congr rfl fun p _ => key p, Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  norm_num

/-- The pair count of the other presentation, for two injective families of lattice points. -/
theorem pairCount_image (f g : Fin n → ℕ × ℕ) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    pairCount (Finset.univ.image f) (Finset.univ.image g) =
      (Finset.univ.filter fun p : Fin n × Fin n =>
        (f p.1).1 < (g p.2).1 ∧ (f p.1).2 < (g p.2).2).card := by
  rw [pairCount, ← Finset.prodMap_image_product, Finset.filter_image,
    Finset.card_image_of_injective _ (hf.prodMap hg), Finset.univ_product_univ]
  rfl

/-- The grid diagram with the same markings in the presentation `Grid.Diagram`. -/
def toDiagram (G : GridDiagram n) : Grid.Diagram n :=
  ⟨G.O, G.X, G.ne⟩

/-- The Maslov grading agrees with the Maslov function `Grid.Diagram.maslov`, which is written
with doubled coordinates. -/
theorem maslovGrading_eq_diagram_maslov (G : GridDiagram n) (x : Equiv.Perm (Fin n)) :
    maslovGrading G x = ((toDiagram G).maslov x : ℚ) := by
  have hs : ∀ y : Equiv.Perm (Fin n),
      Function.Injective fun i : Fin n => (2 * (i : ℕ), 2 * (y i : ℕ)) := fun y i j h =>
    Fin.ext (Nat.eq_of_mul_eq_mul_left two_pos (Prod.mk.inj h).1)
  have hm : ∀ y : Equiv.Perm (Fin n),
      Function.Injective fun i : Fin n => (2 * (i : ℕ) + 1, 2 * (y i : ℕ) + 1) := fun y i j h =>
    Fin.ext (Nat.eq_of_mul_eq_mul_left two_pos (Nat.succ_injective (Prod.mk.inj h).1))
  rw [maslovGrading_eq_card, Diagram.maslov, symPairCount, statePointsB, markPoints,
    pairCount_image _ _ (hs x) (hs x), pairCount_image _ _ (hs x) (hm _),
    pairCount_image _ _ (hm _) (hs x), pairCount_image _ _ (hm _) (hm _)]
  have e1 : (Finset.univ.filter fun p : Fin n × Fin n =>
      2 * (p.1 : ℕ) < 2 * (p.2 : ℕ) ∧ 2 * (x p.1 : ℕ) < 2 * (x p.2 : ℕ)) =
      Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ x p.1 < x p.2 :=
    Finset.filter_congr fun p _ => by simp only [Fin.lt_def]; omega
  have e2 : (Finset.univ.filter fun p : Fin n × Fin n =>
      2 * (p.1 : ℕ) < 2 * (p.2 : ℕ) + 1 ∧ 2 * (x p.1 : ℕ) < 2 * ((toDiagram G).O p.2 : ℕ) + 1) =
      Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2 ∧ x p.1 ≤ G.O p.2 :=
    Finset.filter_congr fun p _ => by simp only [Fin.le_def, toDiagram]; omega
  have e3 : (Finset.univ.filter fun p : Fin n × Fin n =>
      2 * (p.1 : ℕ) + 1 < 2 * (p.2 : ℕ) ∧ 2 * ((toDiagram G).O p.1 : ℕ) + 1 < 2 * (x p.2 : ℕ)) =
      Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.O p.1 < x p.2 :=
    Finset.filter_congr fun p _ => by simp only [Fin.lt_def, toDiagram]; omega
  have e4 : (Finset.univ.filter fun p : Fin n × Fin n =>
      2 * (p.1 : ℕ) + 1 < 2 * (p.2 : ℕ) + 1 ∧
        2 * ((toDiagram G).O p.1 : ℕ) + 1 < 2 * ((toDiagram G).O p.2 : ℕ) + 1) =
      Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.O p.1 < G.O p.2 :=
    Finset.filter_congr fun p _ => by simp only [Fin.lt_def, toDiagram]; omega
  rw [e1, e2, e3, e4]
  push_cast
  ring

end Grid.MaslovSanity
