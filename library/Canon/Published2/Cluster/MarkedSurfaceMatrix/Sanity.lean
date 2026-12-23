import Canon.Lemmas.Surface.IdealTriangulation.SkewAdjacency
import Canon.Lemmas.Surface.IdealVertex
import Canon.Published2.Cluster.MarkedSurfaceMatrix
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for exchange matrices of marked surfaces

* These matrices are skew-symmetric and their entries are between `-2` and `2`.
* The pentagon gives the matrix of type `A₂`; the matrix with the entries `3` and `-3` does not come
  from a marked surface, and neither does its exchange type.
* A matrix and its mutations have the same exchange type.
-/

namespace Published2.Cluster.MarkedSurfaceMatrixSanity

open _root_.Cluster Surface

variable {n : Type*} {A : Matrix n n ℤ}

/-- The entries of an exchange matrix of a marked surface, read off the triangulation. -/
theorem apply_eq {S : Type} [TopologicalSpace S] {F E : Type} [Fintype F] [DecidableEq E]
    {T : IdealTriangulation S F E} {e : n ≃ {e : E // ¬ T.IsBoundaryEdge e}}
    (h : Matrix.reindex e e A = principalPart T.exchangeMatrix) (i j : n) :
    A i j = T.skewAdjacency (e i) (e j) := by
  have h1 := congrFun (congrFun h (e i)) (e j)
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply] at h1
  exact h1

/-- Exchange matrices of marked surfaces are skew-symmetric. -/
theorem apply_eq_neg (h : IsMarkedSurfaceMatrix A) (i j : n) : A i j = -A j i := by
  obtain ⟨S, _, F, E, _, _, T, e, -, -, hA⟩ := h
  rw [apply_eq hA, apply_eq hA, T.skewAdjacency_apply_eq_neg]

/-- The entries of an exchange matrix of a marked surface are at most `2`. -/
theorem apply_le_two (h : IsMarkedSurfaceMatrix A) (i j : n) : A i j ≤ 2 := by
  obtain ⟨S, _, F, E, _, _, T, e, -, -, hA⟩ := h
  rw [apply_eq hA]
  calc T.skewAdjacency (e i) (e j)
      ≤ ∑ f, ∑ k : Fin 3, if T.side f (k + 1) = e j then 1 else 0 := by
        refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun k _ => ?_
        refine (sub_le_self _ (by positivity)).trans ?_
        by_cases h : T.side f (k + 1) = e j
        · rw [if_pos h]; split_ifs <;> norm_num
        · rw [if_neg h, if_neg fun h' => h h'.2]
    _ = ((Finset.univ.filter fun p : F × Fin 3 => T.side p.1 (p.2 + 1) = e j).card : ℤ) := by
        rw [← Finset.univ_product_univ, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
        simp
    _ ≤ 2 := by
        norm_cast
        refine not_lt.1 fun hlt => ?_
        obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hlt
        rw [Finset.mem_filter_univ] at ha hb hc
        have key : ∀ p q : F × Fin 3, (p.1, p.2 + 1) = (q.1, q.2 + 1) → p = q := fun p q h =>
          Prod.ext (congrArg Prod.fst h :) (add_right_cancel (congrArg Prod.snd h :))
        rcases T.side_le_two (a.1, a.2 + 1) (b.1, b.2 + 1) (c.1, c.2 + 1) (ha.trans hb.symm)
          (hb.trans hc.symm) with h1 | h1 | h1
        exacts [hab (key _ _ h1), hbc (key _ _ h1), hac (key _ _ h1)]

/-- The sides of the three triangles of a pentagon cut by the two diagonals `5` and `6` from one
vertex; the sides of the pentagon are `0, 1, 2, 3, 4` in counterclockwise order. -/
def pentagonSide : Fin 3 → Fin 3 → Fin 7 := ![![0, 1, 5], ![5, 2, 6], ![6, 3, 4]]

/-- The pentagon cut into three triangles. -/
noncomputable def pentagon : IdealTriangulation (IdealRealization pentagonSide) (Fin 3) (Fin 7) :=
  IdealTriangulation.ofSide pentagonSide (by decide) (by unfold SideLeTwo; decide)

/-- The sides of the pentagon are its boundary edges. -/
theorem isBoundaryEdge_pentagon (e : Fin 7) : pentagon.IsBoundaryEdge e ↔ e ≠ 5 ∧ e ≠ 6 := by
  have key : ∀ e : Fin 7, (∃! p : Fin 3 × Fin 3, pentagonSide p.1 p.2 = e) ↔ e ≠ 5 ∧ e ≠ 6 := by
    unfold ExistsUnique
    decide
  exact key e

/-- The numbering of the vertices of the pentagon. -/
def label : Fin 3 × Fin 3 → Fin 5 := fun p => ![![0, 1, 2], ![0, 2, 3], ![0, 3, 4]] p.1 p.2

/-- The two diagonals of the pentagon. -/
def diagonals : Fin 2 ≃ {e : Fin 7 // ¬ pentagon.IsBoundaryEdge e} where
  toFun i := ⟨![5, 6] i, fun h => by
    have := (isBoundaryEdge_pentagon _).1 h
    fin_cases i <;> simp at this⟩
  invFun e := if (e : Fin 7) = 5 then 0 else 1
  left_inv i := by fin_cases i <;> simp
  right_inv e := by
    have h : (e : Fin 7) = 5 ∨ (e : Fin 7) = 6 := by
      have := e.2
      rw [isBoundaryEdge_pentagon] at this
      tauto
    rcases h with h | h <;> exact Subtype.ext (by simp [h])

/-- Glued corners of the pentagon have the same number. -/
theorem label_eq (p q : Fin 3 × Fin 3) (h : CornerGlued pentagon.side p q) : label p = label q := by
  revert p q
  change ∀ p q : Fin 3 × Fin 3, CornerGlued pentagonSide p q → label p = label q
  unfold CornerGlued
  decide

/-- **Example.** The pentagon gives the matrix of type `A₂`. -/
theorem isMarkedSurfaceMatrix_pentagon : IsMarkedSurfaceMatrix !![0, -1; 1, 0] := by
  refine ⟨IdealRealization pentagonSide, inferInstance, Fin 3, Fin 7, inferInstance, inferInstance,
    pentagon, diagonals, fun v => ?_, fun x => ?_, ?_⟩
  · obtain ⟨f, k, rfl⟩ := IdealTriangulation.exists_vertex_eq pentagon v
    have key : ∀ f k : Fin 3, (pentagonSide f k ≠ 5 ∧ pentagonSide f k ≠ 6) ∨
        (pentagonSide f (k + 2) ≠ 5 ∧ pentagonSide f (k + 2) ≠ 6) ∨ f = 1 ∧ k = 0 := by decide
    rcases key f k with h | h | ⟨rfl, rfl⟩
    · exact ⟨f, k, (isBoundaryEdge_pentagon _).2 h, Or.inl rfl⟩
    · exact ⟨f, k + 2, (isBoundaryEdge_pentagon _).2 h, Or.inr (by
        rw [add_assoc, show (2 + 1 : Fin 3) = 0 from rfl, add_zero])⟩
    · exact ⟨0, 0, (isBoundaryEdge_pentagon _).2 (by decide), Or.inl
        (pentagon.vertex_eq_of_side_eq (f := 0) (k := 2) (g := 1) (l := 0) rfl (by decide)).2⟩
  · have hlab : ∀ f : Fin 3, label (f, 0) ≠ label (f, 1) := by decide
    have hx : x ∈ ⋃ f, pentagon.faceSet f := pentagon.iUnion_faceSet ▸ Set.mem_univ x
    obtain ⟨f, hf⟩ := Set.mem_iUnion.1 hx
    refine ⟨pentagon.vertex f 0, ⟨f, 0, ⟨x, hf, mem_connectedComponent⟩, rfl⟩,
      pentagon.vertex f 1, ⟨f, 1, ⟨x, hf, mem_connectedComponent⟩, rfl⟩,
      pentagon.vertex_ne_of_label label label_eq (hlab f)⟩
  · rw [← Equiv.eq_symm_apply]
    ext i j
    have h56 : pentagon.skewAdjacency 5 5 = 0 ∧ pentagon.skewAdjacency 5 6 = -1 ∧
      pentagon.skewAdjacency 6 5 = 1 ∧ pentagon.skewAdjacency 6 6 = 0 := by decide
    fin_cases i <;> fin_cases j
    exacts [h56.1.symm, h56.2.1.symm, h56.2.2.1.symm, h56.2.2.2.symm]

/-- **Non-example.** The matrix with the entries `3` and `-3` is no exchange matrix of a marked
surface. -/
theorem not_isMarkedSurfaceMatrix_three : ¬ IsMarkedSurfaceMatrix !![0, 3; -3, 0] := fun h =>
  absurd (apply_le_two h 0 1) (by decide)

/-- An exchange matrix of a marked surface has the exchange type of one. -/
theorem hasMarkedSurfaceType [DecidableEq n] (h : IsMarkedSurfaceMatrix A) :
    HasMarkedSurfaceType A :=
  ⟨A, ⟨Equiv.refl n, .refl⟩, h⟩

/-- The exchange type of a matrix that comes from a marked surface is shared by its mutations. -/
theorem hasMarkedSurfaceType_mutation {n : Type*} [DecidableEq n] {A : Matrix n n ℤ} (i : n)
    (h : HasMarkedSurfaceType (matrixMutation id A i)) : HasMarkedSurfaceType A := by
  obtain ⟨B, ⟨e, he⟩, hB⟩ := h
  refine ⟨B, ⟨e, .head ⟨e i, ?_⟩ he⟩, hB⟩
  ext j k
  simp [matrixMutation, Equiv.symm_apply_eq]

/-- A mutation of a skew-symmetric `2 × 2` matrix changes its sign. -/
theorem matrixMutation_fin_two {X : Matrix (Fin 2) (Fin 2) ℤ} (h0 : X 0 0 = 0) (h1 : X 1 1 = 0)
    (h2 : X 0 1 = -X 1 0) (i : Fin 2) : matrixMutation id X i = -X := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [matrixMutation, h0, h1, h2, mul_comm |X 1 0|]

/-- **Non-example.** The exchange type of the matrix with the entries `3` and `-3` does not come
from a marked surface. -/
theorem not_hasMarkedSurfaceType_three : ¬ HasMarkedSurfaceType !![0, 3; -3, 0] := by
  rintro ⟨B, ⟨e, he⟩, hB⟩
  have key : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, Relation.ReflTransGen
      (fun X Y : Matrix (Fin 2) (Fin 2) ℤ => ∃ i, Y = matrixMutation id X i)
        (Matrix.reindex e e !![0, 3; -3, 0]) X →
      X 0 0 = 0 ∧ X 1 1 = 0 ∧ (X 0 1 = 3 ∨ X 1 0 = 3) ∧ X 0 1 = -X 1 0 := by
    intro X hX
    induction hX with
    | refl =>
      clear he
      revert e
      decide
    | tail _ h ih =>
      obtain ⟨i, rfl⟩ := h
      rw [matrixMutation_fin_two ih.1 ih.2.1 ih.2.2.2]
      obtain ⟨h0, h1, h2, h3⟩ := ih
      simp only [Matrix.neg_apply]
      omega
  rcases (key B he).2.2.1 with h | h
  · exact absurd (apply_le_two hB 0 1) (by rw [h]; decide)
  · exact absurd (apply_le_two hB 1 0) (by rw [h]; decide)

end Published2.Cluster.MarkedSurfaceMatrixSanity
