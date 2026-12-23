import Canon.Geometry.Tetrahedron
import Canon.Published.SixJ.EdgeSums
import Canon.RepresentationTheory.QuantumGroup.SixJ.Unitary
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Face sums and quadrilateral sums: values and first properties

The sums are read off from the end points of the edges and computed for some labels. Halved, they
are the limits of summation in Racah's formula, and a quadrilateral sum is never less than a face
sum exactly when the triangle inequalities hold on all four faces.
-/

namespace Published.SixJ.Sanity

open Finset Tetrahedron QuantumGroup

/-- The sums of the labels `1, 2, …, 6` and of the labels `1, 10, …, 10 ^ 5`, whose decimal digits
show the edges that occur. -/
theorem sums_values :
    faceSum ![1, 2, 3, 4, 5, 6] = ![6, 12, 12, 12] ∧
      quadSum ![1, 2, 3, 4, 5, 6] = ![12, 14, 16] ∧
      faceSum ![1, 10, 100, 1000, 10000, 100000] = ![111, 110001, 101010, 11100] ∧
      quadSum ![1, 10, 100, 1000, 10000, 100000] = ![11011, 101101, 110110] := by
  decide

/-- The face sums are the sums over the edges that avoid one vertex: the vertices `3, 0, 1, 2`, in
this order. -/
theorem faceSum_eq_sum_edges {R : Type*} [AddCommMonoid R] (x : Fin 6 → R) (a : Fin 4) :
    faceSum x a = ∑ e with (edgeEnds e).1 ≠ ![3, 0, 1, 2] a ∧ (edgeEnds e).2 ≠ ![3, 0, 1, 2] a,
      x e := by
  rw [Finset.sum_filter, Fin.sum_univ_six]
  fin_cases a <;> simp [faceSum, edgeEnds] <;> abel

/-- The quadrilateral sums are the sums over the edges outside one pair of opposite edges. -/
theorem quadSum_eq_sum_edges {R : Type*} [AddCommMonoid R] (x : Fin 6 → R) (b : Fin 3) :
    quadSum x b = ∑ e with e ≠ ![2, 1, 0] b ∧ e ≠ ![2, 1, 0] b + 3, x e := by
  rw [Finset.sum_filter, Fin.sum_univ_six]
  fin_cases b <;> simp [quadSum] <;> abel

/-- Every edge lies on two faces and on two quadrilaterals: the four face sums and the three
quadrilateral sums have the same total, twice the sum of the labels. -/
theorem sum_faceSum_eq_sum_quadSum {R : Type*} [AddCommMonoid R] (x : Fin 6 → R) :
    ∑ a, faceSum x a = 2 • ∑ e, x e ∧ ∑ b, quadSum x b = 2 • ∑ e, x e := by
  constructor <;> simp [faceSum, quadSum, Fin.sum_univ_succ, two_nsmul] <;> abel

/-- No face sum exceeds a quadrilateral sum exactly when the triangle inequalities hold on the four
faces. -/
theorem faceSum_le_quadSum_iff (x : Fin 6 → ℝ) :
    (∀ a b, faceSum x a ≤ quadSum x b) ↔
      ∀ f ∈ [(x 0, x 1, x 2), (x 0, x 4, x 5), (x 3, x 1, x 5), (x 3, x 4, x 2)],
        f.1 ≤ f.2.1 + f.2.2 ∧ f.2.1 ≤ f.1 + f.2.2 ∧ f.2.2 ≤ f.1 + f.2.1 := by
  simp only [Fin.forall_fin_succ, faceSum, quadSum]
  simp
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ⟨h7, h8, h9⟩, h10, h11, h12⟩
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ⟨h7, h8, h9⟩, h10, h11, h12⟩
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- In Racah's formula for integral colours the sum runs between the halves of these sums. -/
theorem racahFaceSum_eq (i j k l m n : ℕ) :
    (∀ a, racahFaceSum i j k l m n a = faceSum ![i, j, k, l, m, n] a / 2) ∧
      ∀ b, racahQuadSum i j k l m n b = quadSum ![i, j, k, l, m, n] b / 2 := by
  constructor
  · intro a
    fin_cases a <;> simp [racahFaceSum, faceSum] <;> congr 1 <;> ring
  · intro b
    fin_cases b <;> simp [racahQuadSum, quadSum] <;> congr 1 <;> ring

end Published.SixJ.Sanity
