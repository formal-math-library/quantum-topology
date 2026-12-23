import Canon.Published2.TemperleyLieb.MeanderMatrix
import Canon.Published2.PlanarDiagram.Sanity
import Canon.Lemmas.TemperleyLieb.Count
import Canon.Lemmas.TemperleyLieb.GramForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Tests for the meander matrix

Values: the determinants for two, four and six points are those of the formula of Di Francesco,
Golinelli and Guitter: `δ`, `δ² (δ² - 1)` and `δ⁵ (δ² - 1)⁴ (δ² - 2)`; for an odd number of points
the matrix is empty.
Properties: the matrix is symmetric; its entries are the coefficients by which the Temperley–Lieb
category composes a matching with the mirror image of another one; it is the Gram matrix of the link
states without defects.
-/

namespace Published2.TemperleyLiebMeanderMatrixSanity

open Published2.TemperleyLieb TemperleyLiebB

variable {k : Type*} [CommRing k] (δ : k) {n : ℕ}

/-- The meander matrix is symmetric. -/
theorem isSymm_meanderMatrix : (meanderMatrix δ n).IsSymm :=
  Matrix.ext fun a b => congrArg (δ ^ ·) (PlanarDiagramSanity.meanderCircles_comm b a)

/-- A matching followed by the mirror image of another one is a multiple of the empty diagram, and
the coefficient is the entry of the meander matrix. -/
theorem compose_single_flipLin (a b : Diagram 0 n) :
    compose δ (Finsupp.single a 1) (flipLin (Finsupp.single b 1)) =
      Finsupp.single (Diagram.id 0) (meanderMatrix δ n a b) := by
  rw [flipLin_single, PlanarDiagramSanity.compose_single, meanderMatrix, Matrix.of_apply,
    PlanarDiagramSanity.meanderCircles_top]
  exact congrArg (Finsupp.single · _) ((by decide : ∀ c : Diagram 0 0, c = Diagram.id 0) _)

/-- The meander matrix is the Gram matrix of the link states without defects. -/
theorem meanderMatrix_eq_gram (a b : MonicDiagram 0 n) :
    meanderMatrix δ n a.1 b.1 = gram δ 0 n a b := by
  rw [← compose_flipLin_apply_id, compose_single_flipLin, Finsupp.single_eq_same]
  exact (isSymm_meanderMatrix δ).apply _ _

/-- An odd number of points has no matching. -/
theorem isEmpty_of_odd (h : Odd n) : IsEmpty (Diagram 0 n) := by
  rw [← Fintype.card_eq_zero_iff, card_diagram, Nat.zero_add, if_neg (Nat.not_even_iff_odd.2 h)]

/-- The determinant of the meander matrix, computed with any list of the matchings and any table of
the numbers of circles that they form. -/
theorem det_meanderMatrix {r : ℕ} (l : Fin r → Diagram 0 n) (hl : Function.Injective l)
    (hcard : Fintype.card (Diagram 0 n) = r) (c : Fin r → Fin r → ℕ)
    (hc : ∀ i j, PlanarDiagram.meanderCircles (l i) (l j) = c i j) :
    (meanderMatrix δ n).det = (Matrix.of fun i j => δ ^ c i j).det := by
  have h : Function.Bijective l :=
    (Fintype.bijective_iff_injective_and_card l).2 ⟨hl, (Fintype.card_fin r).trans hcard.symm⟩
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective l h)]
  exact congrArg Matrix.det (Matrix.ext fun i j => congrArg (δ ^ ·) (hc i j))

/-- Two points have one matching, which forms a circle with itself. -/
theorem det_two : (meanderMatrix δ 2).det = δ := by
  rw [det_meanderMatrix δ ![Diagram.arcUp] (by decide) (by decide) ![![1]] (by decide)]
  simp

/-- Two neighbouring arcs. -/
def neighbours : Diagram 0 4 :=
  Diagram.arcUp.tensor Diagram.arcUp

/-- Two nested arcs. -/
def nested : Diagram 0 4 :=
  Diagram.arcUp.comp (((Diagram.id 1).tensor Diagram.arcUp).tensor (Diagram.id 1))

/-- The determinant for four points, which have two matchings. -/
theorem det_four : (meanderMatrix δ 4).det = δ ^ 2 * (δ ^ 2 - 1) := by
  rw [det_meanderMatrix δ ![neighbours, nested] (by decide) (by decide) ![![2, 1], ![1, 2]]
    (by decide), Matrix.det_fin_two]
  simp
  ring

/-- The determinant for six points, which have five matchings. -/
theorem det_six : (meanderMatrix δ 6).det = δ ^ 5 * (δ ^ 2 - 1) ^ 4 * (δ ^ 2 - 2) := by
  have hcard : Fintype.card (Diagram 0 6) = 5 := by
    rw [card_diagram, if_pos (by decide)]
    exact catalan_three
  rw [det_meanderMatrix δ ![neighbours.tensor Diagram.arcUp, nested.tensor Diagram.arcUp,
    Diagram.arcUp.tensor nested,
    Diagram.arcUp.comp (((Diagram.id 1).tensor neighbours).tensor (Diagram.id 1)),
    Diagram.arcUp.comp (((Diagram.id 1).tensor nested).tensor (Diagram.id 1))] (by decide) hcard
    ![![3, 2, 2, 1, 2], ![2, 3, 1, 2, 1], ![2, 1, 3, 2, 1], ![1, 2, 2, 3, 2], ![2, 1, 1, 2, 3]]
    (by decide)]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

end Published2.TemperleyLiebMeanderMatrixSanity
