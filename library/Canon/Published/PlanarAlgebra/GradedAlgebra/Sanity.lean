import Canon.Lemmas.Links.PlanarAlgebra.GradedAlgebra
import Canon.PlanarAlgebra.Shaded.Witnesses.Scalar
import Canon.Published.PlanarAlgebra.GradedAlgebra

/-!
# Tests for the graded algebras of a planar algebra
-/

namespace Published.PlanarAlgebra.GradedAlgebraSanity

open ShadedPlanar

universe u

/-! ### The tangles -/

/-- Two boxes with two strands on top and one strand on either side, one strand being joined on
top: the slices of the tangle, read upwards. -/
theorem word_joinPicture :
    (joinPicture 1 1 1 1 (by decide) (by decide)).word =
      [Slice.disc 0 false, Slice.disc 2 true, Slice.max 5, Slice.max 1] :=
  rfl

/-- Two boxes with different numbers of strands on top and without strands on the sides. -/
theorem word_joinPicture_noSides :
    (joinPicture 0 2 1 2 (by decide) (by decide)).word =
      [Slice.disc 0 false, Slice.disc 4 true, Slice.max 3, Slice.max 2] :=
  rfl

/-- The two strands on the sides of a box are led around it. -/
theorem word_turnPicture :
    (turnPicture 1 1).word =
      [Slice.min 0, Slice.min 1, Slice.disc 2 (), Slice.max 1, Slice.max 0] :=
  rfl

/-- The third and the fourth strand on top are joined. -/
theorem word_capPicture : (capPicture 3 1).word = [Slice.disc 0 (), Slice.max 2] :=
  rfl

/-- The third strand on the right side, which follows the two strands on top, is joined to the next
strand, which is the lowest one on the left side. -/
theorem word_closePicture : (closePicture 2 1).word = [Slice.disc 0 (), Slice.max 4] :=
  rfl

/-! ### The laws of the algebra -/

section Laws

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ} {k : ℕ}

/-- The product is associative. -/
theorem gradedMul_assoc (h : IsSubfactor O δ) (a b c : GradedBoxes P k) :
    gradedMul O (gradedMul O a b) c = gradedMul O a (gradedMul O b c) :=
  PlanarAlgebra.gradedMul_assoc h a b c

/-- The unit consists of the strands on the sides. -/
theorem one_gradedMul (h : IsSubfactor O δ) (a : GradedBoxes P k) :
    gradedMul O (DirectSum.of (fun n => P (false, n + k)) 0 (O.unit false (0 + k))) a = a ∧
      gradedMul O a (DirectSum.of (fun n => P (false, n + k)) 0 (O.unit false (0 + k))) = a :=
  ⟨PlanarAlgebra.one_gradedMul h a, PlanarAlgebra.gradedMul_one h a⟩

/-- The involution is an involution and exchanges the factors of a product. -/
theorem dagger_gradedMul (h : IsSubfactor O δ) (a b : GradedBoxes P k) :
    dagger O (dagger O a) = a ∧
      dagger O (gradedMul O a b) = gradedMul O (dagger O b) (dagger O a) :=
  ⟨PlanarAlgebra.dagger_dagger h a, PlanarAlgebra.dagger_gradedMul h a b⟩

/-- The trace is a trace, and it is one on the unit. -/
theorem gradedTrace_comm (h : IsSubfactor O δ) (a b : GradedBoxes P k) :
    gradedTrace O (gradedMul O a b) = gradedTrace O (gradedMul O b a) ∧
      gradedTrace O (DirectSum.of (fun n => P (false, n + k)) 0 (O.unit false (0 + k))) = 1 :=
  ⟨gradedTrace_gradedMul_comm h a b, gradedTrace_one h⟩

/-- The inner product of `a` and `b` is the trace of `b† a`, and it is positive definite. -/
theorem gradedForm_eq (h : IsSubfactor O δ) (a b : GradedBoxes P k) :
    gradedForm O a b = gradedTrace O (gradedMul O (dagger O b) a) ∧
      (a ≠ 0 → ∃ r : ℝ, 0 < r ∧ gradedForm O a a = (r : ℂ)) :=
  ⟨(gradedTrace_dagger_gradedMul h a b).symm, gradedForm_self_pos h a⟩

/-- Boxes without strands on top form the algebra `P (+, k)` with the opposite product. -/
theorem gradedMul_degree_zero (h : IsSubfactor O δ) (x y : P (false, 0 + k)) :
    gradedMul O (DirectSum.of (fun n => P (false, n + k)) 0 x)
        (DirectSum.of (fun n => P (false, n + k)) 0 y) =
      DirectSum.of (fun n => P (false, n + k)) 0 (O.mul y x) ∧
    dagger O (DirectSum.of (fun n => P (false, n + k)) 0 x) =
      DirectSum.of (fun n => P (false, n + k)) 0 (O.star x) :=
  ⟨gradedMul_of_zero h x y, dagger_of_zero h x⟩

/-- The conditional expectation preserves the trace, and a box with a further strand below it is
sent to the box. -/
theorem gradedExpectation_eq (h : IsSubfactor O δ) (a : GradedBoxes P (k + 1)) {n : ℕ}
    (x : P (false, n + k)) (T : Picture (fun _ : Unit => ((false, n + k) : Colour))
      (false, n + (k + 1))) (hT : T.word = [Slice.disc 0 (), Slice.min (2 * n + k)]) :
    gradedTrace O (gradedExpectation O a) = gradedTrace O a ∧
      gradedExpectation O (DirectSum.of (fun n => P (false, n + (k + 1))) n
        (O.act T fun _ => x)) = DirectSum.of (fun n => P (false, n + k)) n x :=
  ⟨gradedTrace_gradedExpectation h a, gradedExpectation_strand h x T hT⟩

/-- Joining the last two strands on top is joining a cup with both its strands. -/
theorem capTop_eq (h : IsSubfactor O δ) {n : ℕ} (x : P (false, n + 1 + k))
    (T : Picture (Empty.elim : Empty → Colour) (false, 1 + k))
    (hT : T.word = mins 0 k ++ [Slice.min 0]) :
    capTop O (DirectSum.of (fun n => P (false, n + k)) (n + 1) x) =
      DirectSum.of (fun n => P (false, n + k)) (n + 1 + 1 - 2)
        (joinBoxes O 2 (by omega) (by omega) x (O.act T nofun)) :=
  capTop_of_eq_joinBoxes h x T hT

end Laws

/-! ### The planar algebra of index one -/

/-- In the planar algebra of index one all diagrams are equal, and the product of two boxes with two
strands on top has one term for each of the three numbers of joined strands. -/
theorem gradedMul_scalar (x y : ℂ) :
    gradedMul (⟨fun T x => ((discs T.word).map x).prod, fun z => (starRingEnd ℂ) z⟩ :
        Operations fun _ : Colour => ℂ) (k := 0) (DirectSum.of (fun _ : ℕ => ℂ) 1 x)
        (DirectSum.of (fun _ : ℕ => ℂ) 1 y) =
      DirectSum.of (fun _ : ℕ => ℂ) 2 (x * y) + DirectSum.of (fun _ : ℕ => ℂ) 1 (x * y) +
        DirectSum.of (fun _ : ℕ => ℂ) 0 (x * y) := by
  refine (gradedMul_of_of scalarOperations_isSubfactor (k := 0) (m := 1) (n := 1) x y).trans ?_
  refine (Finset.sum_congr rfl fun i _ => congrArg _ ?_).trans
    (Fin.sum_univ_three fun i : Fin 3 => DirectSum.of (fun _ : ℕ => ℂ) (1 + 1 - i) (x * y))
  simp [joinBoxes, joinPicture, scalarOperations, discs_cons, discs_append, discs_maxes,
    Slice.name?]

end Published.PlanarAlgebra.GradedAlgebraSanity
