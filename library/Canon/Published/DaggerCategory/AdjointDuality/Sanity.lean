import Canon.Published.DaggerCategory.AdjointDuality
import Canon.Lemmas.CategoryTheory.Dagger.GradedLinesPivotal
import Canon.Models.HilbZ2

/-!
# Tests for the adjoint of a duality

* Taking the adjoint twice gives the duality back, and the mates of adjoint morphisms for the
  adjoint dualities are the adjoints of the mates.
* The standard duality of a finite-dimensional Hilbert space with itself is its own adjoint.
* A duality of a line with itself whose coevaluation has the scalar `2 i` has an adjoint whose
  coevaluation has the scalar `i / 2`; exchanging the two factors would leave the scalar `2 i`.
-/

namespace Published.DaggerCategory

namespace AdjointDualitySanity

open CategoryTheory MonoidalCategory

universe v u

section General

variable {C : Type u} [Category.{v} C] [CategoryTheory.DaggerCategory C] [MonoidalCategory C]

omit [CategoryTheory.DaggerCategory C] in
/-- Two dualities with the same coevaluation and the same evaluation are equal. -/
theorem exactPairing_ext {X Y : C} {p q : ExactPairing X Y}
    (h : p.coevaluation' = q.coevaluation') (h' : p.evaluation' = q.evaluation') : p = q := by
  obtain ⟨a, b, _, _⟩ := p
  obtain ⟨c, d, _, _⟩ := q
  obtain rfl : a = c := h
  obtain rfl : b = d := h'
  rfl

variable [IsDaggerMonoidal C]

/-- Property. The adjoint of the adjoint of a duality is the duality. -/
theorem adjointDuality_adjointDuality {X Y : C} (p : ExactPairing X Y) :
    adjointDuality (adjointDuality p) = p :=
  exactPairing_ext (DaggerCategory.dagger_dagger _) (DaggerCategory.dagger_dagger _)

/-- Property. Let `X'` and `Y'` be duals of `X` and `Y`. The mate `X' ⟶ Y'` of the adjoint of a
morphism `f : X ⟶ Y` for the adjoint dualities is the adjoint of the mate `Y' ⟶ X'` of `f`. -/
theorem leftAdjointMate_dagger {X Y X' Y' : C} (p : ExactPairing X X') (q : ExactPairing Y Y')
    (f : X ⟶ Y) :
    letI : HasRightDual X := { rightDual := X', exact := p }
    letI : HasRightDual Y := { rightDual := Y', exact := q }
    letI : HasLeftDual X := { leftDual := X', exact := adjointDuality p }
    letI : HasLeftDual Y := { leftDual := Y', exact := adjointDuality q }
    (ᘁ(f†)) = (fᘁ)† := by
  simp only [leftAdjointMate, rightAdjointMate, DaggerCategory.dagger_comp, dagger_whiskerLeft,
    dagger_whiskerRight, dagger_hom_of_isUnitary, dagger_inv_of_isUnitary, Category.assoc]
  rw [associator_naturality_middle_assoc]
  rfl

end General

section HilbertSpaces

open HilbZ2 HMat

/-- Example. The standard duality `1 ↦ Σ eₐ ⊗ eₐ` of a finite-dimensional Hilbert space with itself
is its own adjoint. -/
theorem adjointDuality_exactPairing (X : HMat) :
    adjointDuality (exactPairing X) = exactPairing X := by
  refine exactPairing_ext (HMat.hom_ext fun a b => ?_) (HMat.hom_ext fun a b => ?_)
  · change star (cap X b a) = cup X a b
    simp [cup, cap]
  · change star (cup X b a) = cap X a b
    simp [cup, cap]

end HilbertSpaces

section Lines

open RibbonBalancedSanity Complex

/-- Value. If the coevaluation of a duality of the line of degree `0` with itself has the scalar
`2 i`, then the coevaluation of its adjoint has the scalar `i / 2`. -/
theorem coevaluation_adjointDuality_line (p : ExactPairing (⟨0⟩ : Ln ℤ) ⟨0⟩)
    (hp : v p.coevaluation' = 2 * I) : v (adjointDuality p).coevaluation' = I / 2 := by
  have h := congrArg v p.evaluation_coevaluation'
  simp only [v_comp, v_whiskerRight, v_whiskerLeft, v_associator_hom, v_leftUnitor_hom,
    v_rightUnitor_inv, hp] at h
  have h' : v p.evaluation' = -I / 2 := by
    linear_combination (-I / 2) * h + v p.evaluation' * I_sq
  change star (v p.evaluation') = I / 2
  simp [h']

end Lines

end AdjointDualitySanity

end Published.DaggerCategory
