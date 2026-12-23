import Canon.Lemmas.Links3.Frobenius.ExactPairing
import Canon.Lemmas.Links3.Frobenius.Objects
import Canon.Published3.Frobenius.Pairing
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Tests of the Frobenius pairing and of the transpose

* The pairing and the copairing satisfy the two zigzag identities, so they make a Frobenius object a
  dual of itself.
* The transpose is the adjoint mate of Mathlib for these self-dualities. It is the only morphism
  with the adjoint relation `⟨f' y, x⟩ = ⟨y, f x⟩`, and it reverses composites.
* The transpose of the multiplication by an element on the left is the multiplication by it on the
  right, for every Frobenius object, symmetric or not.
* For a Frobenius homomorphism the transpose is a two-sided inverse. So every Frobenius homomorphism
  is an isomorphism, in any monoidal category.
* Values in `ℚ × ℚ` with the sum of the coordinates: `⟨(a, b), (c, d)⟩ = a c + b d`, and the
  transpose of `(a, b) ↦ (a, a)` is `(a, b) ↦ (a + b, 0)`, which is no inverse.
* They are the evaluation and the coevaluation of the duality that the library has for a Frobenius
  object.
-/

namespace Published3.Frobenius.PairingTests

open CategoryTheory MonoidalCategory MonObj ComonObj

open scoped TensorProduct

universe v u

section Category

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The first zigzag identity of the copairing and the pairing. -/
theorem copairing_comp_pairing (X : C) [FrobeniusObj X] :
    X ◁ copairing X ≫ (α_ X X X).inv ≫ pairing X ▷ X = (ρ_ X).hom ≫ (λ_ X).inv :=
  zigzag_right X

/-- **A Frobenius object is its own dual.** The copairing is the coevaluation and the pairing is the
evaluation. -/
@[instance_reducible]
def selfDuality (X : C) [FrobeniusObj X] : ExactPairing X X where
  coevaluation' := copairing X
  evaluation' := pairing X
  coevaluation_evaluation' := zigzag_right X
  evaluation_coevaluation' := zigzag_left X

/-- A Frobenius object as its own right dual. -/
@[instance_reducible]
def selfDual (X : C) [FrobeniusObj X] : HasRightDual X :=
  @HasRightDual.mk C _ _ X X (selfDuality X)

/-- The transpose is the adjoint mate of Mathlib for the self-dualities. -/
theorem transpose_eq_rightAdjointMate {X Y : C} [FrobeniusObj X] [FrobeniusObj Y] (f : X ⟶ Y) :
    transpose f = @rightAdjointMate C _ _ X Y (selfDual X) (selfDual Y) f :=
  rfl

/-- The adjoint relation `⟨f' y, x⟩ = ⟨y, f x⟩`. -/
theorem transpose_whiskerRight_pairing {X Y : C} [FrobeniusObj X] [FrobeniusObj Y] (f : X ⟶ Y) :
    transpose f ▷ X ≫ pairing X = Y ◁ f ≫ pairing Y :=
  @rightAdjointMate_comp_evaluation C _ _ X Y (selfDual X) (selfDual Y) f

/-- The transpose is the only morphism with the adjoint relation. -/
theorem eq_transpose {X Y : C} [FrobeniusObj X] [FrobeniusObj Y] (f : X ⟶ Y) (g : Y ⟶ X)
    (h : g ▷ X ≫ pairing X = Y ◁ f ≫ pairing Y) : g = transpose f := by
  let := selfDual X
  have key (k : Y ⟶ X) : tensorRightHomEquiv Y X Xᘁ (𝟙_ C) (k ▷ X ≫ pairing X) = k ≫ (λ_ X).inv :=
    tensorRightHomEquiv_whiskerRight_comp_evaluation (X := X) k
  rw [← cancel_mono (λ_ X).inv, ← key, ← key, h, transpose_whiskerRight_pairing]

/-- The transpose of the identity is the identity. -/
theorem transpose_id (X : C) [FrobeniusObj X] : transpose (𝟙 X) = 𝟙 X :=
  (eq_transpose _ _ (by simp)).symm

/-- The transpose reverses composites. -/
theorem transpose_comp {X Y Z : C} [FrobeniusObj X] [FrobeniusObj Y] [FrobeniusObj Z] (f : X ⟶ Y)
    (g : Y ⟶ Z) : transpose (f ≫ g) = transpose g ≫ transpose f := by
  refine (eq_transpose _ _ ?_).symm
  rw [comp_whiskerRight, Category.assoc, transpose_whiskerRight_pairing, ← whisker_exchange_assoc,
    transpose_whiskerRight_pairing, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The transpose of the multiplication by `a` on the left is the multiplication by `a` on the
right. -/
theorem transpose_mulLeft (X : C) [FrobeniusObj X] (a : 𝟙_ C ⟶ X) :
    transpose ((λ_ X).inv ≫ a ▷ X ≫ μ[X]) = (ρ_ X).inv ≫ X ◁ a ≫ μ[X] := by
  refine (eq_transpose _ _ ?_).symm
  simp [pairing]

/-- For a homomorphism of monoids that preserves the counit, the transpose is a retraction. -/
theorem comp_transpose {X Y : C} [FrobeniusObj X] [FrobeniusObj Y] (f : X ⟶ Y) [IsMonHom f]
    (h : f ≫ ε[Y] = ε[X]) : f ≫ transpose f = 𝟙 X := by
  rw [← transpose_id X]
  refine eq_transpose _ _ ?_
  rw [comp_whiskerRight, Category.assoc, transpose_whiskerRight_pairing, pairing, pairing,
    ← tensorHom_def_assoc, ← IsMonHom.mul_hom_assoc, h, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- For a homomorphism of comonoids that preserves the unit, the transpose is a section. -/
theorem transpose_comp_self {X Y : C} [FrobeniusObj X] [FrobeniusObj Y] (f : X ⟶ Y) [IsComonHom f]
    (h : η[X] ≫ f = η[Y]) : transpose f ≫ f = 𝟙 Y := by
  let := selfDual X
  let := selfDual Y
  have h₁ : copairing Y ≫ Y ◁ transpose f = copairing X ≫ f ▷ X :=
    coevaluation_comp_rightAdjointMate f
  have h₂ : copairing Y ≫ Y ◁ (transpose f ≫ f) = copairing Y := by
    rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% h₁, ← tensorHom_def, copairing, copairing,
      Category.assoc, ← IsComonHom.hom_comul, reassoc_of% h]
  let := selfDuality Y
  have key (k : Y ⟶ Y) :
      (tensorLeftHomEquiv (𝟙_ C) Y Y Y).symm (copairing Y ≫ Y ◁ k) = (ρ_ Y).hom ≫ k :=
    tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft (Y := Y) (Y' := Y) k
  rw [← cancel_epi (ρ_ Y).hom, ← key, ← key, h₂, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- **Every Frobenius homomorphism is an isomorphism**, with the transpose as its inverse. -/
@[simps]
def isoOfFrobeniusHom {X Y : C} [FrobeniusObj X] [FrobeniusObj Y] (f : X ⟶ Y) [IsFrobeniusHom f] :
    X ≅ Y where
  hom := f
  inv := transpose f
  hom_inv_id := comp_transpose f (IsComonHom.hom_counit f)
  inv_hom_id := transpose_comp_self f (IsMonHom.one_hom f)

end Category

section Pair

attribute [local instance] pairObj

/-- The pairing of `ℚ × ℚ` with the sum of the coordinates as counit is
`⟨(a, b), (c, d)⟩ = a c + b d`. -/
theorem pairing_pairObj (x y : ℚ × ℚ) :
    (pairing (ModuleCat.of ℚ (ℚ × ℚ))).hom (x ⊗ₜ[ℚ] y) = x.1 * y.1 + x.2 * y.2 :=
  rfl

/-- The copairing of `ℚ × ℚ` is `(1, 0) ⊗ (1, 0) + (0, 1) ⊗ (0, 1)`. -/
theorem copairing_pairObj :
    (copairing (ModuleCat.of ℚ (ℚ × ℚ))).hom (1 : ℚ) =
      ((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ) + ((0, 1) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ) := by
  show Coalgebra.comul (R := ℚ) ((1, 1) : ℚ × ℚ) = _
  simp [_root_.Prod.comul_apply]

/-- In `ℚ × ℚ` the transpose of `(a, b) ↦ (a, a)` is `(a, b) ↦ (a + b, 0)`. -/
theorem transpose_pairObj :
    transpose (ModuleCat.ofHom ((LinearMap.fst ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ))) =
      ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ ∘ₗ (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ)) := by
  refine (eq_transpose _ _ (ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_))).symm
  show (x.1 + x.2) * y.1 + 0 * y.2 = x.1 * y.1 + x.2 * y.1
  ring

end Pair

/-- The pairing and the copairing are the evaluation and the coevaluation of the library's duality
of a Frobenius object with itself. -/
theorem pairing_eq_evaluation {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C)
    [FrobeniusObj X] :
    pairing X = (Published.TensorCategory.frobeniusExactPairing X).evaluation' ∧
      copairing X = (Published.TensorCategory.frobeniusExactPairing X).coevaluation' :=
  ⟨pairing_eq X, copairing_eq X⟩

end Published3.Frobenius.PairingTests
