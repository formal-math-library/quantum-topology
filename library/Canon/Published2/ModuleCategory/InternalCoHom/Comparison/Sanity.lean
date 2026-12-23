/-
Tests for the notions of `Canon.Published2.ModuleCategory.InternalCoHom.Comparison`.
-/
import Canon.Lemmas.Links2.InternalCoHom.GradedLines
import Canon.Published2.ModuleCategory.InternalCoHom.Comparison
import Canon.Published2.ModuleCategory.InternalCoHom.Functor.Sanity

/-!
# Tests for the canonical morphism `⟨X, Y ⊙ᵣ b⟩ ⟶ ⟨X, Y⟩ ⊗ b`

* The canonical morphism is determined by the coevaluations.
* In a monoidal category acting on itself, for an object `X` with a dual `X'`, it is the inverse
  associator `X' ⊗ (Y ⊗ b) ⟶ (X' ⊗ Y) ⊗ b`.
* For graded lines with rescaled coevaluations it is the quotient of the scalars.
* For the ordered monoid `ℕ`, where the internal co-Homs are truncated differences, it is not
  invertible: the object `1` has no dual.
-/

namespace Published2.InternalCoHomComparisonSanity

open CategoryTheory MonoidalCategory MonoidalRightAction InternalCoHom InternalCoHomFunctorSanity
  RibbonBalancedSanity

universe v₁ u₁ v₂ u₂

section General

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

/-- The canonical morphism is the only one that carries the coevaluation of `⟨X, Y ⊙ᵣ b⟩` to that of
`⟨X, Y⟩` acted on by `b`. -/
theorem eq_actComparison_iff {X Y : M} {b : B} (h : InternalCoHom B X Y)
    (h' : InternalCoHom B X (Y ⊙ᵣ b)) (φ : h'.obj ⟶ h.obj ⊗ b) :
    φ = actComparison h h' ↔ h'.coev ≫ X ⊴ᵣ φ = h.coev ⊵ᵣ b ≫ (αᵣ X h.obj b).inv :=
  ⟨fun e => e ▸ coev_actComparison h h',
    fun w => h'.hom_ext (w.trans (coev_actComparison h h').symm)⟩

/-- Value. In a monoidal category acting on itself, let `X` have a dual `X'`, so that the objects
`X' ⊗ Y` are internal co-Homs `⟨X, Y⟩`. Their canonical morphism is the inverse associator. -/
theorem dualTensor_actComparison (X X' : B) [ExactPairing X X'] (Y b : B) :
    actComparison (dualTensor X X' Y) (dualTensor X X' (Y ⊗ b)) = (α_ X' Y b).inv := by
  refine ((eq_actComparison_iff _ _ _).2 ?_).symm
  refine (congrArg (· ≫ X ◁ (α_ X' Y b).inv) (dualTensor_coev X X' (Y ⊗ b))).trans
    (Eq.trans ?_ (congrArg (· ▷ b ≫ (α_ X (X' ⊗ Y) b).hom) (dualTensor_coev X X' Y)).symm)
  simp

end General

/-- Value. For internal co-Homs of graded lines the canonical morphism is the quotient of the
scalars of the coevaluations. -/
theorem v_actComparison_lineCoHom (c c' : ℂˣ) (X Y b : Ln ℤ) :
    v (actComparison (lineCoHom c X Y) (lineCoHom c' X (Y ⊗ b))) = c / c' := by
  change (↑c'⁻¹ : ℂ) * (c * 1 * 1) = _
  rw [Units.val_inv_eq_inv_val, mul_one, mul_one, inv_mul_eq_div]

section Nat

/-- The ordered monoid `ℕ` as a monoidal category. -/
@[instance_reducible]
def natMonoidal : MonoidalCategory ℕ where
  tensorObj := (· + ·)
  whiskerLeft a _ _ f := homOfLE (Nat.add_le_add_left (leOfHom f) a)
  whiskerRight f a := homOfLE (Nat.add_le_add_right (leOfHom f) a)
  tensorUnit := 0
  associator a b c := eqToIso (Nat.add_assoc a b c)
  leftUnitor a := eqToIso (Nat.zero_add a)
  rightUnitor a := eqToIso (Nat.add_zero a)

attribute [local instance] natMonoidal

/-- In this category, acting on itself, the truncated difference is an internal co-Hom. -/
def natCoHom (x y : ℕ) : InternalCoHom ℕ x y where
  obj := y - x
  homEquiv _ :=
    { toFun := fun f => homOfLE (Nat.sub_le_iff_le_add'.1 (leOfHom f))
      invFun := fun f => homOfLE (Nat.sub_le_iff_le_add'.2 (leOfHom f))
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  homEquiv_naturality _ _ := Subsingleton.elim _ _

/-- Non-example. The canonical morphism `⟨1, 0 + 1⟩ ⟶ ⟨1, 0⟩ + 1`, which says that `0 ≤ 1`, is not
invertible. -/
theorem not_isIso_actComparison_natCoHom :
    ¬ IsIso (actComparison (b := (1 : ℕ)) (natCoHom 1 0) (natCoHom 1 1)) :=
  fun h => absurd (leOfHom h.out.choose) (by decide)

end Nat

end Published2.InternalCoHomComparisonSanity
