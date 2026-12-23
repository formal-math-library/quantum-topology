import Canon.Lemmas.TensorCat.Dual.TwoSidedAction
import Canon.TensorCat.GappedBoundary.Excitation

/-!
# Strings around an excitation on a line in the bulk

Folding the plane along a line in the bulk of the Levin–Wen model of `C` turns the line into a
boundary, acted on by the strings from its two sides: `C` itself, with `(x, y) ⊙ m = (x ⊗ m) ⊗ y`.

* `StringNet.stripLeft`, `StringNet.stripRight`: a string pulled around an excitation on the
  line from one of its two sides.
-/

universe w v u

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

attribute [local instance] twoSidedLeftAction

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The strings from the two sides of the line act linearly on morphisms. -/
instance isLinearMap_twoSidedLeftAction :
    Fact (∀ (x : C × Cᴹᵒᵖ) (a b : C),
      IsLinearMap k fun e : a ⟶ b => MonoidalLeftAction.actionHomRight x e) :=
  ⟨fun x _ _ =>
    ⟨fun e e' => show (x.1 ◁ (e + e')) ▷ x.2.unmop = (x.1 ◁ e) ▷ x.2.unmop +
        (x.1 ◁ e') ▷ x.2.unmop by simp,
      fun r e => show (x.1 ◁ (r • e)) ▷ x.2.unmop = r • (x.1 ◁ e) ▷ x.2.unmop by simp⟩⟩

/-- The string `x` pulled around an excitation on the line from the left. -/
def stripLeft (E : BoundaryExcitation k (C × Cᴹᵒᵖ) C) (x a b : C) :
    E.obj a b →ₗ[k] E.obj (x ⊗ a) (x ⊗ b) :=
  E.mapRight _ (ρ_ (x ⊗ b)).hom ∘ₗ E.mapLeft _ (ρ_ (x ⊗ a)).inv ∘ₗ E.strip (x, mop (𝟙_ C)) a b

/-- The string `y` pulled around an excitation on the line from the right. -/
def stripRight (E : BoundaryExcitation k (C × Cᴹᵒᵖ) C) (y a b : C) :
    E.obj a b →ₗ[k] E.obj (a ⊗ y) (b ⊗ y) :=
  E.mapRight _ ((λ_ b).hom ▷ y) ∘ₗ E.mapLeft _ ((λ_ a).inv ▷ y) ∘ₗ E.strip (𝟙_ C, mop y) a b

end StringNet
