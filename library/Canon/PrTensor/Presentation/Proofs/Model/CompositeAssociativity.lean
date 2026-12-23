import Canon.PrTensor.Presentation.Proofs.Model.CollageBundled
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Associativity

/-!
# Composites of composites in a collage

In a collage of coded presentable categories the compositions over `x ≤ y ≤ z`, `y ≤ z ≤ e` and
`x ≤ z ≤ e` determine the one over `x ≤ y ≤ e`: if the first three exhibit balanced Deligne–Kelly
products, so does the fourth, by associativity of these products.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open Canon

namespace BraidedDualizability.TensModel.Collage

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {B : Collage k P} {x y z e : P}
  {h₁ : x ≤ y} {h₂ : y ≤ z} {h₃ : z ≤ e}

attribute [local instance] monoidal leftAction rightAction bimoduleCategory

variable (B h₁ h₂) in
/-- The associators compare the right action at `z` on composites over `x ≤ y ≤ z` with the action
on the second factor. -/
def balancedRightComparison :
    (B.balanced h₁ h₂).RightComparison (E := B.Cell z z le_rfl) where
  iso := (B.bimoduleBalanced h₁ h₂).rightIso
  naturality_left := (B.bimoduleBalanced h₁ h₂).rightIso_naturality_left
  naturality_middle := (B.bimoduleBalanced h₁ h₂).rightIso_naturality_middle
  naturality_right := (B.bimoduleBalanced h₁ h₂).rightIso_naturality_right
  assoc := (B.bimoduleBalanced h₁ h₂).rightIso_assoc
  unit := (B.bimoduleBalanced h₁ h₂).rightIso_unit
  balance_comm := (B.bimoduleBalanced h₁ h₂).rightIso_balance

variable (B h₂ h₃) in
/-- The associators compare the left action at `y` on composites over `y ≤ z ≤ e` with the action
on the first factor. -/
def balancedLeftComparison :
    (B.balanced h₂ h₃).LeftComparison (A := B.Cell y y le_rfl) where
  iso := (B.bimoduleBalanced h₂ h₃).leftIso
  naturality_left := (B.bimoduleBalanced h₂ h₃).leftIso_naturality_left
  naturality_middle := (B.bimoduleBalanced h₂ h₃).leftIso_naturality_middle
  naturality_right := (B.bimoduleBalanced h₂ h₃).leftIso_naturality_right
  assoc := (B.bimoduleBalanced h₂ h₃).leftIso_assoc
  unit := (B.bimoduleBalanced h₂ h₃).leftIso_unit
  balance_comm := (B.bimoduleBalanced h₂ h₃).leftIso_balance

variable (B h₁ h₂ h₃) in
/-- The associator identifies the two iterated compositions over four points. -/
def tripleComparison :
    BalancedFunctor.TripleComparison (balancedRightComparison B h₁ h₂)
      (balancedLeftComparison B h₂ h₃)
      (B.balanced (h₁.trans h₂) h₃) (B.balanced h₁ (h₂.trans h₃)) where
  iso := B.assoc h₁ h₂ h₃
  naturality_left f n r := B.assoc_naturality_left h₁ h₂ h₃ f n r
  naturality_middle m _ _ g r := B.assoc_naturality_middle h₁ h₂ h₃ m g r
  naturality_right m n _ _ f := B.assoc_naturality_right h₁ h₂ h₃ m n f
  balance_left m a n r := by
    change B.mulRight (h₁.trans h₂) h₃ (B.assoc h₁ le_rfl h₂ m a n).hom r ≫
        (B.assoc h₁ h₂ h₃ m (B.mul le_rfl h₂ a n) r).hom =
      (B.assoc h₁ h₂ h₃ (B.mul h₁ le_rfl m a) n r).hom ≫
        (B.assoc h₁ le_rfl (h₂.trans h₃) m a (B.mul h₂ h₃ n r)).hom ≫
          B.mulLeft h₁ (h₂.trans h₃) m (B.assoc le_rfl h₂ h₃ a n r).inv
    have hinv : B.mulLeft h₁ (h₂.trans h₃) m (B.assoc le_rfl h₂ h₃ a n r).hom ≫
        B.mulLeft h₁ (h₂.trans h₃) m (B.assoc le_rfl h₂ h₃ a n r).inv = 𝟙 _ := by
      simp [mulLeft, ← Functor.map_comp]
    rw [← reassoc_of% (B.pentagon h₁ le_rfl h₂ h₃ m a n r), hinv, Category.comp_id]
  balance_right m n c r :=
    (B.pentagon h₁ h₂ le_rfl h₃ m n c r).symm

/-- Composites of composites: if the compositions over `x ≤ y ≤ z`, `y ≤ z ≤ e` and `x ≤ z ≤ e`
exhibit balanced Deligne–Kelly products, so does the one over `x ≤ y ≤ e`. -/
theorem isBalancedDeligneKellyProduct_of_through
    (hμ : (B.balanced h₁ h₂).IsBalancedDeligneKellyProduct)
    (hU : (B.balanced h₂ h₃).IsBalancedDeligneKellyProduct)
    (hR : (B.balanced (h₁.trans h₂) h₃).IsBalancedDeligneKellyProduct) :
    (B.balanced h₁ (h₂.trans h₃)).IsBalancedDeligneKellyProduct :=
  (tripleComparison B h₁ h₂ h₃).isBalancedDeligneKellyProduct hμ hU hR
    ⟨fun X ↦ B.cocontinuous_left h₁ (h₂.trans h₃) X,
      fun Y ↦ B.cocontinuous_right h₁ (h₂.trans h₃) Y⟩
    fun d ↦ B.cocontinuous_right (h₁.trans h₂) le_rfl d

end BraidedDualizability.TensModel.Collage

end
