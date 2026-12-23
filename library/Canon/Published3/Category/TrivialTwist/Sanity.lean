import Canon.Lemmas.TensorCat.PointedClasses
import Canon.Lemmas.TensorCat.PointedRibbonCategory
import Canon.Lemmas.TensorCat.PointedSymmetric
import Canon.Published3.Category.TrivialTwist

/-!
# Tests for the trivial twist of a symmetric monoidal category

* The trivial twist is a twist in the sense of `TensorCat.IsTwist`, and only a symmetric braiding
  admits it.
* For the category of even and odd lines with the sign rule: the odd line has dimension `-1` for the
  trivial twist, and there is a second twist, for which it has dimension `1`.
-/

namespace Published3.TrivialTwist

section General

universe v u

open CategoryTheory MonoidalCategory

/-- A braided category in which every twist is the identity is symmetric. -/
theorem symmetry_of_twist_eq {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [BalancedCategory C] (h : ∀ X : C, BalancedCategory.twist X = Iso.refl X) (X Y : C) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  have h1 := BalancedCategory.twist_tensor X Y
  rw [h, h, h] at h1
  simpa using h1.symm

/-- The trivial twist, as an automorphism of the identity functor, is a twist. -/
theorem isTwist_balanced (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] :
    TensorCat.IsTwist (NatIso.ofComponents (F := 𝟭 C) (G := 𝟭 C) (balanced C).twist
      (balanced C).twist_naturality) :=
  (balanced C).twist_tensor

end General

section SuperLines

open CategoryTheory TensorCat TensorCat.Pointed

/-- The even and the odd line with the sign rule form a symmetric category. -/
local instance : SymmetricCategory (Pointed signTwo) := symmetricOfSymm signTwo_symm

/-- For the trivial twist the odd line has dimension `-1`. -/
theorem scalar_ribbonDim_odd :
    scalar (ribbonDim (NatIso.ofComponents (F := 𝟭 (Pointed signTwo)) (G := 𝟭 (Pointed signTwo))
      (balanced (Pointed signTwo)).twist (balanced (Pointed signTwo)).twist_naturality) ⟨1⟩) =
        -1 := by
  rw [scalar_ribbonDim]
  exact (one_mul _).trans signTwo_one_one

/-- The same symmetric category has a second twist, which is `-1` on the odd line. -/
theorem balanced_ne : balanced (Pointed signTwo) ≠ Pointed.balancedCategory signTwo := by
  intro h
  have h1 := congrArg (fun B : BalancedCategory (Pointed signTwo) => scalar (B.twist ⟨1⟩).hom) h
  have h2 : (1 : ℚ) = -1 := h1.trans signTwo_one_one
  norm_num at h2

end SuperLines

end Published3.TrivialTwist
