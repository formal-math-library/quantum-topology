import Canon.Lemmas.Pivotal.FullTwist
import Canon.TensorCat.BraidedModule

/-!
# A braided category as a braided module category over itself

## Main definitions

* `Published3.regularBraidedModule A`: the braided monoidal category `A`, acting on itself by the
  tensor product, as a braided module category.
-/

universe v u

namespace Published3

open CategoryTheory MonoidalCategory MonoidalRightAction

variable (A : Type u) [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- A braided monoidal category `A` as a braided module category over itself: `A` acts on the right
by the tensor product, and the automorphism of `m ⊗ x` is the inverse of the double braiding
`σ_{x,m} ∘ σ_{m,x}`.

See more: bzbj-quantum-character-varieties p.4
Convention: the source does not write down the automorphism; this one is the identity for `m = 𝟙`, which determines it. -/
def regularBraidedModule : TensorCat.BraidedModuleCategory A A where
  aut m x := (β_ m x ≪≫ β_ x m).symm
  aut_naturality f g := by simp
  aut_action m x y := by simp
  aut_tensor m x y := by
    have comm : Pivotal.monodromy m x ▷ y ≫ (β_ (m ⊗ x) y ≪≫ β_ y (m ⊗ x)).inv =
        (β_ (m ⊗ x) y ≪≫ β_ y (m ⊗ x)).inv ≫ Pivotal.monodromy m x ▷ y := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (Pivotal.monodromy_naturality_left (Pivotal.monodromy m x) y).symm
    have key : Pivotal.monodromy m (x ⊗ y) ≫ m ◁ Pivotal.monodromy x y ≫ (α_ m x y).inv =
        (α_ m x y).inv ≫ Pivotal.monodromy (m ⊗ x) y ≫ Pivotal.monodromy m x ▷ y := by
      rw [← Pivotal.monodromy_tensor_assoc, Iso.inv_hom_id_assoc]
    refine Iso.inv_ext (Eq.trans (b := (Pivotal.monodromy m (x ⊗ y) ≫ m ◁ Pivotal.monodromy x y ≫
      (α_ m x y).inv) ≫ (β_ (m ⊗ x) y ≪≫ β_ y (m ⊗ x)).inv ≫ (β_ m x ≪≫ β_ x m).inv ▷ y ≫
        (α_ m x y).hom) (by simp [Pivotal.monodromy]) ?_)
    rw [key, Category.assoc, Category.assoc, reassoc_of% comm]
    simp [Pivotal.monodromy]

end Published3
