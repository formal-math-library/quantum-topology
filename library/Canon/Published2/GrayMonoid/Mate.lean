/-
The mates of a 1-morphism for the duality of objects in a pivotal 2-category.
-/
import Canon.CategoryTheory.Bicategory.Semistrict.Pivotal

/-!
# Mates in a pivotal 2-category

In a pivotal 2-category every object `A` has a dual object `A#` with folds `i_A : I ⟶ A# ⊗ A` and
`e_A : A ⊗ A# ⟶ I`, and `A## = A`. Bending both ends of a 1-morphism `f : A ⟶ X` gives a 1-morphism
`X# ⟶ A#`, in two ways: the right mate `f#` and the left mate `#f`.

## Main definitions

* `Published2.GrayMonoid.rightMate`: the right mates of 1- and 2-morphisms.
* `Published2.GrayMonoid.leftMate`: the left mates of 1- and 2-morphisms.
-/

namespace Published2.GrayMonoid

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal}

/-- The *right mate* in a pivotal 2-category: a 1-morphism `f : A ⟶ X` goes to
`f# = (A# ⊗ e_X) ∘ (A# ⊗ f ⊗ X#) ∘ (i_A ⊗ X#)`, a 1-morphism from `X#` to `A#`, and a 2-morphism `α`
to `α# = (A# ⊗ e_X) ∘ (A# ⊗ α ⊗ X#) ∘ (i_A ⊗ X#)`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.49
See more: douglas-reutter-fusion-2-categories-4-manifolds p.50
See more: douglas-reutter-fusion-2-categories-4-manifolds p.51 -/
def rightMate (S : SemistrictMonoidal.Pivotal P) (A X : B) : (A ⟶ X) ⥤ (S.dualObj X ⟶ S.dualObj A) where
  obj f := M.rightMate S.dualObj S.coev S.ev f
  map α := M.rightMateMap S.dualObj S.coev S.ev α
  map_id f := by simp [SemistrictMonoidal.rightMateMap, SemistrictMonoidal.rightMate]
  map_comp α β := by simp [SemistrictMonoidal.rightMateMap, SemistrictMonoidal.rightMate]

/-- The *left mate* in a pivotal 2-category: a 1-morphism `f : A ⟶ X` goes to
`#f = (e_{X#} ⊗ A#) ∘ (X# ⊗ f ⊗ A#) ∘ (X# ⊗ i_{A#})`, a 1-morphism from `X#` to `A#`, and a
2-morphism `α` to the composite `#α` of the same form. Here `A## = A` and `X## = X`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.49
See more: douglas-reutter-fusion-2-categories-4-manifolds p.50
See more: douglas-reutter-fusion-2-categories-4-manifolds p.51 -/
def leftMate (S : SemistrictMonoidal.Pivotal P) (A X : B) : (A ⟶ X) ⥤ (S.dualObj X ⟶ S.dualObj A) where
  obj f := M.leftMate S.dualObj S.coev S.ev S.dualObj_dualObj f
  map α := _ ◁ (_ ◁ ((M.tensorLeft (S.dualObj X)).map ((M.tensorRight (S.dualObj A)).map α) ▷ _))
  map_id f := by simp [SemistrictMonoidal.leftMate]
  map_comp α β := by simp [SemistrictMonoidal.leftMate]

end Published2.GrayMonoid
