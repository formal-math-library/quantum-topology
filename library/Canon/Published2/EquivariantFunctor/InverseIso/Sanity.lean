/-
Tests for the isomorphisms of the inverse of an equivariant equivalence.
-/
import Canon.Published2.EquivariantFunctor.InverseIso
import Canon.TensorCat.CategoryGroupAction.Examples
import Mathlib.CategoryTheory.CatCommSq
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for `Published2.EquivariantFunctor.inverseIso`

The isomorphisms are determined by the condition that the counit commutes with them.  They are the
horizontal inverses of the squares formed by the given ones.  For trivial actions on a category with
one object they are the inverses of the given automorphisms.
-/

namespace Published2.EquivariantFunctorSanity

open CategoryTheory TensorCat

universe w v v' u u'

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {T : CategoryGroupAction G C} {T' : CategoryGroupAction G D}

variable (e : C ≌ D) (s : ∀ g, T.F g ⋙ e.functor ≅ e.functor ⋙ T'.F g)

/-- The isomorphisms of the inverse are the only ones with which the counit commutes. -/
theorem eq_inverseIso_iff {g : G} (t : T'.F g ⋙ e.inverse ≅ e.inverse ⋙ T.F g) :
    t = EquivariantFunctor.inverseIso e s g ↔ ∀ Y, e.functor.map (t.hom.app Y) ≫
      (s g).hom.app (e.inverse.obj Y) ≫ (T'.F g).map (e.counitIso.hom.app Y) =
        e.counitIso.hom.app ((T'.F g).obj Y) := by
  constructor
  · rintro rfl Y
    rw [EquivariantFunctor.map_inverseIso_hom_app]
    simp [← Functor.map_comp]
  · refine fun h => Iso.ext (NatTrans.ext (funext fun Y => e.functor.map_injective ?_))
    rw [EquivariantFunctor.map_inverseIso_hom_app, ← h Y]
    simp [← Functor.map_comp_assoc]

/-- The isomorphism of the inverse is that of the square of functors in which `e` is replaced by its
inverse, Mathlib's horizontal inverse of a square. -/
theorem inverseIso_eq_hInv (g : G) : EquivariantFunctor.inverseIso e s g =
    (CatCommSq.hInv e (T.F g) (T'.F g) e ⟨(s g).symm⟩).iso.symm := by
  ext Y
  simp [EquivariantFunctor.inverseIso]

/-- For trivial actions on the category with one object and the elements of a commutative group as
morphisms, the isomorphism of the inverse of the identity functor is the inverse of the given
one. -/
theorem inverseIso_hom_app_singleObj {A : Type u} [CommGroup A]
    (s : G → (𝟭 (SingleObj A) ≅ 𝟭 (SingleObj A))) (g : G) :
    (EquivariantFunctor.inverseIso (T := CategoryGroupAction.trivial G (SingleObj A))
      (T' := CategoryGroupAction.trivial G (SingleObj A)) CategoryTheory.Equivalence.refl s
        g).hom.app (SingleObj.star A) = (s g).inv.app (SingleObj.star A) := by
  change (𝟙 (SingleObj.star A) ≫ (s g).inv.app (SingleObj.star A)) ≫ 𝟙 (SingleObj.star A) = _
  rw [Category.id_comp]
  exact Category.comp_id _

end Published2.EquivariantFunctorSanity
