/-
Sum diagrams in a symmetric monoidal category.
-/
import Canon.AlgebraicTopology.Theta.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Sum diagrams in a symmetric monoidal category

A sum diagram in a symmetric monoidal category over a finite pointed set `A` is a family of objects,
one for each element of `A` other than the base point, together with chosen tensor products of its
members over all sets of such elements.

## Main definitions

* `Published3.SumDiagram C A`: the sum diagrams in `C` over `A`.
* `Published3.SumDiagram.Hom X Y`: the morphisms of sum diagrams.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3

/-- A set of elements of a finite pointed set `A` that does not contain the base point. -/
abbrev UnbasedSet (A : FinitePointed) : Type := {S : Set A.obj.X // A.obj.point ∉ S}

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- A **sum diagram** in a symmetric monoidal category `C`, indexed by a finite pointed set `A`: an
object for every set of elements of `A` other than the base point, and an isomorphism from the
tensor product of the objects at two disjoint sets to the object at their union.  The object at the
empty set is the unit, and the isomorphisms respect the unit, the braiding and the associativity.

See more: schwede-symmetric-spectra p.164
Convention: stated for every symmetric monoidal category, where the source has a small permutative category, whose tensor product is strictly associative with a strict unit. -/
structure SumDiagram (A : FinitePointed) where
  /-- The object at a set. -/
  obj : UnbasedSet A → C
  /-- The isomorphism from the tensor product of the objects at two disjoint sets `S` and `T` to the
  object at their union `R`. -/
  sum {S T R : UnbasedSet A} : Disjoint S.1 T.1 → S.1 ∪ T.1 = R.1 → (obj S ⊗ obj T ≅ obj R)
  obj_empty {E : UnbasedSet A} : E.1 = ∅ → obj E = 𝟙_ C
  sum_empty {S E : UnbasedSet A} (hE : E.1 = ∅) (h : Disjoint S.1 E.1) (hR : S.1 ∪ E.1 = S.1) :
    (sum h hR).hom = obj S ◁ eqToHom (obj_empty hE) ≫ (ρ_ (obj S)).hom
  sum_comm {S T R : UnbasedSet A} (h : Disjoint S.1 T.1) (hR : S.1 ∪ T.1 = R.1)
    (hR' : T.1 ∪ S.1 = R.1) : (β_ (obj S) (obj T)).hom ≫ (sum h.symm hR').hom = (sum h hR).hom
  sum_assoc {S T U P Q R : UnbasedSet A} (hST : Disjoint S.1 T.1) (hP : S.1 ∪ T.1 = P.1)
    (hPU : Disjoint P.1 U.1) (hR : P.1 ∪ U.1 = R.1) (hTU : Disjoint T.1 U.1)
    (hQ : T.1 ∪ U.1 = Q.1) (hSQ : Disjoint S.1 Q.1) (hR' : S.1 ∪ Q.1 = R.1) :
    (sum hST hP).hom ▷ obj U ≫ (sum hPU hR).hom =
      (α_ (obj S) (obj T) (obj U)).hom ≫ obj S ◁ (sum hTU hQ).hom ≫ (sum hSQ hR').hom

namespace SumDiagram

variable {C} {A : FinitePointed}

/-- A **morphism of sum diagrams**: a morphism between the objects at every set, which is the
identity at the empty set and respects the isomorphisms from the tensor products.

See more: schwede-symmetric-spectra p.165 -/
@[ext]
structure Hom (X Y : SumDiagram C A) where
  /-- The morphism at a set. -/
  app (S : UnbasedSet A) : X.obj S ⟶ Y.obj S
  app_empty {E : UnbasedSet A} (h : E.1 = ∅) :
    app E = eqToHom ((X.obj_empty h).trans (Y.obj_empty h).symm)
  naturality {S T R : UnbasedSet A} (h : Disjoint S.1 T.1) (hR : S.1 ∪ T.1 = R.1) :
    (X.sum h hR).hom ≫ app R = (app S ⊗ₘ app T) ≫ (Y.sum h hR).hom

/-- The category of sum diagrams. -/
instance category : Category (SumDiagram C A) where
  Hom := Hom
  id X := ⟨fun _ => 𝟙 _, fun _ => (eqToHom_refl _ _).symm, fun _ _ => by simp⟩
  comp f g :=
    { app S := f.app S ≫ g.app S
      app_empty h := by rw [f.app_empty h, g.app_empty h, eqToHom_trans]
      naturality h hR := by
        rw [reassoc_of% f.naturality h hR, g.naturality h hR, ← tensorHom_comp_tensorHom,
          Category.assoc] }
  id_comp _ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => Category.assoc _ _ _)

end SumDiagram

end Published3
