/-
The monoidal category of connected 3-dimensional relative cobordisms.
-/
import Canon.FiniteTypeFoundations.Cobordism.Category
import Canon.FiniteTypeFoundations.Cobordism.TensorClass
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.IdentityTensor
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TensorAssoc
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TensorFunctor
import Canon.Lemmas.StatementNotions.RelativeCobordism.HalfTurn

/-!
# The category of relative cobordisms

The compact connected oriented surfaces with one boundary circle, one for each genus, are the
objects of the category `3Cob`, and the classes of connected relative cobordisms, read from the
bottom to the top, are its morphisms.  Boundary connected sum makes it a monoidal category.

## Main definitions

* `StatementNotions.RelativeCobordismCat`: the category.
* `StatementNotions.RelativeCobordismCat.of`: the surface of a given genus, as an object.
* `StatementNotions.RelativeCobordismCat.monoidalCategory`: its tensor product.
-/

open CategoryTheory MonoidalCategory FiniteTypeFoundations

noncomputable section

namespace StatementNotions

/-- The category `3Cob` of connected 3-dimensional relative cobordisms.  Its objects are the natural
numbers, `g` standing for the surface `F_g` of genus `g` with one boundary circle.  A morphism from
`s` to `t` is a class of compact connected oriented 3-manifolds whose boundary is identified with
`F_t` and the reversed `F_s`, joined along the boundary circles, up to the homeomorphisms that
respect the identifications.  The composite `f ≫ g` is `g` glued on top of `f`, and the identity of
`g` is `F_g × [-1, 1]`.

See more: bbrp-algebraic-presentation-4 p.42
See more: bbrp-algebraic-presentation-4 p.40
Convention: morphisms are the classes of `CobordismClass t s`, in which `F_t` is at the top and `F_s` at the bottom, composed from the bottom upwards as the source reads them; topological manifolds, which in dimension 3 are the same as smooth ones. -/
def RelativeCobordismCat : Cat.{1, 0} :=
  @Cat.of ℕ
    { Hom := fun s t => CobordismClass t s
      id := fun g => CobordismClass.mk (Cobordism.identity g)
      comp := fun f g => CobordismClass.comp g f
      id_comp := fun f => CobordismClass.comp_identity f
      comp_id := fun f => CobordismClass.identity_comp f
      assoc := fun f g h => (CobordismClass.comp_assoc h g f).symm }

namespace RelativeCobordismCat

/-- The object `F_g` of relative cobordisms: the compact connected oriented surface of genus `g`
with one boundary circle.  The punctured torus is `of 1`.

See more: bbrp-algebraic-presentation-4 p.42
Convention: the surfaces are numbered by their genera, the surface `F_g` being `standardSurface g`. -/
def of (g : ℕ) : RelativeCobordismCat :=
  g

/-- Classes that agree when the genera are renamed agree up to the identities of equal genera. -/
theorem comp_eqToHom_of_cast {s s' t t' : RelativeCobordismCat} (hs : s = s') (ht : t = t')
    {f : s ⟶ t} {g : s' ⟶ t'} (h : cast (congrArg₂ CobordismClass ht hs) f = g) :
    f ≫ eqToHom ht = eqToHom hs ≫ g := by
  subst hs ht h
  exact (Category.comp_id f).trans (Category.id_comp f).symm

/-- Boundary connected sum of relative cobordisms, with the identities of equal genera for the
associators and the unitors. -/
@[reducible] def monoidalStruct : MonoidalCategoryStruct RelativeCobordismCat where
  tensorObj := fun s t : ℕ => s + t
  tensorHom f g := CobordismClass.tensor f g
  whiskerLeft s _ _ f := CobordismClass.tensor (𝟙 s) f
  whiskerRight f t := CobordismClass.tensor f (𝟙 t)
  tensorUnit := (0 : ℕ)
  associator r s t := eqToIso (Nat.add_assoc r s t)
  leftUnitor s := eqToIso (Nat.zero_add s)
  rightUnitor s := eqToIso (Nat.add_zero s)

section Struct

attribute [local instance] monoidalStruct

theorem id_tensorHom_id (s t : RelativeCobordismCat) : (𝟙 s ⊗ₘ 𝟙 t) = 𝟙 (s ⊗ t) :=
  CobordismClass.tensor_mk (Cobordism.isTensor_identity s t)

theorem eqToHom_tensorHom_id {s s' : RelativeCobordismCat} (h : s = s') (t : RelativeCobordismCat) :
    (eqToHom h ⊗ₘ 𝟙 t) = eqToHom (by rw [h]) := by
  subst h
  exact id_tensorHom_id s t

theorem id_tensorHom_eqToHom {s s' : RelativeCobordismCat} (h : s = s') (t : RelativeCobordismCat) :
    (𝟙 t ⊗ₘ eqToHom h) = eqToHom (by rw [h]) := by
  subst h
  exact id_tensorHom_id t s

theorem assoc_obj (r s t : RelativeCobordismCat) : (r ⊗ s) ⊗ t = r ⊗ s ⊗ t :=
  Nat.add_assoc r s t

theorem unit_obj (s : RelativeCobordismCat) : 𝟙_ RelativeCobordismCat ⊗ s = s :=
  Nat.zero_add s

theorem obj_unit (s : RelativeCobordismCat) : s ⊗ 𝟙_ RelativeCobordismCat = s :=
  Nat.add_zero s

theorem associator_eq (r s t : RelativeCobordismCat) : α_ r s t = eqToIso (assoc_obj r s t) :=
  rfl

theorem leftUnitor_eq (s : RelativeCobordismCat) : λ_ s = eqToIso (unit_obj s) :=
  rfl

theorem rightUnitor_eq (s : RelativeCobordismCat) : ρ_ s = eqToIso (obj_unit s) :=
  rfl

/-- Relative cobordisms form a monoidal category: genera add, `f ⊗ₘ g` is the boundary connected sum
of `f` and `g` along their vertical sides, with `f` on the left, and the unit has genus `0`.

See more: bbrp-algebraic-presentation-4 p.42
Convention: the associators and the unitors are the identities of equal genera, so the category is strict up to the equality of sums of natural numbers. -/
instance monoidalCategory : MonoidalCategory RelativeCobordismCat :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := id_tensorHom_id)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => CobordismClass.comp_tensor g₁ g₂ f₁ f₂)
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ =>
      comp_eqToHom_of_cast (Nat.add_assoc X₁ X₂ X₃) (Nat.add_assoc Y₁ Y₂ Y₃)
        (CobordismClass.tensor_assoc f₁ f₂ f₃))
    (leftUnitor_naturality := fun {X Y} f =>
      comp_eqToHom_of_cast (Nat.zero_add X) (Nat.zero_add Y)
        (RelativeCobordism.identity_zero_tensor f))
    (rightUnitor_naturality := fun {X Y} f =>
      comp_eqToHom_of_cast (Nat.add_zero X) (Nat.add_zero Y)
        (RelativeCobordism.tensor_identity_zero f))
    (pentagon := fun W X Y Z => by
      simp only [associator_eq, eqToIso.hom]
      rw [eqToHom_tensorHom_id, id_tensorHom_eqToHom]
      simp)
    (triangle := fun X Y => by
      simp only [associator_eq, leftUnitor_eq, rightUnitor_eq, eqToIso.hom]
      rw [eqToHom_tensorHom_id, id_tensorHom_eqToHom]
      simp)

end Struct

end RelativeCobordismCat

end StatementNotions

end
