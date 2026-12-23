import Canon.CategoryTheory.Monoidal.Fusion.ModularCategory
import Canon.TensorCat.Graded

/-!
# The centre of a graded category relative to its neutral component

* `CategoryTheory.RelativeCenter.preadditive`, `CategoryTheory.RelativeCenter.linear`: a relative
  centre of a linear monoidal category is linear.
* `TensorCat.Grading.GCentre`: the `G`-centre of a graded category.
* `TensorCat.Grading.GCentre.monoidalCategory`: its monoidal structure.
* `TensorCat.Grading.GCentre.forget`: its forgetful functor, which is monoidal.

`Canon.TensorCat.GCentre.Structure` says when a braided `G`-crossed structure on it is the canonical
one, `Canon.TensorCat.GCentre.Construction` constructs that structure.
-/

universe w w' v u

noncomputable section

namespace CategoryTheory.RelativeCenter

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : ObjectProperty C}

variable [Preadditive C] [MonoidalPreadditive C]

instance addHom (X Y : RelativeCenter D) : Add (X ⟶ Y) where
  add f g := ⟨f.f + g.f, fun V hV => by simp [f.comm V hV, g.comm V hV]⟩

instance zeroHom (X Y : RelativeCenter D) : Zero (X ⟶ Y) where
  zero := ⟨0, fun V hV => by simp⟩

instance negHom (X Y : RelativeCenter D) : Neg (X ⟶ Y) where
  neg f := ⟨-f.f, fun V hV => by
    rw [show (-f.f) ▷ V = -(f.f ▷ V) from (tensorRight V).map_neg,
      show V ◁ (-f.f) = -(V ◁ f.f) from (tensorLeft V).map_neg, Preadditive.neg_comp,
      Preadditive.comp_neg, f.comm V hV]⟩

instance preadditive : Preadditive (RelativeCenter D) where
  homGroup X Y :=
    { (inferInstance : Add (X ⟶ Y)), (inferInstance : Zero (X ⟶ Y)),
      (inferInstance : Neg (X ⟶ Y)) with
      add_assoc := fun f g h => Hom.ext (add_assoc f.f g.f h.f)
      zero_add := fun f => Hom.ext (zero_add f.f)
      add_zero := fun f => Hom.ext (add_zero f.f)
      add_comm := fun f g => Hom.ext (add_comm f.f g.f)
      neg_add_cancel := fun f => Hom.ext (neg_add_cancel f.f)
      nsmul := nsmulRec
      zsmul := zsmulRec }
  add_comp _ _ _ f g h := Hom.ext (Preadditive.add_comp _ _ _ f.f g.f h.f)
  comp_add _ _ _ f g h := Hom.ext (Preadditive.comp_add _ _ _ f.f g.f h.f)

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

instance smulHom (X Y : RelativeCenter D) : SMul k (X ⟶ Y) where
  smul a f := ⟨a • f.f, fun V hV => by simp [f.comm V hV]⟩

instance linear : Linear k (RelativeCenter D) where
  homModule X Y :=
    { one_smul := fun f => Hom.ext (one_smul k f.f)
      mul_smul := fun a b f => Hom.ext (mul_smul a b f.f)
      smul_zero := fun a => Hom.ext (smul_zero a)
      smul_add := fun a f g => Hom.ext (smul_add a f.f g.f)
      add_smul := fun a b f => Hom.ext (add_smul a b f.f)
      zero_smul := fun f => Hom.ext (zero_smul k f.f) }
  smul_comp _ _ _ a f g := Hom.ext (Linear.smul_comp _ _ _ a f.f g.f)
  comp_smul _ _ _ f a g := Hom.ext (Linear.comp_smul _ _ _ f.f a g.f)

end CategoryTheory.RelativeCenter

namespace TensorCat.Grading

open CategoryTheory MonoidalCategory

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The `G`-centre of a `G`-graded category: its centre relative to the component of degree `1`,
whose objects are objects of the category with half-braidings `A ⊗ X ≅ X ⊗ A` for `X` of degree
`1`.

See more: turaev-virelizier-3-dimensional-homotopy p.8 -/
def GCentre (γ : Grading G C) : Type _ :=
  RelativeCenter (γ.component 1)

namespace GCentre

variable {γ : Grading G C}

instance category : Category γ.GCentre :=
  inferInstanceAs (Category (RelativeCenter _))

/-- The monoidal structure of the `G`-centre: the product of two half-braidings is the product
of their objects, passed by the second half-braiding and then by the first, the unit is the unit
object passed by the unit constraints, and the constraints are those of the category.

See more: turaev-virelizier-3-dimensional-homotopy p.8 -/
instance monoidalCategory : MonoidalCategory γ.GCentre :=
  inferInstanceAs (MonoidalCategory (RelativeCenter _))

instance preadditive : Preadditive γ.GCentre :=
  inferInstanceAs (Preadditive (RelativeCenter _))

instance linear : Linear k γ.GCentre :=
  inferInstanceAs (Linear k (RelativeCenter _))

/-- The forgetful functor of the `G`-centre, which sends a half-braiding to its object.

See more: turaev-virelizier-3-dimensional-homotopy p.8 -/
def forget (γ : Grading G C) : γ.GCentre ⥤ C where
  obj A := A.1
  map f := f.f

instance forgetMonoidal : (forget γ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun A B E => by
        change 𝟙 _ ▷ E.1 ≫ 𝟙 _ ≫ (α_ A.1 B.1 E.1).hom =
          (α_ A.1 B.1 E.1).hom ≫ A.1 ◁ 𝟙 _ ≫ 𝟙 _
        simp
      left_unitality := fun A => by
        change (λ_ A.1).hom = 𝟙 _ ▷ A.1 ≫ 𝟙 _ ≫ (λ_ A.1).hom
        simp
      right_unitality := fun A => by
        change (ρ_ A.1).hom = A.1 ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ A.1).hom
        simp }

end GCentre

end TensorCat.Grading
