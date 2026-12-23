/-
The 2- and 3-morphisms of a dicategory object between given ends.
-/
import Canon.FieldTheoryResults.Dicategory.Forget
import Canon.Lemmas.StatementNotions.Dicategory.EqualEnds

/-!
# The 2-morphisms of a dicategory object between given ends

The 2-morphisms from one 1-cell of a dicategory object to another and the 3-morphisms between them
form a category. Vertical composition, its units and its associator are those of the dicategory
object, between cells with given ends.

## Main definitions

* `StatementNotions.TwoCell.category`: the category of 2-morphisms between two 1-cells.
* `StatementNotions.TwoCell.vcomp`, `StatementNotions.TwoCell.vcompMap`: vertical composites of
  2-morphisms and of 3-morphisms.
* `StatementNotions.TwoCell.vassoc`, `StatementNotions.TwoCell.topId`,
  `StatementNotions.TwoCell.bottomId`: the associator and the units.
-/

universe u v

noncomputable section

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.TwoCell

variable {K : ConcreteTwoCategory.{u, v}}

/-- The category of the 2-morphisms from `D` to `E` and of the 3-morphisms between them. -/
@[reducible]
def category {C : Cells K} (D E : C.C₁.carrier) : Category.{v} (C.TwoCell D E) where
  Hom h k := C.ThreeCell h.1 k.1
  id h := ⟨𝟙 h.1, by simpa using IsEqToHom.refl _, by simpa using IsEqToHom.refl _⟩
  comp f g := f.comp g
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

attribute [local instance] category

/-- An isomorphism of 2-cells over identities, between 2-morphisms with the same ends. -/
def isoMk {C : Cells K} {D E : C.C₁.carrier} {h k : C.TwoCell D E} {x y : C.C₂.carrier} (f : x ≅ y)
    (hx : h.1 = x) (hy : y = k.1) (hs : IsEqToHom (C.s₁.toFunctor.map f.hom))
    (ht : IsEqToHom (C.t₁.toFunctor.map f.hom)) : h ≅ k where
  hom := ⟨(eqToIso hx ≪≫ f ≪≫ eqToIso hy).hom,
    ((isEqUpTo_eqToIso_trans hx f hy).map _).isEqToHom hs,
    ((isEqUpTo_eqToIso_trans hx f hy).map _).isEqToHom ht⟩
  inv := ⟨(eqToIso hx ≪≫ f ≪≫ eqToIso hy).inv,
    ((isEqUpTo_eqToIso_trans hx f hy).isoInv.map _).isEqToHom (IsEqToHom.mapIsoInv f _),
    ((isEqUpTo_eqToIso_trans hx f hy).isoInv.map _).isEqToHom (IsEqToHom.mapIsoInv f _)⟩
  hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
  inv_hom_id := Subtype.ext (Iso.inv_hom_id _)

section

variable {C : Operations K} {D E F : C.C₁.carrier}

/-- The identity 2-morphism of `D`. -/
def idCell (D : C.C₁.carrier) : C.TwoCell D D :=
  ⟨C.idCell₂ D, C.src₁_idCell₂ D, C.tgt₁_idCell₂ D⟩

/-- The vertical composite of two 2-morphisms. -/
def vcomp (h : C.TwoCell D E) (k : C.TwoCell E F) : C.TwoCell D F :=
  ⟨C.compV h.1 k.1 (h.2.2.trans k.2.1.symm), (C.src₁_compV ..).trans h.2.1,
    (C.tgt₁_compV ..).trans k.2.2⟩

/-- The vertical composite of two 3-morphisms. -/
def vcompMap {h h' : C.TwoCell D E} {k k' : C.TwoCell E F} (f : h ⟶ h') (g : k ⟶ k') :
    vcomp h k ⟶ vcomp h' k' :=
  ⟨C.vcomp.toFunctor.map
      { fst := f.1, snd := g.1, w := comp_eqToHom_of_isEqToHom f.2.2 g.2.1 _ _ },
    (isEqUpTo_map (congrArg Hom.toFunctor C.vcomp_source) _).isEqToHom f.2.1,
    (isEqUpTo_map (congrArg Hom.toFunctor C.vcomp_target) _).isEqToHom g.2.2⟩

end

variable {C : Transformations K} {D E F G : C.C₁.carrier}

/-- The associator of vertical composition. -/
def vassoc (h : C.TwoCell D E) (k : C.TwoCell E F) (l : C.TwoCell F G) :
    vcomp (vcomp h k) l ≅ vcomp h (vcomp k l) :=
  isoMk (C.vassoc h.1 k.1 l.1 (h.2.2.trans k.2.1.symm) (k.2.2.trans l.2.1.symm)) rfl rfl
    (C.vassoc_source ..) (C.vassoc_target ..)

/-- An identity above a 2-morphism is absorbed. -/
def topId (h : C.TwoCell D E) : vcomp (idCell D) h ≅ h :=
  isoMk (C.topId h.1) (by obtain ⟨h, rfl, rfl⟩ := h; rfl) rfl (C.topId_source _)
    (C.topId_target _)

/-- An identity below a 2-morphism is absorbed. -/
def bottomId (h : C.TwoCell D E) : vcomp h (idCell E) ≅ h :=
  isoMk (C.bottomId h.1) (by obtain ⟨h, rfl, rfl⟩ := h; rfl) rfl (C.bottomId_source _)
    (C.bottomId_target _)

end StatementNotions.TwoCell
