import Canon.TangleGeneral.Glued.Proofs.FamilyMembers
import Mathlib.CategoryTheory.Elements

/-!
# Maps out of a family of diagrams over the simplices of a base

A family of diagrams, one for each simplex of `T` and contravariant in it, gives the simplicial
set over `T` of maps out of its members, with which the maps out of a cosimplicial diagram are
compared along natural maps.  A natural map from the members to a constant one gives sections of
this simplicial set.

## Main definitions

* `TangleGeneral.Glued.singOver P Z`, `singOverLabel P Z`: the maps out of the members.
* `TangleGeneral.Glued.singOverValue α Z`: restriction along a map into the members.
* `TangleGeneral.Glued.memberSection f Z`: the sections given by maps out of a receiver.
* `TangleGeneral.Glued.fibreSection`: the same in the fibres over a value at a base.

## Main results

* `TangleGeneral.Glued.memberSection_value`: the values of these sections.
* `TangleGeneral.Glued.memberSection_value_eq_precomp`: for members of a product with `T`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits
open TangleGeneral.Local (Diagram sing singMap prism graphApp tensorMapIso)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Glued

variable {N : ℕ} {T : SSet.{0}}

/-- The dimension of a simplex. -/
abbrev elementDegree (T : SSet.{0}) : (Functor.Elements T)ᵒᵖ ⥤ SimplexCategory :=
  (CategoryOfElements.π T).leftOp

/-- A simplex as an element. -/
abbrev element {L : SimplexCategoryᵒᵖ} (s : T.obj L) : (Functor.Elements T)ᵒᵖ :=
  op ⟨L, s⟩

/-- An operator from a simplex to its image. -/
abbrev elementMap {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L') {s : T.obj L} {s' : T.obj L'}
    (h : T.map θ s = s') : element s' ⟶ element s :=
  (CategoryOfElements.homMk ⟨L, s⟩ ⟨L', s'⟩ θ h).op

variable (P : (Functor.Elements T)ᵒᵖ ⥤ Diagram N) (Z : Diagram N)

/-- A simplex of the base with a map out of its member. -/
structure OverSimplex (L : SimplexCategoryᵒᵖ) where
  /-- The simplex of the base. -/
  base : T.obj L
  /-- The map out of its member. -/
  map : P.obj (element base) ⟶ Z

variable {P Z}

/-- A map out of a member, read at an image of its simplex. -/
def OverSimplex.read {L L' : SimplexCategoryᵒᵖ} (x : OverSimplex P Z L) (θ : L ⟶ L')
    {s : T.obj L'} (h : T.map θ x.base = s) : P.obj (element s) ⟶ Z :=
  P.map (elementMap θ h) ≫ x.map

/-- Reading twice is reading at the composite. -/
theorem OverSimplex.map_read {L L' L'' : SimplexCategoryᵒᵖ} (x : OverSimplex P Z L) (θ : L ⟶ L')
    (η : L' ⟶ L'') {s : T.obj L'} {s' : T.obj L''} (h : T.map θ x.base = s)
    (h' : T.map η s = s') (h'' : T.map (θ ≫ η) x.base = s') :
    P.map (elementMap η h') ≫ x.read θ h = x.read (θ ≫ η) h'' :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.map) (P.map_comp _ _).symm)

/-- Reading at the identity is the map. -/
theorem OverSimplex.read_id {L : SimplexCategoryᵒᵖ} (x : OverSimplex P Z L)
    (h : T.map (𝟙 L) x.base = x.base) : x.read (𝟙 L) h = x.map :=
  (congrArg (· ≫ x.map) (P.map_id _)).trans (Category.id_comp _)

/-- Simplices over the same simplex with the same map are equal. -/
theorem OverSimplex.ext' {L : SimplexCategoryᵒᵖ} {x y : OverSimplex P Z L} (h : x.base = y.base)
    (hmap : x.read (𝟙 L) (show T.map (𝟙 L) x.base = y.base by simpa using h) = y.map) : x = y := by
  obtain ⟨s, f⟩ := x
  obtain ⟨s', g⟩ := y
  obtain rfl : s = s' := h
  obtain rfl : f = g := (OverSimplex.read_id ⟨s, f⟩ (by simp)).symm.trans hmap
  rfl

variable (P Z)

/-- **The maps out of the members of a family of diagrams over the simplices.** -/
def singOver : SSet.{0} where
  obj L := OverSimplex P Z L
  map θ := ↾fun x ↦ ⟨T.map θ x.base, x.read θ rfl⟩
  map_id L := by
    ext x
    refine OverSimplex.ext' (T.map_id_apply L x.base) ?_
    exact (x.map_read (𝟙 L) (𝟙 L) (s := T.map (𝟙 L) x.base) (s' := x.base) rfl
      (by simp) (by simp)).trans (x.read_id (T.map_id_apply L x.base))
  map_comp {L L' L''} θ η := by
    ext x
    refine OverSimplex.ext' (T.map_comp_apply θ η x.base) ?_
    exact (x.map_read (θ ≫ η) (𝟙 L'') (s := T.map (θ ≫ η) x.base)
      (s' := T.map η (T.map θ x.base)) rfl (by simp) (by simp)).trans
        (x.map_read θ η rfl rfl (by simp)).symm

/-- The simplex of the base. -/
def singOverLabel : singOver P Z ⟶ T where
  app _ := ↾fun x ↦ x.base
  naturality _ _ _ := rfl

variable {P} {G G₀ D : SimplexCategory ⥤ Diagram N}

/-- Restriction along a map into the members. -/
def singOverValue (α : elementDegree T ⋙ G ⟶ P) : singOver P Z ⟶ sing G Z where
  app L := ↾fun x ↦ α.app (element x.base) ≫ x.map
  naturality L L' θ := by
    ext x
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.map)
      (α.naturality (elementMap θ (show T.map θ x.base = _ from rfl))).symm)).trans
        (Category.assoc _ _ _)

/-- Maps out of a receiver, read in the members. -/
def singOverMember (f : P ⟶ elementDegree T ⋙ G) : T ⊗ sing G Z ⟶ singOver P Z where
  app L := ↾fun z ↦ ⟨z.1, f.app (element z.1) ≫ z.2⟩
  naturality L L' θ := by
    ext z
    refine OverSimplex.ext' rfl ((OverSimplex.read_id
      (⟨T.map θ z.1, f.app (element (T.map θ z.1)) ≫ (sing G Z).map θ z.2⟩ :
        OverSimplex P Z L') (T.map_id_apply L' _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z.2)
      (f.naturality (elementMap θ (show T.map θ z.1 = T.map θ z.1 from rfl))).symm).trans
        (Category.assoc _ _ _))

/-- A natural map of the dimensions, as a family over the simplices. -/
def simplexFamily (β : elementDegree T ⋙ G ⟶ elementDegree T ⋙ D) : SimplexFamily T G D where
  app _ s := β.app (element s)
  naturality g s := β.naturality (elementMap g.op (show T.map g.op s = _ from rfl))

/-- Values of maps out of a receiver are pulled back along the composite. -/
theorem singOverMember_value (f : P ⟶ elementDegree T ⋙ D) (α : elementDegree T ⋙ G ⟶ P) :
    singOverMember Z f ≫ singOverValue Z α = (simplexFamily (α ≫ f)).pull Z := by
  ext L z
  exact (Category.assoc _ _ _).symm

/-- **The sections given by maps out of a receiver.** -/
def memberSection (f : P ⟶ elementDegree T ⋙ G) : sing G Z ⟶ sectionSpace (singOverLabel P Z) :=
  pullback.lift (curry (singOverMember Z f)) (toUnit _) (by
    rw [← curry_natural_right, show singOverMember Z f ≫ singOverLabel P Z =
      fst T (sing G Z) from rfl, ← curry_natural_left, whiskerLeft_fst])

/-- The values of these sections. -/
theorem memberSection_value (f : P ⟶ elementDegree T ⋙ D) (α : elementDegree T ⋙ G ⟶ P) :
    memberSection Z f ≫ sectionSpaceι _ ≫ (ihom T).map (singOverValue Z α) =
      curry ((simplexFamily (α ≫ f)).pull Z) := by
  rw [memberSection, pullback.lift_fst_assoc, ← curry_natural_right, singOverMember_value]

/-- **Members of a product with the base**: the values of the sections of maps out of `R` are
restriction along `att`, when the members are those of `att`. -/
theorem memberSection_value_eq_precomp {A R : Diagram N} (f : P ⟶ elementDegree T ⋙ prism R)
    (α : elementDegree T ⋙ prism A ⟶ P) (att : A ⋙ tensorRight T ⟶ R)
    (h : ∀ (m : SimplexCategory) (s : T.obj (op m)), (α ≫ f).app (element s) =
      graphApp (simplexOfParams A s) ≫ (prismMap att).app m) :
    memberSection Z f ≫ sectionSpaceι _ ≫ (ihom T).map (singOverValue Z α) =
      mapSpace.precomp att Z ≫ (tensorMapIso A Z T).hom := by
  rw [memberSection_value, SimplexFamily.pull_eq_member _ att (𝟙 T) h]
  refine Eq.trans ?_ (curry_natural_left _ _)
  exact congrArg curry (by simp; rfl)

variable {K : SSet.{0}} {g : G₀ ⟶ G}

/-- The members of a map in the fibre of restriction to a base over `c`. -/
def fibreMember (f : P ⟶ elementDegree T ⋙ G) (α : elementDegree T ⋙ G₀ ⟶ P)
    (h : α ≫ f = Functor.whiskerLeft (elementDegree T) g) (c : K ⟶ sing G₀ Z) :
    T ⊗ pullback (singMap g Z) c ⟶ pullback (singOverValue Z α) c :=
  pullback.lift (T ◁ pullback.fst _ _ ≫ singOverMember Z f) (snd T _ ≫ pullback.snd _ _) (by
    rw [Category.assoc, singOverMember_value,
      show (simplexFamily (α ≫ f)).pull Z = snd T (sing G Z) ≫ singMap g Z by
        rw [h]
        ext L z
        rfl,
      whiskerLeft_snd_assoc, pullback.condition, Category.assoc])

/-- The sections in the fibres over a value at the base. -/
def fibreSection (f : P ⟶ elementDegree T ⋙ G) (α : elementDegree T ⋙ G₀ ⟶ P)
    (h : α ≫ f = Functor.whiskerLeft (elementDegree T) g) (c : K ⟶ sing G₀ Z) :
    pullback (singMap g Z) c ⟶
      sectionSpace (pullback.fst (singOverValue Z α) c ≫ singOverLabel P Z) :=
  pullback.lift (curry (fibreMember Z f α h c)) (toUnit _) (by
    rw [← curry_natural_right, fibreMember, pullback.lift_fst_assoc, Category.assoc,
      show singOverMember Z f ≫ singOverLabel P Z = fst T (sing G Z) from rfl,
      whiskerLeft_fst, ← curry_natural_left, whiskerLeft_fst])

/-- They are the sections of the maps. -/
theorem fibreSection_incl (f : P ⟶ elementDegree T ⋙ G) (α : elementDegree T ⋙ G₀ ⟶ P)
    (h : α ≫ f = Functor.whiskerLeft (elementDegree T) g) (c : K ⟶ sing G₀ Z) :
    fibreSection Z f α h c ≫ sectionSpaceMap (pullback.fst _ _) rfl =
      pullback.fst _ _ ≫ memberSection Z f := by
  refine pullback.hom_ext ?_ (toUnit_unique _ _)
  simp only [Category.assoc, sectionSpaceMap_ι, memberSection, fibreSection,
    pullback.lift_fst, pullback.lift_fst_assoc]
  rw [← curry_natural_right, ← curry_natural_left, fibreMember, pullback.lift_fst]

end TangleGeneral.Glued
