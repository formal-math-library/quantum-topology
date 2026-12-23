import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommHopfAlgCat
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory Opposite Algebra.TensorProduct
open scoped TensorProduct

namespace AlgebraicGeometry.AffineGroupScheme

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [HopfAlgebra k A]

abbrev pt : CommAlgCat.{u} k := CommAlgCat.of k k

abbrev prodH (R : CommAlgCat.{u} k) : CommAlgCat.{u} k := R ⊗ CommAlgCat.of k A

abbrev projH (R : CommAlgCat.{u} k) : R ⟶ prodH k A R :=
  CommAlgCat.ofHom (includeLeft : R →ₐ[k] R ⊗[k] A)

def comulH : CommAlgCat.of k A ⟶ CommAlgCat.of k A ⊗ CommAlgCat.of k A :=
  (MonObj.mul (X := op (CommAlgCat.of k A))).unop

def counitH : CommAlgCat.of k A ⟶ 𝟙_ (CommAlgCat.{u} k) :=
  (MonObj.one (X := op (CommAlgCat.of k A))).unop

@[simp] theorem comulH_hom : (comulH k A).hom = Bialgebra.comulAlgHom k A := rfl

@[simp] theorem counitH_hom : (counitH k A).hom = Bialgebra.counitAlgHom k A := rfl

abbrev unitSection (R : CommAlgCat.{u} k) : prodH k A R ⟶ R :=
  R ◁ counitH k A ≫ (ρ_ R).hom

abbrev multH (R : CommAlgCat.{u} k) : prodH k A R ⟶ prodH k A (prodH k A R) :=
  R ◁ comulH k A ≫ (α_ R _ _).inv

abbrev prodMapH {R R' : CommAlgCat.{u} k} (f : R ⟶ R') : prodH k A R ⟶ prodH k A R' :=
  f ▷ CommAlgCat.of k A

section Identities

variable {k A}

theorem prodMapH_id (R : CommAlgCat.{u} k) : prodMapH k A (𝟙 R) = 𝟙 (prodH k A R) :=
  id_whiskerRight _ _

theorem prodMapH_comp {R R' R'' : CommAlgCat.{u} k} (f : R ⟶ R') (g : R' ⟶ R'') :
    prodMapH k A (f ≫ g) = prodMapH k A f ≫ prodMapH k A g :=
  comp_whiskerRight _ _ _

theorem multH_comp_unitSection (R : CommAlgCat.{u} k) :
    multH k A R ≫ unitSection k A (prodH k A R) = 𝟙 _ := by
  have h : comulH k A ≫ CommAlgCat.of k A ◁ counitH k A = (ρ_ _).inv :=
    congrArg Quiver.Hom.unop (MonObj.mul_one (op (CommAlgCat.of k A)))
  simp only [multH, unitSection, Category.assoc, ← associator_inv_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, h]
  monoidal

theorem multH_comp_prodMapH_unitSection (R : CommAlgCat.{u} k) :
    multH k A R ≫ prodMapH k A (unitSection k A R) = 𝟙 _ := by
  have h : comulH k A ≫ counitH k A ▷ CommAlgCat.of k A = (λ_ _).inv :=
    congrArg Quiver.Hom.unop (MonObj.one_mul (op (CommAlgCat.of k A)))
  simp only [multH, unitSection, prodMapH, Category.assoc, comp_whiskerRight,
    ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc, h]
  monoidal

theorem multH_comp_multH (R : CommAlgCat.{u} k) :
    multH k A R ≫ multH k A (prodH k A R) = multH k A R ≫ prodMapH k A (multH k A R) := by
  have h : comulH k A ≫ comulH k A ▷ CommAlgCat.of k A =
      comulH k A ≫ CommAlgCat.of k A ◁ comulH k A ≫ (α_ _ _ _).inv :=
    congrArg Quiver.Hom.unop (MonObj.mul_assoc (op (CommAlgCat.of k A)))
  simp only [multH, prodMapH, Category.assoc, comp_whiskerRight,
    ← associator_inv_naturality_right_assoc, ← associator_inv_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, h]
  monoidal

theorem prodMapH_comp_unitSection {R R' : CommAlgCat.{u} k} (f : R ⟶ R') :
    prodMapH k A f ≫ unitSection k A R' = unitSection k A R ≫ f := by
  simp only [prodMapH, unitSection, Category.assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality]

theorem multH_comp_prodMapH_prodMapH {R R' : CommAlgCat.{u} k} (f : R ⟶ R') :
    multH k A R ≫ prodMapH k A (prodMapH k A f) = prodMapH k A f ≫ multH k A R' := by
  simp only [multH, prodMapH, Category.assoc, ← associator_inv_naturality_left,
    ← whisker_exchange_assoc]

end Identities

structure WeakAction (F : CommAlgCat.{u} k ⥤ Cat.{v, w}) where
  act (R : CommAlgCat.{u} k) : F.obj R ⥤ F.obj (prodH k A R)
  baseChange {R R' : CommAlgCat.{u} k} (f : R ⟶ R') :
    (F.map f).toFunctor ⋙ act R' ≅ act R ⋙ (F.map (prodMapH k A f)).toFunctor
  unitIso (R : CommAlgCat.{u} k) : act R ⋙ (F.map (unitSection k A R)).toFunctor ≅ 𝟭 (F.obj R)
  assocIso (R : CommAlgCat.{u} k) :
    act R ⋙ act (prodH k A R) ≅ act R ⋙ (F.map (multH k A R)).toFunctor
  baseChange_id (R : CommAlgCat.{u} k) (X : F.obj R) :
    (baseChange (𝟙 R)).hom.app X = eqToHom (by rw [F.map_id, prodMapH_id, F.map_id]; rfl)
  baseChange_comp {R R' R'' : CommAlgCat.{u} k} (f : R ⟶ R') (g : R' ⟶ R'') (X : F.obj R) :
    (baseChange (f ≫ g)).hom.app X =
      eqToHom (by rw [F.map_comp]; rfl) ≫ (baseChange g).hom.app ((F.map f).toFunctor.obj X) ≫
        (F.map (prodMapH k A g)).toFunctor.map ((baseChange f).hom.app X) ≫
          eqToHom (by rw [prodMapH_comp, F.map_comp]; rfl)
  unit_natural {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (X : F.obj R) :
    (F.map (unitSection k A R')).toFunctor.map ((baseChange f).hom.app X) ≫
        eqToHom (by
          simp only [Functor.comp_obj]
          rw [← Cat.Hom.comp_obj, ← Cat.Hom.comp_obj, ← F.map_comp, ← F.map_comp,
            prodMapH_comp_unitSection]) ≫
        (F.map f).toFunctor.map ((unitIso R).hom.app X) =
      (unitIso R').hom.app ((F.map f).toFunctor.obj X)
  assoc_natural {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (X : F.obj R) :
    (act (prodH k A R')).map ((baseChange f).hom.app X) ≫
        (baseChange (prodMapH k A f)).hom.app ((act R).obj X) ≫
          (F.map (prodMapH k A (prodMapH k A f))).toFunctor.map ((assocIso R).hom.app X) ≫
            eqToHom (by
              simp only [Functor.comp_obj]
              rw [← Cat.Hom.comp_obj, ← Cat.Hom.comp_obj, ← F.map_comp, ← F.map_comp,
                multH_comp_prodMapH_prodMapH]) =
      (assocIso R').hom.app ((F.map f).toFunctor.obj X) ≫
        (F.map (multH k A R')).toFunctor.map ((baseChange f).hom.app X)
  unit_right (R : CommAlgCat.{u} k) (X : F.obj R) :
    (F.map (unitSection k A (prodH k A R))).toFunctor.map ((assocIso R).hom.app X) ≫
        eqToHom (by
          simp only [Functor.comp_obj, Functor.id_obj]
          rw [← Cat.Hom.comp_obj, ← F.map_comp, multH_comp_unitSection, F.map_id]; rfl) =
      (unitIso (prodH k A R)).hom.app ((act R).obj X)
  unit_left (R : CommAlgCat.{u} k) (X : F.obj R) :
    (F.map (prodMapH k A (unitSection k A R))).toFunctor.map ((assocIso R).hom.app X) ≫
        eqToHom (by
          simp only [Functor.comp_obj, Functor.id_obj]
          rw [← Cat.Hom.comp_obj, ← F.map_comp, multH_comp_prodMapH_unitSection, F.map_id]
          rfl) =
      (baseChange (unitSection k A R)).inv.app ((act R).obj X) ≫
        (act R).map ((unitIso R).hom.app X)
  pentagon (R : CommAlgCat.{u} k) (X : F.obj R) :
    (act (prodH k A (prodH k A R))).map ((assocIso R).hom.app X) ≫
        (baseChange (multH k A R)).hom.app ((act R).obj X) ≫
          (F.map (prodMapH k A (multH k A R))).toFunctor.map ((assocIso R).hom.app X) =
      (assocIso (prodH k A R)).hom.app ((act R).obj X) ≫
        (F.map (multH k A (prodH k A R))).toFunctor.map ((assocIso R).hom.app X) ≫
          eqToHom (by
            simp only [Functor.comp_obj]
            rw [← Cat.Hom.comp_obj, ← Cat.Hom.comp_obj, ← F.map_comp, ← F.map_comp,
              multH_comp_multH])

abbrev tautological (F : CommAlgCat.{u} k ⥤ Cat.{v, w}) (R : CommAlgCat.{u} k) :
    F.obj R ⥤ F.obj (prodH k A R) :=
  (F.map (projH k A R)).toFunctor

namespace WeakAction

variable {k A} {F : CommAlgCat.{u} k ⥤ Cat.{v, w}} (a : WeakAction k A F)

structure WeaklyEquivariant where
  obj : F.obj (pt k)
  iso : (a.act (pt k)).obj obj ≅ (tautological k A F (pt k)).obj obj
  cocycle : (a.assocIso (pt k)).hom.app obj ≫ (F.map (multH k A (pt k))).toFunctor.map iso.hom ≫
      eqToHom (by
        rw [← Cat.Hom.comp_obj, ← Cat.Hom.comp_obj, ← F.map_comp, ← F.map_comp,
          show projH k A (pt k) ≫ multH k A (pt k) = projH k A (pt k) ≫
            prodMapH k A (projH k A (pt k)) from CommAlgCat.hom_ext (Subsingleton.elim _ _)]) =
    (a.act (prodH k A (pt k))).map iso.hom ≫ (a.baseChange (projH k A (pt k))).hom.app obj ≫
      (F.map (prodMapH k A (projH k A (pt k)))).toFunctor.map iso.hom

@[ext]
structure WeaklyEquivariant.Hom (X Y : a.WeaklyEquivariant) where
  hom : X.obj ⟶ Y.obj
  comm : (a.act (pt k)).map hom ≫ Y.iso.hom = X.iso.hom ≫ (tautological k A F (pt k)).map hom

instance : Category a.WeaklyEquivariant where
  Hom := WeaklyEquivariant.Hom a
  id X := ⟨𝟙 _, by
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [Functor.map_comp, Category.assoc, g.comm, reassoc_of% f.comm, Functor.map_comp]⟩
  id_comp f := WeaklyEquivariant.Hom.ext (Category.id_comp f.hom)
  comp_id f := WeaklyEquivariant.Hom.ext (Category.comp_id f.hom)
  assoc f g h := WeaklyEquivariant.Hom.ext (Category.assoc f.hom g.hom h.hom)

def forget : a.WeaklyEquivariant ⥤ F.obj (pt k) where
  obj X := X.obj
  map f := WeaklyEquivariant.Hom.hom f

end WeakAction

end AlgebraicGeometry.AffineGroupScheme

namespace ComplementaryLemmas

open CategoryTheory MonoidalCategory

/-- The inverse images of sheaves along the maps of a groupoid `h_l, h_r : 𝒢 ⇉ 𝒴`. The categories
`Y`, `G` and `G₂` are those of sheaves on the objects `𝒴`, on the arrows `𝒢` and on the composable
pairs of arrows `(g₁, g₂)`, where `h_r(g₁) = h_l(g₂)`. -/
structure GroupoidInverseImages (Y G G₂ : Type*) [Category Y] [Category G] [MonoidalCategory G]
    [Category G₂] [MonoidalCategory G₂] where
  /-- The inverse image `h_l^*`. -/
  left : Y ⥤ G
  /-- The inverse image `h_r^*`. -/
  right : Y ⥤ G
  /-- The inverse image along `(g₁, g₂) ↦ g₁`. -/
  fst : G ⥤ G₂
  /-- The inverse image along `(g₁, g₂) ↦ g₂`. -/
  snd : G ⥤ G₂
  /-- The inverse image along the composition `(g₁, g₂) ↦ g₁g₂`. -/
  comp : G ⥤ G₂
  /-- `(g₁, g₂) ↦ g₁` has a monoidal inverse image. -/
  [fstMonoidal : fst.Monoidal]
  /-- `(g₁, g₂) ↦ g₂` has a monoidal inverse image. -/
  [sndMonoidal : snd.Monoidal]
  /-- The composition has a monoidal inverse image. -/
  [compMonoidal : comp.Monoidal]
  /-- `h_l(g₁g₂) = h_l(g₁)`. -/
  leftIso : left ⋙ comp ≅ left ⋙ fst
  /-- `h_r(g₁) = h_l(g₂)`. -/
  middleIso : right ⋙ fst ≅ left ⋙ snd
  /-- `h_r(g₁g₂) = h_r(g₂)`. -/
  rightIso : right ⋙ comp ≅ right ⋙ snd

section Instances

variable {Y G G₂ : Type*} [Category Y] [Category G] [MonoidalCategory G] [Category G₂]
  [MonoidalCategory G₂] (S : GroupoidInverseImages Y G G₂)

instance : S.fst.Monoidal := S.fstMonoidal

instance : S.snd.Monoidal := S.sndMonoidal

instance : S.comp.Monoidal := S.compMonoidal

end Instances

end ComplementaryLemmas

namespace CategoryTheory

open Functor.Monoidal

variable {Y G G₂ : Type*} [Category Y] [Category G] [MonoidalCategory G] [Category G₂]
  [MonoidalCategory G₂]

/-- An object `M` of sheaves on `𝒴` that is equivariant for a groupoid `𝒢 ⇉ 𝒴` and twisted by a
multiplicative line bundle `L` on `𝒢`, whose multiplicativity `L_{g₁g₂} ≅ L_{g₁} ⊗ L_{g₂}` is
`mult`. The isomorphism `M_{h_l(g)} ≅ L_g ⊗ M_{h_r(g)}` for the arrows `g` of `𝒢` has to be
compatible with composition: that of `g₁g₂` is that of `g₁` followed by that of `g₂`.

The source takes this in stable infinity-categories, with all higher compatibilities, for the
Hecke groupoid completed along the unit, where `Y` is `Rep(L⁺G)`. Here the categories are ordinary
ones, in which this one compatibility is all of them.
See more: glc-ii-kac-moody-fle, Sect. 13.1.1, formula (13.1). -/
structure TwistedHeckeEquivariant (S : ComplementaryLemmas.GroupoidInverseImages Y G G₂) (L : G)
    (mult : S.comp.obj L ≅ S.fst.obj L ⊗ S.snd.obj L) where
  /-- The sheaf `M` on the objects. -/
  obj : Y
  /-- The isomorphism `h_l^*M ≅ L ⊗ h_r^*M` on the arrows. -/
  iso : S.left.obj obj ≅ L ⊗ S.right.obj obj
  /-- The isomorphism is compatible with the composition of arrows. -/
  cocycle : S.comp.map iso.hom ≫ (μIso S.comp L (S.right.obj obj)).inv ≫
      (mult.hom ⊗ₘ S.rightIso.hom.app obj) ≫ (α_ _ _ _).hom =
    S.leftIso.hom.app obj ≫ S.fst.map iso.hom ≫ (μIso S.fst L (S.right.obj obj)).inv ≫
      S.fst.obj L ◁ (S.middleIso.hom.app obj ≫ S.snd.map iso.hom ≫
        (μIso S.snd L (S.right.obj obj)).inv)

namespace TwistedHeckeEquivariant

variable {S : ComplementaryLemmas.GroupoidInverseImages Y G G₂} {L : G}
  {mult : S.comp.obj L ≅ S.fst.obj L ⊗ S.snd.obj L}

/-- A morphism of twisted equivariant objects: a morphism of sheaves on the objects that commutes
with the isomorphisms on the arrows. -/
@[ext]
structure Hom (M N : TwistedHeckeEquivariant S L mult) where
  /-- The morphism of sheaves on the objects. -/
  hom : M.obj ⟶ N.obj
  /-- It commutes with the isomorphisms on the arrows. -/
  comm : S.left.map hom ≫ N.iso.hom = M.iso.hom ≫ L ◁ S.right.map hom

instance : Category (TwistedHeckeEquivariant S L mult) where
  Hom := Hom
  id M := ⟨𝟙 _, by simp only [Functor.map_id, Category.id_comp, whiskerLeft_id, Category.comp_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [Functor.map_comp, Category.assoc, g.comm, reassoc_of% f.comm, Functor.map_comp,
      whiskerLeft_comp]⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

end TwistedHeckeEquivariant

end CategoryTheory

end
