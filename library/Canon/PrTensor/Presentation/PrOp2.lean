/-
The category of operators of the 2-category of locally presentable linear categories, with all
natural transformations as 2-cells.
-/
import Canon.PrTensor.Operad
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# The category of operators of locally presentable linear categories

For a commutative ring `k`, the locally presentable `k`-linear categories, the functors that are
cocontinuous and `k`-linear, and the natural transformations form a 2-category `Pr`, symmetric
monoidal with the Deligne–Kelly tensor product.  This tensor product is the target of a universal
functor of two variables, cocontinuous and linear in each, so the symmetric monoidal structure is
carried by the functors of several variables.  This file collects them in one bicategory over the
category of pointed finite sets, the category of operators.

The simplicial set `PrTensor.PrOp k` has the same objects and 1-cells, but only the natural
isomorphisms.

## Main definitions

* `PrTensor.PrOp2 k`: the bicategory of finite families of locally presentable `k`-linear
  categories.  Its 1-cells are the morphisms of families of `PrTensor.PrOp k`, its 2-cells all the
  natural transformations.
* `PrTensor.PrOp2.proj k`: the projection of this bicategory to the category of pointed finite sets.
-/

universe w

open CategoryTheory

namespace PrTensor

open InfinityCat (FinPtd)

/-- The finite families of locally presentable `k`-linear categories: a natural number `n` and
categories `C 0, …, C (n - 1)`. -/
def PrOp2 (k : Type w) [CommRing k] : Type (w + 2) :=
  PrOp.Fam.{w} k

namespace PrOp2

variable {k : Type w} [CommRing k]

/-- The number of categories of a family. -/
abbrev size (X : PrOp2.{w} k) : ℕ :=
  X.1

/-- The `i`-th category of a family. -/
abbrev cat (X : PrOp2.{w} k) (i : Fin X.size) : Pr.{w, w, w + 1} k :=
  X.2 i

/-- The product of the categories of a family. -/
abbrev total (X : PrOp2.{w} k) : Type (w + 1) :=
  ∀ i : Fin X.size, X.cat i

/-- The condition on a pair `(α, Φ)` to be a 1-cell from the family `X` to the family `Y`, where
`α` is a map of pointed finite sets between the indices and `Φ` is a functor from the product of
the categories of `X` to the product of those of `Y`: for every `j`, the `j`-th coordinate of
`Φ` is a functor `G` of the variables `i` with `α i = j` alone, cocontinuous and `k`-linear in
each of them. -/
def IsHom (X Y : PrOp2.{w} k)
    (p : (FinPtd.of.{w + 2} X.size ⟶ FinPtd.of Y.size) × (X.total ⥤ Y.total)) : Prop :=
  ∀ j : Fin Y.size, ∃ G : (∀ i : {i : Fin X.size // p.1 i = some j}, X.cat i.1) ⥤ Y.cat j,
    IsCocontinuousMultilinear k G ∧
      p.2 ⋙ Pi.eval _ j = Pi.comap (fun i => (X.cat i : Type (w + 1))) Subtype.val ⋙ G

/-- The condition on 1-cells is that on the morphisms of families of `PrTensor.PrOp`. -/
theorem isHom_iff {X Y : PrOp2.{w} k}
    {p : (FinPtd.of.{w + 2} X.size ⟶ FinPtd.of Y.size) × (X.total ⥤ Y.total)} :
    IsHom X Y p ↔ PrOp.Fam.IsHom X Y (fun i => i.bind p.1, p.2) :=
  ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

/-- A 1-cell from the family `X` to the family `Y`: a map `α` of pointed finite sets between the
indices and a functor `Φ` between the products such that the `j`-th coordinate of `Φ` is a functor
of the variables `i` with `α i = j`, cocontinuous and `k`-linear in each of them.  The variables
that `α` sends to the base point are not used. -/
def Hom (X Y : PrOp2.{w} k) : Type (w + 1) :=
  {p : (FinPtd.of.{w + 2} X.size ⟶ FinPtd.of Y.size) × (X.total ⥤ Y.total) // IsHom X Y p}

section

variable {X Y Z : PrOp2.{w} k}

/-- The map of pointed finite sets between the indices that belongs to a 1-cell. -/
def Hom.index (f : Hom X Y) : FinPtd.of.{w + 2} X.size ⟶ FinPtd.of Y.size :=
  f.1.1

/-- The functor between the products that belongs to a 1-cell. -/
def Hom.functor (f : Hom X Y) : X.total ⥤ Y.total :=
  f.1.2

variable (X) in
theorem isHom_id : IsHom X X (𝟙 _, 𝟭 X.total) := by
  have h : (fun i : Option (Fin X.size) => i.bind (𝟙 (FinPtd.of.{w + 2} X.size))) = id :=
    funext fun i => by cases i <;> rfl
  exact isHom_iff.2 <|
    (congrArg (fun α => PrOp.Fam.IsHom X X (α, 𝟭 X.total)) h).mpr (PrOp.Fam.isHom_id X)

theorem isHom_comp {p : (FinPtd.of.{w + 2} X.size ⟶ FinPtd.of Y.size) × (X.total ⥤ Y.total)}
    {q : (FinPtd.of.{w + 2} Y.size ⟶ FinPtd.of Z.size) × (Y.total ⥤ Z.total)}
    (hp : IsHom X Y p) (hq : IsHom Y Z q) : IsHom X Z (p.1 ≫ q.1, p.2 ⋙ q.2) := by
  have h : (fun i : Option (Fin X.size) => i.bind (p.1 ≫ q.1)) =
      (fun j => j.bind q.1) ∘ fun i => i.bind p.1 := funext fun i => by cases i <;> rfl
  exact isHom_iff.2 <| (congrArg (fun α => PrOp.Fam.IsHom X Z (α, p.2 ⋙ q.2)) h).mpr
    (PrOp.Fam.isHom_comp (isHom_iff.1 hp) (isHom_iff.1 hq))

/-- Identities and composition of 1-cells: the index maps and the functors are composed. -/
instance categoryStruct : CategoryStruct.{w + 1} (PrOp2.{w} k) where
  Hom := Hom
  id X := ⟨(𝟙 _, 𝟭 X.total), isHom_id X⟩
  comp f g := ⟨(f.index ≫ g.index, f.functor ⋙ g.functor), isHom_comp f.2 g.2⟩

@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.index = g.index) (h' : f.functor = g.functor) : f = g :=
  Subtype.ext (Prod.ext h h')

variable (X) in
@[simp]
theorem id_index : (𝟙 X : X ⟶ X).index = 𝟙 _ :=
  rfl

variable (X) in
@[simp]
theorem id_functor : (𝟙 X : X ⟶ X).functor = 𝟭 _ :=
  rfl

@[simp]
theorem comp_index (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).index = f.index ≫ g.index :=
  rfl

@[simp]
theorem comp_functor (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).functor = f.functor ⋙ g.functor :=
  rfl

/-- The 2-cells from `f` to `g`: the natural transformations between the functors, if `f` and
`g` have the same index map, and none otherwise. -/
def Hom₂ (f g : X ⟶ Y) : Type (w + 1) :=
  {_η : f.functor ⟶ g.functor // f.index = g.index}

/-- The natural transformation that a 2-cell is. -/
def Hom₂.natTrans {f g : X ⟶ Y} (η : Hom₂ f g) : f.functor ⟶ g.functor :=
  η.1

/-- The 1-cells from `X` to `Y` and the 2-cells between them form a category, with the
composition of natural transformations. -/
instance homCategory (X Y : PrOp2.{w} k) : Category.{w + 1} (X ⟶ Y) where
  Hom := Hom₂
  id _ := ⟨𝟙 _, rfl⟩
  comp η θ := ⟨η.natTrans ≫ θ.natTrans, η.2.trans θ.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

@[ext]
theorem hom₂_ext {f g : X ⟶ Y} {η θ : f ⟶ g} (h : η.natTrans = θ.natTrans) : η = θ :=
  Subtype.ext h

@[simp]
theorem id_natTrans (f : X ⟶ Y) : (𝟙 f : f ⟶ f).natTrans = 𝟙 f.functor :=
  rfl

@[simp]
theorem comp_natTrans {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) :
    (η ≫ θ).natTrans = η.natTrans ≫ θ.natTrans :=
  rfl

/-- The invertible 2-cell that a natural isomorphism between the functors of two 1-cells with
the same index map is. -/
def isoMk {f g : X ⟶ Y} (e : f.functor ≅ g.functor) (h : f.index = g.index) : f ≅ g where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, h.symm⟩
  hom_inv_id := hom₂_ext e.hom_inv_id
  inv_hom_id := hom₂_ext e.inv_hom_id

end

/-- The *bicategory of locally presentable `k`-linear categories*, with the functors of several
variables that make it symmetric monoidal.  Its objects are the finite families of locally
presentable `k`-linear categories.  A 1-cell is a map `α` of pointed finite sets between the indices
and, for every `j`, a functor to the `j`-th member of the target from the product of the members
`C i` of the source with `α i = j`, cocontinuous and `k`-linear in each variable.  The 2-cells
between 1-cells with the same `α` are the natural transformations.  Composition of 1-cells is
strictly associative and unital, and the 2-cells are composed horizontally as natural
transformations are.  Over `{*, 1}` its chains of 2-cells are those of the 2-category of locally
presentable `k`-linear categories, cocontinuous linear functors and natural transformations
(`PrTensor.PrOp2.isIso_toUnderlying`).

Convention: a symmetric monoidal bicategory is given by its category of operators.

See more: brochier-jordan-snyder-dualizability p.21
See more: lurie-ha p.708 -/
instance bicategory : Bicategory.{w + 1, w + 1} (PrOp2.{w} k) where
  homCategory := homCategory
  whiskerLeft f _ _ η := ⟨Functor.whiskerLeft f.functor η.natTrans, congrArg (f.index ≫ ·) η.2⟩
  whiskerRight η h := ⟨Functor.whiskerRight η.natTrans h.functor, congrArg (· ≫ h.index) η.2⟩
  associator f g h :=
    isoMk (Functor.associator f.functor g.functor h.functor) (Category.assoc _ _ _)
  leftUnitor f := isoMk (Functor.leftUnitor f.functor) (Category.id_comp _)
  rightUnitor f := isoMk (Functor.rightUnitor f.functor) (Category.comp_id _)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := hom₂_ext (NatTrans.ext (funext fun x =>
    show _ = 𝟙 _ ≫ η.natTrans.app x ≫ 𝟙 _ by simp; rfl))
  comp_whiskerLeft f g _ _ η := hom₂_ext (NatTrans.ext (funext fun x =>
    show _ = 𝟙 _ ≫ η.natTrans.app (g.functor.obj (f.functor.obj x)) ≫ 𝟙 _ by simp; rfl))
  id_whiskerRight _ g := hom₂_ext (NatTrans.ext (funext fun x => g.functor.map_id _))
  comp_whiskerRight _ _ g := hom₂_ext (NatTrans.ext (funext fun x => g.functor.map_comp _ _))
  whiskerRight_id η := hom₂_ext (NatTrans.ext (funext fun x =>
    show _ = 𝟙 _ ≫ η.natTrans.app x ≫ 𝟙 _ by simp; rfl))
  whiskerRight_comp η g h := hom₂_ext (NatTrans.ext (funext fun x =>
    show _ = 𝟙 _ ≫ h.functor.map (g.functor.map (η.natTrans.app x)) ≫ 𝟙 _ by simp; rfl))
  whisker_assoc f _ _ η h := hom₂_ext (NatTrans.ext (funext fun x =>
    show _ = 𝟙 _ ≫ h.functor.map (η.natTrans.app (f.functor.obj x)) ≫ 𝟙 _ by simp; rfl))
  whisker_exchange η θ := hom₂_ext (NatTrans.ext (funext fun x => (θ.natTrans.naturality _).symm))
  pentagon _ _ _ i := hom₂_ext (NatTrans.ext (funext fun x =>
    show i.functor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ by simp))
  triangle _ g := hom₂_ext (NatTrans.ext (funext fun x =>
    show 𝟙 _ ≫ 𝟙 _ = g.functor.map (𝟙 _) by simp))

theorem isoMk_eq_eqToIso {X Y : PrOp2.{w} k} {f g : X ⟶ Y} (h : f = g) (e : f.functor ≅ g.functor)
    (he : ∀ x, e.hom.app x = eqToHom (by rw [h])) : isoMk e (congrArg Hom.index h) = eqToIso h := by
  subst h
  exact Iso.ext (hom₂_ext (NatTrans.ext (funext he)))

/-- The associators and the unitors are identities. -/
instance strict : Bicategory.Strict (PrOp2.{w} k) where
  id_comp _ := hom_ext (Category.id_comp _) rfl
  comp_id _ := hom_ext (Category.comp_id _) rfl
  assoc _ _ _ := hom_ext (Category.assoc _ _ _) rfl
  leftUnitor_eqToIso _ := isoMk_eq_eqToIso _ _ fun _ => rfl
  rightUnitor_eqToIso _ := isoMk_eq_eqToIso _ _ fun _ => rfl
  associator_eqToIso _ _ _ := isoMk_eq_eqToIso _ _ fun _ => rfl

/-- The *symmetric monoidal bicategory of locally presentable `k`-linear categories*, given by its
category of operators: the bicategory `PrOp2 k` with its projection to the category of pointed
finite sets.  Over `{*, 1, …, n}` lie the families of `n` locally presentable `k`-linear categories.
A 1-cell over a map `α` consists, for every `j`, of a functor to the `j`-th member of the target
from the product of the members `C i` of the source with `α i = j`, cocontinuous and `k`-linear in
each variable, and the 2-cells are all the natural transformations.  So the Deligne–Kelly tensor
product of a family is the target of a universal functor of several variables.  The rows of this
bicategory are symmetric monoidal ∞-categories over the category of pointed finite sets
(`PrTensor.PrOp2.isSymmetricMonoidal_rowsProj`), and their tensor products are the Deligne–Kelly
products (`PrTensor.PrOp2.IsUniversalHom.isCoCartesianEdge`).  A functor of two variables is a
coCartesian 1-cell for this projection exactly when it exhibits its target as a Deligne–Kelly
product (`PrTensor.PrOp2.isCoCartesianCell_ofBifunctor_iff`).

Convention: a symmetric monoidal bicategory is given by its category of operators.

See more: brochier-jordan-snyder-dualizability p.22
See more: lurie-ha p.708 -/
def proj (k : Type w) [CommRing k] :
    Pseudofunctor (PrOp2.{w} k) (LocallyDiscrete FinPtd.{w + 2}) where
  obj X := ⟨FinPtd.of X.size⟩
  map f := ⟨f.index⟩
  map₂ η := eqToHom (congrArg Discrete.mk η.2)
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _

end PrOp2

end PrTensor
