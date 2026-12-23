/-
The category of operators of the 2-category of finitely cocomplete linear categories.
-/
import Canon.CategoryTheory.Monoidal.Module.Rex
import Canon.InfinityCat.FinPointed
import Canon.Lemmas.PrOperad.Multilinear
import Canon.TensorCat.DeligneKelly
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# The category of operators of finitely cocomplete linear categories

For a commutative ring `k`, the essentially small `k`-linear categories with finite colimits, the
right exact `k`-linear functors and the natural transformations form a 2-category.  It is symmetric
monoidal: its tensor product is the target of a universal functor of two variables, right exact and
linear in each.  So the symmetric monoidal structure is carried by the functors of several
variables, and this file collects them in one bicategory over the category of pointed finite sets,
the category of operators.

## Main definitions

* `ComparisonTheorems.TCPresentation.IsRightExactMultilinear k F`: the functor `F` of several variables is
  right exact and `k`-linear in each variable.
* `ComparisonTheorems.TCPresentation.RexOp k`: the bicategory of finite families of finitely cocomplete
  `k`-linear categories.  A 1-cell is a map of pointed finite sets with a functor of several
  variables for each member of the target, a 2-cell is a natural transformation.
* `ComparisonTheorems.TCPresentation.RexOp.proj k`: the projection of this bicategory to the category of
  pointed finite sets.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace ComparisonTheorems.TCPresentation

open InfinityCat (FinPtd)
open PrTensor (single single_comp_eq_of_const single_comp_comap single_comp_comap_of_forall_ne
  single_comp_eval_self)

section Multilinear

variable {I J : Type} [DecidableEq I] [DecidableEq J] {C : I → Type u} [∀ i, Category.{v} (C i)]
  {D : J → Type u} [∀ j, Category.{v} (D j)] {E : Type u} [Category.{v} E] (k : Type w)
  [CommRing k] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] [∀ j, Preadditive (D j)]
  [∀ j, Linear k (D j)] [Preadditive E] [Linear k E]

/-- A functor `F` of several variables, from the product of the `k`-linear categories `C i` to the
`k`-linear category `E`, is *right exact and linear in each variable* when, for every index `i` and
all objects for the other variables, the functor of the `i`-th variable alone is additive and
`k`-linear on morphisms and preserves finite colimits.  A functor of no variable, an object of `E`,
has this property. -/
def IsRightExactMultilinear (F : (∀ i, C i) ⥤ E) : Prop :=
  ∀ (i : I) (x : ∀ j, C j), TensorCat.rexFunctors k (C i) E (single x i ⋙ F)

/-- Substitution: let the `j`-th coordinate of `P` depend only on the variables `i` with
`π i = j`, and be right exact and linear in each of them.  If `H` is right exact and linear in each
variable, then so is `P ⋙ H`. -/
theorem IsRightExactMultilinear.comp (π : I → J) (P : (∀ i, C i) ⥤ (∀ j, D j)) (H : (∀ j, D j) ⥤ E)
    (hP₁ : ∀ (i : I) (x : ∀ i, C i),
      TensorCat.rexFunctors k (C i) (D (π i)) (single x i ⋙ P ⋙ Pi.eval D (π i)))
    (hP₂ : ∀ (i : I) (x : ∀ i, C i) (j : J), π i ≠ j →
      single x i ⋙ P ⋙ Pi.eval D j = (Functor.const (C i)).obj (P.obj x j))
    (hH : IsRightExactMultilinear k H) : IsRightExactMultilinear k (P ⋙ H) := by
  intro i x
  have key : single x i ⋙ P ⋙ H =
      (single x i ⋙ P ⋙ Pi.eval D (π i)) ⋙ (single (P.obj x) (π i) ⋙ H) := by
    rw [← Functor.assoc, single_comp_eq_of_const P x i (π i) (hP₂ i x)]
    rfl
  rw [key]
  exact TensorCat.rexFunctors_comp k _ (hP₁ i x) (hH (π i) (P.obj x))

/-- A constant functor followed by a functor is constant. -/
theorem const_comp_eq {A B E : Type*} [Category A] [Category B] [Category E] (b : B)
    (G : B ⥤ E) : (Functor.const A).obj b ⋙ G = (Functor.const A).obj (G.obj b) :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by simp)

end Multilinear

/-- The finite families of essentially small `k`-linear categories with finite colimits: a natural
number `n` and categories `C 0, …, C (n - 1)`. -/
def RexOp (k : Type w) [CommRing k] : Type (w + 2) :=
  Σ n : ℕ, Fin n → RexCat.{w, w, w + 1} k

namespace RexOp

variable {k : Type w} [CommRing k]

/-- The number of categories of a family. -/
abbrev size (X : RexOp.{w} k) : ℕ :=
  X.1

/-- The `i`-th category of a family. -/
abbrev cat (X : RexOp.{w} k) (i : Fin X.size) : RexCat.{w, w, w + 1} k :=
  X.2 i

/-- The product of the categories of a family. -/
abbrev total (X : RexOp.{w} k) : Type (w + 1) :=
  ∀ i : Fin X.size, X.cat i

/-- The condition on a pair `(α, Φ)` to be a 1-cell from the family `X` to the family `Y`, where
`α` is a map of pointed finite sets between the indices and `Φ` is a functor from the product of
the categories of `X` to the product of those of `Y`: for every `j`, the `j`-th coordinate of
`Φ` is a functor `G` of the variables `i` with `α i = j` alone, right exact and `k`-linear in
each of them. -/
def IsHom (X Y : RexOp.{w} k)
    (p : (FinPtd.of.{w + 2} X.size ⟶ FinPtd.of Y.size) × (X.total ⥤ Y.total)) : Prop :=
  ∀ j : Fin Y.size, ∃ G : (∀ i : {i : Fin X.size // p.1 i = some j}, X.cat i.1) ⥤ Y.cat j,
    IsRightExactMultilinear k G ∧
      p.2 ⋙ Pi.eval _ j = Pi.comap (fun i => X.cat i) Subtype.val ⋙ G

/-- A 1-cell from the family `X` to the family `Y`: a map `α` of pointed finite sets between the
indices and a functor `Φ` between the products such that the `j`-th coordinate of `Φ` is a functor
of the variables `i` with `α i = j`, right exact and `k`-linear in each of them.  The variables that
`α` sends to the base point are not used. -/
def Hom (X Y : RexOp.{w} k) : Type (w + 1) :=
  {p : (FinPtd.of.{w + 2} X.size ⟶ FinPtd.of Y.size) × (X.total ⥤ Y.total) // IsHom X Y p}

section

variable {X Y Z : RexOp.{w} k}

/-- The map of pointed finite sets between the indices that belongs to a 1-cell. -/
def Hom.index (f : Hom X Y) : FinPtd.of.{w + 2} X.size ⟶ FinPtd.of Y.size :=
  f.1.1

/-- The functor between the products that belongs to a 1-cell. -/
def Hom.functor (f : Hom X Y) : X.total ⥤ Y.total :=
  f.1.2

variable (X) in
theorem isHom_id : IsHom X X (𝟙 _, 𝟭 X.total) := by
  refine fun j => ⟨Pi.eval (fun i : {i : Fin X.size // (𝟙 (FinPtd.of.{w + 2} X.size)) i = some j} =>
    (X.cat i.1 : Type _)) ⟨j, rfl⟩, fun i x => ?_, rfl⟩
  obtain rfl : i = ⟨j, rfl⟩ := Subtype.ext (Option.some_injective _ i.2)
  exact (single_comp_eval_self x _).symm ▸ ⟨inferInstance, inferInstance, inferInstance⟩

theorem isHom_comp {p : (FinPtd.of.{w + 2} X.size ⟶ FinPtd.of Y.size) × (X.total ⥤ Y.total)}
    {q : (FinPtd.of.{w + 2} Y.size ⟶ FinPtd.of Z.size) × (Y.total ⥤ Z.total)}
    (hp : IsHom X Y p) (hq : IsHom Y Z q) : IsHom X Z (p.1 ≫ q.1, p.2 ⋙ q.2) := by
  intro l
  obtain ⟨H, hH, hHeq⟩ := hq l
  choose G hG hGeq using hp
  have hex : ∀ i : {i : Fin X.size // (p.1 ≫ q.1) i = some l},
      ∃ j : Fin Y.size, p.1 i.1 = some j ∧ q.1 j = some l :=
    fun i => Option.bind_eq_some_iff.mp i.2
  choose π hπ₁ hπ₂ using hex
  let ι : ∀ j : {j : Fin Y.size // q.1 j = some l}, {i : Fin X.size // p.1 i = some j.1} →
      {i : Fin X.size // (p.1 ≫ q.1) i = some l} :=
    fun j i => ⟨i.1, Option.bind_eq_some_iff.mpr ⟨j.1, i.2, j.2⟩⟩
  have hι : ∀ j, Function.Injective (ι j) := fun j a b h =>
    Subtype.ext (congrArg (fun z => z.1) h)
  let P : (∀ i : {i : Fin X.size // (p.1 ≫ q.1) i = some l}, X.cat i.1) ⥤
      (∀ j : {j : Fin Y.size // q.1 j = some l}, Y.cat j.1) :=
    Functor.pi' fun j => Pi.comap (fun i : {i : Fin X.size // (p.1 ≫ q.1) i = some l} =>
      (X.cat i.1 : Type _)) (ι j) ⋙ G j.1
  refine ⟨P ⋙ H, ?_, ?_⟩
  · refine IsRightExactMultilinear.comp k (fun i => ⟨π i, hπ₂ i⟩) P H (fun i x => ?_)
      (fun i x j hj => ?_) hH
    · have h := hG (π i) ⟨i.1, hπ₁ i⟩ (fun i' => x (ι ⟨π i, hπ₂ i⟩ i'))
      rw [← single_comp_comap x (hι ⟨π i, hπ₂ i⟩) ⟨i.1, hπ₁ i⟩] at h
      exact h
    · have h : single x i ⋙ Pi.comap (fun i : {i : Fin X.size // (p.1 ≫ q.1) i = some l} =>
          (X.cat i.1 : Type _)) (ι j) = (Functor.const _).obj (fun i' => x (ι j i')) :=
        single_comp_comap_of_forall_ne x (ι j) i fun i' hi => hj (Subtype.ext (by
          have h₁ := hπ₁ i
          have h₂ := i'.2
          have h₃ : i.1 = i'.1 := congrArg Subtype.val hi
          rw [h₃, h₂] at h₁
          exact (Option.some_injective _ h₁).symm))
      change single x i ⋙ (Pi.comap _ (ι j) ⋙ G j.1) = _
      rw [← Functor.assoc, h]
      exact const_comp_eq _ _
  · have h : p.2 ⋙ Pi.comap (fun j => (Y.cat j : Type _)) Subtype.val =
        Pi.comap (fun i => (X.cat i : Type _)) Subtype.val ⋙ P :=
      Functor.pi_ext _ _ fun j => hGeq j.1
    change (p.2 ⋙ q.2) ⋙ Pi.eval _ l = _
    rw [Functor.assoc, hHeq, ← Functor.assoc, h]
    rfl

/-- Identities and composition of 1-cells: the index maps and the functors are composed. -/
instance categoryStruct : CategoryStruct.{w + 1} (RexOp.{w} k) where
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
instance homCategory (X Y : RexOp.{w} k) : Category.{w + 1} (X ⟶ Y) where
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

/-- The *bicategory of finitely cocomplete `k`-linear categories*, with the functors of several
variables that make it symmetric monoidal.  Its objects are the finite families of essentially
small `k`-linear categories with finite colimits.  A 1-cell is a map `α` of pointed finite sets
between the indices and, for every `j`, a functor to the `j`-th member of the target from the
product of the members `C i` of the source with `α i = j`, right exact and `k`-linear in each
variable.  The 2-cells between 1-cells with the same `α` are the natural transformations.
Composition of 1-cells is strictly associative and unital, and the 2-cells are composed
horizontally as natural transformations are.  Every family has a universal 1-cell over every map of
its indices, the functor to the tensor products of its members, by theorem
`ComparisonTheorems.TCPresentation.RexOp.exists_isUniversalHom`.

Convention: a symmetric monoidal bicategory is given by its category of operators.

See more: johnson-freyd-scheimbauer-oplax-transformations p.72
See more: lurie-ha p.708 -/
instance bicategory : Bicategory.{w + 1, w + 1} (RexOp.{w} k) where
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

theorem isoMk_eq_eqToIso {X Y : RexOp.{w} k} {f g : X ⟶ Y} (h : f = g) (e : f.functor ≅ g.functor)
    (he : ∀ x, e.hom.app x = eqToHom (by rw [h])) : isoMk e (congrArg Hom.index h) = eqToIso h := by
  subst h
  exact Iso.ext (hom₂_ext (NatTrans.ext (funext he)))

/-- The associators and the unitors are identities. -/
instance strict : Bicategory.Strict (RexOp.{w} k) where
  id_comp _ := hom_ext (Category.id_comp _) rfl
  comp_id _ := hom_ext (Category.comp_id _) rfl
  assoc _ _ _ := hom_ext (Category.assoc _ _ _) rfl
  leftUnitor_eqToIso _ := isoMk_eq_eqToIso _ _ fun _ => rfl
  rightUnitor_eqToIso _ := isoMk_eq_eqToIso _ _ fun _ => rfl
  associator_eqToIso _ _ _ := isoMk_eq_eqToIso _ _ fun _ => rfl

/-- The *symmetric monoidal bicategory of finitely cocomplete `k`-linear categories*, given by its
category of operators: the bicategory `RexOp k` with its projection to the category of pointed
finite sets.  Over `{*, 1, …, n}` lie the families of `n` essentially small `k`-linear categories
with finite colimits.  A 1-cell over a map `α` consists, for every `j`, of a functor to the `j`-th
member of the target from the product of the members `C i` of the source with `α i = j`, right
exact and `k`-linear in each variable, and the 2-cells are all the natural transformations.  So the
tensor product of a family is the target of a universal functor of several variables.  This is a
symmetric monoidal bicategory: every family of categories has a universal 1-cell over every map of
its indices (`ComparisonTheorems.TCPresentation.RexOp.exists_isUniversalHom`), and the rows over the
simplices are symmetric monoidal ∞-categories
(`ComparisonTheorems.TCPresentation.RexOp.isSymmetricMonoidal_rowsProj`).

Convention: a symmetric monoidal bicategory is given by its category of operators.

See more: johnson-freyd-scheimbauer-oplax-transformations p.72
See more: lurie-ha p.708 -/
def proj (k : Type w) [CommRing k] :
    Pseudofunctor (RexOp.{w} k) (LocallyDiscrete FinPtd.{w + 2}) where
  obj X := ⟨FinPtd.of X.size⟩
  map f := ⟨f.index⟩
  map₂ η := eqToHom (congrArg Discrete.mk η.2)
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _

end RexOp

end ComparisonTheorems.TCPresentation
