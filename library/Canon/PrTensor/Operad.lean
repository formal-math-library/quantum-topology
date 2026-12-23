/-
The 2-category of locally presentable linear categories as a simplicial set over the nerve of
pointed finite sets.
-/
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.CategoryTheory.Groupoid
import Canon.CategoryTheory.Linear.LocallyPresentable
import Canon.InfinityCat.CoherentNerve
import Canon.InfinityCat.FinPointed
import Canon.Lemmas.PrOperad.Multilinear

/-!
# The ∞-operad of locally presentable linear categories

For a commutative ring `k`, the locally presentable `k`-linear categories, the functors that
are cocontinuous and `k`-linear, and the natural isomorphisms form a (2,1)-category `Pr`, with
the Deligne–Kelly tensor product.  This file presents `Pr` with its tensor product as a
simplicial set over the nerve of pointed finite sets, in the form in which symmetric monoidal
∞-categories are used: the homotopy coherent nerve of the category of operators.

## Main definitions

* `PrTensor.PrOp.Fam k`: finite families of locally presentable `k`-linear categories, the
  objects of `CategoryTheory.Pr k` with objects one universe above `k` and morphisms in the
  universe of `k`.  A morphism
  `(C_i)_{i < m} ⟶ (D_j)_{j < n}` is a map of pointed finite sets `α : ⟨m⟩ → ⟨n⟩` together
  with, for every `j`, a functor from the product of the `C_i` with `α i = j` to `D_j` that is
  cocontinuous and linear in each variable.  The morphisms between two families form a
  groupoid, whose isomorphisms are the natural isomorphisms.
* `PrTensor.PrOp k`: the homotopy coherent nerve of this (2,1)-category.
* `PrTensor.PrOp.proj k`: its map to the nerve of pointed finite sets.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial

namespace PrTensor

variable (k : Type w) [CommRing k]

/-- A finite family of locally presentable `k`-linear categories: a natural number `n` and
categories `C 0, …, C (n - 1)`. -/
def PrOp.Fam : Type (w+2) :=
  Σ n : ℕ, (Fin n → Pr.{w, w, w+1} k)

namespace PrOp.Fam

variable {k}

/-- The `i`-th category of a family. -/
abbrev cat (X : PrOp.Fam.{w} k) (i : Fin X.1) : Type (w+1) :=
  (X.2 i).carrier

/-- The product of the categories of a family. -/
abbrev total (X : PrOp.Fam.{w} k) : Type (w+1) :=
  ∀ i : Fin X.1, X.cat i

/-- The condition on a pair `(α, Φ)` to be a morphism of families from `(C_i)_{i < m}` to
`(D_j)_{j < n}`, where `α : Option (Fin m) → Option (Fin n)` is a map between the sets of
indices with a base point `none` added and `Φ` is a functor from the product of the `C_i` to
the product of the `D_j`: the map `α` preserves the base point and, for every `j`, the `j`-th
coordinate of `Φ` is a functor of the variables `i` with `α i = j` alone, cocontinuous and
`k`-linear in each of them: it is the restriction to these variables followed by such a
functor `G`. -/
def IsHom (X Y : PrOp.Fam.{w} k)
    (p : (Option (Fin X.1) → Option (Fin Y.1)) × (X.total ⥤ Y.total)) : Prop :=
  p.1 none = none ∧
    ∀ j : Fin Y.1, ∃ G : (∀ i : {i : Fin X.1 // p.1 (some i) = some j}, X.cat i.1) ⥤ Y.cat j,
      IsCocontinuousMultilinear k G ∧
        p.2 ⋙ Pi.eval _ j = Pi.comap (fun i => X.cat i) Subtype.val ⋙ G

/-- A morphism of families from `(C_i)_{i < m}` to `(D_j)_{j < n}`: a base point preserving
map `α : Option (Fin m) → Option (Fin n)` (a map from `{0, …, m - 1}` with a base point added
to `{0, …, n - 1}` with a base point added, where `none` is the base point) and a functor `Φ`
from the product of the `C_i` to the product of the `D_j` such that, for every `j`, the `j`-th
coordinate of `Φ` is a functor of the variables `i` with `α i = j` alone, cocontinuous and
`k`-linear in each of them.  So a morphism amounts to the map `α` and, for every `j`, a
functor from the product of the `C_i` with `α i = j` to `D_j` that is cocontinuous and linear
in each variable; the variables `i` that `α` sends to the base point are not used. -/
def Hom (X Y : PrOp.Fam.{w} k) : Type (w+1) :=
  {p : (Option (Fin X.1) → Option (Fin Y.1)) × (X.total ⥤ Y.total) // IsHom X Y p}

/-- The index map `α` of a morphism `(α, Φ)` of families, as a map from `{0, …, m - 1}` to
`{0, …, n - 1}` with a base point added. -/
def Hom.index {X Y : PrOp.Fam.{w} k} (f : Hom X Y) : Fin X.1 → Option (Fin Y.1) :=
  fun i => f.1.1 (some i)

/-- The functor `Φ` between the products that underlies a morphism `(α, Φ)` of families. -/
def Hom.functor {X Y : PrOp.Fam.{w} k} (f : Hom X Y) : X.total ⥤ Y.total :=
  f.1.2

theorem isHom_id (X : PrOp.Fam.{w} k) : IsHom X X (id, 𝟭 X.total) := by
  refine ⟨rfl, fun j => ⟨Pi.eval (fun i : {i : Fin X.1 // id (some i) = some j} => X.cat i.1)
    ⟨j, rfl⟩, fun i x => ?_, rfl⟩⟩
  obtain rfl : i = ⟨j, rfl⟩ := Subtype.ext (Option.some_injective _ i.2)
  rw [single_comp_eval_self]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem const_comp_eq {A B E : Type*} [Category A] [Category B] [Category E] (b : B)
    (G : B ⥤ E) : (Functor.const A).obj b ⋙ G = (Functor.const A).obj (G.obj b) :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by simp)

theorem exists_of_comp_eq_some {m n l' : ℕ} (α : Option (Fin m) → Option (Fin n))
    (β : Option (Fin n) → Option (Fin l')) (hβ : β none = none) {l : Fin l'}
    (i : {i : Fin m // β (α (some i)) = some l}) :
    ∃ j : Fin n, α (some i.1) = some j ∧ β (some j) = some l := by
  obtain ⟨i, hi⟩ := i
  cases h : α (some i) with
  | none => rw [h, hβ] at hi; cases hi
  | some j => exact ⟨j, rfl, by rw [h] at hi; exact hi⟩

theorem isHom_comp {X Y Z : PrOp.Fam.{w} k}
    {p : (Option (Fin X.1) → Option (Fin Y.1)) × (X.total ⥤ Y.total)}
    {q : (Option (Fin Y.1) → Option (Fin Z.1)) × (Y.total ⥤ Z.total)}
    (hp : IsHom X Y p) (hq : IsHom Y Z q) : IsHom X Z (q.1 ∘ p.1, p.2 ⋙ q.2) := by
  refine ⟨(congrArg q.1 hp.1).trans hq.1, fun l => ?_⟩
  obtain ⟨H, hH, hHeq⟩ := hq.2 l
  choose G hG hGeq using hp.2
  choose π hπ₁ hπ₂ using exists_of_comp_eq_some p.1 q.1 hq.1 (l := l)
  let ι : ∀ j : {j : Fin Y.1 // q.1 (some j) = some l},
      {i : Fin X.1 // p.1 (some i) = some j.1} →
        {i : Fin X.1 // q.1 (p.1 (some i)) = some l} :=
    fun j i => ⟨i.1, by rw [i.2]; exact j.2⟩
  have hι : ∀ j, Function.Injective (ι j) := fun j a b h =>
    Subtype.ext (show a.1 = b.1 from congrArg
      (fun z : {i : Fin X.1 // q.1 (p.1 (some i)) = some l} => z.1) h)
  let P : (∀ i : {i : Fin X.1 // q.1 (p.1 (some i)) = some l}, X.cat i.1) ⥤
      (∀ j : {j : Fin Y.1 // q.1 (some j) = some l}, Y.cat j.1) :=
    Functor.pi' fun j => Pi.comap (fun i : {i : Fin X.1 // q.1 (p.1 (some i)) = some l} =>
      X.cat i.1) (ι j) ⋙ G j.1
  refine ⟨P ⋙ H, ?_, ?_⟩
  · refine IsCocontinuousMultilinear.comp k (fun i => ⟨π i, hπ₂ i⟩) P H (fun i x => ?_)
      (fun i x j hj => ?_) hH
    · have h := hG (π i) ⟨i.1, hπ₁ i⟩ (fun i' => x (ι ⟨π i, hπ₂ i⟩ i'))
      rw [← single_comp_comap x (hι ⟨π i, hπ₂ i⟩) ⟨i.1, hπ₁ i⟩] at h
      exact h
    · have h : single x i ⋙ Pi.comap (fun i : {i : Fin X.1 // q.1 (p.1 (some i)) = some l} =>
          X.cat i.1) (ι j) = (Functor.const _).obj (fun i' => x (ι j i')) :=
        single_comp_comap_of_forall_ne x (ι j) i fun i' hi => hj (Subtype.ext (by
          have h₁ := hπ₁ i
          have h₂ := i'.2
          have h₃ : i.1 = i'.1 := congrArg Subtype.val hi
          rw [h₃, h₂] at h₁
          exact (Option.some_injective _ h₁).symm))
      change single x i ⋙ (Pi.comap _ (ι j) ⋙ G j.1) = _
      rw [← Functor.assoc, h, const_comp_eq]
      rfl
  · have h : p.2 ⋙ Pi.comap (fun j => Y.cat j) Subtype.val =
        Pi.comap (fun i => X.cat i) Subtype.val ⋙ P :=
      Functor.pi_ext _ _ fun j => hGeq j.1
    change (p.2 ⋙ q.2) ⋙ Pi.eval _ l = _
    rw [Functor.assoc, hHeq, ← Functor.assoc, h]
    rfl

/-- The category of finite families of locally presentable `k`-linear categories.  The
identity is the pair of the identity map and the identity functor; the composite of `(α, Φ)`
and `(β, Ψ)` is the pair of the composites of the maps and of the functors. -/
instance instCategory : Category.{w+1} (PrOp.Fam.{w} k) where
  Hom := Hom
  id X := ⟨(id, 𝟭 _), isHom_id X⟩
  comp f g := ⟨(g.1.1 ∘ f.1.1, f.1.2 ⋙ g.1.2), isHom_comp f.2 g.2⟩

/-- The morphisms between two families form a groupoid: an isomorphism from `(α, Φ)` to
`(β, Ψ)` exists only when `α = β`, and is then a natural isomorphism from `Φ` to `Ψ`. -/
instance instCategoryHom (X Y : PrOp.Fam.{w} k) : Category.{w+1} (X ⟶ Y) where
  Hom f g := {e : Hom.functor f ≅ Hom.functor g // f.1.1 = g.1.1}
  id f := ⟨Iso.refl _, rfl⟩
  comp a b := ⟨a.1 ≪≫ b.1, a.2.trans b.2⟩

@[ext]
theorem hom₂_ext {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y} {a b : f ⟶ g}
    (h : a.1.hom = b.1.hom) : a = b :=
  Subtype.ext (Iso.ext h)

@[simp]
theorem hom₂_id_val {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) : (𝟙 f : f ⟶ f).1 = Iso.refl f.1.2 :=
  rfl

@[simp]
theorem hom₂_comp_val {X Y : PrOp.Fam.{w} k} {f g h : X ⟶ Y} (a : f ⟶ g) (b : g ⟶ h) :
    (a ≫ b).1 = a.1 ≪≫ b.1 :=
  rfl

/-- The category of morphisms between two families is a groupoid: the inverse of an
isomorphism of morphisms of families is the inverse natural isomorphism. -/
instance instGroupoidHom (X Y : PrOp.Fam.{w} k) : Groupoid.{w+1} (X ⟶ Y) where
  inv a := ⟨a.1.symm, a.2.symm⟩
  inv_comp a := hom₂_ext a.1.inv_hom_id
  comp_inv a := hom₂_ext a.1.hom_inv_id

/-- Composition of morphisms of families, as a functor on the groupoids of morphisms: on
isomorphisms it is the horizontal composition of natural isomorphisms. -/
def compFunctor (X Y Z : PrOp.Fam.{w} k) : (X ⟶ Y) × (Y ⟶ Z) ⥤ (X ⟶ Z) where
  obj p := p.1 ≫ p.2
  map {p q} e := ⟨NatIso.hcomp e.1.1 e.2.1, by
    change p.2.1.1 ∘ p.1.1.1 = q.2.1.1 ∘ q.1.1.1
    rw [e.1.2, e.2.2]⟩
  map_id p := hom₂_ext (by
    change (𝟙 p.1.1.2 : p.1.1.2 ⟶ p.1.1.2) ◫ (𝟙 p.2.1.2 : p.2.1.2 ⟶ p.2.1.2) =
      𝟙 (p.1.1.2 ⋙ p.2.1.2)
    ext x
    simp)
  map_comp a b := hom₂_ext (NatTrans.exchange a.1.1.hom b.1.1.hom a.2.1.hom b.2.1.hom)

theorem prod'_const_comp_compFunctor {J : Type*} [Category J] {X Y : PrOp.Fam.{w} k}
    (x : J ⥤ (X ⟶ Y)) :
    Functor.prod' ((Functor.const J).obj (𝟙 X)) x ⋙ compFunctor X X Y = x :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq (hom₂_ext (by
    change (𝟙 (𝟭 X.total) : 𝟭 X.total ⟶ 𝟭 X.total) ◫ (x.map f).1.hom = (x.map f).1.hom
    ext t
    simp))

theorem prod'_comp_const_compFunctor {J : Type*} [Category J] {X Y : PrOp.Fam.{w} k}
    (x : J ⥤ (X ⟶ Y)) :
    Functor.prod' x ((Functor.const J).obj (𝟙 Y)) ⋙ compFunctor X Y Y = x :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq (hom₂_ext (by
    change (x.map f).1.hom ◫ (𝟙 (𝟭 Y.total) : 𝟭 Y.total ⟶ 𝟭 Y.total) = (x.map f).1.hom
    ext t
    simp))

theorem prod'_compFunctor_assoc {J : Type*} [Category J] {W X Y Z : PrOp.Fam.{w} k}
    (x : J ⥤ (W ⟶ X)) (y : J ⥤ (X ⟶ Y)) (z : J ⥤ (Y ⟶ Z)) :
    Functor.prod' (Functor.prod' x y ⋙ compFunctor W X Y) z ⋙ compFunctor W Y Z =
      Functor.prod' x (Functor.prod' y z ⋙ compFunctor X Y Z) ⋙ compFunctor W X Z :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq (hom₂_ext (by
    change ((x.map f).1.hom ◫ (y.map f).1.hom) ◫ (z.map f).1.hom =
      (x.map f).1.hom ◫ ((y.map f).1.hom ◫ (z.map f).1.hom)
    ext t
    simp))

theorem prod'_const_const_compFunctor (J : Type*) [Category J] {X Y Z : PrOp.Fam.{w} k}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    Functor.prod' ((Functor.const J).obj f) ((Functor.const J).obj g) ⋙ compFunctor X Y Z =
      (Functor.const J).obj (f ≫ g) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
    heq_of_eq ((compFunctor X Y Z).map_id (f, g))

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
attribute [local ext (iff := false)] CategoryTheory.Functor.ext in
attribute [local simp] types_tensorObj_def in
/-- The simplicial category of finite families of locally presentable `k`-linear categories:
the simplicial set of morphisms between two families is the nerve of their groupoid of
morphisms. -/
instance instSimplicialCategory : SimplicialCategory (PrOp.Fam.{w} k) where
  Hom X Y := nerve (X ⟶ Y)
  id X := ⟨fun _ ↦ ↾fun _ ↦ (Functor.const _).obj (𝟙 X), fun _ _ _ ↦ by simp; rfl⟩
  comp X Y Z := ⟨fun _ ↦ ↾fun x ↦ x.1.prod' x.2 ⋙ compFunctor X Y Z,
    fun _ _ _ ↦ by simp; rfl⟩
  homEquiv {X Y} := nerveEquiv.symm.trans (SSet.unitHomEquiv (nerve (X ⟶ Y))).symm
  id_comp X Y := by
    ext n x
    exact prod'_const_comp_compFunctor x
  comp_id X Y := by
    ext n x
    exact prod'_comp_const_compFunctor x
  assoc W X Y Z := by
    ext n x
    exact prod'_compFunctor_assoc x.1 x.2.1 x.2.2
  homEquiv_comp f g := by
    ext n x
    exact (prod'_const_const_compFunctor _ f g).symm

theorem homEquiv'_eq {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) :
    SimplicialCategory.homEquiv' X Y f = nerveEquiv.symm f :=
  Equiv.apply_symm_apply (SSet.unitHomEquiv (nerve (X ⟶ Y))) (nerveEquiv.symm f)

theorem homEquiv'_symm_eq {X Y : PrOp.Fam.{w} k} (s : ComposableArrows (X ⟶ Y) 0) :
    (SimplicialCategory.homEquiv' X Y).symm s = nerveEquiv s :=
  (SimplicialCategory.homEquiv' X Y).symm_apply_eq.2
    ((nerveEquiv.symm_apply_apply s).symm.trans (homEquiv'_eq (nerveEquiv s)).symm)

/-- The functor from finite families of categories to pointed finite sets that sends a family
`(C_i)_{i < m}` to the pointed set `⟨m⟩` and a morphism `(α, Φ)` to `α`. -/
def indexFunctor (k : Type w) [CommRing k] : PrOp.Fam.{w} k ⥤ InfinityCat.FinPtd.{w+2} where
  obj X := InfinityCat.FinPtd.of X.1
  map f := Hom.index f
  map_id _ := rfl
  map_comp f g := funext fun i => by
    change g.1.1 (f.1.1 (some i)) = (f.1.1 (some i)).bind fun j => g.1.1 (some j)
    cases f.1.1 (some i) with
    | none => exact g.2.1
    | some j => rfl

theorem isConstantOnEdges_indexFunctor (k : Type w) [CommRing k] :
    CoherentNerve.IsConstantOnEdges (indexFunctor.{w} k) := by
  intro X Y e
  have h₁ := homEquiv'_symm_eq ((nerve (X ⟶ Y)).δ 1 e)
  have h₀ := homEquiv'_symm_eq ((nerve (X ⟶ Y)).δ 0 e)
  refine (congrArg (indexFunctor k).map h₁).trans
    (Eq.trans ?_ (congrArg (indexFunctor k).map h₀).symm)
  exact funext fun i => congrFun (ComposableArrows.map' e 0 1).2 (some i)

end PrOp.Fam

/-- The simplicial set of finite families of locally presentable `k`-linear categories: the
homotopy coherent nerve of the (2,1)-category `PrOp.Fam k`, the category of operators of the
2-category `Pr` of locally presentable `k`-linear categories, cocontinuous `k`-linear functors
and natural isomorphisms.

A vertex is a finite family `(C_i)_{i < m}` of such categories.  An edge is a morphism of
families from `(C_i)_{i < m}` to `(D_j)_{j < n}`: a map of pointed finite sets `α` from
`{0, …, m - 1}` to `{0, …, n - 1}`, each with a base point added, together with, for every
`j`, a functor from the product of the `C_i` with `α i = j` to `D_j` that is cocontinuous and
`k`-linear in each variable.  The morphisms between two families form a groupoid, whose
isomorphisms are the natural isomorphisms; the simplices of higher dimension carry the natural
isomorphisms that make composition coherent.

The tensor product is not a chosen functor: a functor of two variables that exhibits a
Deligne–Kelly product of two categories gives a universal edge out of the family of the two.

See more: lurie-ha p.708
See more: lurie-ha p.707
See more: bzbj-integrating-quantum-groups p.20
Convention: the `k`-linear case, with natural isomorphisms as 2-cells, of the category of operators whose morphisms are functors of several variables preserving colimits in each variable; no Deligne–Kelly product is chosen: it is the target of a universal edge out of two categories. -/
def PrOp (k : Type w) [CommRing k] : SSet.{w+2} :=
  SimplicialNerve (PrOp.Fam.{w} k)

namespace PrOp

/-- The structure map of the simplicial set of finite families of locally presentable
`k`-linear categories, which forgets the categories: the map from `PrOp k` to the nerve of the
category of pointed finite sets that sends a vertex `(C_i)_{i < m}` to the pointed set `⟨m⟩`
and the edge of a morphism of families `(α, Φ)` to the map of pointed sets `α`.  On a simplex
of higher dimension it records the index maps of the morphisms between consecutive vertices;
these do not depend on the natural isomorphisms of the simplex, because isomorphic morphisms
of families have the same index map.

See more: lurie-ha p.708
Convention: the forgetful functor from the category of operators to pointed finite sets, applied to homotopy coherent nerves; the base is `InfinityCat.NFin` in the universe of `PrOp k`. -/
noncomputable def proj (k : Type w) [CommRing k] : PrOp.{w} k ⟶ InfinityCat.NFin.{w+2} where
  app d := ↾fun S =>
    CoherentNerve.toNerveApp (PrOp.Fam.isConstantOnEdges_indexFunctor k) d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality (PrOp.Fam.isConstantOnEdges_indexFunctor k)
      g.unop S

end PrOp

end PrTensor
