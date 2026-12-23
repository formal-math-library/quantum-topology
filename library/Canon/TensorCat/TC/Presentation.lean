/-
Presentations of a symmetric monoidal 3-fold Segal space as the 3-category of finite tensor
categories.
-/
import Canon.HigherCat.Core
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.Gamma
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.HoCat
import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.TensorCat.TC.Adjunction
import Canon.TensorCat.TC.Presentation.MoritaTC
import Canon.TensorCat.TC.Product
import Canon.TensorCat.TC.Subcategory
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Presentations of the 3-category of finite tensor categories

The symmetric monoidal 3-category of finite tensor categories is described by its cells and
by the operations on them. This file says when a functor `A` from Segal's category `Γ` to 3-uple
simplicial spaces, the model of a symmetric monoidal 3-category used in `Canon.HigherCat`,
carries that description:

* `TensorCat.IsUnitObj A x` and `TensorCat.IsTensorObj A x y z`: the distinguished objects of
  the values of a symmetric monoidal `A`, among them the unit of `A⟨1⟩`, and the monoidal
  product of objects that a functor `A` from `Γ` carries: an object of `A⟨2⟩` stands for the
  pair of its two Segal images and has its image under the map `⟨2⟩ ⟶ ⟨1⟩` as their monoidal
  product.

* `TensorCat.IsSymmetricTensorFamily A …`: labelled objects and arrows of `A⟨1⟩` form a
  family of monoidal products with their symmetry, for the monoidal product and the
  braiding that the span `A⟨1⟩ × A⟨1⟩ ⟵ A⟨2⟩ ⟶ A⟨1⟩` and the exchange of `1` and `2` in
  `⟨2⟩` induce on the homotopy category of `A⟨1⟩`.

* `TensorCat.IsDeligneMonoidal A obj one two three`: for given labels of the cells of `A⟨1⟩`,
  `A` is symmetric monoidal with unit the object of `Vect`, the monoidal product of cells of
  every dimension is the Deligne tensor product and the symmetry exchanges the two factors.

* `TensorCat.TCPresentation k A`, for a perfect field `k`: the functor `A` is the 3-category of
  finite tensor categories (`ComparisonTheorems.TCPresentation.IsTC`, of
  `Canon.TensorCat.TC.Presentation.MoritaTC`), with labels on its cells (`obj`, `one`, `two`,
  `three`, from the bicategories of `Canon.TensorCat.TC.Bicategory`) that match the cells
  (`TensorCat.TCPresentation.MatchesCells`) and are compatible with identities, composition, the
  unit `Vect` and the Deligne tensor product.

Labels alone would leave open the associators of the compositions and their coherence. Any two
presentations agree label by label: the homotopy categories of objects, of 1-morphisms and of
2-morphisms are equivalent, compatibly with composition
(`TensorCat.LabelComparison.exists_equivalence_obj`,
`TensorCat.LabelComparison.exists_equivalence_composition`,
`TensorCat.LabelComparison.exists_equivalence_composition_two`), the first also with the monoidal
product, its symmetry and its unit (`TensorCat.LabelComparison.exists_equivalence_tensor`), and the
spaces of 2-morphisms are weakly equivalent
(`TensorCat.LabelComparison.exists_isWeakEquivalence_twoHom`). In every presentation the
endomorphisms of the regular module category of `C`, a 1-morphism from `Vect` to `C`, form the
monoidal category `C` with its associator (`TensorCat.LabelComparison.nonempty_endComparisons`), and
over the complex numbers those of the identity of a multifusion category form its Drinfeld centre
with its braiding (`TensorCat.LabelComparison.nonempty_loopComparisons`).

The abbreviations `TensorCat.oneHom` and `TensorCat.twoHom` name the spaces of 1-morphisms
and of 2-morphisms of a 3-uple simplicial space. The helper relations
`TensorCat.IsCompositeArrow` and `TensorCat.TCPresentation.IsNaturalCompositeAt` read
composition off the simplicial directions of a multiple simplicial space, and
`TensorCat.IsTensorWitness` reads the monoidal structure off the `Γ` direction of `A`;
`TensorCat.TCPresentation.arrowsFunctor` passes from a multisimplicial space to its space of
arrows, so that the monoidal product of morphisms is the monoidal product of objects one
level up, and composition of 3-morphisms along objects is composition of arrows along
objects in the spaces of 2-morphisms;
`TensorCat.TCPresentation.IsDeligneSymmetric`, `TensorCat.TCPresentation.IsDeligneProductTwo` and
`TensorCat.TCPresentation.IsDeligneProductThree` say, for any labels of the cells at one level
and the next, that the monoidal product is the Deligne tensor product;
`TensorCat.TCPresentation.IsSymmetricProduct` is the relation between categories and
functors that `TensorCat.IsSymmetricTensorFamily` reads in the homotopy categories of
`A⟨2⟩` and `A⟨1⟩`, with the exchange of `1` and `2` in `⟨2⟩` (`TensorCat.swapMorphism`), and
`TensorCat.FinTensorCat.Product.IsFlip` says when two presentations of a Deligne tensor
product differ by the exchange of the factors.
-/

namespace TensorCat

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

universe w

/-- A simplicial set is homotopy discrete when it admits a weak homotopy equivalence to a
discrete simplicial set, the constant simplicial set on some set: each of its path
components is weakly contractible. -/
def IsHomotopyDiscrete (K : SSet.{w}) : Prop :=
  ∃ (S : Type w) (φ : K ⟶ (SimplicialObject.const (Type w)).obj S), IsWeakEquivalence φ

/-- In an (n+1)-uple simplicial space `X`, the arrow `h` from `x` to `z` is a composite of
the arrows `f` from `x` to `y` and `g` from `y` to `z`: some composition witness over
`(x, y, z)` has its two sides equivalent to `f` and to `g` and its third side equivalent
to `h`. -/
def IsCompositeArrow {n : ℕ} (X : NUpleSimplicialSpace.{w} (n + 1)) {x y z : X.Obj}
    (f : (X.homSpace x y).Obj) (g : (X.homSpace y z).Obj) (h : (X.homSpace x z).Obj) : Prop :=
  ∃ t : (X.compSpace x y z).Obj,
    IsEquivalentObj (X.homSpace x y) (objMap (X.compFirst x y z) t) f ∧
      IsEquivalentObj (X.homSpace y z) (objMap (X.compSecond x y z) t) g ∧
        IsEquivalentObj (X.homSpace x z) (objMap (X.compComposite x y z) t) h

/-- In an (n+1)-uple simplicial space `X`, the arrow `f` from `x` to `y` is invertible: some
arrow `g` from `y` to `x` has the identity arrow of `x` as a composite of `f` and `g`, and
the identity arrow of `y` as a composite of `g` and `f`. -/
def TCPresentation.IsInvertibleArrow {n : ℕ} (X : NUpleSimplicialSpace.{w} (n + 1)) {x y : X.Obj}
    (f : (X.homSpace x y).Obj) : Prop :=
  ∃ g : (X.homSpace y x).Obj,
    IsCompositeArrow X f g (X.idHom x) ∧ IsCompositeArrow X g f (X.idHom y)

/-- In an (n+1)-uple simplicial space `X`, the square of arrows with sides `f` from `a` to
`b`, `g` from `b` to `d`, `f'` from `a` to `c` and `g'` from `c` to `d` commutes: some arrow
from `a` to `d` is a composite of `f` and `g` and also a composite of `f'` and `g'`. -/
def TCPresentation.IsCommutingSquare {n : ℕ} (X : NUpleSimplicialSpace.{w} (n + 1))
    {a b c d : X.Obj} (f : (X.homSpace a b).Obj) (g : (X.homSpace b d).Obj)
    (f' : (X.homSpace a c).Obj) (g' : (X.homSpace c d).Obj) : Prop :=
  ∃ h : (X.homSpace a d).Obj, IsCompositeArrow X f g h ∧ IsCompositeArrow X f' g' h

/-- Composition along an object is given, naturally, by labelled arrows, with the witnesses `t`.
The maps `φ₁`, `φ₂` and `φ₃` go from an (n+1)-uple simplicial space `W` to spaces `V₁`, `V₂` and
`V₃`: in the use made of this relation `W` is the space of composition witnesses over three
objects `(x, y, z)` of a multiple simplicial space, and the three maps send a witness to its two
sides, arrows from `x` to `y` and from `y` to `z`, and to its composite, an arrow from `x` to
`z`; or `W` is a space of arrows between two such witnesses, with the maps that the three maps
induce. For an index type `T` let `F τ`, `G τ` and `K τ` be objects of `V₁`, `V₂` and `V₃`; for
indices `τ`, `τ'` and each `s` in `S τ τ'` let `Fm s`, `Gm s` and `Km s` be arrows from `F τ` to
`F τ'`, from `G τ` to `G τ'` and from `K τ` to `K τ'`, and for every `τ` let `t τ` be an object
of `W`. The relation says that there are invertible arrows `a τ`, `b τ`, `c τ` from the three
images of `t τ` to `F τ`, `G τ` and `K τ`, and for every `s` in `S τ τ'` an arrow `u` from `t τ`
to `t τ'`, such that the three images of `u` are carried to `Fm s`, `Gm s` and `Km s`: the three
squares formed with `a`, `b` and `c` commute. So `K τ` is a composite of `F τ` and `G τ`, the
arrow `Km s` is the composite of `Fm s` and `Gm s`, and the identifications `c τ` of the
composites do not depend on `s`. -/
def TCPresentation.IsNaturalCompositeAt {n : ℕ} {W V₁ V₂ V₃ : NUpleSimplicialSpace.{w} (n + 1)}
    (φ₁ : W ⟶ V₁) (φ₂ : W ⟶ V₂) (φ₃ : W ⟶ V₃) {T : Type*} {S : T → T → Type*}
    (F : T → V₁.Obj) (G : T → V₂.Obj) (K : T → V₃.Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ) (F τ')).Obj)
    (Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G τ) (G τ')).Obj)
    (Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K τ) (K τ')).Obj) (t : T → W.Obj) : Prop :=
  ∃ (a : ∀ τ, (V₁.homSpace (objMap φ₁ (t τ)) (F τ)).Obj)
    (b : ∀ τ, (V₂.homSpace (objMap φ₂ (t τ)) (G τ)).Obj)
    (c : ∀ τ, (V₃.homSpace (objMap φ₃ (t τ)) (K τ)).Obj),
    (∀ τ, IsInvertibleArrow V₁ (a τ) ∧ IsInvertibleArrow V₂ (b τ) ∧ IsInvertibleArrow V₃ (c τ)) ∧
      ∀ {τ τ' : T} (s : S τ τ'), ∃ u : (W.homSpace (t τ) (t τ')).Obj,
        IsCommutingSquare V₁ (objMap (homSpaceMap φ₁ (t τ) (t τ')) u) (a τ') (a τ) (Fm s) ∧
          IsCommutingSquare V₂ (objMap (homSpaceMap φ₂ (t τ) (t τ')) u) (b τ') (b τ) (Gm s) ∧
            IsCommutingSquare V₃ (objMap (homSpaceMap φ₃ (t τ) (t τ')) u) (c τ') (c τ) (Km s)

/-- Composition along an object is given, naturally, by labelled arrows: some family `t` of
objects of `W` gives it in the sense of `TensorCat.TCPresentation.IsNaturalCompositeAt`. -/
def TCPresentation.IsNaturalComposite {n : ℕ} {W V₁ V₂ V₃ : NUpleSimplicialSpace.{w} (n + 1)}
    (φ₁ : W ⟶ V₁) (φ₂ : W ⟶ V₂) (φ₃ : W ⟶ V₃) {T : Type*} {S : T → T → Type*}
    (F : T → V₁.Obj) (G : T → V₂.Obj) (K : T → V₃.Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ) (F τ')).Obj)
    (Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G τ) (G τ')).Obj)
    (Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K τ) (K τ')).Obj) : Prop :=
  ∃ t : T → W.Obj, IsNaturalCompositeAt φ₁ φ₂ φ₃ F G K Fm Gm Km t

/-- Natural composition with witnesses in a space `W'` that maps to `W` gives natural composition
with witnesses in `W`. -/
theorem TCPresentation.IsNaturalComposite.of_comp {n : ℕ}
    {W' W V₁ V₂ V₃ : NUpleSimplicialSpace.{w} (n + 1)} (θ : W' ⟶ W)
    {φ₁ : W ⟶ V₁} {φ₂ : W ⟶ V₂} {φ₃ : W ⟶ V₃} {T : Type*} {S : T → T → Type*}
    {F : T → V₁.Obj} {G : T → V₂.Obj} {K : T → V₃.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K τ) (K τ')).Obj}
    (h : IsNaturalComposite (θ ≫ φ₁) (θ ≫ φ₂) (θ ≫ φ₃) F G K Fm Gm Km) :
    IsNaturalComposite φ₁ φ₂ φ₃ F G K Fm Gm Km := by
  obtain ⟨t, a, b, c, hinv, hnat⟩ := h
  refine ⟨fun τ => objMap θ (t τ), a, b, c, hinv, fun {τ τ'} s => ?_⟩
  obtain ⟨u, h₁, h₂, h₃⟩ := hnat s
  rw [homSpaceMap_comp] at h₁ h₂ h₃
  exact ⟨objMap (homSpaceMap θ (t τ) (t τ')) u, h₁, h₂, h₃⟩

/-- The morphism `⟨2⟩ ⟶ ⟨1⟩` of Segal's category `Γ` that sends both `1` and `2` to `1`.
A functor out of `Γ` sends it to the monoidal product. -/
def foldMorphism : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun j : Fin 3 => if j = 0 then (0 : Fin 2) else 1
      map_point := if_pos rfl }

/-- The morphism `⟨0⟩ ⟶ ⟨1⟩` of Segal's category `Γ`. A functor out of `Γ` sends it to the
inclusion of the unit object. -/
def unitMorphism : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun _ : Fin 1 => (0 : Fin 2)
      map_point := rfl }

variable {n : ℕ}

/-- For a functor `A` from Segal's category `Γ` to n-uple simplicial spaces, the object `p`
of `A⟨2⟩` presents the object `z` of `A⟨1⟩` as a monoidal product of the objects `x` and
`y`: its images under the two Segal morphisms are equivalent to `x` and to `y`, and its
image under the morphism `⟨2⟩ ⟶ ⟨1⟩` that sends `1` and `2` to `1` is equivalent to `z`. -/
abbrev IsTensorWitness (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (p : (A.obj (2 : ℕ)).Obj)
    (x y z : (A.obj (1 : ℕ)).Obj) : Prop :=
  IsEquivalentObj (A.obj (1 : ℕ)) (objMap (A.map (SegalGamma.segalMorphism 2 0)) p) x ∧
    IsEquivalentObj (A.obj (1 : ℕ)) (objMap (A.map (SegalGamma.segalMorphism 2 1)) p) y ∧
      IsEquivalentObj (A.obj (1 : ℕ)) (objMap (A.map foldMorphism) p) z

/-- For a functor `A` from Segal's category `Γ` to n-uple simplicial spaces, the object `z`
of `A⟨1⟩` is a monoidal product of the objects `x` and `y`: some object of `A⟨2⟩` has its
images under the two Segal morphisms equivalent to `x` and to `y`, and its image under the
morphism `⟨2⟩ ⟶ ⟨1⟩` that sends `1` and `2` to `1` equivalent to `z`. In a symmetric monoidal
complete n-fold Segal space any two objects have one (`FurtherProofs.exists_isTensorObj`). For a
symmetric monoidal `A` this is the monoidal product of the span `A⟨1⟩ × A⟨1⟩ ⟵ A⟨2⟩ ⟶ A⟨1⟩`, whose
left leg is an equivalence. So `z` is isomorphic to the tensor product `x ⊗ y` of the homotopy
category, with the symmetric monoidal structure that `A` induces there
(`Checks.isTensorObj_iff_nonempty_iso_tensor`).

Convention: a relation, up to equivalence of objects, no product is chosen; it is stated for every functor from `Γ` and is the monoidal product when `A` is symmetric monoidal.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22 -/
def IsTensorObj (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (x y z : (A.obj (1 : ℕ)).Obj) :
    Prop :=
  ∃ p : (A.obj (2 : ℕ)).Obj, IsTensorWitness A p x y z

/-- In a symmetric monoidal n-fold Segal space `A`, the object `x` of the value `A⟨m⟩` is the
distinguished object `1⟨m⟩`: it is equivalent to the image of an object of `A⟨0⟩` under the
morphism `⟨0⟩ ⟶ ⟨m⟩`. The value `A⟨0⟩` is weakly equivalent to a point, so that the objects
with this property are equivalent to one another; those of `A⟨1⟩` are the unit objects of the
monoidal structure (`Checks.isUnitObj_iff_nonempty_iso_unit`).

Convention: a relation, up to equivalence of objects, no object is chosen; it holds of nothing unless `A` is a symmetric monoidal n-fold Segal space.

See more: calaque-scheimbauer-infinity-n-cobordisms p.23
See more: calaque-scheimbauer-infinity-n-cobordisms p.22 -/
def IsUnitObj (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) {m : SegalGamma}
    (x : (A.obj m).Obj) : Prop :=
  IsSymmetricMonoidal A ∧
    ∃ e : (A.obj (0 : ℕ)).Obj,
      IsEquivalentObj (A.obj m) (objMap (A.map (SegalGamma.unitHom m)) e) x

/-- The functor from (n+1)-uple simplicial spaces to n-uple simplicial spaces that sends
`X` to `X_{1, •}`, its n-uple simplicial space of arrows: the first index is set to `⦋1⦌`. -/
def TCPresentation.arrowsFunctor (n : ℕ) :
    NUpleSimplicialSpace.{w} (n + 1) ⥤ NUpleSimplicialSpace.{w} n :=
  (Functor.whiskeringLeft _ _ _).obj
      ((prodOpEquiv SimplexCategory).inverse ⋙ (consFunctor n).op) ⋙
    Functor.curry ⋙ (evaluation _ _).obj (op ⦋1⦌)

/-- The arrow underlying an object of a space of arrows, level by level: the projection of
the n-uple space of arrows from `x` to `y` to the n-uple simplicial space `X_{1, •}`, which
forgets the paths to `x` and `y`. -/
noncomputable def TCPresentation.homSpaceArrow {n : ℕ} (X : NUpleSimplicialSpace.{w} (n + 1))
    (x y : X.Obj) :
    X.homSpace x y ⟶ X.curry _⦋1⦌ where
  app K := hoPullback.fst _ _
  naturality K K' φ := by
    dsimp only [homSpace, hoPullbackFunctor]
    exact hoPullback.map_fst _ _ _ _ _

/-- The 2-morphisms of a 3-uple simplicial space `X` underlying the arrows between two
arrows `f` and `g` from `a` to `b`: the map from the simplicial space of arrows from `f` to
`g` to the simplicial space `X_{1, 1, •}`, which forgets the paths to the chosen sources and
targets. -/
noncomputable def TCPresentation.doubleArrowMap (X : NUpleSimplicialSpace.{w} 3) {a b : X.Obj}
    (f g : (X.homSpace a b).Obj) :
    (X.homSpace a b).homSpace f g ⟶ (X.curry _⦋1⦌).curry _⦋1⦌ :=
  homSpaceArrow (X.homSpace a b) f g ≫ (curryMap (homSpaceArrow X a b)).app (op ⦋1⦌)

open TCPresentation (arrowsFunctor homSpaceArrow doubleArrowMap)

/-- The 2-uple simplicial space of 1-morphisms from the object `x` to the object `y` of a
3-uple simplicial space `X`. -/
noncomputable abbrev oneHom (X : NUpleSimplicialSpace.{w} 3) (x y : X.Obj) :
    NUpleSimplicialSpace.{w} 2 :=
  X.homSpace x y

/-- The simplicial space of 2-morphisms from the 1-morphism `f` to the 1-morphism `g` of a
3-uple simplicial space `X`, both from `x` to `y`. -/
noncomputable abbrev twoHom (X : NUpleSimplicialSpace.{w} 3) {x y : X.Obj}
    (f g : (oneHom X x y).Obj) : NUpleSimplicialSpace.{w} 1 :=
  (oneHom X x y).homSpace f g

/-- The morphism `⟨2⟩ ⟶ ⟨2⟩` of Segal's category `Γ` that exchanges `1` and `2`. A functor out
of `Γ` sends it to the exchange of the two factors of a monoidal product. -/
def swapMorphism : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun j : Fin 3 => if j = 1 then (2 : Fin 3) else if j = 2 then 1 else 0
      map_point := by decide }

/-- The exchange of `1` and `2` followed by the first Segal morphism is the second. -/
theorem swapMorphism_comp_segalMorphism_zero :
    swapMorphism ≫ SegalGamma.segalMorphism 2 0 = SegalGamma.segalMorphism 2 1 := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases j <;> rfl

/-- The exchange of `1` and `2` followed by the second Segal morphism is the first. -/
theorem swapMorphism_comp_segalMorphism_one :
    swapMorphism ≫ SegalGamma.segalMorphism 2 1 = SegalGamma.segalMorphism 2 0 := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases j <;> rfl

/-- The morphism `⟨2⟩ ⟶ ⟨1⟩` that gives the monoidal product does not see the exchange of
`1` and `2`. -/
theorem swapMorphism_comp_foldMorphism : swapMorphism ≫ foldMorphism = foldMorphism := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases j <;> rfl

/-- For a functor `A` from Segal's category `Γ`, the first Segal image of the exchange of an
object of `A⟨2⟩` is its second Segal image. -/
theorem objMap_swapMorphism_segalMorphism_zero (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (p : (A.obj (2 : ℕ)).Obj) :
    objMap (A.map (SegalGamma.segalMorphism 2 0)) (objMap (A.map swapMorphism) p) =
      objMap (A.map (SegalGamma.segalMorphism 2 1)) p := by
  rw [← swapMorphism_comp_segalMorphism_zero, A.map_comp]
  rfl

/-- For a functor `A` from Segal's category `Γ`, the second Segal image of the exchange of
an object of `A⟨2⟩` is its first Segal image. -/
theorem objMap_swapMorphism_segalMorphism_one (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (p : (A.obj (2 : ℕ)).Obj) :
    objMap (A.map (SegalGamma.segalMorphism 2 1)) (objMap (A.map swapMorphism) p) =
      objMap (A.map (SegalGamma.segalMorphism 2 0)) p := by
  rw [← swapMorphism_comp_segalMorphism_one, A.map_comp]
  rfl

/-- For a functor `A` from Segal's category `Γ`, an object of `A⟨2⟩` and its exchange have
the same image under the morphism `⟨2⟩ ⟶ ⟨1⟩` that gives the monoidal product. -/
theorem objMap_swapMorphism_foldMorphism (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (p : (A.obj (2 : ℕ)).Obj) :
    objMap (A.map foldMorphism) (objMap (A.map swapMorphism) p) =
      objMap (A.map foldMorphism) p := by
  conv_rhs => rw [← swapMorphism_comp_foldMorphism, A.map_comp]
  rfl

/-- For a functor `A` from Segal's category `Γ`, on the homotopy category of `A⟨2⟩` the
exchange followed by the first Segal functor agrees on objects with the second Segal
functor. -/
theorem hoCat_map_swapMorphism_segalMorphism_zero
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) (p : hoCat (A.obj (2 : ℕ))) :
    (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj
        ((hoCat.map (A.map swapMorphism)).obj p) =
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj p :=
  congrArg hoCat.mk (objMap_swapMorphism_segalMorphism_zero A p.as)

/-- For a functor `A` from Segal's category `Γ`, on the homotopy category of `A⟨2⟩` the
exchange followed by the second Segal functor agrees on objects with the first Segal
functor. -/
theorem hoCat_map_swapMorphism_segalMorphism_one
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) (p : hoCat (A.obj (2 : ℕ))) :
    (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj
        ((hoCat.map (A.map swapMorphism)).obj p) =
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj p :=
  congrArg hoCat.mk (objMap_swapMorphism_segalMorphism_one A p.as)

/-- For a functor `A` from Segal's category `Γ`, on the homotopy category of `A⟨2⟩` the
exchange followed by the functor that gives the monoidal product agrees on objects with
that functor. -/
theorem hoCat_map_swapMorphism_foldMorphism
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) (p : hoCat (A.obj (2 : ℕ))) :
    (hoCat.map (A.map foldMorphism)).obj ((hoCat.map (A.map swapMorphism)).obj p) =
      (hoCat.map (A.map foldMorphism)).obj p :=
  congrArg hoCat.mk (objMap_swapMorphism_foldMorphism A p.as)

open MonoidalCategory Functor.LaxMonoidal in
/-- Two presentations of the same finite tensor category `E`, one as `C ⊠ D` and one as
`D ⊠ C`, differ by the exchange of the two factors: there are isomorphisms
`c ⊠ d ≅ d ⊠ c` in `E`, from the value of the first at `(c, d)` to the value of the second
at `(d, c)`, natural in the two variables and compatible with the monoidal structures of the
two functors. -/
def FinTensorCat.Product.IsFlip {k : Type w} [Field k] {C D E : FinTensorCat.{w, w, w + 1} k}
    (T : FinTensorCat.Product C D E) (T' : FinTensorCat.Product D C E) : Prop :=
  ∃ φ : ∀ (c : C.carrier) (d : D.carrier), T.functor.obj (c, d) ≅ T'.functor.obj (d, c),
    (∀ {c c' : C.carrier} {d d' : D.carrier} (f : c ⟶ c') (g : d ⟶ d'),
        T.functor.map (Prod.mkHom f g) ≫ (φ c' d').hom =
          (φ c d).hom ≫ T'.functor.map (Prod.mkHom g f)) ∧
    (∀ (c c' : C.carrier) (d d' : D.carrier),
        μ T.functor (c, d) (c', d') ≫ (φ (c ⊗ c') (d ⊗ d')).hom =
          ((φ c d).hom ⊗ₘ (φ c' d').hom) ≫ μ T'.functor (d, c) (d', c')) ∧
    ε T.functor ≫ (φ (𝟙_ C.carrier) (𝟙_ D.carrier)).hom = ε T'.functor

/-- The monoidal product is given, naturally and symmetrically, by labelled objects and
morphisms. The functors `Φ₁` and `Φ₂` go from a category `W` to `V`, the functor `Φ₃` from
`W` to `V₃`, and `σ` is a functor from `W` to itself that, on objects, exchanges `Φ₁` and
`Φ₂` and does not change `Φ₃` (`h₁`, `h₂`, `h₃`): in the use made of this relation `W` is
the homotopy category of the value at `⟨2⟩` of a functor from Segal's category `Γ`, both `V`
and `V₃` are the homotopy category of its value at `⟨1⟩`, the functors `Φ₁` and `Φ₂` are
induced by the two Segal maps, `Φ₃` by the map that gives the monoidal product and `σ` by
the exchange of `1` and `2`. For an index type `T` let `F τ` and `G τ` be objects of `V` and
`K τ` an object of `V₃`; for indices `τ`, `τ'` and each `s` in `S τ τ'` let `Fm s`, `Gm s`
and `Km s` be morphisms from `F τ` to `F τ'`, from `G τ` to `G τ'` and from `K τ` to `K τ'`;
and let every `β` in `B` have two indices `l β` and `r β`, with morphisms `Fb β` from
`G (l β)` to `F (r β)`, `Gb β` from `F (l β)` to `G (r β)` and `Kb β` from `K (l β)` to
`K (r β)`. The relation says that there are, for every `τ`, an object `t τ` of `W` and
isomorphisms `a τ`, `b τ`, `c τ` from its three images to `F τ`, `G τ` and `K τ`, such that
* for every `s` in `S τ τ'` some morphism from `t τ` to `t τ'` has its three images carried
  to `Fm s`, `Gm s` and `Km s`: the three squares formed with `a`, `b` and `c` commute;
* for every `β` some morphism from the image of `t (l β)` under `σ` to `t (r β)` has its
  three images carried to `Fb β`, `Gb β` and `Kb β`: the squares formed with `b (l β)` and
  `a (r β)`, with `a (l β)` and `b (r β)`, and with `c (l β)` and `c (r β)` commute, the
  images of the object `σ (t (l β))` being those of `t (l β)` with the first two exchanged.

So `K τ` is a product of `F τ` and `G τ`; the morphism `Km s` is the product of `Fm s` and
`Gm s`, with the identifications at its two ends that the objects have; and under these
identifications the exchange `σ` takes the product labelled by `l β` to the one labelled by
`r β`, through the morphisms `Fb β` and `Gb β` on the factors and `Kb β` on the product. -/
def TCPresentation.IsSymmetricProduct {W V V₃ : Type*} [Category W] [Category V] [Category V₃]
    (Φ₁ Φ₂ : W ⥤ V) (Φ₃ : W ⥤ V₃) (σ : W ⥤ W)
    (h₁ : ∀ p : W, Φ₁.obj (σ.obj p) = Φ₂.obj p) (h₂ : ∀ p : W, Φ₂.obj (σ.obj p) = Φ₁.obj p)
    (h₃ : ∀ p : W, Φ₃.obj (σ.obj p) = Φ₃.obj p)
    {T : Type*} {S : T → T → Type*} {B : Type*} (l r : B → T) (F G : T → V) (K : T → V₃)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (F τ ⟶ F τ')) (Gm : ∀ {τ τ' : T}, S τ τ' → (G τ ⟶ G τ'))
    (Km : ∀ {τ τ' : T}, S τ τ' → (K τ ⟶ K τ')) (Fb : ∀ β : B, G (l β) ⟶ F (r β))
    (Gb : ∀ β : B, F (l β) ⟶ G (r β)) (Kb : ∀ β : B, K (l β) ⟶ K (r β)) : Prop :=
  ∃ (t : T → W) (a : ∀ τ, Φ₁.obj (t τ) ≅ F τ) (b : ∀ τ, Φ₂.obj (t τ) ≅ G τ)
    (c : ∀ τ, Φ₃.obj (t τ) ≅ K τ),
    (∀ {τ τ' : T} (s : S τ τ'), ∃ u : t τ ⟶ t τ',
      Φ₁.map u ≫ (a τ').hom = (a τ).hom ≫ Fm s ∧ Φ₂.map u ≫ (b τ').hom = (b τ).hom ≫ Gm s ∧
        Φ₃.map u ≫ (c τ').hom = (c τ).hom ≫ Km s) ∧
      ∀ β : B, ∃ e : σ.obj (t (l β)) ⟶ t (r β),
        Φ₁.map e ≫ (a (r β)).hom = eqToHom (h₁ _) ≫ (b (l β)).hom ≫ Fb β ∧
          Φ₂.map e ≫ (b (r β)).hom = eqToHom (h₂ _) ≫ (a (l β)).hom ≫ Gb β ∧
            Φ₃.map e ≫ (c (r β)).hom = eqToHom (h₃ _) ≫ (c (l β)).hom ≫ Kb β

/-- In a symmetric monoidal (n+1)-fold Segal space `A`, labelled objects and arrows of `A⟨1⟩` form a
family of monoidal products, with their symmetry. Equivalently, their classes are tensor products
and braidings in the homotopy category of `A⟨1⟩`:
`TensorCat.isSymmetricTensorFamily_iff_exists_iso_tensor`.

Convention: the graph of the source's product map and of its braiding, as a relation between labelled families up to isomorphism in homotopy categories, no inverse of the equivalence chosen; it holds of nothing unless `A` is symmetric monoidal; the unit is `TensorCat.IsUnitObj`, associativity a theorem.

In detail, `A` is symmetric monoidal, and the labels are related as follows. For an index type `T`
let `F τ`, `G τ` and `K τ` be objects of `A⟨1⟩`; for indices `τ`, `τ'` and each `s` in `S τ τ'` let
`Fm s`, `Gm s` and `Km s` be arrows from `F τ` to `F τ'`, from `G τ` to `G τ'` and from `K τ` to
`K τ'`; and let every `β` in `B` have two indices `l β` and `r β`, with arrows `Fb β` from `G (l β)`
to `F (r β)`, `Gb β` from `F (l β)` to `G (r β)` and `Kb β` from `K (l β)` to `K (r β)`. The
relation is read in the homotopy categories of `A⟨2⟩` and `A⟨1⟩`, through the span
`A⟨1⟩ × A⟨1⟩ ⟵ A⟨2⟩ ⟶ A⟨1⟩` of the two Segal morphisms and the morphism `⟨2⟩ ⟶ ⟨1⟩` that sends `1`
and `2` to `1`, and through the exchange of `1` and `2` in `⟨2⟩`, in the sense of
`TensorCat.TCPresentation.IsSymmetricProduct`: there are, for every `τ`, an object `t τ` of `A⟨2⟩`
and isomorphisms of the homotopy category of `A⟨1⟩` from its two Segal images to `F τ` and `G τ` and
from its image under the third morphism to `K τ`, such that
* for every `s` in `S τ τ'` some morphism from `t τ` to `t τ'` of the homotopy category of
  `A⟨2⟩` has its three images carried by these isomorphisms to the classes of `Fm s`, `Gm s`
  and `Km s`;
* for every `β` some morphism from the exchange of `t (l β)` to `t (r β)` has its three
  images carried to the classes of `Fb β`, `Gb β` and `Kb β`.

As `A` is symmetric monoidal, the left leg of the span is an equivalence, so the objects and
morphisms over `⟨2⟩` that the relation asks for are those that invert it; the span induces
the monoidal product of the homotopy category of `A⟨1⟩` and the exchange induces its
braiding: `K τ` is the product of `F τ` and `G τ`, the class of `Km s` is the product of the
classes of `Fm s` and `Gm s`, and the class of `Kb β` is the braiding of `F (l β)` and
`G (l β)` followed by the product of the classes of `Fb β` and `Gb β`, all through one family
of isomorphisms from the products `F τ ⊗ G τ` to the objects `K τ`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22 -/
def IsSymmetricTensorFamily (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1))
    {T : Type*} {S : T → T → Type*} {B : Type*} (l r : B → T)
    (F G K : T → (A.obj (1 : ℕ)).Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj)
    (Gm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj)
    (Km : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj)
    (Fb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (G (l β)) (F (r β))).Obj)
    (Gb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (F (l β)) (G (r β))).Obj)
    (Kb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (K (l β)) (K (r β))).Obj) : Prop :=
  IsSymmetricMonoidal A ∧
  TCPresentation.IsSymmetricProduct (hoCat.map (A.map (SegalGamma.segalMorphism 2 0)))
    (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))) (hoCat.map (A.map foldMorphism))
    (hoCat.map (A.map swapMorphism)) (hoCat_map_swapMorphism_segalMorphism_zero A)
    (hoCat_map_swapMorphism_segalMorphism_one A) (hoCat_map_swapMorphism_foldMorphism A) l r
    (fun τ => hoCat.mk (F τ)) (fun τ => hoCat.mk (G τ)) (fun τ => hoCat.mk (K τ))
    (fun s => hoCat.homMk (Fm s)) (fun s => hoCat.homMk (Gm s)) (fun s => hoCat.homMk (Km s))
    (fun β => hoCat.homMk (Fb β)) (fun β => hoCat.homMk (Gb β)) (fun β => hoCat.homMk (Kb β))

/-- The monoidal product that a functor `A` from `Γ` induces on labelled objects and arrows
is the Deligne tensor product, with its symmetry: `obj` labels objects of `A⟨1⟩` by finite
tensor categories, `one` arrows between them by bimodule categories, and one family of
identifications makes every Deligne tensor product of tensor categories a product of their
objects, every Deligne tensor product of bimodule categories the product of their arrows, and
the exchange of the factors of a Deligne tensor product the braiding. -/
def TCPresentation.IsDeligneSymmetric {k : Type w} [Field k]
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1))
    (obj : FinTensorCat.{w, w, w + 1} k → (A.obj (1 : ℕ)).Obj)
    (one : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D →
      ((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).Obj) : Prop :=
  IsSymmetricTensorFamily A
    (T := Σ C D E : FinTensorCat.{w, w, w + 1} k, FinTensorCat.Product C D E)
    (S := fun τ τ' => Σ (M : FinBimodCat k τ.1 τ'.1) (N : FinBimodCat k τ.2.1 τ'.2.1)
      (Q : FinBimodCat k τ.2.2.1 τ'.2.2.1),
      FinBimodCat.ExternalProduct M N τ.2.2.2 τ'.2.2.2 Q)
    (B := Σ (C D E : FinTensorCat.{w, w, w + 1} k) (T : FinTensorCat.Product C D E)
      (T' : FinTensorCat.Product D C E), PLift (T.IsFlip T'))
    (fun β => ⟨β.1, β.2.1, β.2.2.1, β.2.2.2.1⟩)
    (fun β => ⟨β.2.1, β.1, β.2.2.1, β.2.2.2.2.1⟩)
    (fun τ => obj τ.1) (fun τ => obj τ.2.1) (fun τ => obj τ.2.2.1)
    (fun s => one s.1) (fun s => one s.2.1) (fun s => one s.2.2.1)
    (fun β => (A.obj (1 : ℕ)).idHom (obj β.2.1)) (fun β => (A.obj (1 : ℕ)).idHom (obj β.1))
    (fun β => (A.obj (1 : ℕ)).idHom (obj β.2.2.1))

/-- One level up, `one` labels objects of `A⟨1⟩` by bimodule categories and `two` arrows
between them by bimodule functors: for given presentations of products of finite tensor
categories, one family of identifications of the products of bimodule categories makes every
Deligne product of bimodule functors the product of their arrows (a functor `h` is a product
of `f` and `g` through `i` when the identity transformations are). There is no exchange to
account for here, so the index type of exchanges is empty. -/
def TCPresentation.IsDeligneProductTwo {k : Type w} [Field k] [PerfectField k]
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1))
    (one : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D → (A.obj (1 : ℕ)).Obj)
    (two : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D},
      (M ⟶ N) → ((A.obj (1 : ℕ)).homSpace (one M) (one N)).Obj) : Prop :=
  ∀ {C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, w, w + 1} k}
    (TC : FinTensorCat.Product C₁ C₂ C) (TD : FinTensorCat.Product D₁ D₂ D),
    IsSymmetricTensorFamily A
      (T := Σ (M : FinBimodCat k C₁ D₁) (N : FinBimodCat k C₂ D₂) (Q : FinBimodCat k C D),
        FinBimodCat.ExternalProduct M N TC TD Q)
      (S := fun τ τ' => {s : (τ.1 ⟶ τ'.1) × (τ.2.1 ⟶ τ'.2.1) × (τ.2.2.1 ⟶ τ'.2.2.1) //
        ∃ i, SubThreeCat.IsProductTransformation τ.2.2.2 τ'.2.2.2 i i (𝟙 s.1) (𝟙 s.2.1)
          (𝟙 s.2.2)})
      (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (fun τ => one τ.1) (fun τ => one τ.2.1) (fun τ => one τ.2.2.1)
      (fun s => two s.1.1) (fun s => two s.1.2.1) (fun s => two s.1.2.2)
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim)

/-- Two levels up, `two` labels objects of `A⟨1⟩` by bimodule functors and `three` arrows
between them by bimodule transformations: for given presentations of products of bimodule
categories, one family of identifications of the products of functors makes every Deligne
product of bimodule transformations the product of their arrows. -/
def TCPresentation.IsDeligneProductThree {k : Type w} [Field k] [PerfectField k]
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1))
    (two : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D},
      (M ⟶ N) → (A.obj (1 : ℕ)).Obj)
    (three : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N},
      (f ⟶ g) → ((A.obj (1 : ℕ)).homSpace (two f) (two g)).Obj) : Prop :=
  ∀ {C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, w, w + 1} k}
    {M M' : FinBimodCat k C₁ D₁} {N N' : FinBimodCat k C₂ D₂}
    {TC : FinTensorCat.Product C₁ C₂ C} {TD : FinTensorCat.Product D₁ D₂ D}
    {Q Q' : FinBimodCat k C D} (E : FinBimodCat.ExternalProduct M N TC TD Q)
    (E' : FinBimodCat.ExternalProduct M' N' TC TD Q'),
    IsSymmetricTensorFamily A
      (T := Σ (f : M ⟶ M') (g : N ⟶ N') (h : Q ⟶ Q'),
        {i : SubThreeCat.ProductComparison E E' f g h //
          SubThreeCat.IsProductTransformation E E' i i (𝟙 f) (𝟙 g) (𝟙 h)})
      (S := fun τ τ' => {s : (τ.1 ⟶ τ'.1) × (τ.2.1 ⟶ τ'.2.1) × (τ.2.2.1 ⟶ τ'.2.2.1) //
        SubThreeCat.IsProductTransformation E E' τ.2.2.2.1 τ'.2.2.2.1 s.1 s.2.1 s.2.2})
      (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (fun τ => two τ.1) (fun τ => two τ.2.1) (fun τ => two τ.2.2.1)
      (fun s => three s.1.1) (fun s => three s.1.2.1) (fun s => three s.1.2.2)
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim)

/-- The symmetric monoidal structure of the 3-category of finite tensor categories over a perfect
field `k`, as a property of labelled cells: the functor `A` from Segal's category `Γ` is symmetric
monoidal, the category of finite-dimensional vector spaces labels its unit, and its product is the
Deligne tensor product. The labels attach objects of `A⟨1⟩` to finite tensor categories (`obj`),
1-morphisms to finite bimodule categories (`one`), 2-morphisms to bimodule functors (`two`) and
3-morphisms to bimodule transformations (`three`).

Convention: the monoidal structure given by the Deligne tensor product over `Vect`, as a property of labelled cells in all dimensions; products up to equivalence, none chosen, unit `Vect`, and the symmetry exchanges the two factors.

The last three clauses say:

* the product of objects and of 1-morphisms is the Deligne tensor product, through one family
  of identifications under which the symmetry from `C ⊠ D` to `D ⊠ C` exchanges the two
  factors (`TensorCat.TCPresentation.IsDeligneSymmetric`);
* one level up, in the spaces of all 1-morphisms, one family of identifications makes every
  Deligne product of bimodule functors the product of their 2-morphisms
  (`TensorCat.TCPresentation.IsDeligneProductTwo`);
* and one level further up so it is for bimodule transformations and 3-morphisms
  (`TensorCat.TCPresentation.IsDeligneProductThree`).

The last two clauses are read in the spaces of cells with free boundary, where loops of the boundary
act. They therefore determine the products of labelled 2-morphisms only up to invertible central
objects, and those of labelled 3-morphisms only up to invertible scalars.

The 3-category `TC` of finite tensor categories carries such a structure, with labels that tell all
its cells apart: `TensorCat.TCPresentation.exists_isDeligneMonoidal_of_isTC`.
See more: dsps-dualizable-tensor-categories p.42 -/
def IsDeligneMonoidal {k : Type w} [Field k] [PerfectField k]
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3)
    (obj : FinTensorCat.{w, w, w + 1} k → (A.obj (1 : ℕ)).Obj)
    (one : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D →
      (oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).Obj)
    (two : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D},
      (M ⟶ N) → (twoHom (A.obj (1 : ℕ)) (one M) (one N)).Obj)
    (three : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N},
      (f ⟶ g) →
        ((twoHom (A.obj (1 : ℕ)) (one M) (one N)).homSpace (two f) (two g)).Obj) : Prop :=
  IsSymmetricMonoidal A ∧ IsUnitObj A (obj (FinTensorCat.vect k)) ∧
  TCPresentation.IsDeligneSymmetric A obj one ∧
    TCPresentation.IsDeligneProductTwo (A ⋙ arrowsFunctor 2)
        (fun {C D} M => objMap (homSpaceArrow _ (obj C) (obj D)) (one M))
        (fun {C D} {_ _} f => objMap (homSpaceMap (homSpaceArrow _ (obj C) (obj D)) _ _) (two f)) ∧
      TCPresentation.IsDeligneProductThree (A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
        (fun {_ _} {M N} f => objMap (doubleArrowMap _ (one M) (one N)) (two f))
        (fun {_ _} {M N} {_ _} η =>
          objMap (homSpaceMap (doubleArrowMap _ (one M) (one N)) _ _) (three η))

/-- The labels `obj`, `one`, `two` and `three` *match the cells* of a 3-uple simplicial space `X`.
Here `obj` labels objects by finite tensor categories, `one` labels 1-morphisms by bimodule
categories, and `two` and `three` use the morphisms and 2-morphisms of the bicategories that these
form. To match means:

* every object, 1-morphism, 2-morphism and 3-morphism is equivalent to one with a label;
* two labels give equivalent cells exactly when they are equivalent: Morita equivalent tensor
  categories, equivalent bimodule categories, isomorphic bimodule functors, equal bimodule
  transformations;
* the spaces of 3-morphisms are homotopy discrete. -/
def TCPresentation.MatchesCells {k : Type w} [Field k] (X : NUpleSimplicialSpace.{w} 3)
    (obj : FinTensorCat.{w, w, w + 1} k → X.Obj)
    (one : ∀ {C D : FinTensorCat.{w, w, w + 1} k},
      FinBimodCat k C D → (oneHom X (obj C) (obj D)).Obj)
    (two : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D},
      (M ⟶ N) → (twoHom X (one M) (one N)).Obj)
    (three : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N},
      (f ⟶ g) → ((twoHom X (one M) (one N)).homSpace (two f) (two g)).Obj) : Prop :=
  (∀ x : X.Obj, ∃ C, IsEquivalentObj X (obj C) x) ∧
  (∀ {C D} (x : (oneHom X (obj C) (obj D)).Obj),
    ∃ M : FinBimodCat k C D, IsEquivalentObj (oneHom X (obj C) (obj D)) (one M) x) ∧
  (∀ {C D} {M N : FinBimodCat k C D} (x : (twoHom X (one M) (one N)).Obj),
    ∃ f : M ⟶ N, IsEquivalentObj (twoHom X (one M) (one N)) (two f) x) ∧
  (∀ {C D} {M N : FinBimodCat k C D} {f g : M ⟶ N}
    (x : ((twoHom X (one M) (one N)).homSpace (two f) (two g)).Obj),
    ∃ η : f ⟶ g,
      IsEquivalentObj ((twoHom X (one M) (one N)).homSpace (two f) (two g)) (three η) x) ∧
  (∀ {C D}, IsEquivalentObj X (obj C) (obj D) ↔
    ∃ (M : FinBimodCat k C D) (N : FinBimodCat k D C),
      Nonempty (FinBimodCat.Composite M N (.regular C)) ∧
        Nonempty (FinBimodCat.Composite N M (.regular D))) ∧
  (∀ {C D} {M N : FinBimodCat k C D},
    IsEquivalentObj (oneHom X (obj C) (obj D)) (one M) (one N) ↔
      Nonempty (Bicategory.Equivalence M N)) ∧
  (∀ {C D} {M N : FinBimodCat k C D} {f g : M ⟶ N},
    IsEquivalentObj (twoHom X (one M) (one N)) (two f) (two g) ↔ Nonempty (f ≅ g)) ∧
  (∀ {C D} {M N : FinBimodCat k C D} {f g : M ⟶ N} (η θ : f ⟶ g),
    IsEquivalentObj ((twoHom X (one M) (one N)).homSpace (two f) (two g)) (three η) (three θ) →
      η = θ) ∧
  ∀ {C D} {M N : FinBimodCat k C D} (f g : M ⟶ N),
    IsHomotopyDiscrete ((twoHom X (one M) (one N)).homSpace (two f) (two g)).core

set_option genInjectivity false in
/-- A presentation of a functor `A` from Segal's category `Γ` to 3-uple simplicial spaces as the
symmetric monoidal 3-category `TC` of finite tensor categories over a perfect field `k`: `A` is `TC`
(`isTC`, in the sense of `ComparisonTheorems.TCPresentation.IsTC`), and finite tensor categories, finite
bimodule categories, their functors and the transformations of these label its cells, with the
units, the compositions and the products that the source lists.

A functor is `TC` exactly when it has a presentation
(`TensorCat.TCPresentation.isTC_iff_nonempty`). In one presentation every finite tensor category
labels the object, and every finite bimodule category the 1-morphism, that it is itself in the
Morita category (`ComparisonTheorems.TCPresentation.exists_presentation_isMorphismOf`). The labels of any
two presentations correspond under an equivalence of the homotopy categories of objects
(`TensorCat.LabelComparison.exists_equivalence_obj`), and in every presentation the endomorphisms of
the regular module category of `C`, a 1-morphism from `Vect` to `C`, form the monoidal category `C`
(`TensorCat.LabelComparison.nonempty_endComparisons`). There are no morphisms above dimension three
(`TensorCat.TCPresentation.isNCategory`). `TC` exists
(`ComparisonTheorems.TCPresentation.exists_isTC_and_nonempty_presentation`), and any two models of it are
equivalent (`ComparisonTheorems.TCPresentation.IsTC.exists_span`).

Convention: TC is characterised by all that the source states of it: a symmetric monoidal complete 3-fold Segal space, discrete in 3-morphisms, with these cells, units, compositions and product, up to invertible cells, so objects up to Morita equivalence; coherence is its own, Theorem 2.2.18 states none.

See more: dsps-dualizable-tensor-categories p.66
See more: dsps-dualizable-tensor-categories p.42
See more: standard textbooks -/
structure TCPresentation (k : Type w) [Field k] [PerfectField k]
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3) where
  /-- The functor `A` is a symmetric monoidal complete 3-fold Segal space. -/
  monoidal : IsSymmetricMonoidalComplete A
  /-- The object labelled by a finite tensor category. -/
  obj : FinTensorCat.{w, w, w + 1} k → (A.obj (1 : ℕ)).Obj
  /-- The 1-morphism labelled by a finite bimodule category. -/
  one {C D} : FinBimodCat k C D → (oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).Obj
  /-- The 2-morphism labelled by a right exact bimodule functor. -/
  two {C D} {M N : FinBimodCat k C D} :
    (M ⟶ N) → (twoHom (A.obj (1 : ℕ)) (one M) (one N)).Obj
  /-- The 3-morphism labelled by a bimodule transformation. -/
  three {C D} {M N : FinBimodCat k C D} {f g : M ⟶ N} :
    (f ⟶ g) → ((twoHom (A.obj (1 : ℕ)) (one M) (one N)).homSpace (two f) (two g)).Obj
  /-- The labels match the cells: they exhaust these, and equivalent cells have equivalent
  labels. -/
  cells : TCPresentation.MatchesCells (A.obj (1 : ℕ)) obj one two three
  /-- The identity 1-morphism of an object is labelled by the identity bimodule category. -/
  one_regular (C) :
    IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (obj C) (obj C)) (one (FinBimodCat.regular C))
      ((A.obj (1 : ℕ)).idHom (obj C))
  /-- Composition along objects is the relative Deligne tensor product, with one family of
  composition witnesses `t` for all three dimensions: it composes bimodule categories to their
  relative Deligne tensor product and, naturally, bimodule functors to the functor induced on
  these; and for two composites with witnesses `t τ` and `t τ'` the witnesses for the diagrams of
  2-morphisms and 3-morphisms induced on them are arrows from `t τ` to `t τ'` and arrows between
  those, so composition of 3-morphisms along objects is the induced bimodule transformation. -/
  composition (B C D) :
    let X := A.obj (1 : ℕ)
    let T := Σ (M : FinBimodCat k B C) (N : FinBimodCat k C D) (P : FinBimodCat k B D),
      FinBimodCat.Composite M N P
    let S := fun τ τ' : T => {s : (τ.1 ⟶ τ'.1) × (τ.2.1 ⟶ τ'.2.1) × (τ.2.2.1 ⟶ τ'.2.2.1) //
      τ.2.2.2.IsInduced τ'.2.2.2 s.1 s.2.1 s.2.2}
    ∃ t : T → (X.compSpace (obj B) (obj C) (obj D)).Obj,
      TCPresentation.IsNaturalCompositeAt (X.compFirst (obj B) (obj C) (obj D))
          (X.compSecond (obj B) (obj C) (obj D)) (X.compComposite (obj B) (obj C) (obj D)) (S := S)
          (fun τ => one τ.1) (fun τ => one τ.2.1) (fun τ => one τ.2.2.1)
          (fun s => two s.1.1) (fun s => two s.1.2.1) (fun s => two s.1.2.2) t ∧
        ∀ {M M' : FinBimodCat k B C} {N N' : FinBimodCat k C D} {P P' : FinBimodCat k B D}
          {c : FinBimodCat.Composite M N P} {c' : FinBimodCat.Composite M' N' P'}
          {J : Type (w + 1)} [Category.{w + 1} J]
          {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ : J ⥤ (P ⟶ P')},
          SubThreeCat.IsInducedDiagram c c' Φ₁ Φ₂ Φ₃ →
            ∃ t', TCPresentation.IsNaturalCompositeAt
              (homSpaceArrow _ (t ⟨M, N, P, c⟩) (t ⟨M', N', P', c'⟩) ≫
                (curryMap (X.compFirst (obj B) (obj C) (obj D))).app (op ⦋1⦌))
              (homSpaceArrow _ (t ⟨M, N, P, c⟩) (t ⟨M', N', P', c'⟩) ≫
                (curryMap (X.compSecond (obj B) (obj C) (obj D))).app (op ⦋1⦌))
              (homSpaceArrow _ (t ⟨M, N, P, c⟩) (t ⟨M', N', P', c'⟩) ≫
                (curryMap (X.compComposite (obj B) (obj C) (obj D))).app (op ⦋1⦌))
              (T := J) (S := fun i j => i ⟶ j)
              (fun j => objMap (homSpaceArrow _ (one M) (one M')) (two (Φ₁.obj j)))
              (fun j => objMap (homSpaceArrow _ (one N) (one N')) (two (Φ₂.obj j)))
              (fun j => objMap (homSpaceArrow _ (one P) (one P')) (two (Φ₃.obj j)))
              (fun s => objMap (homSpaceMap (homSpaceArrow _ (one M) (one M')) _ _)
                (three (Φ₁.map s)))
              (fun s => objMap (homSpaceMap (homSpaceArrow _ (one N) (one N')) _ _)
                (three (Φ₂.map s)))
              (fun s => objMap (homSpaceMap (homSpaceArrow _ (one P) (one P')) _ _)
                (three (Φ₃.map s))) t'
  /-- The identity 2-morphism of a 1-morphism is labelled by the identity functor. -/
  two_id {C D} (M) :
    IsEquivalentObj (twoHom (A.obj (1 : ℕ)) (one M) (one M)) (two (𝟙 M))
      ((oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).idHom (one M))
  /-- The identity 3-morphism of a 2-morphism is labelled by the identity transformation. -/
  three_id {C D} {M N : FinBimodCat k C D} (f : M ⟶ N) :
    IsEquivalentObj ((twoHom (A.obj (1 : ℕ)) (one M) (one N)).homSpace (two f) (two f))
      (three (𝟙 f)) ((twoHom (A.obj (1 : ℕ)) (one M) (one N)).idHom (two f))
  /-- Composition of 2-morphisms is composition of bimodule functors, and horizontal
  composition of 3-morphisms is horizontal composition of bimodule transformations. -/
  three_hcomp {C D} (M N Q : FinBimodCat k C D) :
    ∃ t, TCPresentation.IsNaturalCompositeAt
      ((oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).compFirst (one M) (one N) (one Q))
      ((oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).compSecond (one M) (one N) (one Q))
      ((oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).compComposite (one M) (one N) (one Q))
      (T := (M ⟶ N) × (N ⟶ Q)) (S := fun p q => (p.1 ⟶ q.1) × (p.2 ⟶ q.2))
      (fun p => two p.1) (fun p => two p.2) (fun p => two (p.1 ≫ p.2))
      (fun s => three s.1) (fun s => three s.2)
      (fun {p q} s => three ((s.1 ▷ p.2) ≫ (q.1 ◁ s.2))) t
  /-- Composition of 3-morphisms is composition of bimodule transformations. -/
  three_comp {C D} {M N : FinBimodCat k C D} {f g h : M ⟶ N}
    (η : f ⟶ g) (θ : g ⟶ h) :
    IsCompositeArrow (twoHom (A.obj (1 : ℕ)) (one M) (one N)) (three η) (three θ) (three (η ≫ θ))
  /-- The category of finite-dimensional vector spaces is the unit object, the monoidal product
  of cells of every dimension is the Deligne tensor product, and the symmetry exchanges its two
  factors. -/
  product : IsDeligneMonoidal A obj one two three
  /-- The functor `A` is the 3-category of finite tensor categories, with its coherence. -/
  isTC : ComparisonTheorems.TCPresentation.IsTC k A

namespace TCPresentation

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

/-- The 3-fold Segal space underlying a presentation is complete. -/
theorem complete (P : TCPresentation k A) : IsCompleteNFoldSegal (A.obj (1 : ℕ)) :=
  P.monoidal.2 _

/-- Every object is equivalent to the object of a finite tensor category. -/
theorem obj_essSurj (P : TCPresentation k A) (x : (A.obj (1 : ℕ)).Obj) :
    ∃ C, IsEquivalentObj (A.obj (1 : ℕ)) (P.obj C) x :=
  P.cells.1 x

/-- Every 1-morphism is equivalent to that of a finite bimodule category. -/
theorem one_essSurj (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k}
    (x : (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).Obj) : ∃ M : FinBimodCat k C D,
      IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)) (P.one M) x :=
  P.cells.2.1 x

/-- Every 2-morphism is equivalent to that of a right exact bimodule functor. -/
theorem two_essSurj (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D} (x : (twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)).Obj) :
    ∃ f : M ⟶ N, IsEquivalentObj (twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)) (P.two f) x :=
  P.cells.2.2.1 x

/-- Every 3-morphism lies in the path component of that of a bimodule transformation. -/
theorem three_surjective (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D} {f g : M ⟶ N}
    (x : ((twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)).homSpace (P.two f) (P.two g)).Obj) :
    ∃ η : f ⟶ g, IsEquivalentObj
      ((twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)).homSpace (P.two f) (P.two g)) (P.three η) x :=
  P.cells.2.2.2.1 x

/-- The objects of finite tensor categories are equivalent exactly when the categories are
Morita equivalent: bimodule categories between them compose, in both orders, to the identity
bimodule categories. -/
theorem obj_equiv_iff (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k} :
    IsEquivalentObj (A.obj (1 : ℕ)) (P.obj C) (P.obj D) ↔
      ∃ (M : FinBimodCat k C D) (N : FinBimodCat k D C),
        Nonempty (FinBimodCat.Composite M N (.regular C)) ∧
          Nonempty (FinBimodCat.Composite N M (.regular D)) :=
  P.cells.2.2.2.2.1

/-- The 1-morphisms of bimodule categories are equivalent exactly when the bimodule categories
are. -/
theorem one_equiv_iff (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D} :
    IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)) (P.one M) (P.one N) ↔
      Nonempty (Bicategory.Equivalence M N) :=
  P.cells.2.2.2.2.2.1

/-- The 2-morphisms of bimodule functors are equivalent exactly when the functors are
isomorphic. -/
theorem two_equiv_iff (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D} {f g : M ⟶ N} :
    IsEquivalentObj (twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)) (P.two f) (P.two g) ↔
      Nonempty (f ≅ g) :=
  P.cells.2.2.2.2.2.2.1

/-- Distinct bimodule transformations give 3-morphisms in distinct path components. -/
theorem three_injective (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D} {f g : M ⟶ N} (η θ : f ⟶ g) :
    IsEquivalentObj ((twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)).homSpace (P.two f) (P.two g))
      (P.three η) (P.three θ) → η = θ :=
  P.cells.2.2.2.2.2.2.2.1 η θ

/-- The spaces of 3-morphisms are homotopy discrete. -/
theorem three_discrete (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D} (f g : M ⟶ N) : IsHomotopyDiscrete
      ((twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)).homSpace (P.two f) (P.two g)).core :=
  P.cells.2.2.2.2.2.2.2.2 f g

/-- Composition along objects is the relative Deligne tensor product: of bimodule categories for
1-morphisms, and the functor induced on relative Deligne tensor products for 2-morphisms. -/
theorem composite (P : TCPresentation k A) (B C D : FinTensorCat.{w, w, w + 1} k) :
    IsNaturalComposite ((A.obj (1 : ℕ)).compFirst (P.obj B) (P.obj C) (P.obj D))
      ((A.obj (1 : ℕ)).compSecond (P.obj B) (P.obj C) (P.obj D))
      ((A.obj (1 : ℕ)).compComposite (P.obj B) (P.obj C) (P.obj D))
      (T := Σ (M : FinBimodCat k B C) (N : FinBimodCat k C D) (Q : FinBimodCat k B D),
        FinBimodCat.Composite M N Q)
      (S := fun τ τ' => {s : (τ.1 ⟶ τ'.1) × (τ.2.1 ⟶ τ'.2.1) × (τ.2.2.1 ⟶ τ'.2.2.1) //
        τ.2.2.2.IsInduced τ'.2.2.2 s.1 s.2.1 s.2.2})
      (fun τ => P.one τ.1) (fun τ => P.one τ.2.1) (fun τ => P.one τ.2.2.1)
      (fun s => P.two s.1.1) (fun s => P.two s.1.2.1) (fun s => P.two s.1.2.2) :=
  let ⟨t, ht, _⟩ := P.composition B C D
  ⟨t, ht⟩

/-- Composition of 3-morphisms along objects is the bimodule transformation induced on relative
Deligne tensor products: the 2-morphisms and the 3-morphisms of a diagram induced on composites
are the composites along an object of those of the two diagrams that induce it, naturally, in
the spaces of 2-morphisms between two objects. -/
theorem three_composite (P : TCPresentation k A) {B C D : FinTensorCat.{w, w, w + 1} k}
    {M M' : FinBimodCat k B C} {N N' : FinBimodCat k C D} {Q Q' : FinBimodCat k B D}
    {c : FinBimodCat.Composite M N Q} {c' : FinBimodCat.Composite M' N' Q'} {J : Type (w + 1)}
    [Category.{w + 1} J] {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ : J ⥤ (Q ⟶ Q')}
    (h : SubThreeCat.IsInducedDiagram c c' Φ₁ Φ₂ Φ₃) :
    IsNaturalComposite
      ((curryMap ((A.obj (1 : ℕ)).compFirst (P.obj B) (P.obj C) (P.obj D))).app (op ⦋1⦌))
      ((curryMap ((A.obj (1 : ℕ)).compSecond (P.obj B) (P.obj C) (P.obj D))).app (op ⦋1⦌))
      ((curryMap ((A.obj (1 : ℕ)).compComposite (P.obj B) (P.obj C) (P.obj D))).app (op ⦋1⦌))
      (T := J) (S := fun i j => i ⟶ j)
      (fun j => objMap (homSpaceArrow _ (P.one M) (P.one M')) (P.two (Φ₁.obj j)))
      (fun j => objMap (homSpaceArrow _ (P.one N) (P.one N')) (P.two (Φ₂.obj j)))
      (fun j => objMap (homSpaceArrow _ (P.one Q) (P.one Q')) (P.two (Φ₃.obj j)))
      (fun s => objMap (homSpaceMap (homSpaceArrow _ (P.one M) (P.one M')) _ _)
        (P.three (Φ₁.map s)))
      (fun s => objMap (homSpaceMap (homSpaceArrow _ (P.one N) (P.one N')) _ _)
        (P.three (Φ₂.map s)))
      (fun s => objMap (homSpaceMap (homSpaceArrow _ (P.one Q) (P.one Q')) _ _)
        (P.three (Φ₃.map s))) := by
  obtain ⟨_, -, ht⟩ := P.composition B C D
  exact .of_comp _ (ht h)

/-- The object of `Vect` is a unit object. -/
theorem obj_vect (P : TCPresentation k A) : IsUnitObj A (P.obj (FinTensorCat.vect k)) :=
  P.product.2.1

/-- The monoidal product of objects and of 1-morphisms of a presentation is the Deligne tensor
product, and the symmetry exchanges the two factors. -/
theorem symmetry (P : TCPresentation k A) : IsDeligneSymmetric A P.obj P.one :=
  P.product.2.2.1

/-- The monoidal product of the 2-morphisms of a presentation is the Deligne tensor product of
bimodule functors. -/
theorem product_two (P : TCPresentation k A) :
    IsDeligneProductTwo (A ⋙ arrowsFunctor 2)
      (fun {C D} M => objMap (homSpaceArrow _ (P.obj C) (P.obj D)) (P.one M))
      (fun {C D} {_ _} f =>
        objMap (homSpaceMap (homSpaceArrow _ (P.obj C) (P.obj D)) _ _) (P.two f)) :=
  P.product.2.2.2.1

/-- The monoidal product of the 3-morphisms of a presentation is the Deligne tensor product of
bimodule transformations. -/
theorem product_three (P : TCPresentation k A) :
    IsDeligneProductThree (A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
      (fun {_ _} {M N} f => objMap (doubleArrowMap _ (P.one M) (P.one N)) (P.two f))
      (fun {_ _} {M N} {_ _} η =>
        objMap (homSpaceMap (doubleArrowMap _ (P.one M) (P.one N)) _ _) (P.three η)) :=
  P.product.2.2.2.2

end TCPresentation

end TensorCat
