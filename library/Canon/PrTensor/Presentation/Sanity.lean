/-
Tests for classes of cells of the Morita theory of braided tensor categories and for
presentations of the Morita 4-category of braided tensor categories.
-/
import Canon.HigherCat.ArrowSpace.Sanity
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.Extension.Sanity
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.HoCat.Sanity
import Canon.HigherCat.NFold.Sanity
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.BraidedDualizability.SpanFamilyTerminal
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.IsoEquivalent
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.NaturalFamily
import Canon.Lemmas.HigherCat.CompositeEquivalence
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.ExtensionLoops
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.LevelwiseTerminal
import Canon.Lemmas.HigherCat.NaturalSpanTerminal
import Canon.Lemmas.HigherCat.NerveSquares
import Canon.Lemmas.HigherCat.OrderSpaceComplete
import Canon.Lemmas.HigherCat.PointGamma
import Canon.Lemmas.PrTensor.BarLabels
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.CenteredScalar
import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.Lemmas.PrTensor.DeligneKellyPrecomp
import Canon.Lemmas.PrTensor.IdempotentRep
import Canon.Lemmas.PrTensor.InducedDiagram
import Canon.Lemmas.PrTensor.ModuleCells
import Canon.Lemmas.PrTensor.RepVectCentral
import Canon.Lemmas.PrTensor.TensorHom
import Canon.Lemmas.PrTensor.UnitCells
import Canon.Lemmas.PrTensor.VectEquivalence
import Canon.Lemmas.PrTensor.VectProduct
import Canon.Lemmas.TensorCat.InducedFunctorBasic
import Canon.Lemmas.TensorCat.SingleObjAction
import Canon.Lemmas.MixedLemmas.PrTensor.FlipComposite
import Canon.PrTensor.Cells.Sanity
import Canon.PrTensor.Central.Sanity
import Canon.PrTensor.CentralProduct.Sanity
import Canon.PrTensor.DeligneKelly.Sanity
import Canon.PrTensor.ExternalProduct.Sanity
import Canon.PrTensor.Fusion.Sanity
import Canon.PrTensor.HInducedDiagram.Sanity
import Canon.PrTensor.IndCompletion.Sanity
import Canon.PrTensor.InducedDiagram.Sanity
import Canon.PrTensor.InducedFunctor.Sanity
import Canon.PrTensor.MultiplicationOpposite
import Canon.PrTensor.Presentation
import Canon.PrTensor.Presentation.Tens.Sanity
import Canon.PrTensor.SubBrTens.Sanity
import Canon.TensorCat.TC.Presentation.Sanity
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Data.ZMod.Basic

/-!
# Tests for classes of cells and for presentations of the Morita 4-category

## Sub-4-categories in presentations

The tests of sub-4-categories alone are in `Canon.PrTensor.SubBrTens.Sanity`.

* Sub-4-categories in presentations: every 1-morphism of a sub-4-category is labelled
  between the objects that the laws on sources and targets provide, and its identity
  2-morphism labels the identity; the Deligne–Kelly product of two objects and the composites
  of two 1-morphisms and of two 2-morphisms that the closure laws provide are labelled by a
  monoidal product and by composites of the labelled cells.

## Presentations of the Morita 4-category of braided tensor categories

No presentation is constructed here: that `BrTens` and `BrFus` exist is part of the
theorems of Brochier, Jordan and Snyder. The tests are consequences of the definitions. The
statements use the abbreviations
`HigherCat.Equivalent`, `HigherCat.ComposesTo`, `HigherCat.idArrow` and
`PrTensor.BrTensPresentation.IsNaturalCompSpan`, which take the space of arrows from their
arguments, and `PrTensor.BrTensPresentation.oneCell`, `twoCell`, `threeCell` and `fourCell`
for the labelled cells as points of the spaces of all cells of their dimension.

The relation `MatchesComposition` holds for any labels in a space all of whose levels are points.
At most one endomorphism, as seen in a set, is the constant label of a family that satisfies it,
and it fails for constant labels at one of the two loops of the extended nerve of the group of
order two.

In a presentation:

* Every 4-morphism between labelled 3-morphisms comes from exactly one bimodule
  transformation, the spaces of 4-morphisms are homotopy discrete, distinct scalars give
  4-morphisms in distinct path components, the 4-morphism of a product of scalars is a
  composite, and where the endomorphisms of an identity functor are the scalars so are the
  4-endomorphisms of its 3-morphism.
* Every object is equivalent to a labelled one, and the braided tensor category that
  essential surjectivity chooses for the object of a braided tensor category `X` is Morita
  equivalent to `X` in `S`.
* Identities: the identity arrows of labelled cells are labelled by the identity cells.
* The regular central algebra, which labels the identity 1-morphisms, is a right unit of the
  composition of central algebras, and the arrow of a central algebra is a composite of
  itself and of the arrow of the regular central algebra of its target.
* Morita equivalent braided tensor categories give equivalent objects, Morita equivalent
  central algebras equivalent 1-morphisms, equivalent centered bimodule categories equivalent
  2-morphisms and isomorphic centered bimodule functors equivalent 3-morphisms.
* Faithfulness, the converse: the 3-morphisms of two centered bimodule functors are
  equivalent exactly when the functors are isomorphic, and the 2-morphisms of two centered
  bimodule categories exactly when the categories are equivalent in `S`. The 1-morphisms of
  two central algebras are equivalent exactly when centered bimodule categories of `S` give
  arrows inverse to each other, which for a composite of the two says that it is equivalent
  in `S` to the identity centered bimodule category: central algebras with equivalent
  1-morphisms are Morita equivalent in `S`. Likewise the objects of two braided tensor
  categories are equivalent exactly when central algebras of `S` give arrows inverse to each
  other, and the composites of these then have 1-morphisms equivalent to those of the regular
  central algebras.
* Composition is the one of `BrTens` and nothing else: given a composite `E` of two central
  algebras, an arrow is a composite of their 1-morphisms exactly when it is equivalent to the
  1-morphism of `E`, and likewise for centered bimodule categories; the 3-morphism of a functor
  `h` is a composite of those of `f` and `g` exactly when `h` is isomorphic to `f ≫ g`, and the
  4-morphism of a transformation `ζ` a composite of those of `η` and `θ` exactly when
  `ζ = η ≫ θ`.
* Completeness: two objects are equivalent exactly when they lie in the same path component
  of the space of objects; composable labelled 1-morphisms have a labelled composite, and
  two relative Deligne–Kelly tensor products of the same central algebras or centered
  bimodule categories give equivalent cells.
* Unit laws: a relative Deligne–Kelly tensor product with a regular central algebra or with
  an identity centered bimodule category gives a cell equivalent to the other factor;
  along an object, the 3-morphism of a functor composes with that of an identity functor to
  itself, naturally.
* Natural compositions: whiskering a bimodule transformation by a centered bimodule functor
  on either side is whiskering in the labelled space.
* Composition of 4-morphisms along a 1-morphism and along an object: for a composite `Q` of the
  centered bimodule categories `M` and `N`, of either kind, the composite of the scalars `z` on
  `M` and `z'` on `N` is the scalar `z * z'` on `Q`, naturally in the scalars.
* The full cases. In a presentation by `BrTens` itself, the sub-4-category `⊤`, every braided
  tensor category, central algebra, centered bimodule category and centered bimodule functor
  is a label, with no condition, every cell of `A⟨1⟩` is equivalent to a
  labelled one, and Morita equivalent braided tensor categories give equivalent objects. In
  a presentation by a sub-4-category that is `BrFus`, the labels are the braided fusion
  categories, the central algebras whose tensor category is multifusion, the finite
  semisimple centered bimodule categories and the functors that preserve compact objects.
* The Drinfeld centre. The centre of Mathlib has half-braidings `z ⊗ c ≅ c ⊗ z`, that of
  Definition 2.33 of Brochier, Jordan and Snyder has half-braidings `c ⊗ z ≅ z ⊗ c`; the
  multiplication opposites of the `X`–`Y`-central algebras for that centre label the same
  1-morphisms from the object of `X` to that of `Y`.

In a presentation:

* The object of the category of vector spaces is a unit object and a monoidal product of
  itself with itself; every unit object is equivalent to it, it is a unit for the monoidal
  product of every object, and a Deligne–Kelly product with the category of vector spaces
  gives an equivalent object.
* Products of identities: the regular central algebra of a product, the identity centered
  bimodule category of a product of central algebras and the identity functor of a product of
  centered bimodule categories give monoidal products of the corresponding cells of the
  factors; the 4-morphisms of the scalars `a * b` on a product of centered bimodule
  categories form a natural family of monoidal products with those of `a` and `b` on the
  factors.
* Symmetry: for a Deligne–Kelly product and its flip the exchange of the chosen object over `⟨2⟩`
  lies over the identity of the product object.
* Transformations: for any labels whose product is the Deligne–Kelly product, a map from the
  3-morphisms to the nerve of a commutative monoid takes products of scalars to sums.
* The symmetric monoidal structure: any two labelled objects have a labelled monoidal
  product, and two Deligne–Kelly products of the same braided tensor categories, in either
  order, give equivalent objects; an object is a monoidal product of the objects of two
  braided tensor categories exactly when it is equivalent to the object of their
  Deligne–Kelly product.
* The full case: in a presentation as `BrTens` itself the object of the category of vector
  spaces is a unit object, and the object of a Deligne–Kelly product of any two braided
  tensor categories is a monoidal product of their objects.
* Refusals: a functor all of whose spaces of 4-morphisms are path connected is presented by
  no sub-4-category, so neither as `BrTens` nor as `BrFus`; the point, a complete 4-fold
  Segal space that is symmetric monoidal as a constant functor, has no presentation; the natural
  numbers with addition, every object labelled `1`, do not have the Deligne–Kelly product.
-/

namespace HigherCat

universe u

open CategoryTheory NUpleSimplicialSpace TensorCat

variable {n : ℕ}

/-! ### Abbreviations for the statements of the tests

The spaces of arrows of a labelled space are iterated up to four times. In the forms below of
`HigherCat.IsEquivalentObj`, of `TensorCat.IsCompositeArrow` and of the identity arrow, the
space is the one that the arguments belong to. -/

/-- The objects `x` and `y` are equivalent, in the sense of `HigherCat.IsEquivalentObj`, in
the n-uple simplicial space they belong to. -/
abbrev Equivalent {X : NUpleSimplicialSpace.{u} n} (x y : X.Obj) : Prop :=
  IsEquivalentObj X x y

/-- The identity arrow of the object `x`, in the (n+1)-uple simplicial space that `x` belongs
to. -/
noncomputable abbrev idArrow {X : NUpleSimplicialSpace.{u} (n + 1)} (x : X.Obj) :
    (X.homSpace x x).Obj :=
  X.idHom x

/-- The arrow `h` is a composite of the arrows `f` and `g`, in the sense of
`TensorCat.IsCompositeArrow`, in the (n+1)-uple simplicial space they belong to. -/
abbrev ComposesTo {X : NUpleSimplicialSpace.{u} (n + 1)} {x y z : X.Obj}
    (f : (X.homSpace x y).Obj) (g : (X.homSpace y z).Obj) (h : (X.homSpace x z).Obj) : Prop :=
  IsCompositeArrow X f g h

end HigherCat

/-! ### The Drinfeld centre with half-braidings on the other side -/

namespace FurtherNotions.RightCentre

open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxMonoidal PrTensor

universe u

variable {k : Type u} [Field k]

/-- The Drinfeld centre of a tensor category `D` as in Definition 2.33 of Brochier, Jordan and
Snyder: an object `z` of `D` with isomorphisms `x ⊗ z ≅ z ⊗ x`. These are half-braidings of `z`,
in the sense of Mathlib's centre, in the multiplication opposite of `D`; the monoidal opposite gives
the objects the tensor product of `D`. -/
abbrev Centre (D : TensCat k) : Type (u + 1) :=
  (Center D.mulOpposite.carrier)ᴹᵒᵖ

section Centre

variable {D : TensCat k}

/-- The object of `D` under an object of the centre. -/
abbrev object (z : Centre D) : D.carrier :=
  z.unmop.1

/-- The half-braiding `x ⊗ z ≅ z ⊗ x` of an object `z` of the centre. -/
def halfBraiding (z : Centre D) (x : D.carrier) : x ⊗ object z ≅ object z ⊗ x :=
  z.unmop.2.β x

/-- The tensor product of the centre is that of `D`. -/
theorem object_tensorObj (z z' : Centre D) : object (z ⊗ z') = object z ⊗ object z' :=
  rfl

/-- The braiding `z ⊗ z' ≅ z' ⊗ z` of the centre is the half-braiding of `z'` at `z`. -/
theorem braiding_hom (z z' : Centre D) :
    (β_ z z').hom.unmop.f = (halfBraiding z' (object z)).hom :=
  rfl

end Centre

/-- An `A`–`B`-central algebra for the centre of Definition 2.33: a tensor category `D` with a
functor from `A × B` to this centre that is monoidal, braided for the braiding of `A` and the
reversed braiding of `B`, and cocontinuous and linear in each variable. -/
structure CentralAlgebra (A B : BrTensCat k) where
  /-- The underlying tensor category. -/
  toTensCat : TensCat k
  /-- The central functor. -/
  functor : A.carrier × B.bop.carrier ⥤ Centre toTensCat
  /-- The central functor is monoidal. -/
  [monoidal : functor.Monoidal]
  /-- The central functor is braided. -/
  isProdBraided : TensorCat.IsProdBraided functor
  /-- The central functor is cocontinuous and linear in each variable. -/
  isCocontinuousBilinear :
    IsCocontinuousBilinear k (Functor.curry.obj
      (functor ⋙ unmopFunctor _ ⋙ Center.forget toTensCat.mulOpposite.carrier))

namespace CentralAlgebra

variable {A B : BrTensCat k}

instance (R : CentralAlgebra A B) : R.functor.Monoidal :=
  R.monoidal

/-- The multiplication opposite of a central algebra for the centre of Definition 2.33, with the
same half-braidings: a central algebra for Mathlib's centre. -/
noncomputable def mulOpposite (R : CentralAlgebra A B) : CentralAlg A B where
  toTensCat := R.toTensCat.mulOpposite
  functor := R.functor ⋙ unmopFunctor _
  isProdBraided a a' b b' := by
    have h := congrArg Quiver.Hom.unmop (R.isProdBraided a a' b b')
    change ((β_ _ _).hom ≫ (μ R.functor (a, b) (a', b')).unmop) ≫ _ =
      (β_ _ _).hom ≫ (β_ _ _).hom ≫ (μ R.functor (a', b') (a, b)).unmop
    exact (Category.assoc _ _ _).trans (congrArg ((β_ _ _).hom ≫ ·) h)
  isCocontinuousBilinear := R.isCocontinuousBilinear

/-- The monoidal structure on the functor to the monoidal opposite of a braided category whose
structure morphisms are the inverse braidings. -/
@[instance_reducible]
def mopMonoidal (E : Type*) [Category E] [MonoidalCategory E] [BraidedCategory E] :
    (mopFunctor E).Monoidal :=
  @instMonoidalMopFunctor E _ _ (reverseBraiding E)

/-- The multiplication opposite of a central algebra for Mathlib's centre: a central algebra for
the centre of Definition 2.33. -/
noncomputable def ofMulOpposite (C : CentralAlg A B) : CentralAlgebra A B where
  toTensCat := C.toTensCat.mulOpposite
  functor := C.functor ⋙ mopFunctor (Center C.carrier)
  monoidal := @Functor.Monoidal.instComp _ _ _ _ _ _ _ _ _ C.functor
    (mopFunctor (Center C.carrier)) _ (mopMonoidal _)
  isProdBraided a a' b b' := by
    apply Quiver.Hom.unmop_inj
    change ((β_ (C.functor.obj (a, b)) (C.functor.obj (a', b'))).inv ≫
        μ C.functor (a, b) (a', b')) ≫
        C.functor.map (Prod.mkHom (β_ a a').hom (β_ b b').hom) =
      (β_ (C.functor.obj (a', b')) (C.functor.obj (a, b))).hom ≫
        (β_ (C.functor.obj (a', b')) (C.functor.obj (a, b))).inv ≫
          μ C.functor (a', b') (a, b)
    rw [Category.assoc, C.isProdBraided a a' b b', Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  isCocontinuousBilinear := C.isCocontinuousBilinear

/-- Central algebras for the centre of Definition 2.33 are the multiplication opposites of central
algebras for Mathlib's centre. -/
noncomputable def equivCentralAlg : CentralAlgebra A B ≃ CentralAlg A B where
  toFun := mulOpposite
  invFun := ofMulOpposite
  left_inv R := by
    have key (m : R.functor.Monoidal) (h : m = R.monoidal)
        (hb : @TensorCat.IsProdBraided _ _ _ _ _ _ _ _ _ _ _ _ R.functor m) :
        CentralAlgebra.mk (A := A) (B := B) R.toTensCat R.functor (monoidal := m) hb
          R.isCocontinuousBilinear = R := by
      subst h
      rfl
    refine key _ (Functor.Monoidal.toLaxMonoidal_injective _ (Functor.LaxMonoidal.ext ?_ ?_)) _
    · change 𝟙 _ ≫ (𝟙 _ ≫ (ε R.functor).unmop).mop = ε R.functor
      rw [Category.id_comp, Category.id_comp]
      rfl
    · funext p q
      apply Quiver.Hom.unmop_inj
      exact Iso.inv_hom_id_assoc (β_ (R.functor.obj p).unmop (R.functor.obj q).unmop)
        (μ R.functor p q).unmop
  right_inv C := by
    have key (m : C.functor.Monoidal) (h : m = C.monoidal)
        (hb : @TensorCat.IsProdBraided _ _ _ _ _ _ _ _ _ _ _ _ C.functor m) :
        CentralAlg.mk (A := A) (B := B) C.toTensCat C.functor (monoidal := m) hb
          C.isCocontinuousBilinear = C := by
      subst h
      rfl
    refine key _ (Functor.Monoidal.toLaxMonoidal_injective _ (Functor.LaxMonoidal.ext ?_ ?_)) _
    · change 𝟙 _ ≫ 𝟙 _ ≫ ε C.functor = ε C.functor
      rw [Category.id_comp, Category.id_comp]
    · funext p q
      exact Iso.hom_inv_id_assoc (β_ (C.functor.obj p) (C.functor.obj q)) (μ C.functor p q)

end CentralAlgebra

end FurtherNotions.RightCentre

namespace PrTensor

universe u w

/-! ### Abbreviations for the statements of the tests -/

section Abbreviations

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace _root_.TensorCat

open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)

/-- Arrows that correspond naturally to composites, in a 2-uple simplicial space `X`:
`PrTensor.BrTensPresentation.IsNaturalSpan` for the three maps that send a composition witness
over `(x, y, z)` to its first, second and third side. The triples `F τ` are made of an arrow
from `x` to `y`, one from `y` to `z` and one from `x` to `z`, and the triples `Fm s` of arrows
between these. -/
abbrev BrTensPresentation.IsNaturalCompSpan {X : NUpleSimplicialSpace.{w} 2} {x y z : X.Obj}
    {T : Type*} {S : T → T → Type*}
    (F : T → (X.homSpace x y).Obj × (X.homSpace y z).Obj × (X.homSpace x z).Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → ((X.homSpace x y).homSpace (F τ).1 (F τ').1).Obj ×
      ((X.homSpace y z).homSpace (F τ).2.1 (F τ').2.1).Obj ×
      ((X.homSpace x z).homSpace (F τ).2.2 (F τ').2.2).Obj) : Prop :=
  BrTensPresentation.IsNaturalSpan (X.compFirst x y z) (X.compSecond x y z)
    (X.compComposite x y z) F Fm

namespace BrTensPresentation

open BrTensPresentation (IsNaturalSpan IsNaturalCompSpan arrowsOver)

variable {k : Type u} [Field k] {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 4}

/-- The 1-morphism that a presentation gives to the central algebra `C`, as a point of the
space of all 1-morphisms of `A⟨1⟩`. -/
noncomputable abbrev oneCell (P : BrTensPresentation S A) {X Y : S.Obj} (C : S.One X Y) :
    ((A ⋙ arrowsFunctor 3).obj (1 : ℕ)).Obj :=
  objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one C)

/-- The 2-morphism that a presentation gives to the centered bimodule category `M`, as a point
of the space of all 2-morphisms of `A⟨1⟩`. -/
noncomputable abbrev twoCell (P : BrTensPresentation S A) {X Y : S.Obj} {C D : S.One X Y}
    (M : S.Two C D) : ((A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2).obj (1 : ℕ)).Obj :=
  objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (P.two M)

/-- The 3-morphism that a presentation gives to the centered bimodule functor `f`, as a point
of the space of all 3-morphisms of `A⟨1⟩`. -/
noncomputable abbrev threeCell (P : BrTensPresentation S A) {X Y : S.Obj} {C D : S.One X Y}
    {M N : S.Two C D} (f : S.Three M N) :
    ((A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj (1 : ℕ)).Obj :=
  objMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _) (P.three f)

/-- The 4-morphism that a presentation gives to the bimodule transformation `η`, as a point of
the space of all 4-morphisms of `A⟨1⟩`. -/
noncomputable abbrev fourCell (P : BrTensPresentation S A) {X Y : S.Obj} {C D : S.One X Y}
    {M N : S.Two C D} {f g : S.Three M N} (η : f.1 ⟶ g.1) :
    ((A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1 ⋙ arrowsFunctor 0).obj
      (1 : ℕ)).Obj :=
  objMap (arrowsOver (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _) _ _)
    (P.four η)

end BrTensPresentation

end Abbreviations

namespace BrTensPresentation

open BrTensPresentation (IsNaturalSpan IsNaturalCompSpan arrowsOver)

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace _root_.TensorCat

variable {k : Type u} [Field k] {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 4}
  (L : BrTensPresentation S A)

/-! ### The composition laws for single cells -/

/-- In a presentation, composition of 1-morphisms is the relative Deligne–Kelly tensor product:
the 1-morphism of a central algebra `E` of `S` presented as the composite of `C` and `D` is a
composite of the 1-morphisms of `C` and `D`. This is the natural clause for composition
along an object, read at one presentation. -/
theorem one_composite {X Y Z : S.Obj} {C : S.One X Y} {D : S.One Y Z} {E : S.One X Z}
    (c : CentralAlg.Composite C.1 D.1 E.1) :
    IsCompositeArrow (A.obj (1 : ℕ)) (L.one C) (L.one D) (L.one E) := by
  obtain ⟨t, a, b, d, hinv, -⟩ := L.one_hcomp X Y Z
  exact ⟨t ⟨(C, D, E), c⟩, isEquivalentObj_of_isInvertibleArrow (hinv ⟨(C, D, E), c⟩).1,
    isEquivalentObj_of_isInvertibleArrow (hinv ⟨(C, D, E), c⟩).2.1,
    isEquivalentObj_of_isInvertibleArrow (hinv ⟨(C, D, E), c⟩).2.2⟩

/-- In a presentation, composition of 2-morphisms along a 1-morphism is the relative
Deligne–Kelly tensor product: the 2-morphism of a centered bimodule category `Q` of `S`
presented as the composite of `M` and `N` is a composite of the 2-morphisms of `M` and `N`.
This is the natural clause for composition along a 1-morphism, read at one presentation. -/
theorem two_composite {X Y : S.Obj} {C D E : S.One X Y} {M : S.Two C D} {N : S.Two D E}
    {Q : S.Two C E} (c : CenteredBimod.Composite M.1 N.1 Q.1) :
    IsCompositeArrow ((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)) (L.two M) (L.two N) (L.two Q) :=
        by
  obtain ⟨t, a, b, d, hinv, -⟩ := L.two_hcomp C D E
  exact ⟨t ⟨(M, N, Q), c⟩, isEquivalentObj_of_isInvertibleArrow (hinv ⟨(M, N, Q), c⟩).1,
    isEquivalentObj_of_isInvertibleArrow (hinv ⟨(M, N, Q), c⟩).2.1,
    isEquivalentObj_of_isInvertibleArrow (hinv ⟨(M, N, Q), c⟩).2.2⟩

/-- In a presentation, composition of 3-morphisms along a 2-morphism is composition of
functors: the 3-morphism of `f ≫ g` is a composite of the 3-morphisms of the centered
bimodule functors `f` and `g` of `S`. This is the natural clause for composition along a
2-morphism, read at one pair of functors. -/
theorem three_comp {X Y : S.Obj} {C D : S.One X Y} {M N P : S.Two C D} (f : S.Three M N)
    (g : S.Three N P) :
    IsCompositeArrow (((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).homSpace (L.one C) (L.one D))
      (L.three f) (L.three g) (L.three ⟨f.1 ≫ g.1, S.three_comp f.2 g.2⟩) := by
  obtain ⟨t, a, b, d, hinv, -⟩ := L.three_hcomp M N P
  exact ⟨t (f, g), isEquivalentObj_of_isInvertibleArrow (hinv (f, g)).1,
    isEquivalentObj_of_isInvertibleArrow (hinv (f, g)).2.1,
    isEquivalentObj_of_isInvertibleArrow (hinv (f, g)).2.2⟩

end BrTensPresentation

namespace BrTensPresentation

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace _root_.TensorCat

variable {k : Type u} [Field k] {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 4}

/-! ### The product laws for single cells -/

open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)

/-- In a presentation the object of a Deligne–Kelly product of two braided tensor categories of
`S` is a monoidal product of their objects. This is the symmetry law, read at one product. -/
theorem obj_product (L : BrTensPresentation S A) {X Y P : S.Obj}
    (T : BrTensCat.Product X.1 Y.1 P.1) : IsTensorObj A (L.obj X) (L.obj Y) (L.obj P) := by
  obtain ⟨-, t, a, b, c, -⟩ := L.matchesProduct.1
  exact ⟨(t ⟨(X, Y, P), T⟩).as, isEquivalentObj_of_hoCat_iso L.complete (a ⟨(X, Y, P), T⟩),
    isEquivalentObj_of_hoCat_iso L.complete (b ⟨(X, Y, P), T⟩),
    isEquivalentObj_of_hoCat_iso L.complete (c ⟨(X, Y, P), T⟩)⟩

/-- In a presentation the 1-morphism of a Deligne–Kelly product of two central algebras of `S`
is a monoidal product of their 1-morphisms, in the space of all 1-morphisms. -/
theorem one_product (L : BrTensPresentation S A) {X Y X' Y' XX YY : S.Obj} {C : S.One X Y}
    {C' : S.One X' Y'} {PX : BrTensCat.Product X.1 X'.1 XX.1}
    {PY : BrTensCat.Product Y.1 Y'.1 YY.1} {E : S.One XX YY}
    (h : CentralAlg.Product C.1 C'.1 PX PY E.1) :
    IsTensorObj (A ⋙ arrowsFunctor 3) (L.oneCell C) (L.oneCell C') (L.oneCell E) :=
  (L.matchesProduct.2.1 PX PY).isTensorObj (isCompleteNFoldSegal_arrows L.complete) ⟨(C, C', E), h⟩

/-- In a presentation the 2-morphism of a Deligne–Kelly product of two centered bimodule
categories of `S` is a monoidal product of their 2-morphisms, in the space of all
2-morphisms. -/
theorem two_product (L : BrTensPresentation S A) {X Y X' Y' XX YY : S.Obj} {C D : S.One X Y}
    {C' D' : S.One X' Y'} {PX : BrTensCat.Product X.1 X'.1 XX.1}
    {PY : BrTensCat.Product Y.1 Y'.1 YY.1} {CC DD : S.One XX YY}
    {PC : CentralAlg.Product C.1 C'.1 PX PY CC.1} {PD : CentralAlg.Product D.1 D'.1 PX PY DD.1}
    {M : S.Two C D} {M' : S.Two C' D'} {Q : S.Two CC DD}
    (h : CenteredBimod.Product M.1 M'.1 PC PD Q.1) :
    IsTensorObj (A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2) (L.twoCell M) (L.twoCell M')
      (L.twoCell Q) :=
  (L.matchesProduct.2.2.1 PC PD).isTensorObj
    (isCompleteNFoldSegal_arrows (isCompleteNFoldSegal_arrows L.complete)) ⟨(M, M', Q), h⟩

/-- In a presentation the 3-morphism of a Deligne–Kelly product of two bimodule functors of
`S` is a monoidal product of their 3-morphisms, in the space of all 3-morphisms. -/
theorem three_product (L : BrTensPresentation S A) {X Y X' Y' XX YY : S.Obj} {C D : S.One X Y}
    {C' D' : S.One X' Y'} {PX : BrTensCat.Product X.1 X'.1 XX.1}
    {PY : BrTensCat.Product Y.1 Y'.1 YY.1} {CC DD : S.One XX YY}
    {PC : CentralAlg.Product C.1 C'.1 PX PY CC.1} {PD : CentralAlg.Product D.1 D'.1 PX PY DD.1}
    {M N : S.Two C D} {M' N' : S.Two C' D'} {Q R : S.Two CC DD}
    (E : CenteredBimod.Product M.1 M'.1 PC PD Q.1) (E' : CenteredBimod.Product N.1 N'.1 PC PD R.1)
    {f : S.Three M N} {f' : S.Three M' N'} {h : S.Three Q R}
    (hp : BimodCatB.IsProductFunctor E.toExternalProduct E'.toExternalProduct f.1.toHom
      f'.1.toHom h.1.toHom) :
    IsTensorObj (A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1) (L.threeCell f)
      (L.threeCell f') (L.threeCell h) :=
  hp.elim fun e he => (L.matchesProduct.2.2.2 E E').isTensorObj
    (isCompleteNFoldSegal_arrows (isCompleteNFoldSegal_arrows
      (isCompleteNFoldSegal_arrows L.complete))) ⟨(f, f', h), e, he⟩

end BrTensPresentation

namespace SubBrTens

open CategoryTheory

variable {k : Type u} [Field k]

/-! ### Sub-4-categories in presentations -/

section Presentation

open HigherCat HigherCat.NUpleSimplicialSpace _root_.TensorCat

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 4}

/-- In a presentation every 1-morphism `C` of `S` is labelled, between the objects that the
laws on sources and targets provide, and its identity centered bimodule category, a
2-morphism of `S`, labels the identity 2-morphism of its 1-morphism. -/
theorem isEquivalentObj_two_mk_regular_of_one (P : BrTensPresentation S A) {X Y : BrTensCat k}
    {C : CentralAlg X Y} (hC : S.one C) :
    IsEquivalentObj _
      (P.two (X := ⟨X, S.obj_source hC⟩) (Y := ⟨Y, S.obj_target hC⟩) (C := ⟨C, hC⟩)
        (D := ⟨C, hC⟩) ⟨CenteredBimod.regular C, S.two_regular hC⟩)
      (idHom _ (P.one (X := ⟨X, S.obj_source hC⟩) (Y := ⟨Y, S.obj_target hC⟩) ⟨C, hC⟩)) :=
  P.two_regular _

/-- In a presentation a Deligne–Kelly product of two objects of `S`, an object of `S`,
labels a monoidal product of their objects. -/
theorem isTensorObj_obj_mk_product (P : BrTensPresentation S A) (X Y : S.Obj)
    {Q : BrTensCat k} (T : BrTensCat.Product X.1 Y.1 Q) :
    IsTensorObj A (P.obj X) (P.obj Y) (P.obj ⟨Q, S.obj_product T X.2 Y.2⟩) :=
  P.obj_product (P := ⟨Q, _⟩) T

/-- In a presentation a composite of two 1-morphisms of `S`, a 1-morphism of `S`, labels a
composite of their 1-morphisms. -/
theorem isCompositeArrow_one_mk_composite (P : BrTensPresentation S A) {X Y Z : S.Obj}
    (C : S.One X Y) (D : S.One Y Z) {E : CentralAlg X.1 Z.1}
    (c : CentralAlg.Composite C.1 D.1 E) :
    IsCompositeArrow (A.obj (1 : ℕ)) (P.one C) (P.one D) (P.one ⟨E, S.one_composite c C.2 D.2⟩) :=
  P.one_composite (E := ⟨E, _⟩) c

/-- In a presentation a composite of two 2-morphisms of `S` along a 1-morphism, a 2-morphism of
`S`, labels a composite of their 2-morphisms. -/
theorem isCompositeArrow_two_mk_composite (P : BrTensPresentation S A) {X Y : S.Obj}
    {C D E : S.One X Y} (M : S.Two C D) (N : S.Two D E) {Q : CenteredBimod C.1 E.1}
    (c : CenteredBimod.Composite M.1 N.1 Q) :
    IsCompositeArrow ((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)) (P.two M) (P.two N)
      (P.two ⟨Q, S.two_composite c M.2 N.2⟩) :=
  P.two_composite (Q := ⟨Q, _⟩) c

end Presentation

end SubBrTens

namespace RegularSanity

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace _root_.TensorCat

variable {k : Type u} [Field k]

/-- The regular central algebra, the label of an identity 1-morphism, is a right unit of the
composition of central algebras: every `A₁`–`A₂`-central algebra is a composite of itself
and the regular central algebra of `A₂`. -/
theorem nonempty_composite_regular {A₁ A₂ : BrTensCat k} (C : CentralAlg A₁ A₂) :
    Nonempty (CentralAlg.Composite C (CentralAlg.regular A₂) C) :=
  ⟨CentralAlg.Composite.rightUnit C (CentralAlg.Regular.canonical A₂)⟩

/-- In a presentation, the arrow of a central algebra `C` is a composite of itself and of the
arrow of the regular central algebra of its target: the right unit law of the composition
of central algebras is carried to the space. -/
theorem isCompositeArrow_one_one_regular {S : SubBrTens k}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 4}
    (P : BrTensPresentation S A) {X Y : S.Obj} (C : S.One X Y) :
    IsCompositeArrow (A.obj (1 : ℕ)) (P.one C) (P.one ⟨CentralAlg.regular Y.1, S.one_regular Y.2⟩)
      (P.one C) :=
  P.one_composite (CentralAlg.Composite.rightUnit C.1 (CentralAlg.Regular.canonical Y.1))

end RegularSanity

namespace NaturalSpanSanity

open CategoryTheory CategoryTheory.Limits Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace _root_.TensorCat

open BrTensPresentation (IsNaturalSpan)

/-! ### Labels that compose and labels that do not -/

open TensorCat.TCPresentation (homSpaceArrow)

section CompositionValues

/-- In a 4-uple simplicial space all of whose levels are points any labels compose as in
`BrTens`: every composite and every identity is the only arrow there is. -/
theorem matchesComposition_of_isTerminal {k : Type u} [Field k] (S : SubBrTens k)
    {W : NUpleSimplicialSpace.{w} 4} (h1 : ∀ K, Nonempty (IsTerminal (W.obj K)))
    (obj : S.Obj → W.Obj)
    (one : ∀ {X Y : S.Obj}, S.One X Y → (W.homSpace (obj X) (obj Y)).Obj)
    (two : ∀ {X Y : S.Obj} {C D : S.One X Y},
      S.Two C D → ((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).Obj)
    (three : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}, S.Three M N →
      (((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace (two M) (two N)).Obj)
    (four : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N},
      (f.1 ⟶ g.1) → ((((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
        (two M) (two N)).homSpace (three f) (three g)).Obj) :
    BrTensPresentation.MatchesComposition S W obj @one @two @three @four :=
  have hc1 : ∀ (X : NUpleSimplicialSpace.{w} 3) (_ : ∀ K, Nonempty (IsTerminal (X.obj K))) (K),
      Nonempty (IsTerminal ((X.curry _⦋1⦌).obj K)) :=
    fun _ hX K => hX (op ((consFunctor 2).obj (⦋1⦌, K.unop)))
  have hc2 : ∀ (X : NUpleSimplicialSpace.{w} 2) (_ : ∀ K, Nonempty (IsTerminal (X.obj K))) (K),
      Nonempty (IsTerminal ((X.curry _⦋1⦌).obj K)) :=
    fun _ hX K => hX (op ((consFunctor 1).obj (⦋1⦌, K.unop)))
  have h2 := fun a b => nonempty_isTerminal_homSpace_obj W h1 a b
  have h3 := fun a b f g => nonempty_isTerminal_homSpace_obj _ (h2 a b) f g
  have h4 := fun a b f g s t => nonempty_isTerminal_homSpace_obj _ (h3 a b f g) s t
  have h5 := fun a b f g s t c d => nonempty_isTerminal_homSpace_obj _ (h4 a b f g s t) c d
  ⟨fun _ _ _ => exists_naturalSpan_of_isTerminal
      (nonempty_isTerminal_compSpace_obj _ h1 _ _ _) (h2 _ _) (h2 _ _) (h2 _ _) _ _ _ _ _,
    fun _ _ => exists_naturalSpan_of_isTerminal
      (hc1 _ (nonempty_isTerminal_compSpace_obj _ h1 _ _ _)) (hc1 _ (h2 _ _))
      (hc1 _ (h2 _ _)) (hc1 _ (h2 _ _)) _ _ _ _ _,
    fun _ _ _ _ => exists_naturalSpan_of_isTerminal
      (hc2 _ (hc1 _ (nonempty_isTerminal_compSpace_obj _ h1 _ _ _)))
      (hc2 _ (hc1 _ (h2 _ _))) (hc2 _ (hc1 _ (h2 _ _))) (hc2 _ (hc1 _ (h2 _ _))) _ _ _ _ _,
    fun _ _ _ => exists_naturalSpan_of_isTerminal
      (nonempty_isTerminal_compSpace_obj _ (h2 _ _) _ _ _) (h3 _ _ _ _) (h3 _ _ _ _)
      (h3 _ _ _ _) _ _ _ _ _,
    fun _ _ _ _ => exists_naturalSpan_of_isTerminal
      (hc2 _ (nonempty_isTerminal_compSpace_obj _ (h2 _ _) _ _ _)) (hc2 _ (h3 _ _ _ _))
      (hc2 _ (h3 _ _ _ _)) (hc2 _ (h3 _ _ _ _)) _ _ _ _ _,
    fun _ _ _ => exists_naturalSpan_of_isTerminal
      (nonempty_isTerminal_compSpace_obj _ (h3 _ _ _ _) _ _ _) (h4 _ _ _ _ _ _)
      (h4 _ _ _ _ _ _) (h4 _ _ _ _ _ _) _ _ _ _ _,
    fun _ _ => isCompositeArrow_of_isTerminal' _ (h4 _ _ _ _ _ _) _ _ _,
    fun _ => isEquivalentObj_of_isTerminal _ (h2 _ _) _ _,
    fun _ => isEquivalentObj_of_isTerminal _ (h3 _ _ _ _) _ _,
    fun _ => isEquivalentObj_of_isTerminal _ (h4 _ _ _ _ _ _) _ _,
    fun _ => isEquivalentObj_of_isTerminal _ (h5 _ _ _ _ _ _ _ _) _ _⟩

variable (N : SSet.{w})

/-- The 1-simplices of `N`, seen through the three extensions to a 4-uple simplicial space. -/
noncomputable def edgesFour : (discreteSpace.obj N).extension.extension.extension.curry _⦋1⦌ ⟶
    NUpleSimplicialSpace.const 3 (discrete.obj (N _⦋1⦌)) where
  app k := 𝟙 _
  naturality k k' φ := by
    have h : ((discreteSpace.obj N).extension.extension.extension.curry.obj (op ⦋1⦌)).map φ =
        𝟙 _ := by
      change (N ⋙ discrete).map (𝟙 (op ⦋1⦌)) = 𝟙 _
      rw [CategoryTheory.Functor.map_id]
    rw [h]
    rfl

variable {N} {x : N _⦋0⦌}

/-- The edge of `N` that an endomorphism of a vertex in its 4-uple extension gives. -/
noncomputable def edgeFour
    (u : ((discreteSpace.obj N).extension.extension.extension.homSpace x x).Obj) : N _⦋1⦌ :=
  objMap (homSpaceArrow (discreteSpace.obj N).extension.extension.extension x x ≫ edgesFour N) u

/-- Equivalent endomorphisms give one edge, in four dimensions. -/
theorem edgeFour_eq {u v : ((discreteSpace.obj N).extension.extension.extension.homSpace x x).Obj}
    (h : IsEquivalentObj _ u v) : edgeFour u = edgeFour v :=
  (isEquivalentObj_const_discrete_iff 3 _ _ _).1 (h.map _)

/-- Every loop of `N` is the edge of an endomorphism, in four dimensions. -/
theorem exists_edgeFour_eq (e : N.Edge x x) :
    ∃ u : ((discreteSpace.obj N).extension.extension.extension.homSpace x x).Obj,
      edgeFour u = e.edge := by
  refine ⟨(discreteSpace.homObjEquiv N x x).symm e, ?_⟩
  exact congrArg SSet.Edge.edge ((discreteSpace.homObjEquiv N x x).apply_symm_apply e)

variable {k : Type u} [Field k]

/-- The labels constant at a loop `u` and at its identities compose as in `BrTens`. -/
abbrev ConstMatchesComposition (S : SubBrTens k) {W : NUpleSimplicialSpace.{w} 4} {x : W.Obj}
    (u : (W.homSpace x x).Obj) : Prop :=
  BrTensPresentation.MatchesComposition S W (fun _ => x) (fun _ => u)
    (fun _ => idHom (W.homSpace x x) u)
    (fun _ => idHom ((W.homSpace x x).homSpace u u) (idHom (W.homSpace x x) u))
    (fun _ => idHom (((W.homSpace x x).homSpace u u).homSpace (idHom (W.homSpace x x) u)
        (idHom (W.homSpace x x) u))
      (idHom ((W.homSpace x x).homSpace u u) (idHom (W.homSpace x x) u)))
/-- Labels that compose as in `BrTens` label regular central algebras by identities. -/
theorem isEquivalentObj_one_regular_of_matchesComposition {S : SubBrTens k}
    {W : NUpleSimplicialSpace.{w} 4} {obj : S.Obj → W.Obj}
    {one : ∀ {X Y : S.Obj}, S.One X Y → (W.homSpace (obj X) (obj Y)).Obj}
    {two : ∀ {X Y : S.Obj} {C D : S.One X Y},
      S.Two C D → ((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).Obj}
    {three : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}, S.Three M N →
      (((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace (two M) (two N)).Obj}
    {four : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N},
      (f.1 ⟶ g.1) → ((((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
        (two M) (two N)).homSpace (three f) (three g)).Obj}
    (h : BrTensPresentation.MatchesComposition S W obj @one @two @three @four) (X : S.Obj) :
    IsEquivalentObj _ (one ⟨CentralAlg.regular X.1, S.one_regular X.2⟩) (W.idHom (obj X)) :=
  h.2.2.2.2.2.2.2.1 X

/-- Labels that compose as in `BrTens` label invertible bimodule transformations by invertible
4-morphisms. -/
theorem isInvertibleArrow_four_of_matchesComposition {S : SubBrTens k}
    {W : NUpleSimplicialSpace.{w} 4} {obj : S.Obj → W.Obj}
    {one : ∀ {X Y : S.Obj}, S.One X Y → (W.homSpace (obj X) (obj Y)).Obj}
    {two : ∀ {X Y : S.Obj} {C D : S.One X Y},
      S.Two C D → ((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).Obj}
    {three : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}, S.Three M N →
      (((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace (two M) (two N)).Obj}
    {four : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N},
      (f.1 ⟶ g.1) → ((((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
        (two M) (two N)).homSpace (three f) (three g)).Obj}
    (h : BrTensPresentation.MatchesComposition S W obj @one @two @three @four) {X Y : S.Obj}
    {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N} (η : f.1 ≅ g.1) :
    TCPresentation.IsInvertibleArrow _ (four η.hom) := by
  have key {f g : S.Three M N} (η : f.1 ≅ g.1) :
      IsCompositeArrow _ (four η.hom) (four η.inv) (idHom _ (three f)) := by
    obtain ⟨t, h₁, h₂, h₃⟩ := h.2.2.2.2.2.2.1 η.hom η.inv
    rw [η.hom_inv_id] at h₃
    exact ⟨t, h₁, h₂, h₃.trans (h.2.2.2.2.2.2.2.2.2.2 f)⟩
  exact ⟨four η.inv, key η, key η.symm⟩

/-- Labels that compose as in `BrTens` obey the right unit law of the composition of 3-morphisms
along an object, naturally: on the identity centered bimodule categories of a central algebra `C`
from `X` to `Y` and of the regular central algebra of `Y`, whose composite along `Y` is that of
`C`, the label of every centered bimodule endofunctor `F` of the first is the composite along `Y`
of itself and of the label of the identity functor of the second. -/
theorem isNaturalSpan_three_rightUnit_of_matchesComposition {S : SubBrTens k}
    {W : NUpleSimplicialSpace.{w} 4} {obj : S.Obj → W.Obj}
    {one : ∀ {X Y : S.Obj}, S.One X Y → (W.homSpace (obj X) (obj Y)).Obj}
    {two : ∀ {X Y : S.Obj} {C D : S.One X Y},
      S.Two C D → ((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).Obj}
    {three : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}, S.Three M N →
      (((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace (two M) (two N)).Obj}
    {four : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N},
      (f.1 ⟶ g.1) → ((((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
        (two M) (two N)).homSpace (three f) (three g)).Obj}
    (h : BrTensPresentation.MatchesComposition S W obj @one @two @three @four) {X Y : S.Obj}
    (C : S.One X Y) :
    let R : S.One Y Y := ⟨CentralAlg.regular Y.1, S.one_regular Y.2⟩
    let idC : S.Two C C := ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩
    let idR : S.Two R R := ⟨CenteredBimod.regular R.1, S.two_regular R.2⟩
    IsNaturalSpan ((curryMap (W.compFirst (obj X) (obj Y) (obj Y))).app (op ⦋1⦌))
      ((curryMap (W.compSecond (obj X) (obj Y) (obj Y))).app (op ⦋1⦌))
      ((curryMap (W.compComposite (obj X) (obj Y) (obj Y))).app (op ⦋1⦌))
      (T := Unit) (S := fun _ _ => S.Three idC idC)
      (fun _ => (objMap (homSpaceArrow _ (one C) (one C)) (two idC),
        objMap (homSpaceArrow _ (one R) (one R)) (two idR),
        objMap (homSpaceArrow _ (one C) (one C)) (two idC)))
      (fun F => (objMap (homSpaceMap (homSpaceArrow _ (one C) (one C)) _ _) (three F),
        objMap (homSpaceMap (homSpaceArrow _ (one R) (one R)) _ _)
          (three ⟨𝟙 idR.1, S.three_id idR.2⟩),
        objMap (homSpaceMap (homSpaceArrow _ (one C) (one C)) _ _) (three F))) := by
  intro R idC idR
  let cC := CentralAlg.Composite.rightUnit C.1 (CentralAlg.Regular.canonical Y.1)
  exact TensCellsSanity.isNaturalSpan_comap
    (h.2.1 (C₁ := C) (D₁ := C) (C₂ := R) (D₂ := R) (CC := C) (DD := C) cC cC)
    (fun _ => ⟨(idC, idR, idC), CenteredBimod.HComposite.regular cC⟩)
    (fun F => ⟨(F, ⟨𝟙 idR.1, S.three_id idR.2⟩, F), CenteredBimod.isHInducedFunctor_rightUnit C.1
      (CentralAlg.Regular.canonical Y.1) F.1⟩)

/-- Constant labels that compose as in `BrTens` label the regular central algebra by an
identity, so the constant 1-morphism is one. -/
theorem isEquivalentObj_idHom_of_matchesComposition (S : SubBrTens k)
    {W : NUpleSimplicialSpace.{w} 4} {x : W.Obj} {u : (W.homSpace x x).Obj}
    (h : ConstMatchesComposition S u) :
    IsEquivalentObj (W.homSpace x x) u (W.idHom x) :=
  isEquivalentObj_one_regular_of_matchesComposition h
    ⟨BrTensCat.vect k, S.obj_vect⟩

/-- At most one endomorphism, as seen by a map to a set, can be the constant label of a family
that composes as in `BrTens`. -/
theorem objMap_eq_of_matchesComposition (S : SubBrTens k) {W : NUpleSimplicialSpace.{w} 4}
    {x : W.Obj} {u v : (W.homSpace x x).Obj} {T : Type w}
    (φ : W.homSpace x x ⟶ NUpleSimplicialSpace.const 3 (discrete.obj T))
    (hu : ConstMatchesComposition S u)
    (hv : ConstMatchesComposition S v) :
    objMap φ u = objMap φ v :=
  ((isEquivalentObj_const_discrete_iff 3 _ _ _).1
      ((isEquivalentObj_idHom_of_matchesComposition S hu).map φ)).trans
    ((isEquivalentObj_const_discrete_iff 3 _ _ _).1
      ((isEquivalentObj_idHom_of_matchesComposition S hv).map φ)).symm

/-- Labels need not compose as in `BrTens`: in the nerve of the group of order two, extended,
the constant labels at one of the two endomorphisms do not. -/
theorem exists_not_matchesComposition (S : SubBrTens k) :
    ∃ (W : NUpleSimplicialSpace.{0} 4) (x : W.Obj) (u : (W.homSpace x x).Obj),
      ¬ ConstMatchesComposition S u := by
  obtain ⟨e, e', he⟩ := exists_edge_ne
  obtain ⟨u, hu⟩ := exists_edgeFour_eq e
  obtain ⟨u', hu'⟩ := exists_edgeFour_eq e'
  let N := nerve (SingleObj (Multiplicative (ZMod 2)))
  let x : N _⦋0⦌ := nerveEquiv.symm (SingleObj.star _)
  by_cases hid : edgeFour u = edgeFour (N := N) (x := x)
      ((discreteSpace.obj N).extension.extension.extension.idHom x)
  · exact ⟨_, _, u', fun h => he (hu.symm.trans ((hid.trans
      (edgeFour_eq (isEquivalentObj_idHom_of_matchesComposition S h)).symm).trans hu'))⟩
  · exact ⟨_, _, u, fun h => hid (edgeFour_eq (isEquivalentObj_idHom_of_matchesComposition S h))⟩

end CompositionValues

end NaturalSpanSanity

namespace BrTensPresentation

open BrTensPresentation (IsNaturalSpan IsNaturalCompSpan arrowsOver)

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace _root_.TensorCat
open MonoidalCategory

open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)

open BrTensPresentation (IsFlip MatchesProduct)

attribute [local instance] uliftCategory

variable {k : Type u} [Field k] {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 4}
  (L : BrTensPresentation S A)

/-- In a presentation, every 4-morphism between the 3-morphisms of two centered bimodule
functors lies in the path component of the 4-morphism of exactly one bimodule
transformation. -/
theorem existsUnique_isEquivalentObj_four {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    {f g : S.Three M N}
    (x : (((((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).homSpace (L.one C) (L.one D)).homSpace
        (L.two M)
      (L.two N)).homSpace (L.three f) (L.three g)).Obj) :
    ∃! η : f.1 ⟶ g.1, Equivalent (L.four η) x := by
  obtain ⟨η, hη⟩ := L.four_surjective x
  refine ⟨η, hη, fun θ hθ => L.four_injective θ η ?_⟩
  exact Eq.trans hθ (Eq.symm hη)

/-- In a presentation, the bimodule transformations between two centered bimodule functors of
`S` are in bijection with the path components of the space of 4-morphisms between their
3-morphisms. -/
theorem bijective_π₀_four {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f g : S.Three M N) :
    Function.Bijective fun η : f.1 ⟶ g.1 =>
      SSet.π₀.mk (X := (((((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).homSpace (L.one C)
        (L.one D)).homSpace (L.two M) (L.two N)).homSpace (L.three f) (L.three g)).core)
        (L.four η) := by
  refine ⟨fun η θ h => L.four_injective η θ h, fun c => ?_⟩
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨η, hη⟩ := L.four_surjective x
  exact ⟨η, hη⟩

/-- In a presentation, the space of 4-morphisms between two labelled 3-morphisms is weakly
equivalent to a discrete space, and each of its path components is the class of the
4-morphism of a bimodule transformation. -/
theorem exists_isWeakEquivalence_four {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    (f g : S.Three M N) :
    (∃ (T : Type w)
        (φ : (((((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).homSpace (L.one C)
            (L.one D)).homSpace
          (L.two M) (L.two N)).homSpace (L.three f) (L.three g)).core ⟶
            (SimplicialObject.const (Type w)).obj T), IsWeakEquivalence φ) ∧
      ∀ c : SSet.π₀ (((((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).homSpace (L.one C)
          (L.one D)).homSpace
          (L.two M) (L.two N)).homSpace (L.three f) (L.three g)).core,
        ∃ η : f.1 ⟶ g.1, SSet.π₀.mk (L.four η) = c :=
  ⟨L.four_discrete f g, (bijective_π₀_four L f g).2⟩

/-- In a presentation, distinct scalars give 4-endomorphisms, of the 3-morphism of the identity
functor of a centered bimodule category of `S` with an object that is not a zero object, that
lie in distinct path components. -/
theorem not_isEquivalentObj_scalar_four {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D)
    {m : M.1.carrier} (hm : 𝟙 m ≠ 0) {z z' : k} (hz : z ≠ z') :
    ¬ Equivalent
        (L.four (f := ⟨𝟙 M.1, S.three_id M.2⟩) (g := ⟨𝟙 M.1, S.three_id M.2⟩)
          (CenteredBimod.scalar M.1 z))
        (L.four (f := ⟨𝟙 M.1, S.three_id M.2⟩) (g := ⟨𝟙 M.1, S.three_id M.2⟩)
          (CenteredBimod.scalar M.1 z')) :=
  fun he => hz (CenteredBimod.scalar_injective M.1 hm
    (L.four_injective (f := ⟨𝟙 M.1, S.three_id M.2⟩) (g := ⟨𝟙 M.1, S.three_id M.2⟩) _ _ he))

/-- In a presentation, the 4-morphism of the scalar `z * z'` is a composite of those of the
scalars `z` and `z'`, and the 4-morphism of the scalar `1` is an identity arrow. -/
theorem isCompositeArrow_scalar_four {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D) (z z' : k) :
    ComposesTo
        (L.four (f := ⟨𝟙 M.1, S.three_id M.2⟩) (g := ⟨𝟙 M.1, S.three_id M.2⟩)
          (CenteredBimod.scalar M.1 z))
        (L.four (f := ⟨𝟙 M.1, S.three_id M.2⟩) (g := ⟨𝟙 M.1, S.three_id M.2⟩)
          (CenteredBimod.scalar M.1 z'))
        (L.four (f := ⟨𝟙 M.1, S.three_id M.2⟩) (g := ⟨𝟙 M.1, S.three_id M.2⟩)
          (CenteredBimod.scalar M.1 (z * z'))) ∧
      Equivalent
        (L.four (f := ⟨𝟙 M.1, S.three_id M.2⟩) (g := ⟨𝟙 M.1, S.three_id M.2⟩)
          (CenteredBimod.scalar M.1 1))
        (idArrow (L.three ⟨𝟙 M.1, S.three_id M.2⟩)) := by
  rw [CenteredBimod.scalar_mul, CenteredBimod.scalar_one]
  exact ⟨L.four_comp (f := ⟨𝟙 M.1, S.three_id M.2⟩) (g := ⟨𝟙 M.1, S.three_id M.2⟩)
      (h := ⟨𝟙 M.1, S.three_id M.2⟩) _ _,
    L.four_id ⟨𝟙 M.1, S.three_id M.2⟩⟩

/-- In a presentation, let `M` be a centered bimodule category of `S` with an object that is not
a zero object, and suppose that every bimodule transformation of the identity functor of `M` is
a scalar. Then every 4-endomorphism of the 3-morphism of the identity functor of `M` lies in the
path component of the 4-morphism of exactly one scalar: these 4-endomorphisms are the ground
field. -/
theorem existsUnique_scalar_isEquivalentObj_four {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D)
    {m : M.1.carrier} (hm : 𝟙 m ≠ 0)
    (hs : ∀ η : (𝟙 M.1 : M.1 ⟶ M.1) ⟶ 𝟙 M.1, ∃ z : k, η = CenteredBimod.scalar M.1 z)
    (x : (((((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).homSpace (L.one C) (L.one D)).homSpace
        (L.two M)
      (L.two M)).homSpace (L.three ⟨𝟙 M.1, S.three_id M.2⟩)
      (L.three ⟨𝟙 M.1, S.three_id M.2⟩)).Obj) :
    ∃! z : k,
      Equivalent
        (L.four (f := ⟨𝟙 M.1, S.three_id M.2⟩) (g := ⟨𝟙 M.1, S.three_id M.2⟩)
          (CenteredBimod.scalar M.1 z)) x := by
  obtain ⟨η, hη, -⟩ := existsUnique_isEquivalentObj_four L x
  obtain ⟨z, rfl⟩ := hs η
  refine ⟨z, hη, fun z' hz' => CenteredBimod.scalar_injective M.1 hm
    (L.four_injective (f := ⟨𝟙 M.1, S.three_id M.2⟩) (g := ⟨𝟙 M.1, S.three_id M.2⟩) _ _ ?_)⟩
  exact Eq.trans hz' (Eq.symm hη)

/-- In a presentation, every object of `A⟨1⟩` is equivalent to the object of a braided tensor
category of `S`, and the identity arrow of a labelled object is the 1-morphism of its regular
central algebra. -/
theorem exists_isEquivalentObj_obj_one_regular (x : (A.obj (1 : ℕ)).Obj) :
    ∃ X : S.Obj, Equivalent (L.obj X) x ∧
      Equivalent (L.one ⟨CentralAlg.regular X.1, S.one_regular X.2⟩) (idArrow (L.obj X)) := by
  obtain ⟨X, hX⟩ := L.obj_essSurj x
  exact ⟨X, hX, L.one_regular X⟩

/-- In a presentation, the identity arrows of labelled cells are labelled by the identity
cells: the identity centered bimodule category of a central algebra, the identity functor of
a centered bimodule category, and the identity transformation of a centered bimodule
functor. -/
theorem isEquivalentObj_idHom {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : S.Three M N) :
    Equivalent (L.two ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩) (idArrow (L.one C)) ∧
      Equivalent (L.three ⟨𝟙 M.1, S.three_id M.2⟩) (idArrow (L.two M)) ∧
      Equivalent (L.four (𝟙 f.1)) (idArrow (L.three f)) :=
  ⟨L.two_regular C, L.three_id M, L.four_id f⟩

/-- In a presentation, Morita equivalent braided tensor categories of `S` give equivalent
objects: if central algebras `C` from `X` to `Y` and `D` from `Y` to `X` of `S` compose, by the
relative Deligne–Kelly tensor product, to the regular central algebras of `X` and of `Y`, then
the arrows of `C` and `D` are inverse to each other in the homotopy category of `A⟨1⟩`, so that
the objects of `X` and `Y` are equivalent. No braided tensor functor between `X` and `Y` is
asked for. -/
theorem isEquivalentObj_obj_of_composite {X Y : S.Obj} {C : S.One X Y} {D : S.One Y X}
    (c : CentralAlg.Composite C.1 D.1 (CentralAlg.regular X.1))
    (c' : CentralAlg.Composite D.1 C.1 (CentralAlg.regular Y.1)) :
    Equivalent (L.obj X) (L.obj Y) := by
  obtain ⟨t, h1, h2, h3⟩ :=
    L.one_composite (E := ⟨CentralAlg.regular X.1, S.one_regular X.2⟩) c
  obtain ⟨t', h1', h2', h3'⟩ :=
    L.one_composite (E := ⟨CentralAlg.regular Y.1, S.one_regular Y.2⟩) c'
  refine ⟨Quot.mk _ (L.one C), Quot.mk _ (L.one D),
    ⟨t, Quot.sound h1, Quot.sound h2, ?_⟩, ⟨t', Quot.sound h1', Quot.sound h2', ?_⟩⟩
  · exact (Quot.sound h3).trans (Quot.sound (L.one_regular X))
  · exact (Quot.sound h3').trans (Quot.sound (L.one_regular Y))

/-- In a presentation, Morita equivalent central algebras of `S` give equivalent 1-morphisms: if
centered bimodule categories `M` from `C` to `D` and `N` from `D` to `C` of `S` compose, by the
relative Deligne–Kelly tensor product, to the identity centered bimodule categories of `C` and
of `D`, then the arrows of `M` and `N` are inverse to each other up to equivalence, so that the
1-morphisms of `C` and `D` are equivalent. -/
theorem isEquivalentObj_one_of_composite {X Y : S.Obj} {C D : S.One X Y} {M : S.Two C D}
    {N : S.Two D C} (c : CenteredBimod.Composite M.1 N.1 (CenteredBimod.regular C.1))
    (c' : CenteredBimod.Composite N.1 M.1 (CenteredBimod.regular D.1)) :
    Equivalent (L.one C) (L.one D) :=
  isEquivalentObj_of_isCompositeArrow _
    (L.two_composite (Q := ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩) c)
    (L.two_composite (Q := ⟨CenteredBimod.regular D.1, S.two_regular D.2⟩) c')
    (Quot.sound (L.two_regular C)) (Quot.sound (L.two_regular D))

/-- In a presentation, isomorphic centered bimodule functors of `S` give equivalent 3-morphisms:
the 4-morphisms of an isomorphism of bimodule transformations and of its inverse are inverse to
each other up to paths. -/
theorem isEquivalentObj_three_of_iso {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    {f g : S.Three M N} (e : f.1 ≅ g.1) :
    Equivalent (L.three f) (L.three g) := by
  have c := L.four_comp (f := f) (g := g) (h := f) e.hom e.inv
  have c' := L.four_comp (f := g) (g := f) (h := g) e.inv e.hom
  rw [e.hom_inv_id] at c
  rw [e.inv_hom_id] at c'
  exact isEquivalentObj_of_isCompositeArrow _ c c' (Quot.sound (L.four_id f))
    (Quot.sound (L.four_id g))

/-- In a presentation, equivalent centered bimodule categories of `S` give equivalent
2-morphisms: if centered bimodule functors `f` from `M` to `N` and `g` from `N` to `M` of `S`
have composites isomorphic to the identity functors, then the arrows of `f` and `g` are inverse
to each other up to equivalence, so that the 2-morphisms of `M` and `N` are equivalent. -/
theorem isEquivalentObj_two_of_iso {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    (f : S.Three M N) (g : S.Three N M) (e : f.1 ≫ g.1 ≅ 𝟙 M.1) (e' : g.1 ≫ f.1 ≅ 𝟙 N.1) :
    Equivalent (L.two M) (L.two N) :=
  isEquivalentObj_of_isCompositeArrow _ (L.three_comp f g) (L.three_comp g f)
    ((Quot.sound (isEquivalentObj_three_of_iso L (f := ⟨f.1 ≫ g.1, S.three_comp f.2 g.2⟩)
      (g := ⟨𝟙 M.1, S.three_id M.2⟩) e)).trans (Quot.sound (L.three_id M)))
    ((Quot.sound (isEquivalentObj_three_of_iso L (f := ⟨g.1 ≫ f.1, S.three_comp g.2 f.2⟩)
      (g := ⟨𝟙 N.1, S.three_id N.2⟩) e')).trans (Quot.sound (L.three_id N)))

/-- In a presentation, the labels are faithful on 3-morphisms: the 3-morphisms of two centered
bimodule functors `f` and `g` of `S` are equivalent exactly when `f` and `g` are isomorphic, by
an invertible bimodule transformation. An equivalence is given by 4-morphisms inverse to each
other up to paths; these are 4-morphisms of bimodule transformations, which compose as the
4-morphisms do and are distinguished by their path components. -/
theorem isEquivalentObj_three_iff {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    (f g : S.Three M N) :
    Equivalent (L.three f) (L.three g) ↔ Nonempty (f.1 ≅ g.1) := by
  have hX : IsCompleteNFoldSegal ((((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).homSpace (L.one C)
      (L.one D)).homSpace (L.two M) (L.two N)) :=
    isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace
      (isCompleteNFoldSegal_homSpace L.complete _ _) _ _) _ _
  constructor
  · intro h
    obtain ⟨a, b, hab, hba⟩ :=
      TensCellsSanity.exists_isCompositeArrow_of_isEquivalentObj hX h
    obtain ⟨η, hη⟩ := L.four_surjective a
    obtain ⟨θ, hθ⟩ := L.four_surjective b
    have c₁ : ComposesTo (L.four η) (L.four θ) (idArrow (L.three f)) :=
      isCompositeArrow_congr_of_isCompleteNFoldSegal hX hab (Eq.symm hη) (Eq.symm hθ) rfl
    have c₂ : ComposesTo (L.four θ) (L.four η) (idArrow (L.three g)) :=
      isCompositeArrow_congr_of_isCompleteNFoldSegal hX hba (Eq.symm hθ) (Eq.symm hη) rfl
    have e₁ : η ≫ θ = 𝟙 f.1 := L.four_injective _ _ (Eq.trans
      (isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal hX (L.four_comp η θ) c₁)
      (Eq.symm (L.four_id f)))
    have e₂ : θ ≫ η = 𝟙 g.1 := L.four_injective _ _ (Eq.trans
      (isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal hX (L.four_comp θ η) c₂)
      (Eq.symm (L.four_id g)))
    exact ⟨⟨η, θ, e₁, e₂⟩⟩
  · rintro ⟨e⟩
    exact isEquivalentObj_three_of_iso L e

/-- In a presentation, the labels are faithful on 2-morphisms: the 2-morphisms of two centered
bimodule categories `M` and `N` of `S` are equivalent exactly when `M` and `N` are equivalent
in `S`, by centered bimodule functors `f` from `M` to `N` and `g` from `N` to `M` of `S` whose
composites are isomorphic to the identity functors. -/
theorem isEquivalentObj_two_iff {X Y : S.Obj} {C D : S.One X Y} (M N : S.Two C D) :
    Equivalent (L.two M) (L.two N) ↔
      ∃ (f : S.Three M N) (g : S.Three N M),
        Nonempty (f.1 ≫ g.1 ≅ 𝟙 M.1) ∧ Nonempty (g.1 ≫ f.1 ≅ 𝟙 N.1) := by
  have hX : IsCompleteNFoldSegal (((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).homSpace (L.one C)
      (L.one D)) :=
    isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace L.complete _ _) _ _
  constructor
  · intro h
    obtain ⟨a, b, hab, hba⟩ :=
      TensCellsSanity.exists_isCompositeArrow_of_isEquivalentObj hX h
    obtain ⟨f, hf⟩ := L.three_essSurj a
    obtain ⟨g, hg⟩ := L.three_essSurj b
    have c₁ : ComposesTo (L.three f) (L.three g) (idArrow (L.two M)) :=
      isCompositeArrow_congr_of_isCompleteNFoldSegal hX hab (IsEquivalentObj.symm hf)
        (IsEquivalentObj.symm hg) (IsEquivalentObj.refl _ _)
    have c₂ : ComposesTo (L.three g) (L.three f) (idArrow (L.two N)) :=
      isCompositeArrow_congr_of_isCompleteNFoldSegal hX hba (IsEquivalentObj.symm hg)
        (IsEquivalentObj.symm hf) (IsEquivalentObj.refl _ _)
    refine ⟨f, g,
      (isEquivalentObj_three_iff L ⟨f.1 ≫ g.1, S.three_comp f.2 g.2⟩
        ⟨𝟙 M.1, S.three_id M.2⟩).1 ?_,
      (isEquivalentObj_three_iff L ⟨g.1 ≫ f.1, S.three_comp g.2 f.2⟩
        ⟨𝟙 N.1, S.three_id N.2⟩).1 ?_⟩
    · exact isEquivalentObj_trans_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX _ _)
        (isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal hX (L.three_comp f g) c₁)
        (IsEquivalentObj.symm (L.three_id M))
    · exact isEquivalentObj_trans_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX _ _)
        (isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal hX (L.three_comp g f) c₂)
        (IsEquivalentObj.symm (L.three_id N))
  · rintro ⟨f, g, ⟨e⟩, ⟨e'⟩⟩
    exact isEquivalentObj_two_of_iso L f g e e'

/-- In a presentation, the 1-morphisms of two central algebras `C` and `D` of `S` are equivalent
exactly when centered bimodule categories `M` from `C` to `D` and `N` from `D` to `C` of `S`
give arrows that are inverse to each other: they compose, in both orders, to identity
arrows. -/
theorem isEquivalentObj_one_iff {X Y : S.Obj} (C D : S.One X Y) :
    Equivalent (L.one C) (L.one D) ↔
      ∃ (M : S.Two C D) (N : S.Two D C),
        ComposesTo (L.two M) (L.two N) (idArrow (L.one C)) ∧
          ComposesTo (L.two N) (L.two M) (idArrow (L.one D)) := by
  have hX : IsCompleteNFoldSegal ((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)) :=
    isCompleteNFoldSegal_homSpace L.complete _ _
  constructor
  · intro h
    obtain ⟨a, b, hab, hba⟩ :=
      TensCellsSanity.exists_isCompositeArrow_of_isEquivalentObj hX h
    obtain ⟨M, hM⟩ := L.two_essSurj a
    obtain ⟨N, hN⟩ := L.two_essSurj b
    exact ⟨M, N,
      isCompositeArrow_congr_of_isCompleteNFoldSegal hX hab (IsEquivalentObj.symm hM)
        (IsEquivalentObj.symm hN) (IsEquivalentObj.refl _ _),
      isCompositeArrow_congr_of_isCompleteNFoldSegal hX hba (IsEquivalentObj.symm hN)
        (IsEquivalentObj.symm hM) (IsEquivalentObj.refl _ _)⟩
  · rintro ⟨M, N, c, c'⟩
    exact isEquivalentObj_of_isCompositeArrow _ c c' rfl rfl

/-- In a presentation, let `Q` be a composite of centered bimodule categories `M` from `C` to `D`
and `N` from `D` to `C` of `S`, their relative Deligne–Kelly tensor product. The arrows of `M`
and `N` compose to the identity arrow of the 1-morphism of `C` exactly when `Q` is equivalent
in `S` to the identity centered bimodule category of `C`. -/
theorem composesTo_two_idArrow_iff {X Y : S.Obj} {C D : S.One X Y} {M : S.Two C D}
    {N : S.Two D C} {Q : S.Two C C} (c : CenteredBimod.Composite M.1 N.1 Q.1) :
    ComposesTo (L.two M) (L.two N) (idArrow (L.one C)) ↔
      ∃ (f : S.Three Q ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩)
        (g : S.Three ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩ Q),
        Nonempty (f.1 ≫ g.1 ≅ 𝟙 Q.1) ∧
          Nonempty (g.1 ≫ f.1 ≅ 𝟙 (CenteredBimod.regular C.1)) := by
  have hX : IsCompleteNFoldSegal ((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)) :=
    isCompleteNFoldSegal_homSpace L.complete _ _
  have hXX := isCompleteNFoldSegal_homSpace hX (L.one C) (L.one C)
  rw [← isEquivalentObj_two_iff L Q ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩]
  constructor
  · intro h
    exact isEquivalentObj_trans_of_isCompleteNFoldSegal hXX
      (isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal hX (L.two_composite c) h)
      (IsEquivalentObj.symm (L.two_regular C))
  · intro h
    exact isCompositeArrow_congr_of_isCompleteNFoldSegal hX (L.two_composite c)
      (IsEquivalentObj.refl _ _) (IsEquivalentObj.refl _ _)
      (isEquivalentObj_trans_of_isCompleteNFoldSegal hXX h (L.two_regular C))

/-- In a presentation, the labels are faithful on 1-morphisms: if the 1-morphisms of two central
algebras `C` and `D` of `S` are equivalent, then `C` and `D` are Morita equivalent in `S`.
There are centered bimodule categories `M` from `C` to `D` and `N` from `D` to `C` of `S` such
that every composite of `M` and `N` is equivalent in `S` to the identity centered bimodule
category of `C`, and every composite of `N` and `M` to that of `D`. -/
theorem exists_two_of_isEquivalentObj_one {X Y : S.Obj} {C D : S.One X Y}
    (h : Equivalent (L.one C) (L.one D)) :
    ∃ (M : S.Two C D) (N : S.Two D C),
      (∀ Q : S.Two C C, CenteredBimod.Composite M.1 N.1 Q.1 →
        ∃ (f : S.Three Q ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩)
          (g : S.Three ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩ Q),
          Nonempty (f.1 ≫ g.1 ≅ 𝟙 Q.1) ∧
            Nonempty (g.1 ≫ f.1 ≅ 𝟙 (CenteredBimod.regular C.1))) ∧
        ∀ Q : S.Two D D, CenteredBimod.Composite N.1 M.1 Q.1 →
          ∃ (f : S.Three Q ⟨CenteredBimod.regular D.1, S.two_regular D.2⟩)
            (g : S.Three ⟨CenteredBimod.regular D.1, S.two_regular D.2⟩ Q),
            Nonempty (f.1 ≫ g.1 ≅ 𝟙 Q.1) ∧
              Nonempty (g.1 ≫ f.1 ≅ 𝟙 (CenteredBimod.regular D.1)) := by
  obtain ⟨M, N, c, c'⟩ := (isEquivalentObj_one_iff L C D).1 h
  exact ⟨M, N, fun Q q => (composesTo_two_idArrow_iff L q).1 c,
    fun Q q => (composesTo_two_idArrow_iff L q).1 c'⟩

/-- In a presentation, the objects of two braided tensor categories `X` and `Y` of `S` are
equivalent exactly when central algebras `C` from `X` to `Y` and `D` from `Y` to `X` of `S`
give arrows that are inverse to each other: they compose, in both orders, to identity
arrows. -/
theorem isEquivalentObj_obj_iff (X Y : S.Obj) :
    Equivalent (L.obj X) (L.obj Y) ↔
      ∃ (C : S.One X Y) (D : S.One Y X),
        ComposesTo (L.one C) (L.one D) (idArrow (L.obj X)) ∧
          ComposesTo (L.one D) (L.one C) (idArrow (L.obj Y)) := by
  constructor
  · intro h
    obtain ⟨a, b, hab, hba⟩ :=
      TensCellsSanity.exists_isCompositeArrow_of_isEquivalentObj L.complete h
    obtain ⟨C, hC⟩ := L.one_essSurj a
    obtain ⟨D, hD⟩ := L.one_essSurj b
    exact ⟨C, D,
      isCompositeArrow_congr_of_isCompleteNFoldSegal L.complete hab (IsEquivalentObj.symm hC)
        (IsEquivalentObj.symm hD) (IsEquivalentObj.refl _ _),
      isCompositeArrow_congr_of_isCompleteNFoldSegal L.complete hba (IsEquivalentObj.symm hD)
        (IsEquivalentObj.symm hC) (IsEquivalentObj.refl _ _)⟩
  · rintro ⟨C, D, c, c'⟩
    exact isEquivalentObj_of_isCompositeArrow _ c c' rfl rfl

/-- In a presentation, let `E` be a composite of central algebras `C` from `X` to `Y` and `D`
from `Y` to `X` of `S`, their relative Deligne–Kelly tensor product. The arrows of `C` and `D`
compose to the identity arrow of the object of `X` exactly when the 1-morphism of `E` is
equivalent to the 1-morphism of the regular central algebra of `X`. -/
theorem composesTo_one_idArrow_iff {X Y : S.Obj} {C : S.One X Y} {D : S.One Y X}
    {E : S.One X X} (c : CentralAlg.Composite C.1 D.1 E.1) :
    ComposesTo (L.one C) (L.one D) (idArrow (L.obj X)) ↔
      Equivalent (L.one E) (L.one ⟨CentralAlg.regular X.1, S.one_regular X.2⟩) := by
  have hXX := isCompleteNFoldSegal_homSpace L.complete (L.obj X) (L.obj X)
  constructor
  · intro h
    exact isEquivalentObj_trans_of_isCompleteNFoldSegal hXX
      (isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal L.complete
        (L.one_composite c) h)
      (IsEquivalentObj.symm (L.one_regular X))
  · intro h
    exact isCompositeArrow_congr_of_isCompleteNFoldSegal L.complete (L.one_composite c)
      (IsEquivalentObj.refl _ _) (IsEquivalentObj.refl _ _)
      (isEquivalentObj_trans_of_isCompleteNFoldSegal hXX h (L.one_regular X))

/-- In a presentation, the labels are faithful on objects: if the objects of two braided tensor
categories `X` and `Y` of `S` are equivalent, then `X` and `Y` are Morita equivalent in `S`.
There are central algebras `C` from `X` to `Y` and `D` from `Y` to `X` of `S` such that every
composite of `C` and `D` has its 1-morphism equivalent to that of the regular central algebra
of `X`, and every composite of `D` and `C` to that of `Y`; by
`PrTensor.BrTensPresentation.exists_two_of_isEquivalentObj_one` these composites are Morita
equivalent in `S` to the regular central algebras. -/
theorem exists_one_of_isEquivalentObj_obj {X Y : S.Obj} (h : Equivalent (L.obj X) (L.obj Y)) :
    ∃ (C : S.One X Y) (D : S.One Y X),
      (∀ E : S.One X X, CentralAlg.Composite C.1 D.1 E.1 →
        Equivalent (L.one E) (L.one ⟨CentralAlg.regular X.1, S.one_regular X.2⟩)) ∧
        ∀ E : S.One Y Y, CentralAlg.Composite D.1 C.1 E.1 →
          Equivalent (L.one E) (L.one ⟨CentralAlg.regular Y.1, S.one_regular Y.2⟩) := by
  obtain ⟨C, D, c, c'⟩ := (isEquivalentObj_obj_iff L X Y).1 h
  exact ⟨C, D, fun E e => (composesTo_one_idArrow_iff L e).1 c,
    fun E e => (composesTo_one_idArrow_iff L e).1 c'⟩

/-- In a presentation, the braided tensor category `Y` of `S` that essential surjectivity on
objects chooses for the object of `X` is Morita equivalent to `X` in `S`: central algebras of
`S` between the two give arrows that compose, in both orders, to identity arrows. -/
theorem exists_composesTo_obj_essSurj_choose (X Y : S.Obj)
    (hY : Y = (L.obj_essSurj (L.obj X)).choose) :
    ∃ (C : S.One Y X) (D : S.One X Y),
      ComposesTo (L.one C) (L.one D) (idArrow (L.obj Y)) ∧
        ComposesTo (L.one D) (L.one C) (idArrow (L.obj X)) := by
  subst hY
  exact (isEquivalentObj_obj_iff L _ X).1 (L.obj_essSurj (L.obj X)).choose_spec

/-- In a presentation, composition of 1-morphisms is the relative Deligne–Kelly tensor product and
nothing else: for a composite `E` of central algebras `C` and `D` of `S`, an arrow of `A⟨1⟩` is a
composite of the arrows of `C` and `D` exactly when it is equivalent to the arrow of `E`. -/
theorem composesTo_one_iff_isEquivalentObj {X Y Z : S.Obj} {C : S.One X Y} {D : S.One Y Z}
    {E : S.One X Z} (c : CentralAlg.Composite C.1 D.1 E.1)
    (x : ((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Z)).Obj) :
    ComposesTo (L.one C) (L.one D) x ↔ Equivalent (L.one E) x :=
  ⟨fun h => isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal L.complete
      (L.one_composite c) h,
    fun h => isCompositeArrow_congr_of_isCompleteNFoldSegal L.complete (L.one_composite c)
      (IsEquivalentObj.refl _ _) (IsEquivalentObj.refl _ _) h⟩

/-- In a presentation, composition of 2-morphisms along a 1-morphism is the relative
Deligne–Kelly tensor product and nothing else: for a composite `Q` of centered bimodule
categories `M` and `N` of `S`, an arrow is a composite of the arrows of `M` and `N` exactly
when it is equivalent to the arrow of `Q`. -/
theorem composesTo_two_iff_isEquivalentObj {X Y : S.Obj} {C D E : S.One X Y} {M : S.Two C D}
    {N : S.Two D E} {Q : S.Two C E} (c : CenteredBimod.Composite M.1 N.1 Q.1)
    (x : (((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).homSpace (L.one C) (L.one E)).Obj) :
    ComposesTo (L.two M) (L.two N) x ↔ Equivalent (L.two Q) x := by
  have hX : IsCompleteNFoldSegal ((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)) :=
    isCompleteNFoldSegal_homSpace L.complete _ _
  exact ⟨fun h => isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal hX
      (L.two_composite c) h,
    fun h => isCompositeArrow_congr_of_isCompleteNFoldSegal hX (L.two_composite c)
      (IsEquivalentObj.refl _ _) (IsEquivalentObj.refl _ _) h⟩

/-- In a presentation, composition of 3-morphisms is composition of functors and nothing else:
the 3-morphism of a centered bimodule functor `h` of `S` is a composite of the 3-morphisms of
`f` and `g` exactly when `h` is isomorphic to the composite functor `f ≫ g`. -/
theorem composesTo_three_iff_nonempty_iso {X Y : S.Obj} {C D : S.One X Y} {M N Q : S.Two C D}
    (f : S.Three M N) (g : S.Three N Q) (h : S.Three M Q) :
    ComposesTo (L.three f) (L.three g) (L.three h) ↔ Nonempty (f.1 ≫ g.1 ≅ h.1) := by
  have hX : IsCompleteNFoldSegal (((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).homSpace (L.one C)
      (L.one D)) :=
    isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace L.complete _ _) _ _
  rw [← isEquivalentObj_three_iff L ⟨f.1 ≫ g.1, S.three_comp f.2 g.2⟩ h]
  exact ⟨fun c => isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal hX
      (L.three_comp f g) c,
    fun e => isCompositeArrow_congr_of_isCompleteNFoldSegal hX (L.three_comp f g)
      (IsEquivalentObj.refl _ _) (IsEquivalentObj.refl _ _) e⟩

/-- In a presentation, composition of 4-morphisms is composition of bimodule transformations and
nothing else: the 4-morphism of `ζ` is a composite of the 4-morphisms of `η` and `θ` exactly
when `ζ` is the composite `η ≫ θ`. -/
theorem composesTo_four_iff_eq {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    {f g h : S.Three M N} (η : f.1 ⟶ g.1) (θ : g.1 ⟶ h.1) (ζ : f.1 ⟶ h.1) :
    ComposesTo (L.four η) (L.four θ) (L.four ζ) ↔ η ≫ θ = ζ := by
  have hX : IsCompleteNFoldSegal ((((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).homSpace (L.one C)
      (L.one D)).homSpace (L.two M) (L.two N)) :=
    isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace
      (isCompleteNFoldSegal_homSpace L.complete _ _) _ _) _ _
  constructor
  · intro c
    exact L.four_injective _ _
      (isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal hX (L.four_comp η θ) c)
  · rintro rfl
    exact L.four_comp η θ

/-- In a presentation, two objects are equivalent exactly when they lie in the same path
component of the space of objects: the labelled space is complete. -/
theorem isEquivalentObj_iff_π₀_mk_eq (L : BrTensPresentation S A) (x y : (A.obj (1 : ℕ)).Obj) :
    Equivalent x y ↔ SSet.π₀.mk x = SSet.π₀.mk y :=
  isEquivalentObj_iff_of_isCompleteNFoldSegal L.complete x y

/-- In a presentation, the composite that the Segal condition provides for the 1-morphisms of
two composable central algebras of `S` is equivalent to the 1-morphism of a central algebra of
`S`. -/
theorem exists_isEquivalentObj_one_composite_choose {X Y Z : S.Obj} (C : S.One X Y)
    (D : S.One Y Z) :
    ∃ E : S.One X Z,
      Equivalent (L.one E)
        (exists_isCompositeArrow_of_isCompleteNFoldSegal L.complete (L.one C)
          (L.one D)).choose :=
  L.one_essSurj _

/-- In a presentation, the 1-morphisms of any two composable central algebras of `S` have a
composite that is the 1-morphism of a central algebra of `S`. -/
theorem exists_isCompositeArrow_one {X Y Z : S.Obj} (C : S.One X Y) (D : S.One Y Z) :
    ∃ E : S.One X Z, ComposesTo (L.one C) (L.one D) (L.one E) := by
  obtain ⟨E, hE⟩ := L.exists_isEquivalentObj_one_composite_choose C D
  obtain ⟨t, h1, h2, h3⟩ := (exists_isCompositeArrow_of_isCompleteNFoldSegal L.complete
    (L.one C) (L.one D)).choose_spec
  exact ⟨E, t, h1, h2, isEquivalentObj_trans_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace L.complete _ _) h3 hE.symm⟩

open MixedLemmas.PrTensor.CentralAlg (flip nonempty_composite_of_flip) in
/-- In a presentation, composition of 1-morphisms is well defined, for either Drinfeld centre. For
that of Definition 2.33 of Brochier, Jordan and Snyder, `C` is a `Y`–`X`-central algebra and `D` a
`Z`–`Y`-central algebra (`flip`), and a composite `E'` of `D` and `C`, as on their p. 37, gives a
1-morphism equivalent to that of a composite `E` of `C` and `D`. -/
theorem isEquivalentObj_one_of_composite_of_composite {X Y Z : S.Obj} {C : S.One X Y}
    {D : S.One Y Z} {E E' : S.One X Z} (c : CentralAlg.Composite C.1 D.1 E.1)
    (c' : CentralAlg.Composite (flip D.1) (flip C.1) (flip E'.1)) :
    Equivalent (L.one E) (L.one E') :=
  (nonempty_composite_of_flip c').elim fun c' =>
    isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal L.complete (L.one_composite c)
      (L.one_composite c')

/-- In a presentation, composition of 2-morphisms is well defined: two relative Deligne–Kelly
tensor products of the same two centered bimodule categories of `S` give equivalent 2-morphisms.
-/
theorem isEquivalentObj_two_of_composite_of_composite {X Y : S.Obj} {C D E : S.One X Y}
    {M : S.Two C D} {N : S.Two D E} {Q Q' : S.Two C E} (c : CenteredBimod.Composite M.1 N.1 Q.1)
    (c' : CenteredBimod.Composite M.1 N.1 Q'.1) :
    Equivalent (L.two Q) (L.two Q') :=
  isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace L.complete _ _) (L.two_composite c) (L.two_composite c')

/-- In a presentation, the regular central algebra is a unit for composition, up to equivalence:
a relative Deligne–Kelly tensor product of the regular central algebra of an object with a
central algebra `C` of `S`, on either side, gives a 1-morphism equivalent to that of `C`. -/
theorem isEquivalentObj_one_of_composite_regular {X Y : S.Obj} {C E E' : S.One X Y}
    (c : CentralAlg.Composite (CentralAlg.regular X.1) C.1 E.1)
    (c' : CentralAlg.Composite C.1 (CentralAlg.regular Y.1) E'.1) :
    Equivalent (L.one E) (L.one C) ∧ Equivalent (L.one E') (L.one C) := by
  have u := isCompositeArrow_idHom_of_isCompleteNFoldSegal L.complete (L.one C)
  have r := IsEquivalentObj.refl ((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)) (L.one C)
  exact ⟨isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal L.complete
      (L.one_composite (C := ⟨CentralAlg.regular X.1, S.one_regular X.2⟩) c)
      (isCompositeArrow_congr_of_isCompleteNFoldSegal L.complete u.1 (L.one_regular X).symm r r),
    isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal L.complete
      (L.one_composite (D := ⟨CentralAlg.regular Y.1, S.one_regular Y.2⟩) c')
      (isCompositeArrow_congr_of_isCompleteNFoldSegal L.complete u.2 r (L.one_regular Y).symm
        r)⟩

/-- In a presentation, an identity centered bimodule category is a unit for composition, up to
equivalence: a relative Deligne–Kelly tensor product of the identity centered bimodule category
of `C` with a centered bimodule category `M` from `C` to `D` of `S` gives a 2-morphism
equivalent to that of `M`. -/
theorem isEquivalentObj_two_of_composite_regular {X Y : S.Obj} {C D : S.One X Y} {M Q : S.Two C D}
    (c : CenteredBimod.Composite (CenteredBimod.regular C.1) M.1 Q.1) :
    Equivalent (L.two Q) (L.two M) := by
  have hc := isCompleteNFoldSegal_homSpace L.complete (L.obj X) (L.obj Y)
  have u := isCompositeArrow_idHom_of_isCompleteNFoldSegal hc (L.two M)
  have r := IsEquivalentObj.refl (((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).homSpace
    (L.one C) (L.one D)) (L.two M)
  exact isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal hc
    (L.two_composite (M := ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩) c)
    (isCompositeArrow_congr_of_isCompleteNFoldSegal hc u.1 (L.two_regular C).symm r r)

/-- In a presentation, whiskering bimodule transformations on the right by a centered bimodule
functor `g` of `S` is whiskering in `A⟨1⟩`: the 3-morphisms of the functors `f ≫ g`, with the
4-morphisms of the whiskered transformations `η ▷ g`, correspond naturally to the composites of
the 3-morphisms of the functors `f`, with the 4-morphisms of the transformations `η`, and the
3-morphism of `g`, with the 4-morphism of its identity transformation. -/
theorem isNaturalSpan_four_whiskerRight {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D)
    {N Q : S.Two C D} (g : S.Three N Q) :
    IsNaturalCompSpan (T := S.Three M N) (S := fun f f' => f.1 ⟶ f'.1)
      (fun f => (L.three f, L.three g, L.three ⟨f.1 ≫ g.1, S.three_comp f.2 g.2⟩))
      (fun η => (L.four η, L.four (𝟙 g.1), L.four (Bicategory.whiskerRight η g.1))) := by
  have h := TensCellsSanity.isNaturalSpan_comap (L.three_hcomp M N Q)
    (T' := S.Three M N) (S' := fun f f' => f.1 ⟶ f'.1) (fun f => (f, g))
    (fun η => (η, 𝟙 g.1))
  have e : ∀ {f f' : S.Three M N} (η : f.1 ⟶ f'.1),
      Bicategory.whiskerRight η g.1 ≫ Bicategory.whiskerLeft f'.1 (𝟙 g.1) =
        Bicategory.whiskerRight η g.1 := fun η => by
    rw [Bicategory.whiskerLeft_id, Category.comp_id]
  simp only [e] at h
  exact h

/-- In a presentation, whiskering bimodule transformations on the left by a centered bimodule
functor `f` of `S` is whiskering in `A⟨1⟩`: the 4-morphisms of the transformations `f ◁ θ`
correspond naturally to the composites of the 4-morphism of the identity transformation of `f` and
of those of the `θ`. -/
theorem isNaturalSpan_four_whiskerLeft {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    (f : S.Three M N) (Q : S.Two C D) :
    IsNaturalCompSpan (T := S.Three N Q) (S := fun g g' => g.1 ⟶ g'.1)
      (fun g => (L.three f, L.three g, L.three ⟨f.1 ≫ g.1, S.three_comp f.2 g.2⟩))
      (fun θ => (L.four (𝟙 f.1), L.four θ, L.four (Bicategory.whiskerLeft f.1 θ))) := by
  have h := TensCellsSanity.isNaturalSpan_comap (L.three_hcomp M N Q) (T' := S.Three N Q)
    (S' := fun g g' => g.1 ⟶ g'.1) (fun g => (f, g)) (fun θ => (𝟙 f.1, θ))
  have e : ∀ {g g' : S.Three N Q} (θ : g.1 ⟶ g'.1),
      Bicategory.whiskerRight (𝟙 f.1) g.1 ≫ Bicategory.whiskerLeft f.1 θ =
        Bicategory.whiskerLeft f.1 θ := fun θ => by
    rw [Bicategory.id_whiskerRight, Category.id_comp]
  simp only [e] at h
  exact h

/-- In a presentation, composition along an object is bilinear: for a horizontal composite `Q` of
the centered bimodule categories `M` and `N` of `S`, the 4-morphism of the scalar `z * z'` on `Q` is
the composite along the object of those of `z` on `M` and `z'` on `N`, naturally in the two
scalars. -/
theorem isNaturalSpan_four_scalar_object {X Y Z : S.Obj} {C₁ D₁ : S.One X Y} {C₂ D₂ : S.One Y Z}
    {CC DD : S.One X Z} {cC : CentralAlg.Composite C₁.1 C₂.1 CC.1}
    {cD : CentralAlg.Composite D₁.1 D₂.1 DD.1} {M : S.Two C₁ D₁} {N : S.Two C₂ D₂}
    {Q : S.Two CC DD} (c : CenteredBimod.HComposite M.1 N.1 cC cD Q.1) :
    IsNaturalSpan
      ((curryMap ((curryMap ((A.obj (1 : ℕ)).compFirst
        (L.obj X) (L.obj Y) (L.obj Z))).app (op ⦋1⦌))).app (op ⦋1⦌))
      ((curryMap ((curryMap ((A.obj (1 : ℕ)).compSecond
        (L.obj X) (L.obj Y) (L.obj Z))).app (op ⦋1⦌))).app (op ⦋1⦌))
      ((curryMap ((curryMap ((A.obj (1 : ℕ)).compComposite
        (L.obj X) (L.obj Y) (L.obj Z))).app (op ⦋1⦌))).app (op ⦋1⦌))
      (T := Unit) (S := fun _ _ => k × k)
      (fun _ =>
        (objMap (arrowsOver (homSpaceArrow _ (L.one C₁) (L.one D₁)) (L.two M) (L.two M))
            (L.three ⟨𝟙 M.1, S.three_id M.2⟩),
          objMap (arrowsOver (homSpaceArrow _ (L.one C₂) (L.one D₂)) (L.two N) (L.two N))
            (L.three ⟨𝟙 N.1, S.three_id N.2⟩),
          objMap (arrowsOver (homSpaceArrow _ (L.one CC) (L.one DD)) (L.two Q) (L.two Q))
            (L.three ⟨𝟙 Q.1, S.three_id Q.2⟩)))
      (fun z =>
        (objMap (homSpaceMap (arrowsOver (homSpaceArrow _ (L.one C₁) (L.one D₁)) (L.two M)
            (L.two M)) _ _) (L.four (f := ⟨𝟙 M.1, S.three_id M.2⟩)
              (g := ⟨𝟙 M.1, S.three_id M.2⟩) (CenteredBimod.scalar M.1 z.1)),
          objMap (homSpaceMap (arrowsOver (homSpaceArrow _ (L.one C₂) (L.one D₂)) (L.two N)
            (L.two N)) _ _) (L.four (f := ⟨𝟙 N.1, S.three_id N.2⟩)
              (g := ⟨𝟙 N.1, S.three_id N.2⟩) (CenteredBimod.scalar N.1 z.2)),
          objMap (homSpaceMap (arrowsOver (homSpaceArrow _ (L.one CC) (L.one DD)) (L.two Q)
            (L.two Q)) _ _) (L.four (f := ⟨𝟙 Q.1, S.three_id Q.2⟩)
              (g := ⟨𝟙 Q.1, S.three_id Q.2⟩) (CenteredBimod.scalar Q.1 (z.1 * z.2))))) := by
  let e : ULift.{u + 1} (k × k) →* k × k :=
    (MulEquiv.ulift : ULift.{u + 1} (k × k) ≃* k × k).toMonoidHom
  have h := L.four_hcomposite (fun _ => S.three_id M.2) (fun _ => S.three_id N.2)
    (fun _ => S.three_id Q.2) ((CenteredBimod.isHInducedDiagram_scalarDiagram c
      ((MonoidHom.fst k k).comp e) ((MonoidHom.snd k k).comp e)).comp_functor
        (ULift.downFunctor : ULift.{u + 1} (SingleObj (ULift.{u + 1} (k × k))) ⥤ _))
  exact TensCellsSanity.isNaturalSpan_comap h (fun _ => ULift.up (SingleObj.star _))
    (fun z => ULift.up z)

/-- In a presentation, composition along a 1-morphism is bilinear: for a composite `Q` of the
centered bimodule categories `M` and `N` of `S`, the 4-morphism of the scalar `z * z'` on `Q` is the
composite along the 1-morphism of those of `z` on `M` and `z'` on `N`, naturally in the two
scalars. -/
theorem isNaturalSpan_four_scalar_one {X Y : S.Obj} {C D E : S.One X Y} {M : S.Two C D}
    {N : S.Two D E} {Q : S.Two C E} (c : CenteredBimod.Composite M.1 N.1 Q.1) :
    IsNaturalSpan
      ((curryMap (((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).compFirst (L.one C) (L.one D)
        (L.one E))).app (op ⦋1⦌))
      ((curryMap (((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).compSecond (L.one C) (L.one D)
        (L.one E))).app (op ⦋1⦌))
      ((curryMap (((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).compComposite (L.one C) (L.one D)
        (L.one E))).app (op ⦋1⦌))
      (T := Unit) (S := fun _ _ => k × k)
      (fun _ => (objMap (homSpaceArrow _ (L.two M) (L.two M)) (L.three ⟨𝟙 M.1, S.three_id M.2⟩),
        objMap (homSpaceArrow _ (L.two N) (L.two N)) (L.three ⟨𝟙 N.1, S.three_id N.2⟩),
        objMap (homSpaceArrow _ (L.two Q) (L.two Q)) (L.three ⟨𝟙 Q.1, S.three_id Q.2⟩)))
      (fun z =>
        (objMap (homSpaceMap (homSpaceArrow _ (L.two M) (L.two M)) _ _)
            (L.four (f := ⟨𝟙 M.1, S.three_id M.2⟩) (g := ⟨𝟙 M.1, S.three_id M.2⟩)
              (CenteredBimod.scalar M.1 z.1)),
          objMap (homSpaceMap (homSpaceArrow _ (L.two N) (L.two N)) _ _)
            (L.four (f := ⟨𝟙 N.1, S.three_id N.2⟩) (g := ⟨𝟙 N.1, S.three_id N.2⟩)
              (CenteredBimod.scalar N.1 z.2)),
          objMap (homSpaceMap (homSpaceArrow _ (L.two Q) (L.two Q)) _ _)
            (L.four (f := ⟨𝟙 Q.1, S.three_id Q.2⟩) (g := ⟨𝟙 Q.1, S.three_id Q.2⟩)
              (CenteredBimod.scalar Q.1 (z.1 * z.2))))) := by
  let e : ULift.{u + 1} (k × k) →* k × k :=
    (MulEquiv.ulift : ULift.{u + 1} (k × k) ≃* k × k).toMonoidHom
  let K : ULift.{u + 1} (SingleObj (ULift.{u + 1} (k × k))) ⥤ SingleObj (ULift.{u + 1} (k × k)) :=
    ULift.downFunctor
  have h := L.four_composite (c := c) (c' := c)
    (Φ₁ := K ⋙ CenteredBimod.scalarDiagram M.1 ((MonoidHom.fst k k).comp e))
    (Φ₂ := K ⋙ CenteredBimod.scalarDiagram N.1 ((MonoidHom.snd k k).comp e))
    (Φ₃ := K ⋙ CenteredBimod.scalarDiagram Q.1
      ((MonoidHom.fst k k).comp e * (MonoidHom.snd k k).comp e))
    (fun _ => S.three_id M.2) (fun _ => S.three_id N.2) (fun _ => S.three_id Q.2)
    ((c.toComposite.isInducedDiagram_scalarDiagram ((MonoidHom.fst k k).comp e)
      ((MonoidHom.snd k k).comp e)).comp_functor K)
  exact TensCellsSanity.isNaturalSpan_comap h (fun _ => ULift.up (SingleObj.star _))
    (fun z => ULift.up z)

/-- In a presentation, central algebras for the centre of Definition 2.33 of Brochier, Jordan and
Snyder, with half-braidings `c ⊗ z ≅ z ⊗ c`, label the same 1-morphisms: every 1-morphism from the
object of `X` to that of `Y` is equivalent to that of the multiplication opposite of such a central
algebra. -/
theorem exists_isEquivalentObj_one_mulOpposite {X Y : S.Obj}
    (x : ((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).Obj) :
    ∃ (R : FurtherNotions.RightCentre.CentralAlgebra X.1 Y.1) (hR : S.one R.mulOpposite),
      Equivalent (L.one ⟨R.mulOpposite, hR⟩) x := by
  obtain ⟨⟨C, hC⟩, h⟩ := L.one_essSurj x
  obtain ⟨R, rfl⟩ := FurtherNotions.RightCentre.CentralAlgebra.equivCentralAlg.surjective C
  exact ⟨R, hC, h⟩

/-! ### The monoidal structure -/

/-- In a presentation, the unit objects are exactly the objects equivalent to the object of the
category of vector spaces. -/
theorem isUnitObj_iff (x : (A.obj (1 : ℕ)).Obj) :
    IsUnitObj A x ↔ Equivalent (L.obj ⟨BrTensCat.vect k, S.obj_vect⟩) x :=
  ⟨isEquivalentObj_of_isUnitObj L.symmetricMonoidal L.complete L.obj_vect, fun h =>
    ⟨L.symmetricMonoidal, _,
      isEquivalentObj_trans_of_isCompleteNFoldSegal L.complete L.obj_vect.2.choose_spec h⟩⟩

/-- In a presentation, the object of the category of vector spaces is a unit for the monoidal
product of every object, on either side. -/
theorem isTensorObj_obj_vect (x : (A.obj (1 : ℕ)).Obj) :
    IsTensorObj A (L.obj ⟨BrTensCat.vect k, S.obj_vect⟩) x x ∧
      IsTensorObj A x (L.obj ⟨BrTensCat.vect k, S.obj_vect⟩) x :=
  isTensorObj_of_isUnitObj L.symmetricMonoidal L.complete L.obj_vect x

/-- In a presentation, the monoidal product of objects is the Deligne–Kelly product and nothing
else: for a Deligne–Kelly product `P` of `X` and `Y` in `S`, an object is a monoidal product of the
objects of `X` and `Y` exactly when it is equivalent to the object of `P`. -/
theorem isTensorObj_obj_iff {X Y P : S.Obj} (T : BrTensCat.Product X.1 Y.1 P.1)
    (x : (A.obj (1 : ℕ)).Obj) :
    IsTensorObj A (L.obj X) (L.obj Y) x ↔ Equivalent (L.obj P) x := by
  obtain ⟨p, h₁, h₂, h₃⟩ := L.obj_product T
  exact ⟨isEquivalentObj_of_isTensorObj L.symmetricMonoidal L.complete (L.obj_product T), fun h =>
    ⟨p, h₁, h₂, isEquivalentObj_trans_of_isCompleteNFoldSegal L.complete h₃ h⟩⟩

/-- In a presentation, the monoidal product of objects is symmetric: two Deligne–Kelly products of
the same two braided tensor categories of `S`, in the same order or in the two orders, give
equivalent objects. -/
theorem isEquivalentObj_obj_of_product {X Y P P' P'' : S.Obj} (T : BrTensCat.Product X.1 Y.1 P.1)
    (T' : BrTensCat.Product X.1 Y.1 P'.1) (T'' : BrTensCat.Product Y.1 X.1 P''.1) :
    Equivalent (L.obj P) (L.obj P') ∧ Equivalent (L.obj P) (L.obj P'') :=
  ⟨(isTensorObj_obj_iff L T _).1 (L.obj_product T'),
    (isTensorObj_obj_iff L T _).1 (L.obj_product T'').symm⟩

/-- In a presentation, a Deligne–Kelly product of `X` with the category of vector spaces gives an
object equivalent to that of `X`. -/
theorem isEquivalentObj_obj_of_product_vect {X P : S.Obj}
    (T : BrTensCat.Product (BrTensCat.vect k) X.1 P.1) : Equivalent (L.obj P) (L.obj X) :=
  (isTensorObj_obj_iff L (X := ⟨_, S.obj_vect⟩) T _).1 (isTensorObj_obj_vect L _).1

/-- In a presentation, the objects of any two braided tensor categories of `S` have a monoidal
product that is the object of one of `S`. -/
theorem exists_isTensorObj_obj (X Y : S.Obj) :
    ∃ P : S.Obj, IsTensorObj A (L.obj X) (L.obj Y) (L.obj P) := by
  have := L.complete.2.1 (zeroIndex 4)
  obtain ⟨z, p, h₁, h₂, h₃⟩ :=
    exists_isTensorObj_of_isSymmetricMonoidal L.symmetricMonoidal (L.obj X) (L.obj Y)
  obtain ⟨P, hP⟩ := L.obj_essSurj z
  exact ⟨P, p, h₁, h₂, isEquivalentObj_trans_of_isCompleteNFoldSegal L.complete h₃ hP.symm⟩

/-- In a presentation, the regular central algebra of a Deligne–Kelly product is a monoidal product
of the regular central algebras of the factors: the monoidal product of identity 1-morphisms is an
identity. -/
theorem isTensorObj_one_regular {X Y P : S.Obj} (T : BrTensCat.Product X.1 Y.1 P.1) :
    IsTensorObj (A ⋙ arrowsFunctor 3) (L.oneCell ⟨CentralAlg.regular X.1, S.one_regular X.2⟩)
      (L.oneCell ⟨CentralAlg.regular Y.1, S.one_regular Y.2⟩)
      (L.oneCell ⟨CentralAlg.regular P.1, S.one_regular P.2⟩) :=
  L.one_product (CentralAlg.Product.regular T)

/-- In a presentation, the identity centered bimodule category of a Deligne–Kelly product `E` of the
central algebras `C` and `C'` gives a monoidal product of the 2-morphisms of those of `C` and
`C'`. -/
theorem isTensorObj_two_regular {X Y X' Y' XX YY : S.Obj} {C : S.One X Y} {C' : S.One X' Y'}
    {PX : BrTensCat.Product X.1 X'.1 XX.1} {PY : BrTensCat.Product Y.1 Y'.1 YY.1}
    {E : S.One XX YY} (PC : CentralAlg.Product C.1 C'.1 PX PY E.1) :
    IsTensorObj (A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2)
      (L.twoCell ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩)
      (L.twoCell ⟨CenteredBimod.regular C'.1, S.two_regular C'.2⟩)
      (L.twoCell ⟨CenteredBimod.regular E.1, S.two_regular E.2⟩) :=
  L.two_product (CenteredBimod.Product.regular PC)

section Bimodules

variable {X Y X' Y' XX YY : S.Obj} {C D : S.One X Y} {C' D' : S.One X' Y'} {CC DD : S.One XX YY}
  {PX : BrTensCat.Product X.1 X'.1 XX.1} {PY : BrTensCat.Product Y.1 Y'.1 YY.1}
  {PC : CentralAlg.Product C.1 C'.1 PX PY CC.1} {PD : CentralAlg.Product D.1 D'.1 PX PY DD.1}
  {M : S.Two C D} {M' : S.Two C' D'} {Q : S.Two CC DD}

/-- In a presentation, the identity functor of a Deligne–Kelly product `Q` of the centered bimodule
categories `M` and `M'` gives a monoidal product of the 3-morphisms of their identity functors. -/
theorem isTensorObj_three_id (E : CenteredBimod.Product M.1 M'.1 PC PD Q.1) :
    IsTensorObj (A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
      (L.threeCell ⟨𝟙 M.1, S.three_id M.2⟩) (L.threeCell ⟨𝟙 M'.1, S.three_id M'.2⟩)
      (L.threeCell ⟨𝟙 Q.1, S.three_id Q.2⟩) :=
  L.three_product E E (BimodCatB.isProductFunctor_id E.toExternalProduct)

/-- In a presentation, the scalar 4-endomorphisms `a` and `b` of the identity functors of the
centered bimodule categories `M` and `M'` have the scalar `a * b` on a Deligne–Kelly product `Q` as
their monoidal product, naturally in the scalars. -/
theorem isSymmetricTensorFamily_four_scalar (E : CenteredBimod.Product M.1 M'.1 PC PD Q.1) :
    IsSymmetricTensorFamily (A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
      (T := PUnit.{1}) (S := fun _ _ => k × k) (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (fun _ => L.threeCell ⟨𝟙 M.1, S.three_id M.2⟩)
      (fun _ => L.threeCell ⟨𝟙 M'.1, S.three_id M'.2⟩)
      (fun _ => L.threeCell ⟨𝟙 Q.1, S.three_id Q.2⟩)
      (fun s => objMap (homSpaceMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _)
        _ _) _ _) _ _) (L.four (f := ⟨𝟙 M.1, S.three_id M.2⟩) (g := ⟨𝟙 M.1, S.three_id M.2⟩)
          (CenteredBimod.scalar M.1 s.1)))
      (fun s => objMap (homSpaceMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _)
        _ _) _ _) _ _) (L.four (f := ⟨𝟙 M'.1, S.three_id M'.2⟩) (g := ⟨𝟙 M'.1, S.three_id M'.2⟩)
          (CenteredBimod.scalar M'.1 s.2)))
      (fun s => objMap (homSpaceMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _)
        _ _) _ _) _ _) (L.four (f := ⟨𝟙 Q.1, S.three_id Q.2⟩) (g := ⟨𝟙 Q.1, S.three_id Q.2⟩)
          (CenteredBimod.scalar Q.1 (s.1 * s.2))))
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim) :=
  isSymmetricTensorFamily_comap (L.matchesProduct.2.2.2 E E) (S' := fun _ _ => k × k)
    (fun _ => ⟨(⟨𝟙 M.1, S.three_id M.2⟩, ⟨𝟙 M'.1, S.three_id M'.2⟩, ⟨𝟙 Q.1, S.three_id Q.2⟩), _,
      BimodCatB.isProductVia_id E.toExternalProduct⟩)
    (fun s => ⟨(CenteredBimod.scalar M.1 s.1, CenteredBimod.scalar M'.1 s.2,
      CenteredBimod.scalar Q.1 (s.1 * s.2)),
      BimodCatB.isProductTransformation_scalar E.toExternalProduct s.1 s.2⟩)

end Bimodules

/-! ### Symmetry -/

/-- In a presentation, the symmetry of `A` is the exchange of the factors: for a Deligne–Kelly
product `P` of `X` and `Y` and a flip of it, witnesses `p` and `p'` over `⟨2⟩` of the two products
are joined by a morphism from the exchange of `p` to `p'` that lies over the identities of the
objects of `Y`, `X` and `P`. -/
theorem exists_exchange_of_isFlip {X Y P : S.Obj} {T : BrTensCat.Product X.1 Y.1 P.1}
    {T' : BrTensCat.Product Y.1 X.1 P.1} (h : IsFlip T.functor T'.functor) :
    ∃ (p p' : hoCat (A.obj (2 : ℕ)))
      (a : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj p ≅ hoCat.mk (L.obj X))
      (b : (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj p ≅ hoCat.mk (L.obj Y))
      (c : (hoCat.map (A.map foldMorphism)).obj p ≅ hoCat.mk (L.obj P))
      (a' : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj p' ≅ hoCat.mk (L.obj Y))
      (b' : (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj p' ≅ hoCat.mk (L.obj X))
      (c' : (hoCat.map (A.map foldMorphism)).obj p' ≅ hoCat.mk (L.obj P))
      (e : (hoCat.map (A.map swapMorphism)).obj p ⟶ p'),
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).map e ≫ a'.hom =
          eqToHom (hoCat_map_swapMorphism_segalMorphism_zero A p) ≫ b.hom ∧
        (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).map e ≫ b'.hom =
          eqToHom (hoCat_map_swapMorphism_segalMorphism_one A p) ≫ a.hom ∧
        (hoCat.map (A.map foldMorphism)).map e ≫ c'.hom =
          eqToHom (hoCat_map_swapMorphism_foldMorphism A p) ≫ c.hom := by
  obtain ⟨-, t, a, b, c, -, hβ⟩ := L.matchesProduct.1
  obtain ⟨e, h₁, h₂, h₃⟩ := hβ ⟨(X, Y, P), T, T', ⟨h⟩⟩
  have hi : ∀ {x : hoCat (A.obj (1 : ℕ))} {z : (A.obj (1 : ℕ)).Obj} (f : x ⟶ hoCat.mk z),
      f ≫ hoCat.homMk ((A.obj (1 : ℕ)).idHom z) = f := fun f =>
    (congrArg (f ≫ ·) (hoCat.homMk_idHom _)).trans (Category.comp_id f)
  exact ⟨_, _, a _, b _, c _, a _, b _, c _, e, h₁.trans (congrArg (eqToHom _ ≫ ·) (hi _)),
    h₂.trans (congrArg (eqToHom _ ≫ ·) (hi _)), h₃.trans (congrArg (eqToHom _ ≫ ·) (hi _))⟩

/-! ### The full cases -/

section FullCases

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 4}

/-- In a presentation as `BrTens` itself there is no condition on labels: every object is
equivalent to that of a braided tensor category, every 1-morphism between labelled objects to that
of a central algebra, every 2-morphism to that of a centered bimodule category, and every 3-morphism
to that of a centered bimodule functor. -/
theorem exists_isEquivalentObj_top (L : BrTensPresentation (⊤ : SubBrTens k) A) :
    (∀ x : (A.obj (1 : ℕ)).Obj, ∃ X : BrTensCat k, Equivalent (L.obj ⟨X, trivial⟩) x) ∧
      (∀ {X Y : (⊤ : SubBrTens k).Obj} (x : ((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).Obj),
        ∃ C : CentralAlg X.1 Y.1, Equivalent (L.one ⟨C, trivial⟩) x) ∧
      (∀ {X Y : (⊤ : SubBrTens k).Obj} {C D : (⊤ : SubBrTens k).One X Y}
        (x : (((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).homSpace (L.one C) (L.one D)).Obj),
        ∃ M : CenteredBimod C.1 D.1, Equivalent (L.two ⟨M, trivial⟩) x) ∧
      ∀ {X Y : (⊤ : SubBrTens k).Obj} {C D : (⊤ : SubBrTens k).One X Y}
        {M N : (⊤ : SubBrTens k).Two C D}
        (x : ((((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).homSpace (L.one C)
          (L.one D)).homSpace (L.two M) (L.two N)).Obj),
        ∃ f : M.1 ⟶ N.1, Equivalent (L.three ⟨f, trivial⟩) x :=
  ⟨fun x => (L.obj_essSurj x).imp' Subtype.val fun _ => id,
    fun x => (L.one_essSurj x).imp' Subtype.val fun _ => id,
    fun x => (L.two_essSurj x).imp' Subtype.val fun _ => id,
    fun x => (L.three_essSurj x).imp' Subtype.val fun _ => id⟩

/-- In a presentation as `BrFus`, the labels are the cells of braided fusion categories: every
object is equivalent to that of a braided fusion category whose unit object has the scalars as
endomorphisms, every 1-morphism between labelled objects to that of a central algebra whose tensor
category is multifusion, every 2-morphism to that of a finite semisimple centered bimodule category,
and every 3-morphism to that of a functor that preserves compact objects; and all of these are
labels. -/
theorem exists_isEquivalentObj_of_isBrFus (hS : S.IsBrFus) (L : BrTensPresentation S A) :
    (∀ x : (A.obj (1 : ℕ)).Obj, ∃ (X : BrTensCat k) (hX : SubBrTens.IsBrFus.IsObj X),
        Equivalent (L.obj ⟨X, (hS.2.1 X).2 hX⟩) x) ∧
      (∀ {X Y : S.Obj} (x : ((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).Obj),
        ∃ (C : CentralAlg X.1 Y.1) (hC : SubBrTens.IsBrFus.IsOne C),
          Equivalent (L.one ⟨C, (hS.2.2.1 C).2 hC⟩) x) ∧
      (∀ {X Y : S.Obj} {C D : S.One X Y}
        (x : (((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).homSpace (L.one C) (L.one D)).Obj),
        ∃ (M : CenteredBimod C.1 D.1) (hM : SubBrTens.IsBrFus.IsTwo M),
          Equivalent (L.two ⟨M, (hS.2.2.2.1 M).2 hM⟩) x) ∧
      ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
        (x : ((((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).homSpace (L.one C)
          (L.one D)).homSpace (L.two M) (L.two N)).Obj),
        ∃ (f : M.1 ⟶ N.1) (hf : SubBrTens.IsBrFus.IsThree f),
          Equivalent (L.three ⟨f, (hS.2.2.2.2 f).2 hf⟩) x :=
  ⟨fun x => (L.obj_essSurj x).elim fun X hX => ⟨X.1, (hS.2.1 X.1).1 X.2, hX⟩,
    fun x => (L.one_essSurj x).elim fun C hC => ⟨C.1, (hS.2.2.1 C.1).1 C.2, hC⟩,
    fun x => (L.two_essSurj x).elim fun M hM => ⟨M.1, (hS.2.2.2.1 M.1).1 M.2, hM⟩,
    fun x => (L.three_essSurj x).elim fun f hf => ⟨f.1, (hS.2.2.2.2 f.1).1 f.2, hf⟩⟩

/-- In a presentation as `BrTens` itself, Morita equivalent braided tensor categories give
equivalent objects, with no condition on them or on the central algebras between them. -/
theorem isEquivalentObj_obj_top_of_composite (L : BrTensPresentation (⊤ : SubBrTens k) A)
    {X Y : BrTensCat k} {C : CentralAlg X Y} {D : CentralAlg Y X}
    (c : CentralAlg.Composite C D (CentralAlg.regular X))
    (c' : CentralAlg.Composite D C (CentralAlg.regular Y)) :
    Equivalent (L.obj ⟨X, trivial⟩) (L.obj ⟨Y, trivial⟩) :=
  isEquivalentObj_obj_of_composite L (C := ⟨C, trivial⟩) (D := ⟨D, trivial⟩) c c'

/-- In a presentation as `BrTens` itself, the object of the category of vector spaces is a unit
object, and that of a Deligne–Kelly product of any two braided tensor categories is a monoidal
product of their objects. -/
theorem isUnitObj_and_isTensorObj_top (L : BrTensPresentation (⊤ : SubBrTens k) A) :
    IsUnitObj A (L.obj ⟨BrTensCat.vect k, trivial⟩) ∧
      ∀ {X Y P : BrTensCat k}, BrTensCat.Product X Y P →
        IsTensorObj A (L.obj ⟨X, trivial⟩) (L.obj ⟨Y, trivial⟩) (L.obj ⟨P, trivial⟩) :=
  ⟨L.obj_vect, fun T => L.obj_product T⟩

end FullCases

/-! ### Refusals -/

/-- The cells of a sub-4-category with a centered bimodule category that has an object other than
zero do not match those of a 4-uple simplicial space all of whose spaces of 4-morphisms are path
connected: the scalars `0` and `1` would have equivalent 4-morphisms. -/
theorem not_matchesCells_of_forall_isEquivalentObj (S : SubBrTens k)
    {W : NUpleSimplicialSpace.{w} 4} {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D)
    {m : M.1.carrier} (hm : 𝟙 m ≠ 0)
    (h : ∀ (a b : W.Obj) (f g : (W.homSpace a b).Obj) (s t : ((W.homSpace a b).homSpace f g).Obj)
      (p q : (((W.homSpace a b).homSpace f g).homSpace s t).Obj)
      (x y : ((((W.homSpace a b).homSpace f g).homSpace s t).homSpace p q).Obj),
      IsEquivalentObj ((((W.homSpace a b).homSpace f g).homSpace s t).homSpace p q) x y)
    (obj : S.Obj → W.Obj) (one : ∀ {X Y : S.Obj}, S.One X Y → (W.homSpace (obj X) (obj Y)).Obj)
    (two : ∀ {X Y : S.Obj} {C D : S.One X Y},
      S.Two C D → ((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).Obj)
    (three : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}, S.Three M N →
      (((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace (two M) (two N)).Obj)
    (four : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N},
      (f.1 ⟶ g.1) → ((((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
        (two M) (two N)).homSpace (three f) (three g)).Obj) :
    ¬ MatchesCells S W obj @one @two @three @four :=
  fun hW => zero_ne_one (α := k) (CenteredBimod.scalar_injective M.1 hm
    (hW.2.2.2.2.2.1 (f := ⟨𝟙 M.1, S.three_id M.2⟩) (g := ⟨𝟙 M.1, S.three_id M.2⟩) _ _
      (h _ _ _ _ _ _ _ _ _ _)))

/-- A functor all of whose spaces of 4-morphisms at `⟨1⟩` are path connected is presented by no
sub-4-category, so neither by `BrTens` nor by `BrFus`: the identity centered bimodule category of
the category of vector spaces belongs to all of them. -/
theorem isEmpty_brTensPresentation_of_forall_isEquivalentObj (S : SubBrTens k)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 4)
    (h : ∀ (a b : (A.obj (1 : ℕ)).Obj) (f g : ((A.obj (1 : ℕ)).homSpace a b).Obj)
      (s t : (((A.obj (1 : ℕ)).homSpace a b).homSpace f g).Obj)
      (p q : ((((A.obj (1 : ℕ)).homSpace a b).homSpace f g).homSpace s t).Obj)
      (x y : (((((A.obj (1 : ℕ)).homSpace a b).homSpace f g).homSpace s t).homSpace p q).Obj),
      Equivalent x y) :
    IsEmpty (BrTensPresentation S A) :=
  ⟨fun L => not_matchesCells_of_forall_isEquivalentObj S
    (C := ⟨CentralAlg.regular (BrTensCat.vect k), S.one_regular S.obj_vect⟩)
    (X := ⟨_, S.obj_vect⟩) (Y := ⟨_, S.obj_vect⟩)
    ⟨CenteredBimod.regular _, S.two_regular (S.one_regular S.obj_vect)⟩
    (PrTensorLemmas.id_unit_regular_ne_zero k) h _ _ _ _ _ L.matchesCells⟩

/-- The point, constant on Segal's category, is not presented by `BrTens`. -/
theorem isEmpty_brTensPresentation_const_point (k : Type u) [Field k] :
    IsEmpty (BrTensPresentation (⊤ : SubBrTens k)
      ((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const.{w} 4 Δ[0]))) :=
  isEmpty_brTensPresentation_of_forall_isEquivalentObj ⊤ _ fun a b f g s t p q =>
    isEquivalentObj_of_isTerminal _ (nonempty_isTerminal_homSpace_obj _
      (nonempty_isTerminal_homSpace_obj _ (nonempty_isTerminal_homSpace_obj _
        (nonempty_isTerminal_homSpace_obj _ (fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩) a b) f g)
          s t) p q)

/-- The monoidal product of the `Γ`-object of the natural numbers, addition, is not the
Deligne–Kelly product when every braided tensor category labels the number `1`: the product of the
category of vector spaces with itself would make `1` the sum of `1` and `1`. -/
theorem not_matchesProduct_gammaConst (S : SubBrTens k) :
    ¬ MatchesProduct S ((gammaConst 4).obj (AddCommMonCat.of (ULift.{w} ℕ)))
      (fun _ => gammaConst.ofElement 4 _ ⟨1⟩) (fun _ => idHom _ _) (fun _ => idHom _ _)
      (fun _ => idHom _ _) (fun _ => idHom _ _) := by
  intro h
  obtain ⟨T⟩ := BrTensCat.nonempty_product_vect_vect k
  exact absurd (congrArg ULift.down ((isTensorObj_gammaConst_iff _ _ _).1 (h.1.isTensorObj
    ((isSymmetricMonoidalComplete_gammaConst 4 (ULift.{w} ℕ)).2 _)
    ⟨(⟨_, S.obj_vect⟩, ⟨_, S.obj_vect⟩, ⟨_, S.obj_vect⟩), T⟩))) (by decide)

/-- Labels that multiply as in `BrTens` carry products of scalars to monoidal products: a map from
the 3-morphisms to the nerve of a commutative monoid `G`, in which one can cancel, gives the
4-morphism of a scalar on the identity 3-morphism of the unit a weight, and the weight of `a * b`
is the sum of those of `a` and `b`. -/
theorem weight_four_scalar_mul {S : SubBrTens k} {G : Type} [AddCommMonoid G] [IsCancelAdd G]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
    (w : A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1 ⟶
      deloopGamma.obj (AddCommMonCat.of G))
    {obj : S.Obj → (A.obj (1 : ℕ)).Obj}
    {one : ∀ {X Y : S.Obj}, S.One X Y → ((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).Obj}
    {two : ∀ {X Y : S.Obj} {C D : S.One X Y},
      S.Two C D → (((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).Obj}
    {three : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}, S.Three M N →
      ((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
        (two M) (two N)).Obj}
    {four : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N},
      (f.1 ⟶ g.1) → (((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C)
        (one D)).homSpace (two M) (two N)).homSpace (three f) (three g)).Obj}
    (h : MatchesProduct S A obj @one @two @three @four) (a b : k) :
    let M : S.Two (⟨CentralAlg.regular (BrTensCat.vect k), S.one_regular S.obj_vect⟩ :
        S.One ⟨_, S.obj_vect⟩ ⟨_, S.obj_vect⟩) ⟨_, S.one_regular S.obj_vect⟩ :=
      ⟨CenteredBimod.regular _, S.two_regular (S.one_regular S.obj_vect)⟩
    let weightFour : k → G := fun a => BarLabels.weight w (hoCat.homMk (objMap (homSpaceMap
      (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _) _ _)
        (four (f := ⟨𝟙 M.1, S.three_id M.2⟩) (g := ⟨𝟙 M.1, S.three_id M.2⟩)
          (CenteredBimod.scalar M.1 a))))
    weightFour (a * b) = weightFour a + weightFour b := by
  intro M weightFour
  obtain ⟨T⟩ := BrTensCat.nonempty_product_vect_vect k
  let E : CenteredBimod.Product M.1 M.1 (CentralAlg.Product.regular T)
      (CentralAlg.Product.regular T) M.1 := CenteredBimod.Product.regular _
  exact (BarLabels.weight_add_eq w (h.2.2.2 E E)
    (τ := ⟨(⟨𝟙 M.1, S.three_id M.2⟩, ⟨𝟙 M.1, S.three_id M.2⟩, ⟨𝟙 M.1, S.three_id M.2⟩), _,
      BimodCatB.isProductVia_id _⟩)
    ⟨(CenteredBimod.scalar M.1 a, CenteredBimod.scalar M.1 b, CenteredBimod.scalar M.1 (a * b)),
      BimodCatB.isProductTransformation_scalar _ a b⟩).symm

end BrTensPresentation

end PrTensor
