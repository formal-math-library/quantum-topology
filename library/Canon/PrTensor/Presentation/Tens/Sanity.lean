/-
Tests for natural correspondence through a span, for flips of Deligne–Kelly products and for
presentations of the Morita 3-category of tensor categories.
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
import Canon.PrTensor.Presentation.Tens
import Canon.PrTensor.SubBrTens.Sanity
import Canon.TensorCat.TC.Presentation.Sanity
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Data.ZMod.Basic

/-!
# Tests for presentations of the Morita 3-category of tensor categories

## Complete fold Segal spaces

* In a complete n-fold Segal space two objects are equivalent exactly when they lie in the
  same path component of the space of objects, so that equivalence of objects is transitive
  (`Canon.HigherCat.NFold.Witnesses.CompleteObjects`). Here: composable arrows have a
  composite, unique up to equivalence and only depending on the arrows up to equivalence;
  identity arrows are units for composition.
* For a symmetric monoidal functor from `Γ` whose underlying space is complete, any two unit
  objects are equivalent, and so are any two monoidal products of the same two objects;
  every object is a monoidal product of itself and any unit object.

## Presentations of the Morita 3-category of tensor categories

No presentation is constructed here: that one exists is part of the definition-proposition of
Brochier, Jordan and Snyder. The tests are consequences of the definitions.

* In a presentation every 3-morphism between labelled 2-morphisms comes from exactly one
  bimodule transformation, so that distinct scalars give 3-morphisms in distinct path
  components and the 3-endomorphisms of the identity 2-morphism of the identity 1-morphism of
  the object of all vector spaces are exactly the scalars; a functor whose value at `⟨1⟩`
  has path connected spaces of 3-morphisms has no presentation.
* Up to equivalence the objects are those of the tensor categories: a property of objects
  that is invariant under equivalence holds for all of them as soon as it holds for these;
  the tensor categories found for two objects have equivalent objects exactly when the two
  objects are equivalent; Morita equivalent tensor categories, those joined by bimodule
  categories that compose to the identity bimodule categories, give equivalent objects.
* Identities and composites: the arrow of a bimodule category is a composite of itself and
  of the arrow of the identity bimodule category of its source or of its target; the
  3-morphism of a product of scalars is a composite of the 3-morphisms of the scalars, and
  that of the scalar `1` is an identity arrow.
* Natural compositions: arrows that correspond naturally through a span, in the sense of
  `PrTensor.BrTensPresentation.IsNaturalSpan`, still do so after a change of indices, and
  through the span of a space of composition witnesses they are composites. In a presentation
  the unit laws of the composition of bimodule categories hold naturally in the bimodule
  category and in the bimodule functors; whiskering a bimodule transformation by a bimodule
  functor on either side is whiskering in the labelled space.
* Natural correspondence through a span is the existence of witnesses that form a family, as
  `MatchesComposition` of `Tens` asks; induced triples of functors compose and contain the
  identities, so that its laws on composites and identities have content; all transformations
  induced on two composites lie in one induced diagram, from which every other is pulled back.
* Labels that compose as in `Tens` label identity functors and identity transformations by
  identities, also where only compositions are asked for.
* The relations `LabelsIdentities` and `MatchesComposition` hold for any labels in a space all of
  whose levels are points. For constant labels at a loop, `LabelsIdentities` fails at one of the
  two loops of the extended nerve of the group of order two, and `MatchesComposition` at the loop
  `1` of the extended nerve of the natural numbers, as `1 + 1 ≠ 1`.
* The relation `MatchesProduct` fails for the natural numbers with every object labelled
  `1`, and for some 3-morphism as the label of all transformations in the threefold bar
  construction of the natural numbers, which has one object, one 1-morphism and one 2-morphism.
* Faithfulness: in a presentation the 2-morphisms of two bimodule functors are equivalent
  exactly when the functors are isomorphic, and the 1-morphisms of two bimodule categories
  exactly when the bimodule categories are equivalent.
* Composition of 1-morphisms is the relative Deligne–Kelly tensor product and nothing else:
  when `Q₀` is presented as the composite of `M` and `N`, the composites of the 1-morphisms
  of `M` and `N` are the arrows equivalent to the 1-morphism of `Q₀`, and the 1-morphism of a
  bimodule category `Q` is one of them exactly when `Q` is equivalent to `Q₀`.
* The monoidal structure of a presentation: the unit objects are exactly the objects
  equivalent to the object of the category of vector spaces, which is a unit for the monoidal
  product of every object;
  the monoidal products of the objects of `C` and `D` are exactly the objects equivalent to
  the object of a Deligne–Kelly product of `C` and `D`, so that products of the same two
  tensor categories, in either order, give equivalent objects, a product with the category
  of vector spaces gives an equivalent object, and the monoidal products of the object of the
  category of vector spaces with itself are the objects equivalent to it; the 1-morphism of
  a Deligne–Kelly product of tensor categories, as a bimodule category over itself, is a
  monoidal product of the identity 1-morphisms of the factors; the identity
  2-morphism of an external product is a monoidal product of the identity 2-morphisms, and
  the 3-morphisms of products of scalars form a natural family of monoidal products with the
  3-morphisms of the scalars.

## Natural correspondence through a span

Tests of the helper `PrTensor.BrTensPresentation.IsNaturalSpan` in spaces where it can be
computed.

* The relation is `TensorCat.TCPresentation.IsNaturalComposite`, the relation used for the
  Morita 3-category of finite tensor categories, stated for families of triples.
* Over spaces all of whose levels are points any families of objects and of arrows
  correspond naturally through any span; in a constant space at a discrete set, objects of
  which the first and the third differ do not correspond through the identity span.
* In the nerve of a category, families of objects and of morphisms correspond naturally
  through the identity span exactly when one family of objects is isomorphic to all three by
  isomorphisms that are natural in the morphisms; in the nerve of a partial order three
  objects correspond exactly when they are equal.

## Flips

* Every Deligne–Kelly product has its flip, the first projection of pairs of vector spaces is not
  a flip of itself, and the isomorphism of a flip is natural and monoidal, as two examples with
  values in the one-object category of the integers show.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace TensorCat

variable {n : ℕ}

/-! ### Complete fold Segal spaces -/

/-- In a complete (n+1)-fold Segal space any two composable arrows have a composite: by the
Segal condition some composition witness has sides in their path components. -/
theorem exists_isCompositeArrow_of_isCompleteNFoldSegal {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsCompleteNFoldSegal X) {x y z : X.Obj} (a : (X.homSpace x y).Obj)
    (b : (X.homSpace y z).Obj) : ∃ c : (X.homSpace x z).Obj, IsCompositeArrow X a b c := by
  obtain ⟨w, ⟨t, h1, h2, -⟩, -⟩ := existsUnique_isComposite_of_isSegalSpace X.zeroSlice
    (isCompleteSegalSpace_zeroSlice h).1 (x := X.objZero x) (y := X.objZero y)
    (z := X.objZero z) (SSet.π₀.mk a) (SSet.π₀.mk b)
  exact ⟨objMap (X.compComposite x y z) t, t,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h x y) _ _).2 h1,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h y z) _ _).2 h2,
    IsEquivalentObj.refl _ _⟩

/-- In a complete (n+1)-fold Segal space two composites of the same two arrows are
equivalent: composition of path components of arrows is an operation. -/
theorem isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal
    {X : NUpleSimplicialSpace.{u} (n + 1)} (h : IsCompleteNFoldSegal X) {x y z : X.Obj}
    {a : (X.homSpace x y).Obj} {b : (X.homSpace y z).Obj} {c c' : (X.homSpace x z).Obj}
    (hc : IsCompositeArrow X a b c) (hc' : IsCompositeArrow X a b c') :
    IsEquivalentObj (X.homSpace x z) c c' := by
  have hxy := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h x y)
  have hyz := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h y z)
  have hxz := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h x z)
  obtain ⟨t, h1, h2, h3⟩ := hc
  obtain ⟨t', h1', h2', h3'⟩ := hc'
  have k : IsComposite X.zeroSlice (x := X.objZero x) (y := X.objZero y) (z := X.objZero z)
      (SSet.π₀.mk a) (SSet.π₀.mk b) (SSet.π₀.mk c) :=
    ⟨t, (hxy _ _).1 h1, (hyz _ _).1 h2, (hxz _ _).1 h3⟩
  have k' : IsComposite X.zeroSlice (x := X.objZero x) (y := X.objZero y) (z := X.objZero z)
      (SSet.π₀.mk a) (SSet.π₀.mk b) (SSet.π₀.mk c') :=
    ⟨t', (hxy _ _).1 h1', (hyz _ _).1 h2', (hxz _ _).1 h3'⟩
  exact (hxz c c').2 ((existsUnique_isComposite_of_isSegalSpace X.zeroSlice
    (isCompleteSegalSpace_zeroSlice h).1 _ _).unique k k')

/-- The path components of a product of simplicial sets without factors form at most one
point. -/
theorem subsingleton_π₀_pi_fin_zero (F : Fin 0 → SSet.{u}) : Subsingleton (SSet.π₀ (∏ᶜ F)) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨v', rfl⟩ := SSet.π₀.mk_surjective b
  have h : SSet.yonedaEquiv.symm v = SSet.yonedaEquiv.symm v' :=
    Limits.Pi.hom_ext _ _ fun β => β.elim0
  rw [SSet.yonedaEquiv.symm.injective h]

/-- For a symmetric monoidal functor from `Γ` whose underlying space `A⟨1⟩` is complete, any
two unit objects are equivalent: the space of objects of `A⟨0⟩` is weakly contractible. -/
theorem isEquivalentObj_of_isUnitObj {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hA : IsSymmetricMonoidal A) (hc : IsCompleteNFoldSegal (A.obj (1 : ℕ)))
    {x y : (A.obj (1 : ℕ)).Obj} (hx : IsUnitObj A x) (hy : IsUnitObj A y) :
    IsEquivalentObj (A.obj (1 : ℕ)) x y := by
  obtain ⟨-, e, he⟩ := hx
  obtain ⟨-, e', he'⟩ := hy
  have hb := (IsWeakEquivalence.bijective_mapπ₀ (hA.2 0 (op (zeroIndex n)))).1
  have := subsingleton_π₀_pi_fin_zero fun _ : Fin 0 => (A.obj (1 : ℕ)).obj (op (zeroIndex n))
  have h0 : SSet.π₀.mk e = SSet.π₀.mk e' := hb (Subsingleton.elim _ _)
  have h1 : SSet.π₀.mk (objMap (A.map unitMorphism) e) =
      SSet.π₀.mk (objMap (A.map unitMorphism) e') :=
    congrArg (SSet.mapπ₀ ((A.map unitMorphism).app (op (zeroIndex n)))) h0
  exact isEquivalentObj_trans_of_isCompleteNFoldSegal hc he.symm
    (isEquivalentObj_trans_of_isCompleteNFoldSegal hc
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).2 h1) he')

/-- Two vertices of a product of Kan complexes lie in the same path component as soon as
their components do: edges between the components assemble to an edge of the product. -/
theorem π₀_mk_pi_eq {ι : Type} (F : ι → SSet.{u}) [Limits.HasProduct F]
    [∀ β, SSet.KanComplex (F β)] {q q' : (∏ᶜ F) _⦋0⦌}
    (h : ∀ β, SSet.π₀.mk ((Limits.Pi.π F β).app (op ⦋0⦌) q) =
      SSet.π₀.mk ((Limits.Pi.π F β).app (op ⦋0⦌) q')) :
    SSet.π₀.mk q = SSet.π₀.mk q' := by
  have key : ∀ β, ∃ e : Δ[1] ⟶ F β,
      SSet.stdSimplex.δ 1 ≫ e = SSet.const ((Limits.Pi.π F β).app (op ⦋0⦌) q) ∧
        SSet.stdSimplex.δ 0 ≫ e = SSet.const ((Limits.Pi.π F β).app (op ⦋0⦌) q') := by
    intro β
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (F β) (h β)
    refine ⟨SSet.yonedaEquiv.symm e.edge, ?_, ?_⟩
    · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, SSet.yonedaEquiv_symm_zero]
    · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, SSet.yonedaEquiv_symm_zero]
  choose e h₁ h₀ using key
  have H₁ : SSet.stdSimplex.δ 1 ≫ Limits.Pi.lift e = SSet.const q := by
    refine Limits.Pi.hom_ext _ _ fun β => ?_
    rw [Category.assoc, Limits.Pi.lift_π, h₁, SSet.const_comp]
  have H₀ : SSet.stdSimplex.δ 0 ≫ Limits.Pi.lift e = SSet.const q' := by
    refine Limits.Pi.hom_ext _ _ fun β => ?_
    rw [Category.assoc, Limits.Pi.lift_π, h₀, SSet.const_comp]
  refine SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv (Limits.Pi.lift e)) ?_ ?_)
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, H₁, SSet.yonedaEquiv_const]
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, H₀, SSet.yonedaEquiv_const]

/-- For a symmetric monoidal functor from `Γ` whose underlying space `A⟨1⟩` is complete, the
monoidal product of two objects is unique up to equivalence: an object of `A⟨2⟩` is
determined up to paths by its two Segal images. -/
theorem isEquivalentObj_of_isTensorObj {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hA : IsSymmetricMonoidal A) (hc : IsCompleteNFoldSegal (A.obj (1 : ℕ)))
    {x y z z' : (A.obj (1 : ℕ)).Obj} (hz : IsTensorObj A x y z) (hz' : IsTensorObj A x y z') :
    IsEquivalentObj (A.obj (1 : ℕ)) z z' := by
  obtain ⟨p, hx, hy, hp⟩ := hz
  obtain ⟨p', hx', hy', hp'⟩ := hz'
  have iff := isEquivalentObj_iff_of_isCompleteNFoldSegal hc
  have := hc.2.1 (zeroIndex n)
  let F : Fin 2 → SSet.{u} := fun _ => (A.obj (1 : ℕ)).obj (op (zeroIndex n))
  have hb := (IsWeakEquivalence.bijective_mapπ₀ (hA.2 2 (op (zeroIndex n)))).1
  have hF : ∀ β, SSet.KanComplex (F β) := fun _ => hc.2.1 (zeroIndex n)
  have hpp : SSet.π₀.mk p = SSet.π₀.mk p' := by
    apply hb
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine π₀_mk_pi_eq F fun β => ?_
    have e : ∀ r : (A.obj (2 : ℕ)).Obj,
        (Limits.Pi.π F β).app (op ⦋0⦌)
          ((Limits.Pi.lift fun β : Fin 2 =>
            (A.map (SegalGamma.segalMorphism 2 β)).app (op (zeroIndex n))).app (op ⦋0⦌) r) =
          objMap (A.map (SegalGamma.segalMorphism 2 β)) r := by
      intro r
      have := congrArg (fun φ => φ.app (op ⦋0⦌) r) (Limits.Pi.lift_π (f := F)
        (fun β : Fin 2 => (A.map (SegalGamma.segalMorphism 2 β)).app (op (zeroIndex n))) β)
      exact this
    rw [e, e]
    fin_cases β
    · exact ((iff _ _).1 hx).trans ((iff _ _).1 hx').symm
    · exact ((iff _ _).1 hy).trans ((iff _ _).1 hy').symm
  have hfold : SSet.π₀.mk (objMap (A.map foldMorphism) p) =
      SSet.π₀.mk (objMap (A.map foldMorphism) p') :=
    congrArg (SSet.mapπ₀ ((A.map foldMorphism).app (op (zeroIndex n)))) hpp
  exact (iff _ _).2 (((iff _ _).1 hp).symm.trans (hfold.trans ((iff _ _).1 hp')))

/-- In a complete (n+1)-fold Segal space an arrow is a composite of two arrows exactly when
its path component is a composite of their path components, for the composition relation of
the simplicial space of the levels `X_{m, 0, …, 0}`. -/
theorem isCompositeArrow_iff_isComposite {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsCompleteNFoldSegal X) {x y z : X.Obj} (a : (X.homSpace x y).Obj)
    (b : (X.homSpace y z).Obj) (c : (X.homSpace x z).Obj) :
    IsCompositeArrow X a b c ↔
      IsComposite X.zeroSlice (x := X.objZero x) (y := X.objZero y) (z := X.objZero z)
        (SSet.π₀.mk a) (SSet.π₀.mk b) (SSet.π₀.mk c) := by
  have hxy := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h x y)
  have hyz := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h y z)
  have hxz := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h x z)
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    exact ⟨t, (hxy _ _).1 h1, (hyz _ _).1 h2, (hxz _ _).1 h3⟩
  · rintro ⟨t, h1, h2, h3⟩
    exact ⟨t, (hxy _ _).2 h1, (hyz _ _).2 h2, (hxz _ _).2 h3⟩

/-- In a complete (n+1)-fold Segal space composites only depend on the arrows up to
equivalence. -/
theorem isCompositeArrow_congr_of_isCompleteNFoldSegal {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsCompleteNFoldSegal X) {x y z : X.Obj} {a a' : (X.homSpace x y).Obj}
    {b b' : (X.homSpace y z).Obj} {c c' : (X.homSpace x z).Obj}
    (hc : IsCompositeArrow X a b c) (ha : IsEquivalentObj (X.homSpace x y) a a')
    (hb : IsEquivalentObj (X.homSpace y z) b b') (hc' : IsEquivalentObj (X.homSpace x z) c c') :
    IsCompositeArrow X a' b' c' := by
  obtain ⟨t, h1, h2, h3⟩ := hc
  exact ⟨t,
    isEquivalentObj_trans_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h x y) h1 ha,
    isEquivalentObj_trans_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h y z) h2 hb,
    isEquivalentObj_trans_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h x z) h3 hc'⟩

/-- In a complete (n+1)-fold Segal space identity arrows are units for composition: every
arrow is a composite of the identity arrow of its source and itself, and of itself and the
identity arrow of its target. -/
theorem isCompositeArrow_idHom_of_isCompleteNFoldSegal {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsCompleteNFoldSegal X) {x y : X.Obj} (a : (X.homSpace x y).Obj) :
    IsCompositeArrow X (X.idHom x) a a ∧ IsCompositeArrow X a (X.idHom y) a := by
  have hK := (isCompleteSegalSpace_zeroSlice h).1.1 0
  refine ⟨(isCompositeArrow_iff_isComposite h _ _ _).2 ?_,
    (isCompositeArrow_iff_isComposite h _ _ _).2 ?_⟩
  · rw [X.idHom_eq_idPoint x]
    exact isComposite_idPoint_left X.zeroSlice hK _
  · rw [X.idHom_eq_idPoint y]
    exact isComposite_idPoint_right X.zeroSlice hK _

/-- For a symmetric monoidal functor from `Γ` whose underlying space `A⟨1⟩` is complete,
every object is a monoidal product of itself and any unit object, on either side. -/
theorem isTensorObj_of_isUnitObj {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hA : IsSymmetricMonoidal A) (hc : IsCompleteNFoldSegal (A.obj (1 : ℕ)))
    {u : (A.obj (1 : ℕ)).Obj} (hu : IsUnitObj A u) (x : (A.obj (1 : ℕ)).Obj) :
    IsTensorObj A u x x ∧ IsTensorObj A x u x := by
  obtain ⟨u', hu', ⟨p, h1, h2, h3⟩, -⟩ := exists_isUnitObj_and_isTensorObj A hA x
  have key : IsTensorObj A u x x :=
    ⟨p, isEquivalentObj_trans_of_isCompleteNFoldSegal hc h1
      (isEquivalentObj_of_isUnitObj hA hc hu' hu), h2, h3⟩
  exact ⟨key, key.symm⟩

end HigherCat

namespace PrTensor

universe u w

section Families

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace _root_.TensorCat

/-- A family of monoidal products without exchanges stays one after a change of the index
type and of the types of arrows between indices. -/
theorem isSymmetricTensorFamily_comap {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)} {T : Type*} {S : T → T → Type*}
    {F G K : T → (A.obj (1 : ℕ)).Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj}
    (h : IsSymmetricTensorFamily A (B := PEmpty.{1}) PEmpty.elim PEmpty.elim F G K Fm Gm Km
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim))
    {T' : Type*} {S' : T' → T' → Type*} (φ : T' → T)
    (ψ : ∀ {σ σ' : T'}, S' σ σ' → S (φ σ) (φ σ')) :
    IsSymmetricTensorFamily A (S := S') (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (fun σ => F (φ σ)) (fun σ => G (φ σ)) (fun σ => K (φ σ)) (fun s => Fm (ψ s))
      (fun s => Gm (ψ s)) (fun s => Km (ψ s))
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim) := by
  obtain ⟨hA, t, a, b, c, hnat, -⟩ := h
  exact ⟨hA, fun σ => t (φ σ), fun σ => a (φ σ), fun σ => b (φ σ), fun σ => c (φ σ),
    fun s => hnat (ψ s), fun β => β.elim⟩

end Families

namespace TensCellsSanity

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace _root_.TensorCat
open MonoidalCategory

open TensorCat.TCPresentation (IsInvertibleArrow homSpaceArrow)

attribute [local instance] uliftCategory

open BrTensPresentation (IsNaturalSpan)

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k]

/-- An invertible arrow makes its source and its target equivalent. -/
theorem isEquivalentObj_of_isInvertibleArrow {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 1)}
    {x y : X.Obj} {f : (X.homSpace x y).Obj} (h : IsInvertibleArrow X f) :
    IsEquivalentObj X x y := by
  obtain ⟨g, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩ := h
  exact ⟨Quot.mk _ f, Quot.mk _ g, ⟨t, Quot.sound h1, Quot.sound h2, Quot.sound h3⟩,
    ⟨t', Quot.sound h1', Quot.sound h2', Quot.sound h3'⟩⟩

/-- In a complete (n+1)-fold Segal space two equivalent objects are joined by arrows that
compose, in both orders, to identity arrows. -/
theorem exists_isCompositeArrow_of_isEquivalentObj {n : ℕ}
    {X : NUpleSimplicialSpace.{w} (n + 1)} (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    (h : IsEquivalentObj X x y) :
    ∃ (a : (X.homSpace x y).Obj) (b : (X.homSpace y x).Obj),
      IsCompositeArrow X a b (X.idHom x) ∧ IsCompositeArrow X b a (X.idHom y) := by
  have key : ∀ (x y : X.Obj) (a b : (X.homSpace x y).Obj),
      Quot.mk (IsEquivalentObj (X.homSpace x y)) a = Quot.mk _ b →
        IsEquivalentObj (X.homSpace x y) a b := by
    intro x y a b hab
    have hxy := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX x y)
    have := congrArg (Quot.lift (fun c => SSet.π₀.mk c) fun c c' hc => (hxy c c').1 hc) hab
    exact (hxy a b).2 this
  obtain ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩ := h
  exact ⟨objMap (X.compFirst x y x) t, objMap (X.compSecond x y x) t,
    ⟨t, IsEquivalentObj.refl _ _, IsEquivalentObj.refl _ _, key _ _ _ _ h3⟩,
    ⟨t', key _ _ _ _ (h1'.trans h2.symm), key _ _ _ _ (h2'.trans h1.symm), key _ _ _ _ h3'⟩⟩

/-- Arrows that correspond naturally through a span still do so after a change of the index
type and of the types of arrows between indices. -/
theorem isNaturalSpan_comap {m : ℕ} {P A B C : NUpleSimplicialSpace.{w} (m + 1)}
    {α : P ⟶ A} {β : P ⟶ B} {γ : P ⟶ C} {T : Type*} {S : T → T → Type*}
    {F : T → A.Obj × B.Obj × C.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
      (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj}
    (h : IsNaturalSpan α β γ F Fm) {T' : Type*} {S' : T' → T' → Type*} (φ : T' → T)
    (ψ : ∀ {σ σ' : T'}, S' σ σ' → S (φ σ) (φ σ')) :
    IsNaturalSpan α β γ (S := S') (fun σ => F (φ σ)) (fun s => Fm (ψ s)) := by
  obtain ⟨t, a, b, c, hinv, hnat⟩ := h
  exact ⟨fun σ => t (φ σ), fun σ => a (φ σ), fun σ => b (φ σ), fun σ => c (φ σ),
    fun σ => hinv (φ σ), fun s => hnat (ψ s)⟩

/-- Arrows that correspond naturally through the span of a space of composition witnesses,
given by the two sides and the third side of a witness, are composites: the third arrow of
each triple is a composite of the first two. -/
theorem isCompositeArrow_of_isNaturalSpan {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 2)}
    {x y z : X.Obj} {T : Type*} {S : T → T → Type*}
    {F : T → (X.homSpace x y).Obj × (X.homSpace y z).Obj × (X.homSpace x z).Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → ((X.homSpace x y).homSpace (F τ).1 (F τ').1).Obj ×
      ((X.homSpace y z).homSpace (F τ).2.1 (F τ').2.1).Obj ×
        ((X.homSpace x z).homSpace (F τ).2.2 (F τ').2.2).Obj}
    (h : IsNaturalSpan (X.compFirst x y z) (X.compSecond x y z) (X.compComposite x y z) F Fm)
    (τ : T) : IsCompositeArrow X (F τ).1 (F τ).2.1 (F τ).2.2 := by
  obtain ⟨t, a, b, c, hinv, -⟩ := h
  exact ⟨t τ, isEquivalentObj_of_isInvertibleArrow (hinv τ).1,
    isEquivalentObj_of_isInvertibleArrow (hinv τ).2.1,
    isEquivalentObj_of_isInvertibleArrow (hinv τ).2.2⟩

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (P : TensPresentation k A)

/-- The space of 1-morphisms between the objects that a presentation gives to two tensor
categories. -/
noncomputable abbrev oneSpace (P : TensPresentation k A) (C D : TensCat k) :
    NUpleSimplicialSpace.{w} 2 :=
  (A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)

/-- The space of 2-morphisms between the 1-morphisms that a presentation gives to two bimodule
categories. -/
noncomputable abbrev twoSpace (P : TensPresentation k A) {C D : TensCat k} (M N : BimodCatB C D) :
    NUpleSimplicialSpace.{w} 1 :=
  (oneSpace P C D).homSpace (P.one M) (P.one N)

/-- The space of 3-morphisms between the 2-morphisms that a presentation gives to two bimodule
functors. -/
noncomputable abbrev threeSpace (P : TensPresentation k A) {C D : TensCat k} {M N : BimodCatB C D}
    (f g : M ⟶ N) : NUpleSimplicialSpace.{w} 0 :=
  (twoSpace P M N).homSpace (P.two f) (P.two g)

/-- In a presentation, composition of 1-morphisms is the relative Deligne–Kelly tensor
product: this is the natural clause for composition along an object, read at one
presentation of a composite. -/
theorem _root_.PrTensor.TensPresentation.one_composite {B C D : TensCat k}
    {M : BimodCatB B C} {N : BimodCatB C D} {Q : BimodCatB B D} (P : TensPresentation k A)
    (c : BimodCatB.Composite M N Q) :
    IsCompositeArrow (A.obj (1 : ℕ)) (P.one M) (P.one N) (P.one Q) :=
  isCompositeArrow_of_isNaturalSpan (P.one_hcomp B C D) ⟨(M, N, Q), c⟩

/-- In a presentation, composition of 2-morphisms is composition of bimodule functors: this
is the natural clause for composition along a 1-morphism, read at one pair of functors. -/
theorem _root_.PrTensor.TensPresentation.two_comp {C D : TensCat k} {M N Q : BimodCatB C D}
    (P : TensPresentation k A) (f : M ⟶ N) (g : N ⟶ Q) :
    IsCompositeArrow ((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)) (P.two f) (P.two g)
      (P.two (f ≫ g)) := by
  obtain ⟨t, a, b, c, hinv, -⟩ := P.two_hcomp M N Q
  exact ⟨t (f, g), isEquivalentObj_of_isInvertibleArrow (hinv (f, g)).1,
    isEquivalentObj_of_isInvertibleArrow (hinv (f, g)).2.1,
    isEquivalentObj_of_isInvertibleArrow (hinv (f, g)).2.2⟩

/-- In a presentation the object of a Deligne–Kelly product of two tensor categories is a
monoidal product of their objects. This is the symmetry law, read at one product. -/
theorem _root_.PrTensor.TensPresentation.obj_product {C D E : TensCat k}
    (P : TensPresentation k A) (T : TensCat.Product C D E) :
    IsTensorObj A (P.obj C) (P.obj D) (P.obj E) := by
  obtain ⟨-, t, a, b, c, -⟩ := P.matchesProduct.1
  exact ⟨(t ⟨(C, D, E), T⟩).as, isEquivalentObj_of_hoCat_iso P.complete (a ⟨(C, D, E), T⟩),
    isEquivalentObj_of_hoCat_iso P.complete (b ⟨(C, D, E), T⟩),
    isEquivalentObj_of_hoCat_iso P.complete (c ⟨(C, D, E), T⟩)⟩

/-- In a presentation the 1-morphism of a Deligne–Kelly product of two bimodule categories is
a monoidal product of their 1-morphisms, in the space of all 1-morphisms. -/
theorem _root_.PrTensor.TensPresentation.one_product {C₁ C₂ C D₁ D₂ D : TensCat k}
    {M : BimodCatB C₁ D₁} {N : BimodCatB C₂ D₂} {TC : TensCat.Product C₁ C₂ C}
    {TD : TensCat.Product D₁ D₂ D} {Q : BimodCatB C D} (P : TensPresentation k A)
    (h : BimodCatB.ExternalProduct M N TC TD Q) :
    IsTensorObj (A ⋙ TensorCat.TCPresentation.arrowsFunctor 2)
      (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one M))
      (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one N))
      (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one Q)) :=
  (P.matchesProduct.2.1 TC TD).isTensorObj (isCompleteNFoldSegal_arrows P.complete) ⟨(M, N, Q), h⟩

/-- In a presentation the 2-morphism of a Deligne–Kelly product of two bimodule functors is a
monoidal product of their 2-morphisms, in the space of all 2-morphisms. -/
theorem _root_.PrTensor.TensPresentation.two_product {C₁ C₂ C D₁ D₂ D : TensCat k}
    {M M' : BimodCatB C₁ D₁} {N N' : BimodCatB C₂ D₂} {TC : TensCat.Product C₁ C₂ C}
    {TD : TensCat.Product D₁ D₂ D} {Q Q' : BimodCatB C D} (P : TensPresentation k A)
    (E : BimodCatB.ExternalProduct M N TC TD Q) (E' : BimodCatB.ExternalProduct M' N' TC TD Q')
    {f : M ⟶ M'} {g : N ⟶ N'} {h : Q ⟶ Q'} (hp : BimodCatB.IsProductFunctor E E' f g h) :
    IsTensorObj
      (A ⋙ TensorCat.TCPresentation.arrowsFunctor 2 ⋙ TensorCat.TCPresentation.arrowsFunctor 1)
      (objMap (BrTensPresentation.arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (P.two f))
      (objMap (BrTensPresentation.arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (P.two g))
      (objMap (BrTensPresentation.arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (P.two h)) :=
  hp.elim fun e he => (P.matchesProduct.2.2 E E').isTensorObj
    (isCompleteNFoldSegal_arrows (isCompleteNFoldSegal_arrows P.complete)) ⟨(f, g, h), e, he⟩

/-- In a presentation, every 3-morphism between the 2-morphisms of two bimodule functors
lies in the path component of the 3-morphism of exactly one bimodule transformation. -/
theorem existsUnique_three {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N}
    (x : (threeSpace P f g).Obj) :
    ∃! η : f ⟶ g, IsEquivalentObj (threeSpace P f g) (P.three η) x := by
  obtain ⟨η, hη⟩ := P.three_surjective x
  refine ⟨η, hη, fun θ hθ => P.three_injective θ η ?_⟩
  exact Eq.trans hθ (Eq.symm hη)

/-- In a presentation, the bimodule transformations between two bimodule functors are in
bijection with the path components of the space of 3-morphisms between their
2-morphisms. -/
theorem bijective_π₀_three {C D : TensCat k} {M N : BimodCatB C D} (f g : M ⟶ N) :
    Function.Bijective fun η : f ⟶ g =>
      SSet.π₀.mk (X := (threeSpace P f g).core) (P.three η) := by
  refine ⟨fun η θ h => P.three_injective η θ h, fun c => ?_⟩
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨η, hη⟩ := P.three_surjective x
  exact ⟨η, hη⟩

/-- In a presentation, distinct scalars give 3-endomorphisms, of the identity 2-morphism of
the identity 1-morphism of the unit object, that lie in distinct path components. -/
theorem not_isEquivalentObj_three_scalar {z z' : k} (h : z ≠ z') :
    ¬ IsEquivalentObj
      (threeSpace P (𝟙 (BimodCatB.regular (BrTensCat.vect k).toTensCat))
        (𝟙 (BimodCatB.regular (BrTensCat.vect k).toTensCat)))
      (P.three (BimodCatB.scalar (BimodCatB.regular (BrTensCat.vect k).toTensCat) z))
      (P.three (BimodCatB.scalar (BimodCatB.regular (BrTensCat.vect k).toTensCat) z')) :=
  fun he => h (BimodCatB.scalar_injective_vect (P.three_injective _ _ he))

/-- In a presentation, every 3-endomorphism of the identity 2-morphism of the identity
1-morphism of the object of all vector spaces lies in the path component of the 3-morphism of
exactly one scalar: these 3-endomorphisms are the ground field. -/
theorem existsUnique_isEquivalentObj_three_scalar
    (x : (threeSpace P (𝟙 (BimodCatB.regular (BrTensCat.vect k).toTensCat))
      (𝟙 (BimodCatB.regular (BrTensCat.vect k).toTensCat))).Obj) :
    ∃! z : k,
      IsEquivalentObj
        (threeSpace P (𝟙 (BimodCatB.regular (BrTensCat.vect k).toTensCat))
          (𝟙 (BimodCatB.regular (BrTensCat.vect k).toTensCat)))
        (P.three (BimodCatB.scalar (BimodCatB.regular (BrTensCat.vect k).toTensCat) z)) x := by
  obtain ⟨η, hη, -⟩ := existsUnique_three P x
  obtain ⟨z, rfl⟩ := BimodCatB.exists_scalar_eq_vect η
  refine ⟨z, hη, fun z' hz' => BimodCatB.scalar_injective_vect (P.three_injective _ _ ?_)⟩
  exact Eq.trans hz' (Eq.symm hη)

/-- In a presentation, the 3-morphism of the scalar `z * z'` is a composite of those of the
scalars `z` and `z'`, and the 3-morphism of the scalar `1` is an identity arrow. -/
theorem isCompositeArrow_three_scalar {C D : TensCat k} (M : BimodCatB C D) (z z' : k) :
    IsCompositeArrow (twoSpace P M M) (P.three (BimodCatB.scalar M z))
        (P.three (BimodCatB.scalar M z')) (P.three (BimodCatB.scalar M (z * z'))) ∧
      IsEquivalentObj (threeSpace P (𝟙 M) (𝟙 M)) (P.three (BimodCatB.scalar M 1))
        ((twoSpace P M M).idHom (P.two (𝟙 M))) := by
  rw [BimodCatB.scalar_mul, BimodCatB.scalar_one]
  exact ⟨P.three_comp _ _, P.three_id _⟩

/-- In a presentation, a property of the objects of `A⟨1⟩` that is invariant under equivalence
holds for every object as soon as it holds for the objects of the tensor categories: up to
equivalence `A⟨1⟩` has no other objects. -/
theorem forall_obj_iff (p : (A.obj (1 : ℕ)).Obj → Prop)
    (hp : ∀ x y : (A.obj (1 : ℕ)).Obj, IsEquivalentObj (A.obj (1 : ℕ)) x y → p x → p y) :
    (∀ x : (A.obj (1 : ℕ)).Obj, p x) ↔ ∀ C : TensCat k, p (P.obj C) :=
  ⟨fun h C => h (P.obj C), fun h x => by
    obtain ⟨C, hC⟩ := P.obj_essSurj x
    exact hp _ _ hC (h C)⟩

/-- In a presentation, the tensor category found for an object of `A⟨1⟩` depends on the object only
up to equivalence, and determines it up to equivalence: the tensor categories found for two
objects have equivalent objects exactly when the two objects are equivalent. -/
theorem isEquivalentObj_obj_essSurj_choose_iff (x y : (A.obj (1 : ℕ)).Obj) :
    IsEquivalentObj (A.obj (1 : ℕ)) (P.obj (P.obj_essSurj x).choose)
        (P.obj (P.obj_essSurj y).choose) ↔
      IsEquivalentObj (A.obj (1 : ℕ)) x y :=
  ⟨fun h => isEquivalentObj_trans_of_isCompleteNFoldSegal P.complete
      (isEquivalentObj_trans_of_isCompleteNFoldSegal P.complete
        (P.obj_essSurj x).choose_spec.symm h) (P.obj_essSurj y).choose_spec,
    fun h => isEquivalentObj_trans_of_isCompleteNFoldSegal P.complete
      (isEquivalentObj_trans_of_isCompleteNFoldSegal P.complete (P.obj_essSurj x).choose_spec h)
      (P.obj_essSurj y).choose_spec.symm⟩

/-- In a presentation, the unit laws of the composition of bimodule categories hold for the
labelled arrows: the arrow of `M` is a composite of the arrow of the identity bimodule
category of `C` and the arrow of `M`, and a composite of the arrow of `M` and the arrow of the
identity bimodule category of `D`, because the two actions present `M` as these
composites. -/
theorem isCompositeArrow_one_regular {C D : TensCat k} (M : BimodCatB C D) :
    IsCompositeArrow (A.obj (1 : ℕ)) (P.one (BimodCatB.regular C)) (P.one M) (P.one M) ∧
      IsCompositeArrow (A.obj (1 : ℕ)) (P.one M) (P.one (BimodCatB.regular D)) (P.one M) :=
  ⟨P.one_composite (BimodCatB.Composite.ofLeftAction M),
    P.one_composite (BimodCatB.Composite.ofRightAction M)⟩

/-- In a presentation, the space of 3-morphisms between two labelled 2-morphisms is weakly
equivalent to a discrete space, and its path components are the classes of the 3-morphisms
of the bimodule transformations. -/
theorem exists_isWeakEquivalence_three {C D : TensCat k} {M N : BimodCatB C D} (f g : M ⟶ N) :
    (∃ (S : Type w) (φ : (threeSpace P f g).core ⟶ (SimplicialObject.const (Type w)).obj S),
        IsWeakEquivalence φ) ∧
      ∀ c : SSet.π₀ (threeSpace P f g).core, ∃ η : f ⟶ g, SSet.π₀.mk (P.three η) = c :=
  ⟨P.three_discrete f g, (bijective_π₀_three P f g).2⟩

/-- In a presentation, Morita equivalent tensor categories give equivalent objects: if the
bimodule categories `M` from `C` to `D` and `N` from `D` to `C` compose, by the relative
Deligne–Kelly tensor product, to the identity bimodule categories of `C` and of `D`, then the
arrows of `M` and `N` are inverse to each other in the homotopy category of `A⟨1⟩`, so that
the objects of `C` and `D` are equivalent. No tensor functor between `C` and `D` is asked
for. -/
theorem isEquivalentObj_obj_of_composite_regular {C D : TensCat k} {M : BimodCatB C D}
    {N : BimodCatB D C} (h : BimodCatB.Composite M N (BimodCatB.regular C))
    (h' : BimodCatB.Composite N M (BimodCatB.regular D)) :
    IsEquivalentObj (A.obj (1 : ℕ)) (P.obj C) (P.obj D) := by
  obtain ⟨t, h1, h2, h3⟩ := P.one_composite h
  obtain ⟨t', h1', h2', h3'⟩ := P.one_composite h'
  refine ⟨Quot.mk _ (P.one M), Quot.mk _ (P.one N),
    ⟨t, Quot.sound h1, Quot.sound h2, ?_⟩, ⟨t', Quot.sound h1', Quot.sound h2', ?_⟩⟩
  · exact (Quot.sound h3).trans (Quot.sound (P.one_regular C))
  · exact (Quot.sound h3').trans (Quot.sound (P.one_regular D))

/-- In a presentation, the left unit law of the composition along an object holds naturally:
composing with the identity bimodule category of `C`, through the presentations of the
bimodule categories `M` from `C` to `D` as composites that their left actions give, is the
identity on the arrows of the `M` and on the 2-morphisms of the bimodule functors between
them. -/
theorem isNaturalSpan_one_regular_left (C D : TensCat k) :
    IsNaturalSpan ((A.obj (1 : ℕ)).compFirst (P.obj C) (P.obj C) (P.obj D))
      ((A.obj (1 : ℕ)).compSecond (P.obj C) (P.obj C) (P.obj D))
      ((A.obj (1 : ℕ)).compComposite (P.obj C) (P.obj C) (P.obj D))
      (T := BimodCatB C D) (S := fun M M' => M ⟶ M')
      (fun M => (P.one (BimodCatB.regular C), P.one M, P.one M))
      (fun F => (P.two (𝟙 (BimodCatB.regular C)), P.two F, P.two F)) :=
  isNaturalSpan_comap (P.one_hcomp C C D)
    (fun M => ⟨(BimodCatB.regular C, M, M), BimodCatB.Composite.ofLeftAction M⟩)
    (fun F => ⟨(𝟙 _, F, F), TensorCat.isInducedFunctor_ofLeftAction _ _ F.toBimoduleFunctor⟩)

/-- In a presentation, the right unit law of the composition along an object holds naturally:
composing with the identity bimodule category of `D`, through the presentations of the
bimodule categories `M` from `C` to `D` as composites that their right actions give, is the
identity on the arrows of the `M` and on the 2-morphisms of the bimodule functors between
them. -/
theorem isNaturalSpan_one_regular_right (C D : TensCat k) :
    IsNaturalSpan ((A.obj (1 : ℕ)).compFirst (P.obj C) (P.obj D) (P.obj D))
      ((A.obj (1 : ℕ)).compSecond (P.obj C) (P.obj D) (P.obj D))
      ((A.obj (1 : ℕ)).compComposite (P.obj C) (P.obj D) (P.obj D))
      (T := BimodCatB C D) (S := fun M M' => M ⟶ M')
      (fun M => (P.one M, P.one (BimodCatB.regular D), P.one M))
      (fun F => (P.two F, P.two (𝟙 (BimodCatB.regular D)), P.two F)) :=
  isNaturalSpan_comap (P.one_hcomp C D D)
    (fun M => ⟨(M, BimodCatB.regular D, M), BimodCatB.Composite.ofRightAction M⟩)
    (fun F => ⟨(F, 𝟙 _, F), TensorCat.isInducedFunctor_ofRightAction _ _ F.toBimoduleFunctor⟩)

/-- In a presentation, whiskering bimodule transformations on the right by a bimodule functor
`g` is whiskering in `A⟨1⟩`: the 2-morphisms of the functors `f ≫ g`, with the 3-morphisms of
the whiskered transformations `η ▷ g`, correspond naturally to the composites of the
2-morphisms of the functors `f`, with the 3-morphisms of the transformations `η`, and the
2-morphism of `g`, with the 3-morphism of its identity transformation. -/
theorem isNaturalSpan_whiskerRight {C D : TensCat k} (M : BimodCatB C D) {N Q : BimodCatB C D}
    (g : N ⟶ Q) :
    IsNaturalSpan ((oneSpace P C D).compFirst (P.one M) (P.one N) (P.one Q))
      ((oneSpace P C D).compSecond (P.one M) (P.one N) (P.one Q))
      ((oneSpace P C D).compComposite (P.one M) (P.one N) (P.one Q))
      (T := M ⟶ N) (S := fun f f' => f ⟶ f')
      (fun f => (P.two f, P.two g, P.two (f ≫ g)))
      (fun η => (P.three η, P.three (𝟙 g), P.three (Bicategory.whiskerRight η g))) := by
  have h := isNaturalSpan_comap (P.two_hcomp M N Q) (fun f => (f, g)) (fun η => (η, 𝟙 g))
  have e : ∀ {f f' : M ⟶ N} (η : f ⟶ f'),
      Bicategory.whiskerRight η g ≫ Bicategory.whiskerLeft f' (𝟙 g) =
        Bicategory.whiskerRight η g := fun η => by
    rw [Bicategory.whiskerLeft_id, Category.comp_id]
  simp only [e] at h
  exact h

/-- In a presentation, whiskering bimodule transformations on the left by a bimodule functor
`f` is whiskering in `A⟨1⟩`: the 2-morphisms of the functors `f ≫ g`, with the 3-morphisms of
the whiskered transformations `f ◁ θ`, correspond naturally to the composites of the
2-morphism of `f`, with the 3-morphism of its identity transformation, and the 2-morphisms
of the functors `g`, with the 3-morphisms of the transformations `θ`. -/
theorem isNaturalSpan_whiskerLeft {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N)
    (Q : BimodCatB C D) :
    IsNaturalSpan ((oneSpace P C D).compFirst (P.one M) (P.one N) (P.one Q))
      ((oneSpace P C D).compSecond (P.one M) (P.one N) (P.one Q))
      ((oneSpace P C D).compComposite (P.one M) (P.one N) (P.one Q))
      (T := N ⟶ Q) (S := fun g g' => g ⟶ g')
      (fun g => (P.two f, P.two g, P.two (f ≫ g)))
      (fun θ => (P.three (𝟙 f), P.three θ, P.three (Bicategory.whiskerLeft f θ))) := by
  have h := isNaturalSpan_comap (P.two_hcomp M N Q) (fun g => (f, g)) (fun θ => (𝟙 f, θ))
  have e : ∀ {g g' : N ⟶ Q} (θ : g ⟶ g'),
      Bicategory.whiskerRight (𝟙 f) g ≫ Bicategory.whiskerLeft f θ =
        Bicategory.whiskerLeft f θ := fun θ => by
    rw [Bicategory.id_whiskerRight, Category.id_comp]
  simp only [e] at h
  exact h

/-- In a presentation, the composite along an object of two scalars is their product: with
the composite that the left action gives, in the spaces of all 2-morphisms between two
objects, the 3-morphism of the scalar `z * z'` of the identity functor of a bimodule
category `M` is the composite of the 3-morphism of the scalar `z` of the identity functor of
the identity bimodule category of `C` and the 3-morphism of the scalar `z'` of the identity
functor of `M`, naturally in the pair of scalars. -/
theorem isNaturalSpan_three_scalar {C D : TensCat k} (M : BimodCatB C D) :
    IsNaturalSpan ((curryMap ((A.obj (1 : ℕ)).compFirst (P.obj C) (P.obj C) (P.obj D))).app
        (op ⦋1⦌))
      ((curryMap ((A.obj (1 : ℕ)).compSecond (P.obj C) (P.obj C) (P.obj D))).app (op ⦋1⦌))
      ((curryMap ((A.obj (1 : ℕ)).compComposite (P.obj C) (P.obj C) (P.obj D))).app (op ⦋1⦌))
      (T := Unit) (S := fun _ _ => k × k)
      (fun _ => (objMap (homSpaceArrow _ (P.one (BimodCatB.regular C))
          (P.one (BimodCatB.regular C))) (P.two (𝟙 (BimodCatB.regular C))),
        objMap (homSpaceArrow _ (P.one M) (P.one M)) (P.two (𝟙 M)),
        objMap (homSpaceArrow _ (P.one M) (P.one M)) (P.two (𝟙 M))))
      (fun z => (objMap (homSpaceMap (homSpaceArrow _ (P.one (BimodCatB.regular C))
          (P.one (BimodCatB.regular C))) _ _)
            (P.three (BimodCatB.scalar (BimodCatB.regular C) z.1)),
        objMap (homSpaceMap (homSpaceArrow _ (P.one M) (P.one M)) _ _)
          (P.three (BimodCatB.scalar M z.2)),
        objMap (homSpaceMap (homSpaceArrow _ (P.one M) (P.one M)) _ _)
          (P.three (BimodCatB.scalar M (z.1 * z.2))))) := by
  let e : ULift.{u + 1} (k × k) →* k × k :=
    (MulEquiv.ulift : ULift.{u + 1} (k × k) ≃* k × k).toMonoidHom
  have h := P.three_composite
    ((BimodCatB.isInducedDiagram_scalarDiagram M ((MonoidHom.fst k k).comp e)
      ((MonoidHom.snd k k).comp e)).comp_functor
        (ULift.downFunctor : ULift.{u + 1} (SingleObj (ULift.{u + 1} (k × k))) ⥤ _))
  exact isNaturalSpan_comap h (fun _ => ULift.up (SingleObj.star _)) (fun z => ULift.up z)

/-- In a presentation, composition along an object is labelled for all 2-morphisms and all
3-morphisms between two pairs of composable 1-morphisms at once: for presentations `c` and
`c'` of two composites there is a functor `Φ₃` from the pairs of a bimodule functor
`M ⟶ M'` and a bimodule functor `N ⟶ N'` to the bimodule functors `Q ⟶ Q'`, induced on
composites by the two projections, and in the spaces of all 2-morphisms between two objects
the 2-morphisms of the functors `Φ₃ (F, G)`, with the 3-morphisms of the transformations
`Φ₃ (α, β)`, are composites of the 2-morphisms of the functors `F`, with the 3-morphisms of
the transformations `α`, and the 2-morphisms of the functors `G`, with the 3-morphisms of
the transformations `β`, naturally. -/
theorem exists_isNaturalSpan_three_prod {B C D : TensCat k} {M M' : BimodCatB B C}
    {N N' : BimodCatB C D} {Q Q' : BimodCatB B D} (c : BimodCatB.Composite M N Q)
    (c' : BimodCatB.Composite M' N' Q') :
    ∃ Φ₃ : (M ⟶ M') × (N ⟶ N') ⥤ (Q ⟶ Q'),
      BimodCatB.IsInducedDiagram c c' (CategoryTheory.Prod.fst (M ⟶ M') (N ⟶ N'))
          (CategoryTheory.Prod.snd (M ⟶ M') (N ⟶ N')) Φ₃ ∧
        IsNaturalSpan ((curryMap ((A.obj (1 : ℕ)).compFirst (P.obj B) (P.obj C) (P.obj D))).app
            (op ⦋1⦌))
          ((curryMap ((A.obj (1 : ℕ)).compSecond (P.obj B) (P.obj C) (P.obj D))).app (op ⦋1⦌))
          ((curryMap ((A.obj (1 : ℕ)).compComposite (P.obj B) (P.obj C) (P.obj D))).app (op ⦋1⦌))
          (T := (M ⟶ M') × (N ⟶ N')) (S := fun p q => p ⟶ q)
          (fun p => (objMap (homSpaceArrow _ (P.one M) (P.one M')) (P.two p.1),
            objMap (homSpaceArrow _ (P.one N) (P.one N')) (P.two p.2),
            objMap (homSpaceArrow _ (P.one Q) (P.one Q')) (P.two (Φ₃.obj p))))
          (fun s => (objMap (homSpaceMap (homSpaceArrow _ (P.one M) (P.one M')) _ _)
              (P.three s.1),
            objMap (homSpaceMap (homSpaceArrow _ (P.one N) (P.one N')) _ _) (P.three s.2),
            objMap (homSpaceMap (homSpaceArrow _ (P.one Q) (P.one Q')) _ _)
              (P.three (Φ₃.map s)))) := by
  obtain ⟨Φ₃, h⟩ := BimodCatB.exists_isInducedDiagram c c'
    (CategoryTheory.Prod.fst (M ⟶ M') (N ⟶ N')) (CategoryTheory.Prod.snd (M ⟶ M') (N ⟶ N'))
  refine ⟨Φ₃, h, ?_⟩
  have h' := P.three_composite h
  dsimp only [Prod.fst_obj, Prod.snd_obj, Prod.fst_map, Prod.snd_map] at h'
  exact h'

/-- In a presentation, the labels are faithful on 2-morphisms: the 2-morphisms of two bimodule
functors `f` and `g` are equivalent exactly when `f` and `g` are isomorphic, by an invertible
bimodule transformation. An equivalence is given by 3-morphisms inverse to each other up to
paths; these are 3-morphisms of bimodule transformations, which compose as the 3-morphisms
do and are distinguished by their path components. -/
theorem isEquivalentObj_two_iff {C D : TensCat k} {M N : BimodCatB C D} (f g : M ⟶ N) :
    IsEquivalentObj (twoSpace P M N) (P.two f) (P.two g) ↔ Nonempty (f ≅ g) := by
  have hX : IsCompleteNFoldSegal (twoSpace P M N) :=
    isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace P.complete _ _) _ _
  constructor
  · intro h
    obtain ⟨a, b, hab, hba⟩ := exists_isCompositeArrow_of_isEquivalentObj hX h
    obtain ⟨η, hη⟩ := P.three_surjective a
    obtain ⟨θ, hθ⟩ := P.three_surjective b
    have c₁ : IsCompositeArrow (twoSpace P M N) (P.three η) (P.three θ)
        ((twoSpace P M N).idHom (P.two f)) :=
      isCompositeArrow_congr_of_isCompleteNFoldSegal hX hab (Eq.symm hη) (Eq.symm hθ) rfl
    have c₂ : IsCompositeArrow (twoSpace P M N) (P.three θ) (P.three η)
        ((twoSpace P M N).idHom (P.two g)) :=
      isCompositeArrow_congr_of_isCompleteNFoldSegal hX hba (Eq.symm hθ) (Eq.symm hη) rfl
    have e₁ : η ≫ θ = 𝟙 f := P.three_injective _ _ (Eq.trans
      (isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal hX (P.three_comp η θ) c₁)
      (Eq.symm (P.three_id f)))
    have e₂ : θ ≫ η = 𝟙 g := P.three_injective _ _ (Eq.trans
      (isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal hX (P.three_comp θ η) c₂)
      (Eq.symm (P.three_id g)))
    exact ⟨⟨η, θ, e₁, e₂⟩⟩
  · rintro ⟨e⟩
    have c := P.three_comp e.hom e.inv
    have c' := P.three_comp e.inv e.hom
    rw [e.hom_inv_id] at c
    rw [e.inv_hom_id] at c'
    exact isEquivalentObj_of_isCompositeArrow _ c c' (Quot.sound (P.three_id f))
      (Quot.sound (P.three_id g))

/-- In a presentation, the labels are faithful on 1-morphisms: the 1-morphisms of two bimodule
categories `M` and `N` are equivalent exactly when `M` and `N` are equivalent, by cocontinuous
bimodule functors `f` from `M` to `N` and `g` from `N` to `M` whose composites are isomorphic
to the identity functors. -/
theorem isEquivalentObj_one_iff {C D : TensCat k} (M N : BimodCatB C D) :
    IsEquivalentObj (oneSpace P C D) (P.one M) (P.one N) ↔
      ∃ (f : M ⟶ N) (g : N ⟶ M), Nonempty (f ≫ g ≅ 𝟙 M) ∧ Nonempty (g ≫ f ≅ 𝟙 N) := by
  have hX : IsCompleteNFoldSegal (oneSpace P C D) := isCompleteNFoldSegal_homSpace P.complete _ _
  constructor
  · intro h
    obtain ⟨a, b, hab, hba⟩ := exists_isCompositeArrow_of_isEquivalentObj hX h
    obtain ⟨f, hf⟩ := P.two_essSurj a
    obtain ⟨g, hg⟩ := P.two_essSurj b
    have c₁ : IsCompositeArrow (oneSpace P C D) (P.two f) (P.two g)
        ((oneSpace P C D).idHom (P.one M)) :=
      isCompositeArrow_congr_of_isCompleteNFoldSegal hX hab (IsEquivalentObj.symm hf)
        (IsEquivalentObj.symm hg) (IsEquivalentObj.refl _ _)
    have c₂ : IsCompositeArrow (oneSpace P C D) (P.two g) (P.two f)
        ((oneSpace P C D).idHom (P.one N)) :=
      isCompositeArrow_congr_of_isCompleteNFoldSegal hX hba (IsEquivalentObj.symm hg)
        (IsEquivalentObj.symm hf) (IsEquivalentObj.refl _ _)
    refine ⟨f, g, (isEquivalentObj_two_iff P (f ≫ g) (𝟙 M)).1 ?_,
      (isEquivalentObj_two_iff P (g ≫ f) (𝟙 N)).1 ?_⟩
    · exact isEquivalentObj_trans_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX _ _)
        (isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal hX (P.two_comp f g) c₁)
        (IsEquivalentObj.symm (P.two_id M))
    · exact isEquivalentObj_trans_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX _ _)
        (isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal hX (P.two_comp g f) c₂)
        (IsEquivalentObj.symm (P.two_id N))
  · rintro ⟨f, g, ⟨e⟩, ⟨e'⟩⟩
    exact isEquivalentObj_of_isCompositeArrow _ (P.two_comp f g) (P.two_comp g f)
      ((Quot.sound ((isEquivalentObj_two_iff P (f ≫ g) (𝟙 M)).2 ⟨e⟩)).trans
        (Quot.sound (P.two_id M)))
      ((Quot.sound ((isEquivalentObj_two_iff P (g ≫ f) (𝟙 N)).2 ⟨e'⟩)).trans
        (Quot.sound (P.two_id N)))

/-- In a presentation, composition of 1-morphisms is the relative Deligne–Kelly tensor product
and nothing else: when `Q₀` is presented as the composite of `M` and `N`, an arrow of `A⟨1⟩` is a
composite of the 1-morphisms of `M` and `N` exactly when it is equivalent to the 1-morphism
of `Q₀`. -/
theorem isCompositeArrow_one_iff_isEquivalentObj {B C D : TensCat k} {M : BimodCatB B C}
    {N : BimodCatB C D} {Q₀ : BimodCatB B D} (h : BimodCatB.Composite M N Q₀)
    (c : (oneSpace P B D).Obj) :
    IsCompositeArrow (A.obj (1 : ℕ)) (P.one M) (P.one N) c ↔
      IsEquivalentObj (oneSpace P B D) (P.one Q₀) c :=
  ⟨fun hc => isEquivalentObj_of_isCompositeArrow_of_isCompleteNFoldSegal P.complete
      (P.one_composite h) hc,
    fun e => isCompositeArrow_congr_of_isCompleteNFoldSegal P.complete (P.one_composite h)
      (IsEquivalentObj.refl _ _) (IsEquivalentObj.refl _ _) e⟩

/-- In a presentation, the bimodule categories whose 1-morphisms are composites of the
1-morphisms of `M` and `N` are the relative Deligne–Kelly tensor products of `M` and `N`:
when `Q₀` is presented as the composite of `M` and `N`, the 1-morphism of a bimodule category
`Q` is a composite of those of `M` and `N` exactly when `Q` is equivalent to `Q₀`, by
cocontinuous bimodule functors whose composites are isomorphic to the identity functors. -/
theorem isCompositeArrow_one_iff {B C D : TensCat k} {M : BimodCatB B C} {N : BimodCatB C D}
    {Q₀ : BimodCatB B D} (h : BimodCatB.Composite M N Q₀) (Q : BimodCatB B D) :
    IsCompositeArrow (A.obj (1 : ℕ)) (P.one M) (P.one N) (P.one Q) ↔
      ∃ (f : Q₀ ⟶ Q) (g : Q ⟶ Q₀), Nonempty (f ≫ g ≅ 𝟙 Q₀) ∧ Nonempty (g ≫ f ≅ 𝟙 Q) :=
  (isCompositeArrow_one_iff_isEquivalentObj P h (P.one Q)).trans (isEquivalentObj_one_iff P Q₀ Q)

include P in
/-- In a presentation, only Morita equivalent tensor categories give equivalent objects: if the
objects of `C` and `D` are equivalent there are bimodule categories `M` and `N` whose relative
Deligne–Kelly tensor products, in both orders, are equivalent to the identity bimodule
categories, by cocontinuous bimodule functors inverse to each other up to isomorphism. -/
theorem exists_morita_of_isEquivalentObj_obj {C D : TensCat k}
    (h : IsEquivalentObj (A.obj (1 : ℕ)) (P.obj C) (P.obj D)) :
    ∃ (M : BimodCatB C D) (N : BimodCatB D C),
      (∀ Q, BimodCatB.Composite M N Q → ∃ (f : Q ⟶ BimodCatB.regular C)
        (g : BimodCatB.regular C ⟶ Q), Nonempty (f ≫ g ≅ 𝟙 Q) ∧ Nonempty (g ≫ f ≅ 𝟙 _)) ∧
      ∀ Q, BimodCatB.Composite N M Q → ∃ (f : Q ⟶ BimodCatB.regular D)
        (g : BimodCatB.regular D ⟶ Q), Nonempty (f ≫ g ≅ 𝟙 Q) ∧ Nonempty (g ≫ f ≅ 𝟙 _) := by
  obtain ⟨a, b, hab, hba⟩ := exists_isCompositeArrow_of_isEquivalentObj P.complete h
  obtain ⟨M, hM⟩ := P.one_essSurj a
  obtain ⟨N, hN⟩ := P.one_essSurj b
  refine ⟨M, N,
    fun Q c => (isCompositeArrow_one_iff P c (BimodCatB.regular C)).1
      (isCompositeArrow_congr_of_isCompleteNFoldSegal P.complete hab (IsEquivalentObj.symm hM)
        (IsEquivalentObj.symm hN) (IsEquivalentObj.symm (P.one_regular C))),
    fun Q c => (isCompositeArrow_one_iff P c (BimodCatB.regular D)).1
      (isCompositeArrow_congr_of_isCompleteNFoldSegal P.complete hba (IsEquivalentObj.symm hN)
        (IsEquivalentObj.symm hM) (IsEquivalentObj.symm (P.one_regular D)))⟩

include P in
/-- In a labelled 3-category the classes of 3-morphisms between the 2-morphisms of two bimodule
functors, for the equivalence relation that equivalence generates, correspond one to one to the
bimodule transformations between the functors. -/
theorem bijective_quot_mk_three {C D : TensCat k} {M N : BimodCatB C D} (f g : M ⟶ N) :
    Function.Bijective
      (fun η : f ⟶ g => Quot.mk (IsEquivalentObj (threeSpace P f g)) (P.three η)) := by
  have hX : IsCompleteNFoldSegal (threeSpace P f g) := isCompleteNFoldSegal_homSpace
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace P.complete _ _) _ _) _ _
  refine ⟨fun η θ h => P.three_injective η θ ?_, fun c => ?_⟩
  · exact (isEquivalentObj_iff_of_isCompleteNFoldSegal hX _ _).2
      (congrArg (Quot.lift (fun c => SSet.π₀.mk c)
        fun c c' hc => (isEquivalentObj_iff_of_isCompleteNFoldSegal hX c c').1 hc) h)
  · induction c using Quot.ind with
    | mk x =>
      obtain ⟨η, hη⟩ := P.three_surjective x
      exact ⟨η, Quot.sound hη⟩

/-- Labels by the cells of the Morita 3-category of tensor categories do not match those of a 3-uple
simplicial space all of whose spaces of 3-morphisms are path connected: the scalars `0` and `1`
would give the same 3-morphism. -/
theorem not_matchesCells_of_forall_isEquivalentObj {W : NUpleSimplicialSpace.{w} 3}
    (h : ∀ (a b : W.Obj) (f g : (W.homSpace a b).Obj) (s t : ((W.homSpace a b).homSpace f g).Obj)
      (x y : (((W.homSpace a b).homSpace f g).homSpace s t).Obj),
      IsEquivalentObj (((W.homSpace a b).homSpace f g).homSpace s t) x y)
    (obj : TensCat k → W.Obj)
    (one : ∀ {C D : TensCat k}, BimodCatB C D → (W.homSpace (obj C) (obj D)).Obj)
    (two : ∀ {C D : TensCat k} {M N : BimodCatB C D},
      (M ⟶ N) → ((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).Obj)
    (three : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N},
      (f ⟶ g) → (((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace
        (two f) (two g)).Obj) :
    ¬ TensPresentation.MatchesCells obj @one @two @three :=
  fun hW => zero_ne_one (α := k) (BimodCatB.scalar_injective_vect
    (hW.2.2.2.2.1 _ _ (h _ _ _ _ _ _ _ _)))

/-- A functor from Segal's category all of whose spaces of 3-morphisms at `⟨1⟩` are path connected,
such as a constant one at a point, is not the Morita 3-category of tensor categories. -/
theorem isEmpty_tensPresentation_of_forall_isEquivalentObj
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3)
    (h : ∀ (a b : (A.obj (1 : ℕ)).Obj) (f g : ((A.obj (1 : ℕ)).homSpace a b).Obj)
      (u v : (((A.obj (1 : ℕ)).homSpace a b).homSpace f g).Obj)
      (x y : ((((A.obj (1 : ℕ)).homSpace a b).homSpace f g).homSpace u v).Obj),
      IsEquivalentObj ((((A.obj (1 : ℕ)).homSpace a b).homSpace f g).homSpace u v) x y) :
    IsEmpty (TensPresentation k A) :=
  ⟨fun P => not_matchesCells_of_forall_isEquivalentObj h _ _ _ _ P.cells⟩

end TensCellsSanity

namespace TensPresentationSanity

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace _root_.TensorCat
open MonoidalCategory

open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)

open BrTensPresentation (arrowsOver)

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k]

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (P : TensPresentation k A)

/-- The 1-morphism that a presentation gives to a bimodule category, as a point of the space
of all 1-morphisms of `A⟨1⟩`. -/
noncomputable abbrev oneCell (P : TensPresentation k A) {C D : TensCat k} (M : BimodCatB C D) :
    ((A ⋙ arrowsFunctor 2).obj (1 : ℕ)).Obj :=
  objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one M)

/-- The 2-morphism that a presentation gives to a bimodule functor, as a point of the space of
all 2-morphisms of `A⟨1⟩`. -/
noncomputable abbrev twoCell (P : TensPresentation k A) {C D : TensCat k} {M N : BimodCatB C D}
    (f : M ⟶ N) :
    ((A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj (1 : ℕ)).Obj :=
  objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (P.two f)

/-- The 3-morphism that a presentation gives to a bimodule transformation, as a point of the
space of all 3-morphisms of `A⟨1⟩`. -/
noncomputable abbrev threeCell (P : TensPresentation k A) {C D : TensCat k} {M N : BimodCatB C D}
    {f g : M ⟶ N} (η : f ⟶ g) :
    ((A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1 ⋙ arrowsFunctor 0).obj (1 : ℕ)).Obj :=
  objMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _) (P.three η)

include P in
/-- A presented functor is a symmetric monoidal complete 3-fold Segal space, a symmetric
monoidal 3-category: it is a symmetric monoidal 3-fold Segal space and all its values are
complete. -/
theorem isSymmetricMonoidalComplete_of_tensPresentation : IsSymmetricMonoidalComplete A :=
  P.monoidal

include P in
/-- In a presentation, every value `A⟨m⟩` is complete, and not only the value `A⟨1⟩` that
carries the presentation: two objects of `A⟨m⟩` are equivalent exactly when they lie in the
same path component of its space of objects. -/
theorem isEquivalentObj_iff_π₀_mk_eq_of_tensPresentation (m : SegalGamma) (x y : (A.obj m).Obj) :
    IsEquivalentObj (A.obj m) x y ↔ SSet.π₀.mk x = SSet.π₀.mk y :=
  isEquivalentObj_iff_of_isCompleteNFoldSegal (P.complete_values m) x y

/-- In a presentation, the unit objects are exactly the objects equivalent to the object of
the category of vector spaces, and exactly the objects equivalent to the image of the object
of `A⟨0⟩` found for it: the unit of the monoidal structure is unique up to equivalence. -/
theorem isUnitObj_iff (x : (A.obj (1 : ℕ)).Obj) :
    (IsUnitObj A x ↔ IsEquivalentObj (A.obj (1 : ℕ)) (P.obj (BrTensCat.vect k).toTensCat) x) ∧
      (IsUnitObj A x ↔
        IsEquivalentObj (A.obj (1 : ℕ)) (objMap (A.map unitMorphism) P.obj_vect.2.choose) x) :=
  ⟨⟨isEquivalentObj_of_isUnitObj P.symmetricMonoidal P.complete P.obj_vect, fun h =>
      ⟨P.symmetricMonoidal, _,
        isEquivalentObj_trans_of_isCompleteNFoldSegal P.complete P.obj_vect.2.choose_spec h⟩⟩,
    isEquivalentObj_of_isUnitObj P.symmetricMonoidal P.complete
      ⟨P.symmetricMonoidal, _, IsEquivalentObj.refl _ _⟩,
    fun h => ⟨P.symmetricMonoidal, _, h⟩⟩

/-- In a presentation, the object of the category of vector spaces is a unit for the monoidal
product of every object, on either side. -/
theorem isTensorObj_obj_vect (x : (A.obj (1 : ℕ)).Obj) :
    IsTensorObj A (P.obj (BrTensCat.vect k).toTensCat) x x ∧
      IsTensorObj A x (P.obj (BrTensCat.vect k).toTensCat) x :=
  isTensorObj_of_isUnitObj P.symmetricMonoidal P.complete P.obj_vect x

/-- In a presentation, the monoidal product of objects is well defined and symmetric: two
Deligne–Kelly products of the same two tensor categories, taken in the same order or in the
two orders, give equivalent objects. -/
theorem isEquivalentObj_obj_of_product {C D E E' E'' : TensCat k} (T : TensCat.Product C D E)
    (T' : TensCat.Product C D E') (T'' : TensCat.Product D C E'') :
    IsEquivalentObj (A.obj (1 : ℕ)) (P.obj E) (P.obj E') ∧
      IsEquivalentObj (A.obj (1 : ℕ)) (P.obj E) (P.obj E'') :=
  ⟨isEquivalentObj_of_isTensorObj P.symmetricMonoidal P.complete (P.obj_product T)
      (P.obj_product T'),
    isEquivalentObj_of_isTensorObj P.symmetricMonoidal P.complete (P.obj_product T)
      (P.obj_product T'').symm⟩

/-- In a presentation, a Deligne–Kelly product of a tensor category `C` with the category of
vector spaces, on either side, gives an object equivalent to that of `C`. -/
theorem isEquivalentObj_obj_of_product_vect {C E E' : TensCat k}
    (T : TensCat.Product C (BrTensCat.vect k).toTensCat E)
    (T' : TensCat.Product (BrTensCat.vect k).toTensCat C E') :
    IsEquivalentObj (A.obj (1 : ℕ)) (P.obj E) (P.obj C) ∧
      IsEquivalentObj (A.obj (1 : ℕ)) (P.obj E') (P.obj C) :=
  ⟨isEquivalentObj_of_isTensorObj P.symmetricMonoidal P.complete (P.obj_product T)
      (isTensorObj_obj_vect P (P.obj C)).2,
    isEquivalentObj_of_isTensorObj P.symmetricMonoidal P.complete (P.obj_product T')
      (isTensorObj_obj_vect P (P.obj C)).1⟩

/-- In a presentation, the monoidal product of objects is the Deligne–Kelly product and
nothing else: when `E` is presented as the Deligne–Kelly product of `C` and `D`, an object of
`A⟨1⟩` is a monoidal product of the objects of `C` and `D` exactly when it is equivalent to
the object of `E`, and exactly when it is equivalent to the image, under the morphism
`⟨2⟩ ⟶ ⟨1⟩` of the product, of the object of `A⟨2⟩` found for this presentation of `E`. -/
theorem isTensorObj_obj_iff {C D E : TensCat k} (T : TensCat.Product C D E)
    (x : (A.obj (1 : ℕ)).Obj) :
    (IsTensorObj A (P.obj C) (P.obj D) x ↔ IsEquivalentObj (A.obj (1 : ℕ)) (P.obj E) x) ∧
      (IsTensorObj A (P.obj C) (P.obj D) x ↔ IsEquivalentObj (A.obj (1 : ℕ))
        (objMap (A.map foldMorphism) (P.obj_product T).choose) x) :=
  have hT := (P.obj_product T).choose_spec
  ⟨⟨isEquivalentObj_of_isTensorObj P.symmetricMonoidal P.complete (P.obj_product T), fun e =>
      ⟨_, hT.1, hT.2.1, isEquivalentObj_trans_of_isCompleteNFoldSegal P.complete hT.2.2 e⟩⟩,
    isEquivalentObj_of_isTensorObj P.symmetricMonoidal P.complete
      ⟨_, hT.1, hT.2.1, IsEquivalentObj.refl _ _⟩,
    fun e => ⟨_, hT.1, hT.2.1, e⟩⟩

/-- In a presentation, the monoidal products of the object of the category of vector spaces
with itself are the objects equivalent to it: the tensor product of vector spaces presents
the category of vector spaces as the Deligne–Kelly product of itself with itself. -/
theorem isTensorObj_obj_vect_vect_iff (x : (A.obj (1 : ℕ)).Obj) :
    IsTensorObj A (P.obj (BrTensCat.vect k).toTensCat) (P.obj (BrTensCat.vect k).toTensCat) x ↔
      IsEquivalentObj (A.obj (1 : ℕ)) (P.obj (BrTensCat.vect k).toTensCat) x :=
  (isTensorObj_obj_iff P (PrTensorLemmas.vectProduct k) x).1

/-- In a presentation, the identity bimodule category of a Deligne–Kelly product of `C₁` and
`C₂` gives a monoidal product of the 1-morphisms of the identity bimodule categories of `C₁`
and `C₂`, in the space of all 1-morphisms. -/
theorem isTensorObj_one_ofProduct {C₁ C₂ C : TensCat k} (T : TensCat.Product C₁ C₂ C) :
    IsTensorObj (A ⋙ arrowsFunctor 2) (oneCell P (BimodCatB.regular C₁))
      (oneCell P (BimodCatB.regular C₂)) (oneCell P (BimodCatB.regular C)) :=
  P.one_product (BimodCatB.ExternalProduct.ofProduct T)

/-- In a presentation, the identity functor of a Deligne–Kelly product `Q` of the bimodule
categories `M` and `N` gives a monoidal product of the 2-morphisms of the identity functors
of `M` and `N`, in the space of all 2-morphisms. -/
theorem isTensorObj_two_id {C₁ C₂ C D₁ D₂ D : TensCat k} {M : BimodCatB C₁ D₁}
    {N : BimodCatB C₂ D₂} {TC : TensCat.Product C₁ C₂ C} {TD : TensCat.Product D₁ D₂ D}
    {Q : BimodCatB C D} (E : BimodCatB.ExternalProduct M N TC TD Q) :
    IsTensorObj (A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1) (twoCell P (𝟙 M)) (twoCell P (𝟙 N))
      (twoCell P (𝟙 Q)) :=
  P.two_product E E (BimodCatB.isProductFunctor_id E)

/-- In a presentation, the scalar 3-endomorphisms `a` and `b` of the identity functors of the
bimodule categories `M` and `N` have the scalar `a * b` on a Deligne–Kelly product `Q` as
their monoidal product, naturally in the scalars, in the space of all 2-morphisms. -/
theorem isSymmetricTensorFamily_three_scalar {C₁ C₂ C D₁ D₂ D : TensCat k} {M : BimodCatB C₁ D₁}
    {N : BimodCatB C₂ D₂} {TC : TensCat.Product C₁ C₂ C} {TD : TensCat.Product D₁ D₂ D}
    {Q : BimodCatB C D} (E : BimodCatB.ExternalProduct M N TC TD Q) :
    IsSymmetricTensorFamily (A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
      (T := PUnit.{1}) (S := fun _ _ => k × k)
      (B := PEmpty.{1}) PEmpty.elim PEmpty.elim
      (fun _ => twoCell P (𝟙 M))
      (fun _ => twoCell P (𝟙 N))
      (fun _ => twoCell P (𝟙 Q))
      (fun s => objMap (homSpaceMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
            (P.three (BimodCatB.scalar M s.1)))
      (fun s => objMap (homSpaceMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
            (P.three (BimodCatB.scalar N s.2)))
      (fun s => objMap (homSpaceMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
            (P.three (BimodCatB.scalar Q (s.1 * s.2))))
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim) :=
  isSymmetricTensorFamily_comap (P.matchesProduct.2.2 E E) (S' := fun _ _ => k × k)
    (fun _ => ⟨(𝟙 M, 𝟙 N, 𝟙 Q), _, BimodCatB.isProductVia_id E⟩)
    (fun s => ⟨(BimodCatB.scalar M s.1, BimodCatB.scalar N s.2,
      BimodCatB.scalar Q (s.1 * s.2)), BimodCatB.isProductTransformation_scalar E s.1 s.2⟩)

/-- The monoidal product of the `Γ`-object of the natural numbers, addition, is not the
Deligne–Kelly product when every tensor category labels the number `1`: the product of the
category of vector spaces with itself would make `1` the sum of `1` and `1`. -/
theorem not_matchesProduct_gammaConst :
    ¬ TensPresentation.MatchesProduct (k := k)
      ((gammaConst 3).obj (AddCommMonCat.of (ULift.{w} ℕ)))
      (fun _ => gammaConst.ofElement 3 _ ⟨1⟩) (fun _ => NUpleSimplicialSpace.idHom _ _)
      (fun _ => NUpleSimplicialSpace.idHom _ _) (fun _ => NUpleSimplicialSpace.idHom _ _) := by
  intro h
  obtain ⟨T⟩ := TensCat.nonempty_product_vect_vect k
  exact absurd (congrArg ULift.down ((isTensorObj_gammaConst_iff _ _ _).1 (h.1.isTensorObj
    ((isSymmetricMonoidalComplete_gammaConst 3 (ULift.{w} ℕ)).2 _)
    ⟨(_, _, _), T⟩))) (by decide)

/-- Labels constant at one 3-morphism do not have the Deligne–Kelly product as their product when a
map from the 2-morphisms to the nerve of the natural numbers gives that 3-morphism the number `1`:
the category of vector spaces is its own product, so `1` would be the sum of `1` and `1`. -/
theorem not_matchesProduct_of_cellWeight {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (w : A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1 ⟶ deloopGamma.obj (AddCommMonCat.of ℕ))
    {x : (A.obj (1 : ℕ)).Obj} {f : ((A.obj (1 : ℕ)).homSpace x x).Obj}
    {θ : (((A.obj (1 : ℕ)).homSpace x x).homSpace f f).Obj}
    {e : ((((A.obj (1 : ℕ)).homSpace x x).homSpace f f).homSpace θ θ).Obj}
    {c : ((((A.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj}
    (he : objMap (homSpaceArrow _ _ _) (objMap (homSpaceMap
      (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) x x) f f) θ θ) e) = c)
    (hc : BarLabels.cellWeight w c = 1) :
    ¬ TensPresentation.MatchesProduct (k := k) A (fun _ => x) (fun _ => f) (fun _ => θ)
      (fun _ => e) := by
  intro h
  obtain ⟨T⟩ := TensCat.nonempty_product_vect_vect k
  have h' := BarLabels.weight_add_eq w
    (h.2.2 (BimodCatB.ExternalProduct.ofProduct T) (BimodCatB.ExternalProduct.ofProduct T))
    (τ := ⟨(𝟙 _, 𝟙 _, 𝟙 _), _, BimodCatB.isProductVia_id _⟩)
    ⟨(BimodCatB.scalar _ 1, BimodCatB.scalar _ 1, BimodCatB.scalar _ (1 * 1)),
      BimodCatB.isProductTransformation_scalar _ 1 1⟩
  exact one_ne_zero (hc.symm.trans ((BarLabels.weight_homMk w he).symm.trans (add_eq_left.1 h')))

/-- The monoidal product of 3-morphisms is looked at, not only that of objects, 1-morphisms and
2-morphisms: in the threefold bar construction of the natural numbers, where all these are points
and the 3-morphisms are numbers with the sum as product, some 3-morphism cannot label all bimodule
transformations. -/
theorem exists_not_matchesProduct_barGamma
    (x : (((barGamma 3).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ)).Obj) :
    ∃ e, ¬ TensPresentation.MatchesProduct (k := k) ((barGamma 3).obj (AddCommMonCat.of ℕ))
      (fun _ => x) (fun _ => NUpleSimplicialSpace.idHom _ x)
      (fun _ => NUpleSimplicialSpace.idHom _ _) (fun _ => e) :=
  (BarLabels.exists_cellWeight_three_eq ℕ 1).elim fun _ hc =>
    (BarLabels.exists_cell_three (BarLabels.isPointed_barGamma ℕ 3 1) (idHom _ (idHom _ x)) _).imp
      fun _ he => not_matchesProduct_of_cellWeight (BarLabels.toNerveThree ℕ) he hc

end TensPresentationSanity

namespace NaturalSpanSanity

open CategoryTheory CategoryTheory.Limits Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace _root_.TensorCat

open BrTensPresentation (IsNaturalSpan)

/-- The relation `PrTensor.BrTensPresentation.IsNaturalSpan` on families of triples is the
relation `TensorCat.TCPresentation.IsNaturalComposite` on the families of their components:
the two say the same, the second with the three families of objects and the three families
of arrows listed one by one. -/
theorem isNaturalSpan_iff_isNaturalComposite {m : ℕ}
    {P A B C : NUpleSimplicialSpace.{w} (m + 1)} (α : P ⟶ A) (β : P ⟶ B) (γ : P ⟶ C)
    {T : Type*} {S : T → T → Type*} (F : T → A.Obj × B.Obj × C.Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
      (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj) :
    IsNaturalSpan α β γ F Fm ↔
      TCPresentation.IsNaturalComposite α β γ (fun τ => (F τ).1) (fun τ => (F τ).2.1)
        (fun τ => (F τ).2.2) (fun s => (Fm s).1) (fun s => (Fm s).2.1)
        (fun s => (Fm s).2.2) :=
  Iff.rfl

/-- Over multisimplicial spaces all of whose levels are points any families of objects and
of arrows correspond naturally through any span: every arrow between points is invertible
and every square commutes. -/
theorem isNaturalSpan_of_isTerminal {m : ℕ} {P A B C : NUpleSimplicialSpace.{w} (m + 1)}
    (hP : ∀ K, Nonempty (IsTerminal (P.obj K))) (hA : ∀ K, Nonempty (IsTerminal (A.obj K)))
    (hB : ∀ K, Nonempty (IsTerminal (B.obj K))) (hC : ∀ K, Nonempty (IsTerminal (C.obj K)))
    (α : P ⟶ A) (β : P ⟶ B) (γ : P ⟶ C) {T : Type*} {S : T → T → Type*}
    (F : T → A.Obj × B.Obj × C.Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
      (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj) :
    IsNaturalSpan α β γ F Fm :=
  exists_naturalSpan_of_isTerminal hP hA hB hC α β γ F Fm

/-- In a constant multisimplicial space at a discrete simplicial set there are arrows only
from an object to itself, so three objects of which the first and the third differ do not
correspond through the identity span: nothing maps to both. -/
theorem not_isNaturalSpan_const_discrete {m : ℕ} {D : Type w}
    (x y z : (NUpleSimplicialSpace.const (m + 1) (discrete.obj D)).Obj) (h : x ≠ z) :
    ¬ IsNaturalSpan (𝟙 (NUpleSimplicialSpace.const (m + 1) (discrete.obj D))) (𝟙 _) (𝟙 _)
      (T := PUnit.{1}) (S := fun _ _ => PEmpty.{1}) (fun _ => (x, y, z))
      (fun s => s.elim) := by
  rintro ⟨t, a, -, c, -, -⟩
  exact h ((eq_of_homSpace_const_discrete (a ⟨⟩)).symm.trans
    (eq_of_homSpace_const_discrete (c ⟨⟩)))

/-- In the nerve of a category `C`, viewed as a 1-uple simplicial space with discrete
levels, three families of objects `x`, `y`, `z` with morphisms `f`, `g`, `h` between them
correspond naturally through the identity span exactly when one family of objects `t` is
isomorphic to all three, by isomorphisms that are natural: every index of arrows `s` has a
morphism `u` between the objects of `t` that the isomorphisms carry to `f s`, `g s` and
`h s` at once. -/
theorem isNaturalSpan_nerve_iff_exists_iso {C : Type w} [Category.{w} C] {T : Type}
    {S : T → T → Type} (x y z : T → C) (f : ∀ {τ τ' : T}, S τ τ' → (x τ ⟶ x τ'))
    (g : ∀ {τ τ' : T}, S τ τ' → (y τ ⟶ y τ')) (h : ∀ {τ τ' : T}, S τ τ' → (z τ ⟶ z τ')) :
    IsNaturalSpan (𝟙 (discreteSpace.obj (nerve C))) (𝟙 _) (𝟙 _)
        (fun τ => (nerveEquiv.symm (x τ), nerveEquiv.symm (y τ), nerveEquiv.symm (z τ)))
        (fun {τ τ'} s => ((discreteSpace.nerveHomEquiv (x τ) (x τ')).symm (f s),
          (discreteSpace.nerveHomEquiv (y τ) (y τ')).symm (g s),
          (discreteSpace.nerveHomEquiv (z τ) (z τ')).symm (h s))) ↔
      ∃ (t : T → C) (a : ∀ τ, t τ ≅ x τ) (b : ∀ τ, t τ ≅ y τ) (c : ∀ τ, t τ ≅ z τ),
        ∀ {τ τ' : T} (s : S τ τ'), ∃ u : t τ ⟶ t τ',
          u ≫ (a τ').hom = (a τ).hom ≫ f s ∧ u ≫ (b τ').hom = (b τ).hom ≫ g s ∧
            u ≫ (c τ').hom = (c τ).hom ≫ h s := by
  constructor
  · rintro ⟨t, a, b, c, hinv, hs⟩
    have ha := fun τ => (discreteSpace.isInvertibleArrow_iff (a τ)).1 (hinv τ).1
    have hb := fun τ => (discreteSpace.isInvertibleArrow_iff (b τ)).1 (hinv τ).2.1
    have hc := fun τ => (discreteSpace.isInvertibleArrow_iff (c τ)).1 (hinv τ).2.2
    refine ⟨fun τ => nerveEquiv (t τ), fun τ => @asIso _ _ _ _ (discreteSpace.homOf (a τ)) (ha τ),
      fun τ => @asIso _ _ _ _ (discreteSpace.homOf (b τ)) (hb τ),
      fun τ => @asIso _ _ _ _ (discreteSpace.homOf (c τ)) (hc τ), fun {τ τ'} s => ?_⟩
    obtain ⟨u, h₁, h₂, h₃⟩ := hs s
    have e₁ := (discreteSpace.isCommutingSquare_iff _ _ _ _).1 h₁
    have e₂ := (discreteSpace.isCommutingSquare_iff _ _ _ _).1 h₂
    have e₃ := (discreteSpace.isCommutingSquare_iff _ _ _ _).1 h₃
    rw [discreteSpace.homOf_objMap_homSpaceMap_id, discreteSpace.homOf_nerveHomEquiv_symm]
      at e₁ e₂ e₃
    exact ⟨discreteSpace.homOf u, e₁, e₂, e₃⟩
  · rintro ⟨t, a, b, c, hs⟩
    have hi : ∀ {p q : C} (e : p ≅ q), TCPresentation.IsInvertibleArrow
        (discreteSpace.obj (nerve C)) ((discreteSpace.nerveHomEquiv p q).symm e.hom) :=
      fun e => (discreteSpace.isInvertibleArrow_iff _).2
        (by rw [discreteSpace.homOf_nerveHomEquiv_symm]; exact ⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩)
    refine ⟨fun τ => nerveEquiv.symm (t τ),
      fun τ => (discreteSpace.nerveHomEquiv (t τ) (x τ)).symm (a τ).hom,
      fun τ => (discreteSpace.nerveHomEquiv (t τ) (y τ)).symm (b τ).hom,
      fun τ => (discreteSpace.nerveHomEquiv (t τ) (z τ)).symm (c τ).hom,
      fun τ => ⟨hi (a τ), hi (b τ), hi (c τ)⟩, fun {τ τ'} s => ?_⟩
    obtain ⟨u, e₁, e₂, e₃⟩ := hs s
    have k : discreteSpace.homOf (objMap (homSpaceMap (𝟙 (discreteSpace.obj (nerve C)))
        (nerveEquiv.symm (t τ)) (nerveEquiv.symm (t τ')))
          ((discreteSpace.nerveHomEquiv (t τ) (t τ')).symm u)) = u :=
      (discreteSpace.homOf_objMap_homSpaceMap_id _).trans
        (discreteSpace.homOf_nerveHomEquiv_symm u)
    have sq : ∀ {p p' : C} {ap : t τ ⟶ p} {ap' : t τ' ⟶ p'} {fp : p ⟶ p'},
        u ≫ ap' = ap ≫ fp →
          discreteSpace.homOf (objMap (homSpaceMap (𝟙 (discreteSpace.obj (nerve C)))
            (nerveEquiv.symm (t τ)) (nerveEquiv.symm (t τ')))
              ((discreteSpace.nerveHomEquiv (t τ) (t τ')).symm u)) ≫
            discreteSpace.homOf ((discreteSpace.nerveHomEquiv (t τ') p').symm ap') =
          discreteSpace.homOf ((discreteSpace.nerveHomEquiv (t τ) p).symm ap) ≫
            discreteSpace.homOf ((discreteSpace.nerveHomEquiv p p').symm fp) := by
      intro p p' ap ap' fp e
      exact (congrArg₂ (fun φ ψ => φ ≫ ψ) k (discreteSpace.homOf_nerveHomEquiv_symm ap')).trans
        (e.trans (congrArg₂ (fun φ ψ => φ ≫ ψ) (discreteSpace.homOf_nerveHomEquiv_symm ap)
          (discreteSpace.homOf_nerveHomEquiv_symm fp)).symm)
    exact ⟨(discreteSpace.nerveHomEquiv (t τ) (t τ')).symm u,
      (discreteSpace.isCommutingSquare_iff _ _ _ _).2 (sq e₁),
      (discreteSpace.isCommutingSquare_iff _ _ _ _).2 (sq e₂),
      (discreteSpace.isCommutingSquare_iff _ _ _ _).2 (sq e₃)⟩

/-- In the nerve of a partial order three objects correspond through the identity span
exactly when they are equal: the arrows that identify them with the object of the span are
invertible, and an arrow from `x` to `y` with `x < y` is not. -/
theorem isNaturalSpan_nerve_iff {P : Type w} [PartialOrder P] (x y z : P) :
    IsNaturalSpan (𝟙 (discreteSpace.obj (nerve P))) (𝟙 _) (𝟙 _)
      (T := PUnit.{1}) (S := fun _ _ => PEmpty.{1})
      (fun _ => (nerveEquiv.symm x, nerveEquiv.symm y, nerveEquiv.symm z))
      (fun s => s.elim) ↔ x = y ∧ y = z := by
  constructor
  · rintro ⟨t, a, b, c, hinv, -⟩
    obtain ⟨⟨a', -⟩, ⟨b', -⟩, ⟨c', -⟩⟩ := hinv ⟨⟩
    have hx := le_antisymm (discreteSpace.le_of_homSpace_nerve (a ⟨⟩))
      (discreteSpace.le_of_homSpace_nerve a')
    have hy := le_antisymm (discreteSpace.le_of_homSpace_nerve (b ⟨⟩))
      (discreteSpace.le_of_homSpace_nerve b')
    have hz := le_antisymm (discreteSpace.le_of_homSpace_nerve (c ⟨⟩))
      (discreteSpace.le_of_homSpace_nerve c')
    simp only [Equiv.apply_symm_apply] at hx hy hz
    exact ⟨hx.symm.trans hy, hy.symm.trans hz⟩
  · rintro ⟨rfl, rfl⟩
    have hi : TCPresentation.IsInvertibleArrow (discreteSpace.obj (nerve P))
        ((discreteSpace.obj (nerve P)).idHom (nerveEquiv.symm x)) :=
      (discreteSpace.isInvertibleArrow_iff _).2
        ((discreteSpace.homOf_idHom (nerveEquiv.symm x)).symm ▸ inferInstance)
    exact ⟨fun _ => nerveEquiv.symm x, fun _ => (discreteSpace.obj (nerve P)).idHom _,
      fun _ => (discreteSpace.obj (nerve P)).idHom _,
      fun _ => (discreteSpace.obj (nerve P)).idHom _, fun _ => ⟨hi, hi, hi⟩,
      fun s => s.elim⟩

/-! ### Labels that compose and labels that do not -/

open TensorCat.TCPresentation (homSpaceArrow)

section CompositionValues

/-- In a complete 3-fold Segal space all of whose levels are points any labels send identities
to identities and compose as in `Tens`. -/
theorem labels_tens_of_isTerminal {k : Type u} [Field k]
    {W : NUpleSimplicialSpace.{w} 3} (h1 : ∀ K, Nonempty (IsTerminal (W.obj K)))
    (hW : IsCompleteNFoldSegal W) (obj : TensCat k → W.Obj)
    (one : ∀ {C D : TensCat k}, BimodCatB C D → (W.homSpace (obj C) (obj D)).Obj)
    (two : ∀ {C D : TensCat k} {M N : BimodCatB C D},
      (M ⟶ N) → ((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).Obj)
    (three : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N},
      (f ⟶ g) → (((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace
        (two f) (two g)).Obj) :
    TensPresentation.LabelsIdentities obj @one @two @three ∧
      TensPresentation.MatchesComposition obj @one @two @three :=
  have hc1 : ∀ (X : NUpleSimplicialSpace.{w} 2) (_ : ∀ K, Nonempty (IsTerminal (X.obj K))) (K),
      Nonempty (IsTerminal ((X.curry _⦋1⦌).obj K)) :=
    fun _ hX K => hX (op ((consFunctor 1).obj (⦋1⦌, K.unop)))
  have h2 := fun a b => nonempty_isTerminal_homSpace_obj W h1 a b
  have h3 := fun a b f g => nonempty_isTerminal_homSpace_obj _ (h2 a b) f g
  have h4 := fun a b f g s t => nonempty_isTerminal_homSpace_obj _ (h3 a b f g) s t
  ⟨⟨fun _ => isEquivalentObj_of_isTerminal _ (h2 _ _) _ _,
    fun _ => isEquivalentObj_of_isTerminal _ (h3 _ _ _ _) _ _,
    fun _ => isEquivalentObj_of_isTerminal _ (h4 _ _ _ _ _ _) _ _⟩,
    hW, fun C D E => by
      have hP := nonempty_isTerminal_compSpace_obj _ h1 (obj C) (obj D) (obj E)
      have hP' := fun x y => nonempty_isTerminal_homSpace_obj _ hP x y
      refine ⟨fun _ => (nonempty_obj_of_isTerminal _ hP).some,
        fun _ => (nonempty_obj_of_isTerminal _ (hP' _ _)).some,
        BraidedDualizability.exists_squares_of_isTerminal (h2 _ _) (h2 _ _) (h2 _ _) _ _ _ _ _
          _ _,
        fun _ _ _ _ => isCompositeArrow_of_isTerminal' _ hP _ _ _,
        fun _ _ => isEquivalentObj_of_isTerminal _ (hP' _ _) _ _, fun τ τ' => ?_⟩
      intro J _ Φ₁ Φ₂ Φ₃ hΦ v
      have hQ := fun x y => nonempty_isTerminal_homSpace_obj _ (hP'
        (nonempty_obj_of_isTerminal _ hP).some (nonempty_obj_of_isTerminal _ hP).some) x y
      exact ⟨fun _ => (nonempty_obj_of_isTerminal _ (hQ _ _)).some,
        BraidedDualizability.exists_squares_of_isTerminal (hc1 _ (h2 _ _)) (hc1 _ (h2 _ _))
          (hc1 _ (h2 _ _)) _ _ _ _ _ _ _,
        fun _ _ => isCompositeArrow_of_isTerminal' _ (hP' _ _) _ _ _,
        fun _ => isEquivalentObj_of_isTerminal _ (hQ _ _) _ _⟩,
    fun {C D} M N Q => by
      have hP := nonempty_isTerminal_compSpace_obj _ (h2 (obj C) (obj D)) (one M) (one N) (one Q)
      have hP' := fun x y => nonempty_isTerminal_homSpace_obj _ hP x y
      exact ⟨fun _ => (nonempty_obj_of_isTerminal _ hP).some,
        fun _ => (nonempty_obj_of_isTerminal _ (hP' _ _)).some,
        BraidedDualizability.exists_squares_of_isTerminal (h3 _ _ _ _) (h3 _ _ _ _) (h3 _ _ _ _)
          _ _ _ _ _ _ _,
        fun _ _ => isCompositeArrow_of_isTerminal' _ hP _ _ _,
        fun _ => isEquivalentObj_of_isTerminal _ (hP' _ _) _ _⟩,
    fun _ _ => isCompositeArrow_of_isTerminal' _ (h3 _ _ _ _) _ _ _⟩

variable (N : SSet.{w})

/-- The 1-simplices of `N`, seen through the two extensions to a 3-uple simplicial space. -/
noncomputable def edgesThree : (discreteSpace.obj N).extension.extension.curry _⦋1⦌ ⟶
    NUpleSimplicialSpace.const 2 (discrete.obj (N _⦋1⦌)) where
  app k := 𝟙 _
  naturality k k' φ := by
    have h : ((discreteSpace.obj N).extension.extension.curry.obj (op ⦋1⦌)).map φ = 𝟙 _ := by
      change (N ⋙ discrete).map (𝟙 (op ⦋1⦌)) = 𝟙 _
      rw [CategoryTheory.Functor.map_id]
    rw [h]
    rfl

variable {N} {x : N _⦋0⦌}

/-- The edge of `N` that an endomorphism of a vertex in its extension gives. -/
noncomputable def edgeThree
    (u : ((discreteSpace.obj N).extension.extension.homSpace x x).Obj) : N _⦋1⦌ :=
  objMap (homSpaceArrow (discreteSpace.obj N).extension.extension x x ≫ edgesThree N) u

/-- Equivalent endomorphisms give one edge. -/
theorem edgeThree_eq {u v : ((discreteSpace.obj N).extension.extension.homSpace x x).Obj}
    (h : IsEquivalentObj _ u v) : edgeThree u = edgeThree v :=
  (isEquivalentObj_const_discrete_iff 2 _ _ _).1 (h.map _)

/-- Every loop of `N` is the edge of an endomorphism. -/
theorem exists_edgeThree_eq (e : N.Edge x x) :
    ∃ u : ((discreteSpace.obj N).extension.extension.homSpace x x).Obj,
      edgeThree u = e.edge := by
  refine ⟨(discreteSpace.homObjEquiv N x x).symm e, ?_⟩
  exact congrArg SSet.Edge.edge ((discreteSpace.homObjEquiv N x x).apply_symm_apply e)

/-- The nerve of the monoid of natural numbers, extended, is a complete 3-fold Segal space:
only `0` has an inverse. -/
theorem isCompleteNFoldSegal_nerve_nat :
    IsCompleteNFoldSegal
      (discreteSpace.obj (nerve (SingleObj (Multiplicative ℕ)))).extension.extension :=
  isCompleteNFoldSegal_extensionFunctor_obj (isCompleteNFoldSegal_extension_ofSimplicial
    ((isCompleteSegalSpace_nerve_comp_discrete_iff _).2 fun a b f hf => by
      have := hf
      refine ⟨Subsingleton.elim _ _, ?_⟩
      have hu : Multiplicative.toAdd (f : Multiplicative ℕ) = 0 :=
        Nat.eq_zero_of_add_eq_zero_right (show Multiplicative.toAdd (f : Multiplicative ℕ) +
            Multiplicative.toAdd (inv f : Multiplicative ℕ) = 0 from
          congrArg Multiplicative.toAdd (IsIso.inv_hom_id f))
      cases a; cases b
      exact Multiplicative.toAdd.injective hu))

/-- The loop `1` of the monoid of natural numbers is not its own square. -/
theorem exists_edge_not_compStruct :
    ∃ (x : (nerve (SingleObj (Multiplicative ℕ))) _⦋0⦌)
      (e : (nerve (SingleObj (Multiplicative ℕ))).Edge x x),
      IsEmpty (SSet.Edge.CompStruct e e e) := by
  let f : SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star (Multiplicative ℕ) :=
    Multiplicative.ofAdd (1 : ℕ)
  refine ⟨nerveEquiv.symm (SingleObj.star _), nerve.edgeMk f, ⟨fun c => ?_⟩⟩
  have h' := (nerve.nonempty_compStruct_iff f f f).1 ⟨c⟩
  exact absurd (congrArg Multiplicative.toAdd h' : (1 : ℕ) + 1 = 1) (by decide)

/-- Two distinct loops at the object of the one-object category of a group of order two. -/
theorem exists_edge_ne :
    ∃ e e' : (nerve (SingleObj (Multiplicative (ZMod 2)))).Edge
        (nerveEquiv.symm (SingleObj.star _)) (nerveEquiv.symm (SingleObj.star _)),
      e.edge ≠ e'.edge := by
  refine ⟨nerve.edgeMk (C := SingleObj (Multiplicative (ZMod 2)))
      (Multiplicative.ofAdd (0 : ZMod 2) : SingleObj.star _ ⟶ SingleObj.star _),
    nerve.edgeMk (C := SingleObj (Multiplicative (ZMod 2)))
      (Multiplicative.ofAdd (1 : ZMod 2) : SingleObj.star _ ⟶ SingleObj.star _), fun h => ?_⟩
  have h' := congrArg nerve.homEquiv (SSet.Edge.ext h)
  replace h' := (nerve.homEquiv_edgeMk _).symm.trans (h'.trans (nerve.homEquiv_edgeMk _))
  exact absurd (congrArg Multiplicative.toAdd h') (by decide : (0 : ZMod 2) ≠ 1)

variable {k : Type u} [Field k]

/-- The labels constant at a loop `u` and at its identities send identities of `Tens` to
identities. -/
abbrev ConstLabelsIdentities (k : Type u) [Field k] {W : NUpleSimplicialSpace.{w} 3} {x : W.Obj}
    (u : (W.homSpace x x).Obj) : Prop :=
  TensPresentation.LabelsIdentities (k := k) (W := W) (fun _ => x) (fun _ => u)
    (fun _ => idHom (W.homSpace x x) u)
    (fun _ => idHom ((W.homSpace x x).homSpace u u) (idHom (W.homSpace x x) u))

/-- The labels constant at a loop `u` and at its identities compose as in `Tens`. -/
abbrev ConstMatchesCompositionTens (k : Type u) [Field k] {W : NUpleSimplicialSpace.{w} 3}
    {x : W.Obj} (u : (W.homSpace x x).Obj) : Prop :=
  TensPresentation.MatchesComposition (k := k) (W := W) (fun _ => x) (fun _ => u)
    (fun _ => idHom (W.homSpace x x) u)
    (fun _ => idHom ((W.homSpace x x).homSpace u u) (idHom (W.homSpace x x) u))

/-- Constant labels of `Tens` that label identities by identities have the identity as their
constant 1-morphism. -/
theorem isEquivalentObj_idHom_of_labelsIdentities {W : NUpleSimplicialSpace.{w} 3}
    {x : W.Obj} {u : (W.homSpace x x).Obj}
    (h : ConstLabelsIdentities k u) :
    IsEquivalentObj (W.homSpace x x) u (W.idHom x) :=
  h.1 (BrTensCat.vect k).toTensCat

/-- In the extension of a simplicial set at most one loop at a vertex can be the constant label
of a family that labels the identities of `Tens` by identities. -/
theorem edgeThree_eq_of_labelsIdentities {N : SSet.{w}} {x : N _⦋0⦌}
    {u v : ((discreteSpace.obj N).extension.extension.homSpace x x).Obj}
    (hu : ConstLabelsIdentities k (W := (discreteSpace.obj N).extension.extension) u)
    (hv : ConstLabelsIdentities k (W := (discreteSpace.obj N).extension.extension) v) :
    edgeThree u = edgeThree v :=
  (edgeThree_eq (isEquivalentObj_idHom_of_labelsIdentities hu)).trans
    (edgeThree_eq (isEquivalentObj_idHom_of_labelsIdentities hv)).symm

/-- Labels need not send the identities of `Tens` to identities: in the nerve of the group of
order two, extended, the constant labels at one of the two endomorphisms do not. -/
theorem exists_not_labelsIdentities :
    ∃ (W : NUpleSimplicialSpace.{0} 3) (x : W.Obj) (u : (W.homSpace x x).Obj),
      ¬ ConstLabelsIdentities k u := by
  obtain ⟨e, e', he⟩ := exists_edge_ne
  obtain ⟨u, hu⟩ := exists_edgeThree_eq e
  obtain ⟨u', hu'⟩ := exists_edgeThree_eq e'
  let N := nerve (SingleObj (Multiplicative (ZMod 2)))
  let x : N _⦋0⦌ := nerveEquiv.symm (SingleObj.star _)
  by_cases hid : edgeThree u = edgeThree (N := N) (x := x)
      ((discreteSpace.obj N).extension.extension.idHom x)
  · exact ⟨_, _, u', fun h => he (hu.symm.trans ((hid.trans
      (edgeThree_eq (isEquivalentObj_idHom_of_labelsIdentities h)).symm).trans hu'))⟩
  · exact ⟨_, _, u, fun h => hid (edgeThree_eq (isEquivalentObj_idHom_of_labelsIdentities h))⟩

/-- Labels that compose as in `Tens` label a relative Deligne–Kelly product by a composite. -/
theorem isCompositeArrow_one_of_matchesComposition_tens {W : NUpleSimplicialSpace.{w} 3}
    {obj : TensCat k → W.Obj}
    {one : ∀ {C D : TensCat k}, BimodCatB C D → (W.homSpace (obj C) (obj D)).Obj}
    {two : ∀ {C D : TensCat k} {M N : BimodCatB C D},
      (M ⟶ N) → ((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).Obj}
    {three : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N},
      (f ⟶ g) → (((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace
        (two f) (two g)).Obj}
    (h : TensPresentation.MatchesComposition obj @one @two @three) {B C D : TensCat k}
    {M : BimodCatB B C} {N : BimodCatB C D} {Q : BimodCatB B D}
    (c : BimodCatB.Composite M N Q) : IsCompositeArrow W (one M) (one N) (one Q) :=
  TensCellsSanity.isCompositeArrow_of_isNaturalSpan
    (h.2.1 B C D).choose_spec.choose_spec.1.isNaturalSpan ⟨(M, N, Q), c⟩

/-- Constant labels that compose as in `Tens` have an idempotent constant 1-morphism: the
identity bimodule category is the relative Deligne–Kelly product of itself with itself. -/
theorem isCompositeArrow_self_of_matchesComposition_tens {W : NUpleSimplicialSpace.{w} 3}
    {x : W.Obj} {u : (W.homSpace x x).Obj}
    (h : ConstMatchesCompositionTens k u) :
    IsCompositeArrow W u u u :=
  isCompositeArrow_one_of_matchesComposition_tens h
    (BimodCatB.Composite.ofLeftAction (BimodCatB.regular (BrTensCat.vect k).toTensCat))

/-- Labels in a complete 3-fold Segal space need not compose as in `Tens`: in the monoid of
natural numbers, extended, the constant labels at `1` do not, as `1 + 1 ≠ 1`. -/
theorem exists_not_matchesComposition_tens :
    ∃ (W : NUpleSimplicialSpace.{0} 3) (x : W.Obj) (u : (W.homSpace x x).Obj),
      IsCompleteNFoldSegal W ∧
      ¬ ConstMatchesCompositionTens k u := by
  obtain ⟨x, e, he⟩ := exists_edge_not_compStruct
  refine ⟨(discreteSpace.obj (nerve (SingleObj (Multiplicative ℕ)))).extension.extension, x,
    (discreteSpace.homObjEquiv (nerve (SingleObj (Multiplicative ℕ))) x x).symm e,
    isCompleteNFoldSegal_nerve_nat, fun h => ?_⟩
  obtain ⟨c⟩ := discreteSpace.nonempty_compStruct_of_isCompositeArrow_extension _
    (isCompositeArrow_self_of_matchesComposition_tens h)
  rw [Equiv.apply_symm_apply] at c
  exact he.false c

end CompositionValues

end NaturalSpanSanity

namespace TensCompositionSanity

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace _root_.TensorCat

open BrTensPresentation (IsNaturalSpan)

open TensPresentation (IsSpanFamily InducedTriple PresentedComposite)

/-- Objects and arrows correspond naturally through a span exactly when some witnesses in the
middle of the span carry them as a family. -/
theorem exists_isSpanFamily_iff {m : ℕ} {P A B C : NUpleSimplicialSpace.{w} (m + 1)}
    (α : P ⟶ A) (β : P ⟶ B) (γ : P ⟶ C) {T : Type*} {S : T → T → Type*}
    (F : T → A.Obj × B.Obj × C.Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
      (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj) :
    (∃ (t : T → P.Obj) (u : ∀ {τ τ' : T}, S τ τ' → (P.homSpace (t τ) (t τ')).Obj),
      IsSpanFamily α β γ F Fm t u) ↔ IsNaturalSpan α β γ F Fm := by
  refine ⟨fun ⟨t, u, h⟩ => h.isNaturalSpan, fun ⟨t, a, b, c, hinv, hs⟩ => ?_⟩
  choose u hu using @hs
  exact ⟨t, @u, a, b, c, hinv, @hu⟩

/-- In the nerve of a category, witnesses carry three families of objects and of morphisms
exactly when one family of objects is isomorphic to all three, naturally in the morphisms. -/
theorem exists_isSpanFamily_nerve_iff_exists_iso {C : Type w} [Category.{w} C] {T : Type}
    {S : T → T → Type} (x y z : T → C) (f : ∀ {τ τ' : T}, S τ τ' → (x τ ⟶ x τ'))
    (g : ∀ {τ τ' : T}, S τ τ' → (y τ ⟶ y τ')) (h : ∀ {τ τ' : T}, S τ τ' → (z τ ⟶ z τ')) :
    (∃ (t : T → (discreteSpace.obj (nerve C)).Obj)
      (u : ∀ {τ τ' : T}, S τ τ' → ((discreteSpace.obj (nerve C)).homSpace (t τ) (t τ')).Obj),
      IsSpanFamily (𝟙 (discreteSpace.obj (nerve C))) (𝟙 _) (𝟙 _)
        (fun τ => (nerveEquiv.symm (x τ), nerveEquiv.symm (y τ), nerveEquiv.symm (z τ)))
        (fun {τ τ'} s => ((discreteSpace.nerveHomEquiv (x τ) (x τ')).symm (f s),
          (discreteSpace.nerveHomEquiv (y τ) (y τ')).symm (g s),
          (discreteSpace.nerveHomEquiv (z τ) (z τ')).symm (h s))) t u) ↔
      ∃ (t : T → C) (a : ∀ τ, t τ ≅ x τ) (b : ∀ τ, t τ ≅ y τ) (c : ∀ τ, t τ ≅ z τ),
        ∀ {τ τ' : T} (s : S τ τ'), ∃ v : t τ ⟶ t τ',
          v ≫ (a τ').hom = (a τ).hom ≫ f s ∧ v ≫ (b τ').hom = (b τ).hom ≫ g s ∧
            v ≫ (c τ').hom = (c τ).hom ≫ h s :=
  (exists_isSpanFamily_iff _ _ _ _ _).trans
    (NaturalSpanSanity.isNaturalSpan_nerve_iff_exists_iso x y z f g h)

/-- In the nerve of a partial order, a witness carries three objects exactly when they are
equal. -/
theorem exists_isSpanFamily_nerve_iff {P : Type w} [PartialOrder P] (x y z : P) :
    (∃ (t : PUnit.{1} → (discreteSpace.obj (nerve P)).Obj)
      (u : ∀ {τ τ' : PUnit.{1}}, PEmpty.{1} →
        ((discreteSpace.obj (nerve P)).homSpace (t τ) (t τ')).Obj),
      IsSpanFamily (𝟙 (discreteSpace.obj (nerve P))) (𝟙 _) (𝟙 _)
        (S := fun _ _ => PEmpty.{1})
        (fun _ => (nerveEquiv.symm x, nerveEquiv.symm y, nerveEquiv.symm z))
        (fun s => s.elim) t u) ↔ x = y ∧ y = z :=
  (exists_isSpanFamily_iff _ _ _ _ _).trans (NaturalSpanSanity.isNaturalSpan_nerve_iff x y z)

/-- On the composites that the left actions give, the identity functor and `F` complete to an
induced triple by the functors isomorphic to `F` and by no other. -/
theorem exists_inducedTriple_ofLeftAction_iff {k : Type u} [Field k] {A B : TensCat k}
    {M M' : BimodCatB A B} (F H : M ⟶ M') :
    (∃ s : InducedTriple (k := k)
        ⟨(BimodCatB.regular A, M, M), BimodCatB.Composite.ofLeftAction M⟩
        ⟨(BimodCatB.regular A, M', M'), BimodCatB.Composite.ofLeftAction M'⟩,
      s.1 = (𝟙 _, F, H)) ↔ Nonempty (H ≅ F) := by
  refine Iff.trans ⟨?_, fun h => ⟨⟨(𝟙 _, F, H), h⟩, rfl⟩⟩
    (BimodCatB.isInducedFunctor_ofLeftAction_iff F H)
  rintro ⟨⟨s, hs⟩, rfl⟩
  exact hs

section Triples

variable {k : Type u} [Field k] {C D E : TensCat k}

/-- Induced triples compose, and three identity functors are one, so that the laws of
`PrTensor.TensPresentation.MatchesComposition` on composites and on identities of triples speak of
all of them. -/
theorem exists_inducedTriple_comp_and_id {τ τ' τ'' : PresentedComposite C D E}
    (s : InducedTriple τ τ') (s' : InducedTriple τ' τ'') :
    (∃ s'' : InducedTriple τ τ'',
        s''.1 = (s.1.1 ≫ s'.1.1, s.1.2.1 ≫ s'.1.2.1, s.1.2.2 ≫ s'.1.2.2)) ∧
      ∃ i : InducedTriple τ τ, i.1 = (𝟙 _, 𝟙 _, 𝟙 _) :=
  ⟨⟨⟨_, s.2.comp s'.2⟩, rfl⟩, ⟨⟨_, BimodCatB.isInducedFunctor_id τ.2⟩, rfl⟩⟩

/-- All transformations induced on two composites `c` and `c'` lie in one induced diagram, indexed
by all pairs of functors and of transformations: the induced diagrams are those pulled back from it,
up to isomorphism. -/
theorem exists_forall_isInducedDiagram_iff {M M' : BimodCatB C D} {N N' : BimodCatB D E}
    {Q Q' : BimodCatB C E} (c : BimodCatB.Composite M N Q) (c' : BimodCatB.Composite M' N' Q') :
    ∃ Ω : (M ⟶ M') × (N ⟶ N') ⥤ (Q ⟶ Q'), ∀ {J : Type*} [Category J] (Φ₁ : J ⥤ (M ⟶ M'))
      (Φ₂ : J ⥤ (N ⟶ N')) (Φ₃ : J ⥤ (Q ⟶ Q')),
      BimodCatB.IsInducedDiagram c c' Φ₁ Φ₂ Φ₃ ↔ Nonempty (Φ₃ ≅ Φ₁.prod' Φ₂ ⋙ Ω) := by
  obtain ⟨Ω, h⟩ := BimodCatB.exists_isInducedDiagram c c'
    (CategoryTheory.Prod.fst (M ⟶ M') (N ⟶ N')) (CategoryTheory.Prod.snd (M ⟶ M') (N ⟶ N'))
  refine ⟨Ω, fun Φ₁ Φ₂ Φ₃ => ?_⟩
  have h' : BimodCatB.IsInducedDiagram c c' Φ₁ Φ₂ (Φ₁.prod' Φ₂ ⋙ Ω) := h.comp_functor (Φ₁.prod' Φ₂)
  exact ⟨fun H => H.nonempty_iso h', fun ⟨η⟩ => h'.of_iso η.symm⟩

end Triples

open FurtherTheory.FusionLoops.HigherCat (hoCat_homMk_comp_eq_of_isCommutingSquare
  isIso_hoCat_homMk_of_isInvertibleArrow) in
/-- Witnesses in the middle of a span that are identities carry identities: if the arrow `u s` of a
family through a span is equivalent to an identity arrow, then so are the three arrows that it
carries. -/
theorem isEquivalentObj_idHom_of_isSpanFamily {m : ℕ} {P A B C : NUpleSimplicialSpace.{w} (m + 1)}
    {α : P ⟶ A} {β : P ⟶ B} {γ : P ⟶ C} (hA : IsNFoldSegal A) (hB : IsNFoldSegal B)
    (hC : IsNFoldSegal C) {T : Type*} {S : T → T → Type*} {F : T → A.Obj × B.Obj × C.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
      (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj}
    {t : T → P.Obj} {u : ∀ {τ τ' : T}, S τ τ' → (P.homSpace (t τ) (t τ')).Obj}
    (h : IsSpanFamily α β γ F Fm t u) {τ : T} {s : S τ τ}
    (hs : IsEquivalentObj (P.homSpace (t τ) (t τ)) (u s) (P.idHom (t τ))) :
    IsEquivalentObj _ (Fm s).1 (A.idHom (F τ).1) ∧
      IsEquivalentObj _ (Fm s).2.1 (B.idHom (F τ).2.1) ∧
      IsEquivalentObj _ (Fm s).2.2 (C.idHom (F τ).2.2) := by
  have key : ∀ {Y : NUpleSimplicialSpace.{w} (m + 1)} (_ : IsNFoldSegal Y) (φ : P ⟶ Y) {y : Y.Obj}
      {a : (Y.homSpace (objMap φ (t τ)) y).Obj} {f : (Y.homSpace y y).Obj}
      (_ : TCPresentation.IsInvertibleArrow Y a)
      (_ : TCPresentation.IsCommutingSquare Y (objMap (homSpaceMap φ (t τ) (t τ)) (u s)) a a f),
      IsEquivalentObj _ f (Y.idHom y) := by
    intro Y hY φ y a f ha hf
    have := isIso_hoCat_homMk_of_isInvertibleArrow ha
    have e := hoCat_homMk_comp_eq_of_isCommutingSquare hf
    rw [← hoCat.map_map_homMk, hoCat.homMk_eq_of_isEquivalentObj hs, hoCat.homMk_idHom,
      CategoryTheory.Functor.map_id] at e
    exact (HoCatSanity.hoCat.homMk_eq_iff_of_isNFoldSegal hY _ _).1 (((cancel_epi (hoCat.homMk a)).1
      (e.symm.trans ((Category.id_comp _).trans (Category.comp_id _).symm))).trans
        (hoCat.homMk_idHom y).symm)
  obtain ⟨a, b, c, hinv, hu⟩ := h
  exact ⟨key hA α (hinv τ).1 (hu s).1, key hB β (hinv τ).2.1 (hu s).2.1,
    key hC γ (hinv τ).2.2 (hu s).2.2⟩

/-- Labels that compose as in `Tens` label the identity functor of a bimodule category and the
identity transformation of a bimodule functor by identities, though only compositions are asked
for. -/
theorem isEquivalentObj_id_of_matchesComposition {k : Type u} [Field k]
    {W : NUpleSimplicialSpace.{w} 3} {obj : TensCat k → W.Obj}
    {one : ∀ {C D : TensCat k}, BimodCatB C D → (W.homSpace (obj C) (obj D)).Obj}
    {two : ∀ {C D : TensCat k} {M N : BimodCatB C D},
      (M ⟶ N) → ((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).Obj}
    {three : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N},
      (f ⟶ g) → (((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace
        (two f) (two g)).Obj}
    (h : TensPresentation.MatchesComposition obj @one @two @three) {C D : TensCat k}
    {M N : BimodCatB C D} (f : M ⟶ N) :
    IsEquivalentObj _ (two (𝟙 M)) ((W.homSpace (obj C) (obj D)).idHom (one M)) ∧
      IsEquivalentObj _ (three (𝟙 f))
        (((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).idHom (two f)) := by
  have hS : ∀ X Y : TensCat k, IsNFoldSegal (W.homSpace (obj X) (obj Y)) := fun X Y =>
    h.1.1.homSpace _ _
  constructor
  · obtain ⟨t, u, hu, -, hid, -⟩ := h.2.1 C C D
    exact (isEquivalentObj_idHom_of_isSpanFamily (hS _ _) (hS _ _) (hS _ _) hu
      (τ := ⟨(BimodCatB.regular C, M, M), BimodCatB.Composite.ofLeftAction M⟩)
      (s := ⟨(𝟙 _, 𝟙 _, 𝟙 _), BimodCatB.isInducedFunctor_id _⟩) (hid _ rfl)).2.1
  · obtain ⟨t, u, hu, -, hid⟩ := h.2.2.1 M N N
    exact (isEquivalentObj_idHom_of_isSpanFamily ((hS _ _).homSpace _ _) ((hS _ _).homSpace _ _)
      ((hS _ _).homSpace _ _) hu (τ := (f, 𝟙 N)) (s := 𝟙 (f, 𝟙 N)) (hid _)).1

end TensCompositionSanity

namespace BimodCatB

open CategoryTheory MonoidalCategory

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

/-- Composition of bimodule categories is bilinear on scalars: on every composite `Q` of `M` and
`N`, the scalars `f z` on `M` and `g z` on `N` induce the scalars `f z * g z` on `Q`. -/
theorem Composite.isInducedDiagram_scalarDiagram {k : Type u} [Field k] {A B C : TensCat k}
    {M : BimodCatB A B} {N : BimodCatB B C} {Q : BimodCatB A C} (c : Composite M N Q) {G : Type*}
    [Monoid G] (f g : G →* k) :
    IsInducedDiagram c c (scalarDiagram M f) (scalarDiagram N g) (scalarDiagram Q (f * g)) := by
  refine ⟨fun _ _ _ => Iso.refl _, fun _ => ⟨?_, ?_, ?_, ?_⟩, fun z m n => ?_⟩
  · intro m m' n n' f g
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro m b n
    change (c.functor.balancing m b n).hom ≫ 𝟙 _ ≫ (c.functor.functor.obj m).map (𝟙 _) =
      𝟙 _ ≫ (c.functor.functor.map (𝟙 _)).app n ≫ (c.functor.balancing m b n).hom
    simp
  · intro a m n
    change δₗ (c.functor.functor.flip.obj n) a m ≫ 𝟙 _ ≫ (a ⊴ₗ 𝟙 _) =
      𝟙 _ ≫ (c.functor.functor.map (𝟙 _)).app n ≫ δₗ (c.functor.functor.flip.obj n) a m
    simp
  · intro m n b
    change δᵣ (c.functor.functor.obj m) n b ≫ 𝟙 _ ≫ (𝟙 _ ⊵ᵣ b) =
      𝟙 _ ≫ (c.functor.functor.obj m).map (𝟙 _) ≫ δᵣ (c.functor.functor.obj m) n b
    simp
  · have hl := ((c.isRelativeDeligneKellyProduct.isCocontinuousBilinear.1 m).2.1).map_smul
      (𝟙 n) (g z)
    have hr := ((c.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 n).2.1).map_smul
      (𝟙 m) (f z)
    change ((f z * g z) • 𝟙 ((c.functor.functor.obj m).obj n)) ≫ 𝟙 _ =
      𝟙 _ ≫ (c.functor.functor.map (f z • 𝟙 m)).app n ≫
        (c.functor.functor.obj m).map (g z • 𝟙 n)
    have hl' : (c.functor.functor.obj m).map (g z • 𝟙 n) =
        g z • 𝟙 ((c.functor.functor.obj m).obj n) :=
      hl.trans (congrArg (g z • ·) ((c.functor.functor.obj m).map_id n))
    have hr' : (c.functor.functor.map (f z • 𝟙 m)).app n =
        f z • 𝟙 ((c.functor.functor.obj m).obj n) :=
      hr.trans (congrArg (f z • ·) ((c.functor.functor.flip.obj n).map_id m))
    rw [hl', hr', Category.comp_id, Category.id_comp, Linear.smul_comp, Linear.comp_smul,
      Category.comp_id, smul_smul, mul_comm]

end BimodCatB

namespace BrTensPresentation

open BrTensPresentation (IsFlip)

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

/-- Every Deligne–Kelly product of `X` and `Y` has a flip: read with its variables exchanged it is
one of `Y` and `X`. -/
theorem exists_isFlip {k : Type u} [Field k] {X Y P : BrTensCat k} (T : BrTensCat.Product X Y P) :
    ∃ T' : BrTensCat.Product Y X P, IsFlip T.functor T'.functor := by
  let _ : (CategoryTheory.Prod.swap Y.carrier X.carrier).Monoidal :=
    Functor.CoreMonoidal.toMonoidal
      { εIso := Iso.refl _
        μIso := fun _ _ => Iso.refl _ }
  have hμ : ∀ p q : Y.carrier × X.carrier,
      μ (CategoryTheory.Prod.swap Y.carrier X.carrier ⋙ T.functor) p q =
        μ T.functor (p.2, p.1) (q.2, q.1) := fun p q =>
    (congrArg (μ T.functor (p.2, p.1) (q.2, q.1) ≫ ·) (T.functor.map_id _)).trans
      (Category.comp_id _)
  refine ⟨{ functor := CategoryTheory.Prod.swap Y.carrier X.carrier ⋙ T.functor
            isProdBraided := fun a a' b b' => ?_
            isDeligneKellyProduct := T.isDeligneKellyProduct.flip k },
    fun _ => Iso.refl _, fun f => ?_, fun p q => ?_, ?_⟩
  · rw [hμ, hμ]
    exact T.isProdBraided b b' a a'
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (by
      rw [hμ]
      exact ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm)
  · exact (Category.comp_id _).trans
      ((congrArg (ε T.functor ≫ ·) (T.functor.map_id _)).trans (Category.comp_id _)).symm

/-- A flip exchanges the factors: the first projection of pairs of vector spaces is no flip of
itself, with any monoidal structures, as `k` is not isomorphic to `0`. -/
theorem not_isFlip_fst_fst_moduleCat (k : Type u) [Field k]
    (h h' : (CategoryTheory.Prod.fst (ModuleCat.{u} k) (ModuleCat.{u} k)).Monoidal) :
    ¬ @IsFlip _ _ _ _ _ _ _ _ _ (CategoryTheory.Prod.fst (ModuleCat.{u} k) (ModuleCat.{u} k))
      (CategoryTheory.Prod.fst (ModuleCat.{u} k) (ModuleCat.{u} k)) h h' := fun ⟨φ, _⟩ =>
  PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
    ((ModuleCat.isZero_of_subsingleton (ModuleCat.of k PUnit.{u + 1})).of_iso
      (φ (𝟙_ (ModuleCat.{u} k), ModuleCat.of k PUnit.{u + 1})))

attribute [local instance] SingleObj.commMonoidalCategory

/-- A flip exchanges the factors: the first projection of pairs of integers, seen as morphisms
of a category with one object, is not a flip of itself, because no conjugation turns `(1, 0)` into
`(0, 1)`. -/
theorem not_isFlip_fst_fst_singleObj :
    let _ : (CategoryTheory.Prod.fst (SingleObj (Multiplicative ℤ))
        (SingleObj (Multiplicative ℤ))).Monoidal :=
      Functor.CoreMonoidal.toMonoidal
        { εIso := Iso.refl _
          μIso := fun _ _ => Iso.refl _ }
    ¬ IsFlip (CategoryTheory.Prod.fst (SingleObj (Multiplicative ℤ))
        (SingleObj (Multiplicative ℤ)))
      (CategoryTheory.Prod.fst (SingleObj (Multiplicative ℤ))
        (SingleObj (Multiplicative ℤ))) := by
  rintro _ ⟨φ, hn, -, -⟩
  let o : SingleObj (Multiplicative ℤ) := SingleObj.star _
  let v : Multiplicative ℤ := (φ (o, o)).hom
  have h : v * Multiplicative.ofAdd 1 = 1 * v :=
    hn (p := (o, o)) (q := (o, o)) (Prod.mkHom (Multiplicative.ofAdd (1 : ℤ)) (𝟙 o))
  rw [one_mul, mul_eq_left] at h
  exact absurd (congrArg Multiplicative.toAdd h) (by decide : (1 : ℤ) ≠ 0)

/-- The carry in the addition of two residues modulo two. -/
def carry (a b : Multiplicative (ZMod 2)) : Multiplicative ℤ :=
  Multiplicative.ofAdd (if a.toAdd = 1 ∧ b.toAdd = 1 then 1 else 0)

/-- An integer as an automorphism of the object of the category of the integers. -/
def autOf (m : Multiplicative ℤ) :
    SingleObj.star (Multiplicative ℤ) ≅ SingleObj.star (Multiplicative ℤ) where
  hom := m
  inv := (m⁻¹ : Multiplicative ℤ)
  hom_inv_id := inv_mul_cancel m
  inv_hom_id := mul_inv_cancel m

/-- A flip respects the tensor product: two functors to the one-object category of the integers
that differ by the exchange of the factors through a natural isomorphism need not be flips of each
other. The first is strictly monoidal, the structure of the second is the carry. -/
theorem exists_natural_iso_not_isFlip :
    ∃ (F : Discrete (Multiplicative (ZMod 2)) × Discrete PUnit.{1} ⥤ SingleObj (Multiplicative ℤ))
      (G : Discrete PUnit.{1} × Discrete (Multiplicative (ZMod 2)) ⥤ SingleObj (Multiplicative ℤ))
      (_ : F.Monoidal) (_ : G.Monoidal),
      Nonempty (F ≅ CategoryTheory.Prod.swap _ _ ⋙ G) ∧ ¬ IsFlip F G := by
  let F : Discrete (Multiplicative (ZMod 2)) × Discrete PUnit.{1} ⥤ SingleObj (Multiplicative ℤ) :=
    (Functor.const _).obj (SingleObj.star _)
  let G : Discrete PUnit.{1} × Discrete (Multiplicative (ZMod 2)) ⥤ SingleObj (Multiplicative ℤ) :=
    (Functor.const _).obj (SingleObj.star _)
  let hF : F.Monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }
  let hG : G.Monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun p q => autOf (carry p.2.as q.2.as)
      μIso_hom_natural_left := fun {p q} f r => by
        change carry q.2.as r.2.as * 1 = 1 * carry p.2.as r.2.as
        rw [Discrete.eq_of_hom f.2, mul_one, one_mul]
      μIso_hom_natural_right := fun {p q} r f => by
        change carry r.2.as q.2.as * 1 = 1 * carry r.2.as p.2.as
        rw [Discrete.eq_of_hom f.2, mul_one, one_mul]
      associativity := fun p q r => show (1 * carry (p.2.as * q.2.as) r.2.as) *
          carry p.2.as q.2.as = (carry p.2.as (q.2.as * r.2.as) * carry q.2.as r.2.as) * 1 from
        (by decide : ∀ x y z : Multiplicative (ZMod 2),
          (1 * carry (x * y) z) * carry x y = (carry x (y * z) * carry y z) * 1) _ _ _
      left_unitality := fun p => show 1 = (1 * carry 1 p.2.as) * 1 from
        (by decide : ∀ x : Multiplicative (ZMod 2), 1 = (1 * carry 1 x) * 1) _
      right_unitality := fun p => show 1 = (1 * carry p.2.as 1) * 1 from
        (by decide : ∀ x : Multiplicative (ZMod 2), 1 = (1 * carry x 1) * 1) _ }
  refine ⟨F, G, hF, hG, ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl⟩, ?_⟩
  rintro ⟨φ, -, hm, hu⟩
  let f : Multiplicative (ZMod 2) → Multiplicative ℤ := fun x => (φ (⟨x⟩, ⟨⟨⟩⟩)).hom
  let one : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have h : f (one * one) * 1 = carry one one * (f one * f one) := hm (⟨one⟩, ⟨⟨⟩⟩) (⟨one⟩, ⟨⟨⟩⟩)
  have h₀ : f 1 * 1 = 1 := hu
  have h₁ : (f (one * one)).toAdd + 0 = 1 + ((f one).toAdd + (f one).toAdd) :=
    congrArg Multiplicative.toAdd h
  have h₂ : (f 1).toAdd + 0 = 0 := congrArg Multiplicative.toAdd h₀
  rw [show one * one = 1 by decide] at h₁
  omega

end BrTensPresentation

end PrTensor
