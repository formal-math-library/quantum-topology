/-
Categories of basics and entrance ∞-categories.
-/
import Canon.Topology.Stratified.Conical.BasicsNerve
import Canon.InfinityCat.Cofinal
import Canon.InfinityCat.OverSlice
import Canon.InfinityCat.FullSubcomplex

/-!
# Categories of basics and entrance ∞-categories

A category of basics is a right fibration over the ∞-category of basics. Every singular manifold
`Z` has its entrance ∞-category, the ∞-category of basics over `Z`.

## Main definitions

* `CategoryOfBasics`: a right fibration over the ∞-category of basics.
* `Entrance Z`, `Entrance.isoClass Z B`: the entrance ∞-category of `Z` and its piece at the
  isomorphism class of a basic `B`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

noncomputable section

/-- A category of basics: an ∞-category `B` with a functor to the ∞-category `Bsc` of basics
which is a right fibration.

See more: ayala-francis-tanaka-stratified p.9
See more: ayala-francis-tanaka-stratified p.9
Convention: simplicial sets model ∞-categories and `Bsc` is the coherent nerve of its simplicial
category; the source's theorem that this nerve is an ∞-category makes the source of a right
fibration over it one, so that is no separate condition. -/
structure CategoryOfBasics where
  /-- The ∞-category `B`. -/
  carrier : SSet.{1}
  /-- The functor `B → Bsc`. -/
  toBsc : carrier ⟶ bscNerve
  isRightFibration : InfinityCat.IsRightFibration toBsc

/-- The entrance ∞-category `Entr(Z) = Bsc_{/Z}` of a singular manifold `Z`: the full simplicial
subset of the slice of singular manifolds over `Z` on the objects whose underlying singular
manifold is a basic.

See more: ayala-francis-tanaka-stratified p.22
See more: ayala-francis-tanaka-stratified p.22
Convention: the slice is the fat slice, equivalent to Joyal's; as basics form a full ∞-subcategory,
`Bsc ×_Snglr Snglr_{/Z}` is this full simplicial subset of the slice. -/
def Entrance (Z : SnglrInfty) :
    (InfinityCat.altSliceOver (Y := Δ[0]) (SSet.const (snglrNerve.vertex Z))).Subcomplex :=
  InfinityCat.fullSubcomplex _
    {s | (snglrNerve.space ((InfinityCat.altSliceOver.forget _).app _ s)).IsBasic}

/-- The piece `Entr_[B](Z)` of the entrance ∞-category: the full simplicial subset of `Entr(Z)` on
the basics over `Z` which are isomorphic to the basic `B`.

See more: ayala-francis-tanaka-stratified p.22
See more: ayala-francis-tanaka-stratified p.22
Convention: isomorphic means conically smoothly isomorphic. -/
def Entrance.isoClass (Z : SnglrInfty) (B : BscInfty) :
    (InfinityCat.altSliceOver (Y := Δ[0]) (SSet.const (snglrNerve.vertex Z))).Subcomplex :=
  Entrance Z ⊓ InfinityCat.fullSubcomplex _
    {s | Nonempty (Snglr.of (snglrNerve.space ((InfinityCat.altSliceOver.forget _).app _ s)) ≅
      Snglr.of B.toSnglr.space)}
