/-
The dichromatic invariant of a pivotal functor.
-/
import Canon.Kirby.Dotted
import Canon.QuantumInvariant.ClosureSurgery
import Canon.ReshetikhinTuraev.Invariant
import Canon.TensorCat.Centralizer
import Canon.TensorCat.PivotalFunctor
import Canon.TensorCat.SemisimpleSpherical
import Canon.TensorCat.SphericalFusion
import Canon.TensorCat.TwistPivotal

/-!
# The dichromatic invariant of a pivotal functor

Let `C` be a spherical fusion category, let `D` be a ribbon fusion category with twist `θ`, and
let `F : C ⥤ D` be a pivotal functor.  The Kirby colour `Ω_C` is the formal combination
`∑ (dim X) X` of the simple objects, one from each isomorphism class, and `FΩ_C` is its image
`∑ (dim X) FX`.  A framed link with a set of dotted components is evaluated in `D` with the dotted
components coloured by `Ω_D` and the others by `FΩ_C`, and Bärenz and Barrett divide the value by

`dim(Ω_C) ^ (h₂ - h₁) * (dim(Ω_D) * dim((FΩ_C)')) ^ h₁`,

where `h₁` and `h₂` count the dotted and the other components and `(FΩ_C)'` is the transparent
part of `FΩ_C`.  As for `Broda.IsInvariant`, a framed link is given as the closure of a braid
word with its blackboard framing, and the invariant of an oriented 4-manifold is given as a
relation: the scalar is the value of some presentation of the manifold.

## Main definitions

* `Dichromatic.kirbyDim k C`: the dimension of the Kirby colour `Ω_C`.
* `Dichromatic.colourEvaluation k θ V c w d`: the value `⟨L(X, Y)⟩` of the closure of the word
  `w` for two colours, the formal combinations `X` and `Y` that `c` makes of two families of
  objects, the components in `d` carrying `X`.
* `Dichromatic.transparentPart k c`: the coefficients of the transparent colour `X'` of a colour
  `X` written in the simple objects.
* `Dichromatic.kirbyEvaluation k θ F w d`: the value of the closure of the word `w` with the
  components in `d` coloured by `Ω_D` and the others by `FΩ_C`.
* `Dichromatic.transparentDim k θ F`: the dimension of the transparent part of `FΩ_C`.
* `Dichromatic.linkInvariant k θ F w d`: the normalised value `I_F` of the dotted link.
* `Dichromatic.IsInvariant k θ F W o z`: the scalar `z` is the dichromatic invariant of the
  oriented 4-manifold `(W, o)`.
-/

universe w v v' u u'

noncomputable section

namespace Dichromatic

open CategoryTheory MonoidalCategory Limits TensorCat
open scoped Manifold

variable (k : Type w) [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] (θ : 𝟭 D ≅ 𝟭 D) (F : C ⥤ D)

/-- The objects that colour the components: the simple objects of `D` and the images of the
simple objects of `C`, one from each isomorphism class. -/
def colour : SimpleClass D ⊕ SimpleClass C → D :=
  Sum.elim (fun a => a.out) fun b => F.obj b.out

/-- The coefficients of the colours: the dimension in `D` of a simple object of `D`, and the
dimension in `C` of a simple object of `C`. -/
def weight : SimpleClass D ⊕ SimpleClass C → k :=
  Sum.elim (fun a => ribbonScalarDim k θ a.out) fun b => PivotalCategoryB.scalarDim k b.out

variable (C) in
/-- The dimension `dim(Ω_C)` of the Kirby colour of a spherical fusion category `C`: the sum of
the squares of the dimensions of the simple objects, one from each isomorphism class.

See more: barenz-barrett-dichromatic-state-sum p.14
Convention: defined for every linear pivotal category; a dimension that is not a scalar counts as zero, and so does a sum with infinitely many non-zero terms, as never occurs in a fusion category. -/
def kirbyDim : k :=
  ∑ᶠ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out ^ 2

open Classical in
/-- The evaluation `⟨L(X, Y)⟩` of the closure `L` of the braid word `w`, framed by the blackboard,
whose components in `d` are labelled by the colour `X` and whose other components by the colour `Y`.
It is the value of every diagram of the framed link (`Dichromatic.colourEvaluation_eq_endScalar`). A
colour is a formal combination of objects of `D`: the family `V` on `I ⊕ J` and the coefficients `c`
give `X = ∑ c i • V i` over `I` and `Y = ∑ c j • V j` over `J`. The evaluation is linear in the
colours: the sum, over the labellings that give a member of `I` to the components in `d` and a
member of `J` to the others, of the product of the coefficients times the invariant of the link
labelled by the objects.

See more: barenz-barrett-dichromatic-state-sum p.21
See more: barenz-barrett-dichromatic-state-sum p.13
Convention: the link is the closure of a braid word, oriented along the strands, a positive crossing being a letter; so colours need not be self-dual. An endomorphism of the unit is read as its scalar, and as `0` when it is no unique scalar multiple of the identity, which does not occur when `End 𝟙 = k` as in a ribbon fusion category; the formula is stated for any twist `θ` of a braided rigid linear category, a ribbon structure being assumed where it is used. -/
def colourEvaluation {I J : Type*} [Fintype I] [Fintype J] (V : I ⊕ J → D) (c : I ⊕ J → k)
    [HasBiproduct V] {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (d : Set (ReshetikhinTuraev.Component w)) : k :=
  ∑ col : ReshetikhinTuraev.Component w → I ⊕ J,
    if ∀ x, ((col x).isLeft = true ↔ x ∈ d) then
      (∏ x, c (col x)) *
        endScalar k (ReshetikhinTuraev.braidClosureValue.colouredTrace θ V w col)
    else 0

/-- The evaluation `⟨L(Ω_D, FΩ_C)⟩` of the closure `L` of the braid word `w`, framed by the
blackboard: the value for two colours (`Dichromatic.colourEvaluation`) when the components in `d`
carry the Kirby colour `Ω_D = ∑ (dim Y) Y` and the others its analogue `FΩ_C = ∑ (dim X) FX`.  Every
diagram of the framed link gives it (`Dichromatic.kirbyEvaluation_eq_colourEvaluation`).

See more: barenz-barrett-dichromatic-state-sum p.26
Convention: the sums run over one simple object from each isomorphism class, of `D` and of `C`. -/
def kirbyEvaluation [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    [HasBiproduct (colour F)] {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (d : Set (ReshetikhinTuraev.Component w)) : k :=
  colourEvaluation k θ (colour F) (weight k θ) w d

open Classical in
/-- The transparent colour `X'` of a colour `X`: when `X = ∑ c a • a` over the classes `a` of the
simple objects of `D`, the coefficient of `a` in `X'` is `c a` when `a` is transparent and `0`
when it is not.

See more: barenz-barrett-dichromatic-state-sum p.15 -/
def transparentPart (c : SimpleClass D → k) (a : SimpleClass D) : k :=
  if TensorCat.mugerCenter D a.out then c a else 0

/-- The coefficients of the colour `FΩ_C = ∑ (dim X) FX` in the simple objects of `D`: the sum over
the simple objects `X` of `C` of `dim X` times the multiplicity of the class in `FX`, the
dimension of the space of morphisms to `FX`. -/
def imageKirbyColour (a : SimpleClass D) : k :=
  ∑ᶠ b : SimpleClass C,
    PivotalCategoryB.scalarDim k b.out * (Module.finrank k (a.out ⟶ F.obj b.out) : k)

/-- The dimension `dim (FΩ_C)'` of the transparent part of `FΩ_C`: the colour `FΩ_C` is written
in the simple objects of `D`, cut down to its transparent part, and each simple object counts by
its coefficient times its dimension.

See more: barenz-barrett-dichromatic-state-sum p.26
Convention: multiplicity of a simple `Y` = dimension of the morphisms from `Y`, as in a semisimple category with `End Y = k`, the source's setting. Outside fusion categories the defaults are `0`: for an infinite multiplicity, for a sum with infinitely many non-zero terms and for a dimension that is not a scalar. -/
def transparentDim : k :=
  ∑ᶠ a : SimpleClass D, transparentPart k (imageKirbyColour k F) a * ribbonScalarDim k θ a.out

/-- The generalised dichromatic invariant `I_F(L)` of the closure of the braid word `w`, the
components in `d` being the dotted ones: the evaluation `⟨L(Ω_D, FΩ_C)⟩` divided by
`dim(Ω_C) ^ (h₂ - h₁) * (dim(Ω_D) * dim((FΩ_C)')) ^ h₁`, with `h₁` the number of dotted and
`h₂` the number of other components.

See more: barenz-barrett-dichromatic-state-sum p.26
Convention: division by zero gives zero; in the source's setting the three dimensions are not zero, and `Dichromatic.IsInvariant` asks for this. -/
def linkInvariant [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    [HasBiproduct (colour F)] {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (d : Set (ReshetikhinTuraev.Component w)) : k :=
  kirbyEvaluation k θ F w d /
    (kirbyDim k C ^
        ((dᶜ.ncard : ℤ) - (d.ncard : ℤ)) *
      (premodularDim k θ * transparentDim k θ F) ^ d.ncard)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The scalar `z` is the generalised dichromatic invariant `I_F(W)` of the oriented 4-manifold
`(W, o)` for the pivotal functor `F` from the spherical fusion category `C` to the ribbon fusion
category `D` with twist `θ`.  It is read here from braids whose closure presents `(W, o)`; by
`Dichromatic.isInvariant_iff_colourEvaluation` every diagram of every presentation gives this scalar
by the formula of the source.

This means that the source's assumptions hold: `C` is spherical fusion, `D` with `θ` is
pre-modular, the twist of every transparent object is the identity, `F` is `k`-linear and pivotal
for the pivotal structure `u ∘ θ` of `D`; simple objects have only scalar endomorphisms and
`dim Ω_C`, `dim Ω_D`, `dim (FΩ_C)'` are not zero, as over `ℂ`; `W` has no boundary; and some framed
link `L` with a set `d` of dotted components presents `(W, o)` (`Kirby.IsDottedPresentation`, which
makes `W` compact), is the framed closure of a braid word `w`, and has
`z = Dichromatic.linkInvariant k θ F w` for the dotted components `d`.

See more: barenz-barrett-dichromatic-state-sum p.26
Convention: a relation: `z` is the value of some presentation (independence is the theorem); none unless the assumptions hold, all three dimensions are non-zero and `W` is closed. Any field, End of a simple = scalars. -/
def IsInvariant [F.Monoidal] (W : Type*) [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I 1 W] (o : Manifold.Orientation I W) (z : k) : Prop :=
  IsSphericalFusion k C ∧ F.Additive ∧ F.Linear k ∧
    (∃ h : IsPremodular k θ,
      letI : PivotalCategoryB D := twistPivotal θ h.2.1
      IsPivotalFunctor F) ∧
    (∀ Y : D, TensorCat.mugerCenter D Y → θ.hom.app Y = 𝟙 Y) ∧
    (∀ X : C, Simple X → IsSimpleObject k X) ∧ (∀ Y : D, Simple Y → IsSimpleObject k Y) ∧
    kirbyDim k C ≠ 0 ∧
    premodularDim k θ ≠ 0 ∧ transparentDim k θ F ≠ 0 ∧
    I.boundary W = ∅ ∧
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (m : ℕ)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (e : Fin m → ReshetikhinTuraev.Component w) (d : Set (Fin m)),
      Braid.IsFramedClosure w L e ∧ Kirby.IsDottedPresentation L d W o ∧
        ∃ (_ : Fintype (SimpleClass C)) (_ : Fintype (SimpleClass D))
          (_ : HasBiproduct (colour F)),
          z = linkInvariant k θ F w (e '' d)

end Dichromatic
