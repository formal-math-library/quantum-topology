/-
Turaev's multiplicity spaces and normalised 6j-symbols of a ribbon category.
-/
import Canon.TensorCat.Ribbon
import Canon.TensorCat.Scalar
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Multiplicity spaces and normalised 6j-symbols

An edge germ of a shadow has three legs, each a colour with one of two directions; its
multiplicity space is `Hom(𝟙, X ⊗ (Y ⊗ Z))` for the three objects, a leg pointing backwards
giving the dual object.  Square roots of the twists turn the braidings into an action of all
permutations of the legs on these spaces, two opposite germs are paired by three caps, and the
normalised 6j-symbol is the value of the planar tetrahedral graph.

## Main definitions

* `TensorCat.legObj`, `TensorCat.legPairing`: the object of a leg and the cap of two opposite legs.
* `TensorCat.multiplicitySpace`: the space of morphisms from the unit to three legs.
* `TensorCat.swapFirst`, `TensorCat.swapLast`: the normalised transpositions of adjacent legs.
* `TensorCat.multiplicityPairing`: the pairing of opposite multiplicity spaces.
* `TensorCat.normalisedSixJ`: the normalised 6j-symbol.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {ι : Type*}

/-- The leg `ℓ` turned round: the same colour, the other direction. -/
abbrev negLeg (ℓ : ι × Bool) : ι × Bool :=
  (ℓ.1, !ℓ.2)

/-- The object of a leg of colour `i`: `V i` when it points forwards and the dual of `V i` when it
points backwards. -/
def legObj (V : ι → C) : ι × Bool → C
  | (i, true) => V i
  | (i, false) => ((V i)ᘁ : C)

/-- The cap joining a leg to the opposite one on its right: the evaluation `Xᘁ ⊗ X ⟶ 𝟙`, and in
the other order `X ⊗ Xᘁ ⟶ 𝟙` the evaluation after the twist of `X` and the braiding. -/
def legPairing (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C) :
    ∀ ℓ : ι × Bool, legObj V ℓ ⊗ legObj V (negLeg ℓ) ⟶ 𝟙_ C
  | (i, true) =>
    θ.hom.app (V i) ▷ ((V i)ᘁ : C) ≫ (β_ (V i) ((V i)ᘁ : C)).hom ≫ ε_ (V i) ((V i)ᘁ : C)
  | (i, false) => ε_ (V i) ((V i)ᘁ : C)

/-- The multiplicity space of a germ with the legs `x`, `y`, `z`, read from the left: the
morphisms `𝟙 ⟶ X ⊗ (Y ⊗ Z)` for their objects. -/
abbrev multiplicitySpace (V : ι → C) (x y z : ι × Bool) : Type v :=
  𝟙_ C ⟶ legObj V x ⊗ (legObj V y ⊗ legObj V z)

/-- The leg `x` bent down: a vector on the legs `x', y, z` gives a morphism from `x` to `y, z`
by the cap of `x` and `x'`. -/
def bendLeg (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C) {x y z : ι × Bool}
    (g : multiplicitySpace V (negLeg x) y z) :
    legObj V x ⟶ legObj V y ⊗ legObj V z :=
  (ρ_ (legObj V x)).inv ≫ legObj V x ◁ g ≫ (α_ _ _ _).inv ≫
    legPairing θ V x ▷ (legObj V y ⊗ legObj V z) ≫ (λ_ _).hom

/-- The cap of the leg `x` and the next one, opposite to it, to the left of `T`. -/
def capLeg (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C) (x : ι × Bool) (T : C) :
    legObj V x ⊗ (legObj V (negLeg x) ⊗ T) ⟶ T :=
  (α_ _ _ _).inv ≫ legPairing θ V x ▷ T ≫ (λ_ T).hom

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- The transposition of the first two of the three legs `x, y, z`, normalised by square roots
`r` of the twists: the braiding times `r x * r y / r z`.

Convention: the braiding is positive; with `r i ^ 2` the twist of `V i`, the same root for a colour in both directions, and simple objects the inverse braiding times the inverse scalar is the same map, so the transpositions are involutions. -/
def swapFirst (V : ι → C) (r : ι → k) {x y z : ι × Bool} (f : multiplicitySpace V x y z) :
    multiplicitySpace V y x z :=
  (r x.1 * r y.1 / r z.1) • (f ≫ (α_ (legObj V x) (legObj V y) (legObj V z)).inv ≫
    (β_ (legObj V x) (legObj V y)).hom ▷ legObj V z ≫
      (α_ (legObj V y) (legObj V x) (legObj V z)).hom)

/-- The transposition of the last two of the three legs `x, y, z`, normalised by square roots
`r` of the twists: the braiding times `r y * r z / r x`.

Convention: as for `TensorCat.swapFirst`. -/
def swapLast (V : ι → C) (r : ι → k) {x y z : ι × Bool} (f : multiplicitySpace V x y z) :
    multiplicitySpace V x z y :=
  (r y.1 * r z.1 / r x.1) • (f ≫ legObj V x ◁ (β_ (legObj V y) (legObj V z)).hom)

/-- The pairing of the spaces of two opposite germs, legs `x, y, z` and `z', y', x'`, in a ribbon
category: two vectors side by side are followed by three nested caps.  This is the ordinary value of
the planar theta graph with the two vectors at its vertices.  A forward cap is the evaluation of the
right dual after the pivotal isomorphism `drinfeldMorphism ∘ θ` of the ribbon category, as for
`TensorCat.ribbonTrace`.  The modified pairing for colours of dimension zero, which cuts the theta
graph open at an edge, is `CategoryTheory.PivotalCategoryB.thetaPairing`.

Convention: special setting: ordinary evaluation of the theta graph (simple colours of invertible dimension, no cut edge); meant for `k`-linear ribbon, `θ` the ribbon structure, bilinear tensor, scalar unit endomorphisms; default elsewhere: same composite, `0` if it is no unique multiple of `𝟙`.

See more: standard textbooks
See more: gpt-modified-6j-symbols p.9
See more: kirillov-balsam-turaev-viro-extended-tqft p.3 -/
def multiplicityPairing (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C) {x y z : ι × Bool}
    (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) : k :=
  endScalar k (f ≫ legObj V x ◁ (legObj V y ◁ bendLeg θ V g) ≫
    legObj V x ◁ capLeg θ V y (legObj V (negLeg x)) ≫ legPairing θ V x)

/-- Turaev's normalised 6j-symbol of a ribbon category, as a form on the multiplicity spaces of
the four germs: the value of the planar tetrahedral graph.  Its nodes `0, 1, 2` follow one another from left to
right, node `3` is inside; a leg from node `p` to node `q` is the opposite of the one from `q`
to `p`; `a, b, c, d, e, f` are the legs `02, 03, 01, 13, 12, 23`, so that the germs read
`02 03 01`, `10 13 12`, `21 23 20` and `32 31 30` from the left.

Convention: legs `a b c d e f` are `i j k* l m* n*` of `{i j k; l m n}`, last two germs swapped; ordinary evaluation (simple colours, invertible dims), no dimension factor; a form, tensor by pairings; meant for `k`-linear ribbon `θ`, bilinear `⊗`, scalar `End 𝟙`; else same formula, `0` if no unique scalar.

See more: standard textbooks -/
def normalisedSixJ (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C) {a b c d e f : ι × Bool}
    (f₀ : multiplicitySpace V a b c) (f₁ : multiplicitySpace V (negLeg c) d e)
    (f₂ : multiplicitySpace V (negLeg e) f (negLeg a))
    (f₃ : multiplicitySpace V (negLeg f) (negLeg d) (negLeg b)) : k :=
  endScalar k (f₀ ≫ legObj V a ◁ (legObj V b ◁ bendLeg θ V f₁) ≫
    legObj V a ◁ (legObj V b ◁ (legObj V d ◁ bendLeg θ V f₂)) ≫
    legObj V a ◁ (legObj V b ◁ (legObj V d ◁
      (bendLeg θ V f₃ ▷ legObj V (negLeg a) ≫ (α_ _ _ _).hom))) ≫
    legObj V a ◁ (legObj V b ◁
      capLeg θ V d (legObj V (negLeg b) ⊗ legObj V (negLeg a))) ≫
    legObj V a ◁ capLeg θ V b (legObj V (negLeg a)) ≫ legPairing θ V a)

end TensorCat
