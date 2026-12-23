import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Deck transformations and the category of coverings

A deck transformation (covering transformation) of a map `p : E → X` of topological spaces, in
the applications a covering map, is a homeomorphism of the total space `E` onto itself that
commutes with `p`. Deck transformations are given here in two forms, as a subgroup of the
homeomorphism group of the total space and as an automorphism group in a category of spaces over
the base, together with the category of connected coverings of a fixed base.

## Main definitions

* `CoveringIso p₁ p₂`: the homeomorphisms between the total spaces of `p₁` and `p₂` that commute
  with the two projections to the common base.
* `deckTransformations p`: the deck transformations of `p`, as a subgroup of `E ≃ₜ E`.
* `IsNormalCovering p`: `p` is a covering map whose deck transformations act transitively on
  each fibre.
* `TopCat.isConnectedCovering B`: the property of a space over `B` of being a covering of `B`
  with connected total space.
* `TopCat.Covering B`: the category of connected coverings of a connected and locally path
  connected space `B`, with the continuous maps over `B` as morphisms.
* `TopCat.Covering.DeckGroup p`: the deck transformations of a morphism `p` of `TopCat`, as the
  automorphism group of `p` among the spaces over its target.
-/

universe u

open CategoryTheory

section Unbundled

variable {E E₁ E₂ X : Type*} [TopologicalSpace E] [TopologicalSpace E₁] [TopologicalSpace E₂]
  [TopologicalSpace X]

/-- An isomorphism from `p₁ : E₁ → X` to `p₂ : E₂ → X` over the common base `X`: a homeomorphism
of the total spaces that sends the fibre of `p₁` over each point of `X` into the fibre of `p₂`
over the same point. -/
structure CoveringIso (p₁ : E₁ → X) (p₂ : E₂ → X) extends E₁ ≃ₜ E₂ where
  /-- The homeomorphism commutes with the projections to the base. -/
  proj_apply' : ∀ e : E₁, p₂ (toFun e) = p₁ e

namespace CoveringIso

variable {E₃ : Type*} [TopologicalSpace E₃]

/-- The identity of the total space, as an isomorphism from `p` to itself. -/
def refl (p : E → X) : CoveringIso p p :=
  ⟨Homeomorph.refl E, fun _ ↦ rfl⟩

/-- The inverse homeomorphism, as an isomorphism over the base in the other direction. -/
def symm {p₁ : E₁ → X} {p₂ : E₂ → X} (f : CoveringIso p₁ p₂) : CoveringIso p₂ p₁ :=
  ⟨f.toHomeomorph.symm, fun e ↦ by
    obtain ⟨e', rfl⟩ := f.toHomeomorph.surjective e
    exact (congrArg p₁ (f.toHomeomorph.symm_apply_apply e')).trans (f.proj_apply' e').symm⟩

/-- The composite of two isomorphisms over the base. -/
def trans {p₁ : E₁ → X} {p₂ : E₂ → X} {p₃ : E₃ → X} (f : CoveringIso p₁ p₂)
    (g : CoveringIso p₂ p₃) : CoveringIso p₁ p₃ :=
  ⟨f.toHomeomorph.trans g.toHomeomorph, fun e ↦ by
    rw [← f.proj_apply' e, ← g.proj_apply' (f.toFun e)]
    rfl⟩

end CoveringIso

/-- The group of deck transformations (covering transformations) of `p : E → X`: the
homeomorphisms `f` of the total space `E` onto itself with `p ∘ f = p`, that is, those which
send every fibre of `p` into itself. It is a subgroup of the group `E ≃ₜ E` of all
homeomorphisms of `E`, so the product of two deck transformations is their composite as maps,
`(f * g) e = f (g e)`.

The source takes `p` to be a covering map. The definition uses nothing about `p` and is made
for an arbitrary map.
See more: standard textbooks -/
def deckTransformations (p : E → X) : Subgroup (E ≃ₜ E) where
  carrier := {f | p ∘ f = p}
  mul_mem' {_ g} hf hg := funext fun e ↦ (congrFun hf (g e)).trans (congrFun hg e)
  one_mem' := funext fun _ ↦ rfl
  inv_mem' {f} hf := funext fun e ↦
    (congrFun hf (f.symm e)).symm.trans (congrArg p (f.apply_symm_apply e))

/-- A normal (regular) covering: a covering map `p` such that any two points of the total space
with the same image under `p` are carried one to the other by a deck transformation of `p`. -/
structure IsNormalCovering {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (p : E → X) :
    Prop where
  /-- The map is a covering map. -/
  isCoveringMap : IsCoveringMap p
  /-- Any two points of one fibre differ by a deck transformation. -/
  exists_deck : ∀ e e' : E, p e = p e' → ∃ f ∈ deckTransformations p, f e = e'

end Unbundled

namespace TopCat

/-- The spaces over `B` that are connected coverings of `B`: the structure map `p : E → B` is a
covering map and the total space `E` is connected. -/
def isConnectedCovering (B : TopCat.{u}) : ObjectProperty (Over B) :=
  fun X => IsCoveringMap X.hom ∧ ConnectedSpace X.left

/-- The category `Cov(B)` of coverings of a connected and locally path connected space `B`.
An object is a space over `B` whose structure map `p : E → B` is a covering map with connected
total space `E`; the total space is then locally path connected as well, because a covering map
is a local homeomorphism. A morphism from `p : E → B` to `p' : E' → B` is a continuous map
`g : E → E'` with `p' ∘ g = p`, and morphisms compose as maps: `Cov(B)` is the full subcategory
of the category `Over B` of spaces over `B` on these objects.

Convention: connected spaces are nonempty, so the empty covering is not an object.
Original citation: Poonen (2017), Rational points on varieties, p.90.
See more: May, A Concise Course in Algebraic Topology, Chapter 3, §1 and §7; Nicolaescu, Lectures on the
Geometry of Manifolds, Definition 6.2.10 -/
abbrev Covering (B : TopCat.{u}) [ConnectedSpace B] [LocallyPathConnectedSpace B] :=
  (isConnectedCovering B).FullSubcategory

/-- The group of deck transformations of a continuous map `p : E ⟶ B`, in categorical form: the
automorphism group of `p` regarded as an object of the category `Over B` of spaces over `B`.
Its elements are the isomorphisms `g` of `E` in `TopCat`, which are the homeomorphisms of `E`
onto itself, with `g ≫ p = p`; the product `g * g'` is the composite map "first `g'`, then `g`".
It is isomorphic to `deckTransformations p`.

The source takes `p` to be a covering map. The definition uses nothing about `p` and is made
for an arbitrary morphism of `TopCat`.
See more: standard textbooks -/
abbrev Covering.DeckGroup {E B : TopCat.{u}} (p : E ⟶ B) : Type u := Aut (Over.mk p)

end TopCat
