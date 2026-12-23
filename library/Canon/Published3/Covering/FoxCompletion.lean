/-
The completion of a covering to a branched covering.
-/
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Sets.Opens

/-!
# The completion of a covering

Let `h : X → Z` be a covering of a dense subset of `Z`, such as the complement of a link in a
3-manifold.  Fox adds to `X` the points that are missing over the rest of `Z`: a point of the
completion over `z` is a consistent choice of components of the preimages of the open neighbourhoods
of `z`.  The map from the completion to `Z` is the branched covering given by `h`.

## Main definitions

* `Published3.FoxCompletion h`: the completion, a topological space.
* `Published3.FoxCompletion.of h`: the map from `X` to its completion.
* `Published3.FoxCompletion.proj h`: the map from the completion to `Z`.
* `Published3.FoxCompletion.deck e he`: the map of the completion that a covering transformation
  induces.
-/

open TopologicalSpace

universe u v

namespace Published3

variable {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]

/-- A choice `K` of a subset of `X` over every open neighbourhood of a point of `Z` is
**consistent** when every `K U` is a connected component of `h ⁻¹ U` and a smaller neighbourhood has
a smaller component. -/
def FoxCompletion.IsConsistent (h : X → Z) {z : Z} (K : OpenNhdsOf z → Set X) : Prop :=
  (∀ U : OpenNhdsOf z, ∃ x ∈ h ⁻¹' U, K U = connectedComponentIn (h ⁻¹' U) x) ∧ Monotone K

/-- The **completion** of a covering `h` of a dense subset of a space `Z` by a space `X`, after Fox.
A point of the completion consists of a point `z` of `Z` and, for every open neighbourhood `U` of
`z`, a connected component of `h ⁻¹ U`, where a smaller neighbourhood has a smaller component. The
sets of the points with a given component over a given open set are a basis of the topology.

See more: izmestiev-joswig-branched-coverings-triangulations p.18
Original citation: Fox, Covering spaces with singularities.
See more: standard notion (Aaltonen, Monodromy representations of completed coverings, arXiv:1406.6484, Section
3 (after Fox, 1957))
Convention: the completion is defined for every map between topological spaces; a standard treatment asks in addition that the image of `h` is locally connected in `Z`. -/
def FoxCompletion (h : X → Z) : TopCat.{max u v} where
  carrier := {y : Σ z : Z, OpenNhdsOf z → Set X // FoxCompletion.IsConsistent h y.2}
  str := .generateFrom {s | ∃ (U : Opens Z) (K : Set X),
    s = {y | ∃ hU : y.1.1 ∈ U, y.1.2 ⟨U, hU⟩ = K}}

namespace FoxCompletion

/-- The components of a point of `X` are consistent. -/
theorem isConsistent_connectedComponentIn (h : X → Z) (x : X) :
    IsConsistent h fun U : OpenNhdsOf (h x) => connectedComponentIn (h ⁻¹' U) x :=
  ⟨fun U => ⟨x, U.mem, rfl⟩, fun _ _ hUV => connectedComponentIn_mono x (Set.preimage_mono hUV)⟩

/-- A covering transformation takes consistent components to consistent components. -/
theorem IsConsistent.image {h : X → Z} {z : Z} {K : OpenNhdsOf z → Set X} (hK : IsConsistent h K)
    (e : X ≃ₜ X) (he : ∀ x, h (e x) = h x) : IsConsistent h fun U => e '' K U := by
  refine ⟨fun U => ?_, fun _ _ hUV => Set.image_mono (hK.2 hUV)⟩
  obtain ⟨x, hx, hxU⟩ := hK.1 U
  refine ⟨e x, by rwa [Set.mem_preimage, he], ?_⟩
  show e '' K U = _
  rw [hxU, e.image_connectedComponentIn hx, e.image_eq_preimage_symm]
  congr 1
  ext z
  rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, ← he, e.apply_symm_apply]

variable {h : X → Z}

variable (h) in
/-- The **inclusion** of `X` in its completion: over each open neighbourhood of `h x` the component
of `x`.

See more: izmestiev-joswig-branched-coverings-triangulations p.18 -/
def of (x : X) : FoxCompletion h :=
  ⟨⟨h x, fun U => connectedComponentIn (h ⁻¹' U) x⟩, isConsistent_connectedComponentIn h x⟩

variable (h) in
/-- The **branched covering** given by `h`: the map from the completion to `Z`, which extends `h`.

See more: izmestiev-joswig-branched-coverings-triangulations p.18 -/
def proj (y : FoxCompletion h) : Z :=
  y.1.1

/-- The map of the completion **induced by a covering transformation** `e` of `h`: it applies `e` to
all components.

See more: standard textbooks -/
def deck (e : X ≃ₜ X) (he : ∀ x, h (e x) = h x) (y : FoxCompletion h) : FoxCompletion h :=
  ⟨⟨y.1.1, fun U => e '' y.1.2 U⟩, y.2.image e he⟩

end FoxCompletion

end Published3
