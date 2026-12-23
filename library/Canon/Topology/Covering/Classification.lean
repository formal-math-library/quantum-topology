/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Topology/Covering/Quotient.lean
  Copyright (c) 2025 Junyan Xu. Authors: Junyan Xu
-/
import Canon.CategoryTheory.Action.OrbitCategory
import Canon.Topology.Covering.Deck
import Mathlib.Topology.Algebra.ConstMulAction

open Topology

section Actions

variable (G Y : Type*) [TopologicalSpace Y]

/-- An additive action of `G` on a space `Y` is a *covering space action* (satisfies Hatcher's
condition (∗)) if it is an action by homeomorphisms and every `y` has a neighbourhood `U` whose
translates `g +ᵥ U` are pairwise disjoint, i.e. `(g +ᵥ U) ∩ U ≠ ∅` only for `g = 0`.

See more: Friedl, Algebraic topology I-VI, §16.2, Definition (3); Sutherland, 18.786 Number Theory II,
Lecture 2.
Catalogue: ht-def-covering-space-action. -/
class IsAddCoveringSpaceAction [AddGroup G] [AddAction G Y] : Prop
    extends ContinuousConstVAdd G Y where
  /-- Every point has a neighbourhood disjoint from all of its nontrivial translates. -/
  exists_nhds_disjoint (y : Y) : ∃ U ∈ 𝓝 y, ∀ g : G, ((g +ᵥ ·) '' U ∩ U).Nonempty → g = 0

/-- An action of a group `G` on a space `Y` is a *covering space action* (satisfies Hatcher's
condition (∗)) if it is an action by homeomorphisms and every `y ∈ Y` has a neighbourhood `U`
such that `g₁ U ∩ g₂ U ≠ ∅` implies `g₁ = g₂`; equivalently `g U ∩ U ≠ ∅` only for `g = 1`.
Neighbourhoods are filter neighbourhoods; shrinking to the interior gives Hatcher's open `U`.
The empty space and every action of the trivial group satisfy (∗).

See more: Friedl, Algebraic topology I-VI, §16.2, Definition (3); Sutherland, 18.786 Number Theory II,
Lecture 2.
Catalogue: ht-def-covering-space-action. -/
@[to_additive IsAddCoveringSpaceAction]
class IsCoveringSpaceAction [Group G] [MulAction G Y] : Prop extends ContinuousConstSMul G Y where
  /-- Every point has a neighbourhood disjoint from all of its nontrivial translates. -/
  exists_nhds_disjoint (y : Y) : ∃ U ∈ 𝓝 y, ∀ g : G, ((g • ·) '' U ∩ U).Nonempty → g = 1

/-- An additive action of `G` on a space `Y` is *properly discontinuous* in Hatcher's pointwise
sense if it is by homeomorphisms and every point has a neighbourhood `U` with `(g +ᵥ U) ∩ U`
nonempty for only finitely many `g`.

Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Kapovich, A note on properly discontinuous actions, arXiv:2301.05325, §4, after Definition
5, and remark after Theorem 11; Lyubich, Conformal Geometry and Dynamics of Quadratic Polynomials,
vol I-II.
Catalogue: ht-def-properly-discontinuous-action. -/
class PointwiseProperlyDiscontinuousVAdd [AddGroup G] [AddAction G Y] : Prop
    extends ContinuousConstVAdd G Y where
  /-- Every point has a neighbourhood meeting only finitely many of its translates. -/
  exists_nhds_finite (y : Y) : ∃ U ∈ 𝓝 y, {g : G | ((g +ᵥ ·) '' U ∩ U).Nonempty}.Finite

/-- An action of `G` on a space `Y` is *properly discontinuous* in the common sense Hatcher
contrasts with (∗): it is by homeomorphisms and every `y ∈ Y` has a neighbourhood `U` such that
the translate `g • U` meets `U` for only finitely many `g ∈ G`. Fixed points are allowed; every
action by homeomorphisms of a finite group qualifies. Mathlib's `ProperlyDiscontinuousSMul`
(compact sets `K, L`) is a different notion and is not used here.

Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Kapovich, A note on properly discontinuous actions, arXiv:2301.05325, §4, after Definition
5, and remark after Theorem 11; Lyubich, Conformal Geometry and Dynamics of Quadratic Polynomials,
vol I-II.
Catalogue: ht-def-properly-discontinuous-action. -/
@[to_additive]
class PointwiseProperlyDiscontinuousSMul [Group G] [MulAction G Y] : Prop
    extends ContinuousConstSMul G Y where
  /-- Every point has a neighbourhood meeting only finitely many of its translates. -/
  exists_nhds_finite (y : Y) : ∃ U ∈ 𝓝 y, {g : G | ((g • ·) '' U ∩ U).Nonempty}.Finite

end Actions

namespace Homeomorph

variable (X : Type*) [TopologicalSpace X]

/-- The tautological action of the homeomorphism group `Homeo(X)` on `X`, `f • x = f x`, through
which the deck group `deckTransformations p ≤ Homeo(E)` acts on `E`. An action of `G` on `X` in
Hatcher's sense is a homomorphism `G → Homeo(X)`, i.e. this action pulled back. The product
`f * g` is the composite `f ∘ g`, so that `(f * g) • x = f • (g • x)` holds by `rfl`. This is
not the orbit space `X/G`, which is Mathlib's `MulAction.orbitRel.Quotient G X` (see the module
docstring).

Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, §1.5.1.
See more: May, A concise course in algebraic topology, §7 (Ch. 2), unnumbered definition, p. 37.
Catalogue: ht-def-deck-transformation. -/
instance applyMulAction : MulAction (X ≃ₜ X) X where
  smul f x := f x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The tautological action of `Homeo(X)` on `X` is by homeomorphisms.

Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, §1.5.1.
See more: May, A concise course in algebraic topology, §7 (Ch. 2), unnumbered definition, p. 37.
Catalogue: ht-def-deck-transformation. -/
instance continuousConstSMul : ContinuousConstSMul (X ≃ₜ X) X where
  continuous_const_smul f := f.continuous

/-- A homeomorphism acts by evaluation.

Original citation: Hatcher, Algebraic Topology, §1.3.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, §1.5.1.
Catalogue: ht-def-deck-transformation. -/
@[simp]
lemma smul_def (f : X ≃ₜ X) (x : X) : f • x = f x :=
  rfl

end Homeomorph

section DeckQuotient

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- May's space `E(G/H)`: for a map `p : E → B` and a subgroup `H` of its deck group `Aut(E)`,
the orbit space `E/H` of the action of `H` on `E`, with the quotient topology. May's setting is
`p` a universal cover of a connected, locally path-connected, semilocally simply-connected `B`,
with `p(e) = b` and `H` a subgroup of `G = π₁(B, b)`: May's `E(G/H)` is
`DeckQuotient p (H.comap φ)` for the isomorphism `φ : Aut(E) ≃* π₁(B, b)` sending `g` to the
class `[f]` with `g(e) = T(f)(e)`. The existence of `φ` and the fact that `mk` and `proj` are
covering maps are theorems, stated as `exists_mulEquiv_and_isCoveringMap_deckQuotient` in the
statements module; the construction itself needs neither, so it is defined for any `p`.
`H = ⊥` gives `E`, and `H = ⊤` gives `E / Aut(E)`, identified with `B` for a universal cover.

See more: May, A concise course in algebraic topology, §8 (Ch. 2), unnumbered construction, p. 39.
Catalogue: ht-con-construction-of-the-covering-space-e-g-h-as-a-quotient-of-th. -/
def DeckQuotient (p : E → B) (H : Subgroup (deckTransformations p)) : Type _ :=
  MulAction.orbitRel.Quotient H E

namespace DeckQuotient

variable (p : E → B) (H : Subgroup (deckTransformations p))

/-- The quotient topology on `E(G/H) = E/H`.

See more: May, A concise course in algebraic topology, §8 (Ch. 2), unnumbered construction, p. 39.
Catalogue: ht-con-construction-of-the-covering-space-e-g-h-as-a-quotient-of-th. -/
instance : TopologicalSpace (DeckQuotient p H) :=
  inferInstanceAs <| TopologicalSpace (MulAction.orbitRel.Quotient H E)

/-- The quotient map `q : E → E/H = E(G/H)`, sending `e` to its `H`-orbit.

See more: May, A concise course in algebraic topology, §8 (Ch. 2), unnumbered construction, p. 39.
Catalogue: ht-con-construction-of-the-covering-space-e-g-h-as-a-quotient-of-th. -/
def mk : E → DeckQuotient p H :=
  Quotient.mk (MulAction.orbitRel H E)

/-- The map `p' : E/H → B` induced by `p` on orbits, well defined since deck transformations
commute with `p`; it satisfies `p' ∘ q = p`.

See more: May, A concise course in algebraic topology, §8 (Ch. 2), unnumbered construction, p. 39.
Catalogue: ht-con-construction-of-the-covering-space-e-g-h-as-a-quotient-of-th. -/
def proj : DeckQuotient p H → B :=
  Quotient.lift p fun _ e ⟨h, hh⟩ => hh ▸ congrFun h.1.2 e

end DeckQuotient

end DeckQuotient
