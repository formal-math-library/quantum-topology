/-
Gluing skeins of oriented surfaces along glued boundary components.
-/
import Canon.Skein.TangleGluing
import Canon.Skein.TangleRelations

/-!
# Gluing skeins

Let the oriented surface `S` be obtained from two oriented surfaces `S₁` and `S₂` by gluing a
boundary component of `S₁` to a boundary component of `S₂`, or from one oriented surface `S₁` by
gluing two different boundary components of `S₁` to each other.  In the first case a framed link
of `S₁ × ℝ` and a framed link of `S₂ × ℝ` whose ends over the glued components match join into a
framed link of `S × ℝ`; in the second case a framed link of `S₁ × ℝ` whose ends over the two
glued components match closes up into a framed link of `S × ℝ`.  The skein of the new link is
obtained by gluing the skeins of the old ones.

The skeins are those of Bonahon and Wong: the elements of the skein module of the framed links
without states whose ends lie over the boundary of the surface, with vertical upward framing
there and distinct heights over each boundary component, `Skein.TangleSkein o (I.boundary S)
Unit R A`.  This is the module that underlies the skein algebra
`Skein.BonahonWongSkeinAlgebra o R A`; the gluing of skeins does not involve the product.

## Main definitions

* `Skein.IsGluedSkein j₁ j₂ x₁ x₂ x`: the skein `x` of `S` is obtained by gluing the skeins `x₁`
  of `S₁` and `x₂` of `S₂`.
* `Skein.IsSelfGluedSkein j x₁ x`: the skein `x` of `S` is obtained by gluing the skein `x₁` of
  `S₁` to itself.
-/

open scoped Manifold ContDiff

universe u

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S S₁ S₂ : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  {o₁ : Manifold.Orientation I S₁} {o₂ : Manifold.Orientation I S₂}
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {A : Rˣ}

/-- The skein `x` of the oriented surface `S` is *obtained by gluing* the skein `x₁` of the
oriented surface `S₁` and the skein `x₂` of the oriented surface `S₂`.

Here `S` is `S₁` and `S₂` glued along a boundary component of each: the maps `j₁ : S₁ → S` and
`j₂ : S₂ → S` are smooth and preserve the orientations, they are closed embeddings whose images
cover `S`, and the two images meet exactly along the image of one connected component `k₁` of
the boundary of `S₁`, which is also the image of one connected component `k₂` of the boundary
of `S₂` (`Skein.IsBoundaryGluing`).  The skeins are elements of the skein modules of framed
links without states whose ends lie over the boundaries, with vertical upward framing there and
distinct heights over each boundary component.

The relation holds when `x₁` and `x₂` are represented by framed links `K₁` of `S₁ × ℝ` and `K₂`
of `S₂ × ℝ` which match along `k₁ × ℝ = k₂ × ℝ` and join into a framed link `K` of `S × ℝ`
that represents `x`: the bands of `K₁` and of `K₂` are the preimages of the bands of `K`, the
ends of `K₁` and of `K₂` over points that go to the boundary of `S` are the ends of `K`, and the
other ends of `K₁` are glued to those of `K₂`, at the same heights
(`Skein.StatedTangle.IsGluing`).

See more: bonahon-wong-quantum-traces p.13
Convention: two skeins are glued; gluing one skein to itself is the separate notion `Skein.IsSelfGluedSkein`; a relation, for representatives that match as they stand; surfaces are oriented smooth manifolds, any dimension, maybe noncompact; heights in `ℝ`; any ring, unit. -/
def IsGluedSkein (j₁ : S₁ → S) (j₂ : S₂ → S) (x₁ : TangleSkein o₁ (I.boundary S₁) Unit R A)
    (x₂ : TangleSkein o₂ (I.boundary S₂) Unit R A) (x : TangleSkein o (I.boundary S) Unit R A) :
    Prop :=
  ContMDiff I I ∞ j₁ ∧ o₁.Preserves o j₁ ∧ ContMDiff I I ∞ j₂ ∧ o₂.Preserves o j₂ ∧
    ∃ (K : StatedTangle I (I.boundary S) Unit) (K₁ : StatedTangle I (I.boundary S₁) Unit)
      (K₂ : StatedTangle I (I.boundary S₂) Unit),
      StatedTangle.IsGluing j₁ j₂ K K₁ K₂ ∧
        x₁ = TangleSkein.mk o₁ (I.boundary S₁) Unit R A K₁ ∧
        x₂ = TangleSkein.mk o₂ (I.boundary S₂) Unit R A K₂ ∧
        x = TangleSkein.mk o (I.boundary S) Unit R A K

/-- The skein `x` of the oriented surface `S` is *obtained by gluing* the skein `x₁` of the
oriented surface `S₁` *to itself*.

Here `S` is `S₁` with two different boundary components glued to each other: the map
`j : S₁ → S` is smooth and preserves the orientations, it is a quotient map, and there are two
different connected components `k₁` and `k₂` of the boundary of `S₁`, with the same image, such
that two different points of `S₁` have the same image only if one lies on `k₁` and the other on
`k₂` (`Skein.IsBoundarySelfGluing`).  The skeins are elements of the skein modules of framed
links without states whose ends lie over the boundaries, with vertical upward framing there and
distinct heights over each boundary component.  The surface `S₁` need not be connected: if it is
the disjoint union of two surfaces and `k₁` and `k₂` lie on different ones, this is the gluing of
two skeins.

The relation holds when `x₁` is represented by a framed link `K₁` of `S₁ × ℝ` whose ends over
`k₁` match its ends over `k₂`, so that it closes up into a framed link `K` of `S × ℝ` that
represents `x`: the bands of `K₁` are the preimage of the bands of `K`, the ends of `K₁` over
points that go to the boundary of `S` are the ends of `K`, and the other ends of `K₁` are glued
to each other in pairs, at the same heights (`Skein.StatedTangle.IsSelfGluing`).

See more: bonahon-wong-quantum-traces p.13
See more: bonahon-wong-representations-I p.15
See more: bonahon-wong-representations-I p.15
Convention: one skein is glued to itself; gluing two skeins, the separate notion `Skein.IsGluedSkein`, is the case of a disjoint union `S₁`; a relation, for a representative whose ends match as they stand; surfaces: oriented smooth manifolds, any dimension, maybe noncompact; heights in `ℝ`; any ring, unit. -/
def IsSelfGluedSkein (j : S₁ → S) (x₁ : TangleSkein o₁ (I.boundary S₁) Unit R A)
    (x : TangleSkein o (I.boundary S) Unit R A) : Prop :=
  ContMDiff I I ∞ j ∧ o₁.Preserves o j ∧
    ∃ (K : StatedTangle I (I.boundary S) Unit) (K₁ : StatedTangle I (I.boundary S₁) Unit),
      StatedTangle.IsSelfGluing j K K₁ ∧
        x₁ = TangleSkein.mk o₁ (I.boundary S₁) Unit R A K₁ ∧
        x = TangleSkein.mk o (I.boundary S) Unit R A K

end Skein
