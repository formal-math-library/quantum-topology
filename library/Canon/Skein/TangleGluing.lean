/-
Cutting and gluing stated boundary tangles along glued boundary edges of their surfaces.
-/
import Canon.Skein.BoundaryTangle

/-!
# Cutting and gluing tangles in thickened surfaces

When a surface `S` is obtained from surfaces `S₁` and `S₂` by gluing a boundary edge of each, or
from one surface `S₁` by gluing two of its boundary edges, a stated boundary tangle of `S × ℝ`
that crosses the glued edge is cut into stated boundary tangles of the pieces: its preimage, with
the states that it had and with any states on the new ends that agree at ends glued to each
other.  These cut tangles are the lifts of the tangle over which the splitting homomorphism of
Lê is a sum.  Read the other way, the tangle is glued from its pieces as they stand and the
states are compatible; the quantum trace of Bonahon and Wong is a state sum over these pieces.

This file holds the relations between the tangles, for maps `j₁ : S₁ → S`, `j₂ : S₂ → S` (or
`j : S₁ → S`) that glue the pieces along boundary components in the topological sense.  They are
building blocks: the gluing of oriented smooth surfaces itself, with its smoothness and its
compatibility with the orientations, is asked by the notions that use them
(`Surface.IsEdgeGluing` for the splitting homomorphism, the gluing of triangulated surfaces by
smooth orientation preserving maps for the quantum trace).

## Main definitions

* `Skein.IsBoundaryGluing I j₁ j₂`, `Skein.IsBoundarySelfGluing I j`: the maps exhibit `S` as
  `S₁` and `S₂` glued along a boundary component of each, or as `S₁` with two of its boundary
  components glued to each other, as topological spaces.
* `Skein.StatedTangle.IsGluing j₁ j₂ T T₁ T₂`: the stated tangles `T₁` of `S₁ × ℝ` and `T₂` of
  `S₂ × ℝ` are the pieces of the stated tangle `T` of `S × ℝ`, with compatible states.
* `Skein.StatedTangle.IsSelfGluing j T T₁`: the stated tangle `T₁` of `S₁ × ℝ` is the stated
  tangle `T` of `S × ℝ` cut open, with compatible states.
-/

open Set

universe u

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S₁ S₂ : Type u} [TopologicalSpace S] [ChartedSpace H S]
  [TopologicalSpace S₁] [ChartedSpace H S₁] [TopologicalSpace S₂] [ChartedSpace H S₂]
  {L : Type*}

variable (I) in
/-- The maps `j₁ : S₁ → S` and `j₂ : S₂ → S` exhibit `S` as obtained by *gluing `S₁` and `S₂`
along a boundary component of each*: the two maps are closed embeddings, their images cover `S`,
and the two images meet exactly along the image of one connected component of the boundary of
`S₁`, which is also the image of one connected component of the boundary of `S₂`. -/
def IsBoundaryGluing (j₁ : S₁ → S) (j₂ : S₂ → S) : Prop :=
  Topology.IsClosedEmbedding j₁ ∧ Topology.IsClosedEmbedding j₂ ∧
    range j₁ ∪ range j₂ = univ ∧
    ∃ x₁ ∈ I.boundary S₁, ∃ x₂ ∈ I.boundary S₂,
      range j₁ ∩ range j₂ = j₁ '' connectedComponentIn (I.boundary S₁) x₁ ∧
      range j₁ ∩ range j₂ = j₂ '' connectedComponentIn (I.boundary S₂) x₂

variable (I) in
/-- The map `j : S₁ → S` exhibits `S` as obtained by *gluing two boundary components of `S₁` to
each other*: the map is a quotient map (it is onto and `S` has the quotient topology), and there
are two different connected components of the boundary of `S₁`, with the same image, such that
two different points of `S₁` have the same image only if one of them lies on the first component
and the other one on the second. -/
def IsBoundarySelfGluing (j : S₁ → S) : Prop :=
  Topology.IsQuotientMap j ∧
    ∃ x₁ ∈ I.boundary S₁, ∃ x₂ ∈ I.boundary S₁,
      x₂ ∉ connectedComponentIn (I.boundary S₁) x₁ ∧
      j '' connectedComponentIn (I.boundary S₁) x₁ =
        j '' connectedComponentIn (I.boundary S₁) x₂ ∧
      ∀ x y, j x = j y → x = y ∨
        (x ∈ connectedComponentIn (I.boundary S₁) x₁ ∧
          y ∈ connectedComponentIn (I.boundary S₁) x₂) ∨
        (x ∈ connectedComponentIn (I.boundary S₁) x₂ ∧
          y ∈ connectedComponentIn (I.boundary S₁) x₁)

/-- The stated tangles `T₁` of `S₁ × ℝ` and `T₂` of `S₂ × ℝ` are the *pieces* of the stated
tangle `T` of `S × ℝ`, with compatible states: `T` is cut into `T₁` and `T₂`, or, read the other
way, `T` is glued from `T₁` and `T₂` as they stand.  Here the maps `j₁ : S₁ → S` and
`j₂ : S₂ → S` glue `S₁` and `S₂` along a boundary component of each as topological spaces
(`Skein.IsBoundaryGluing`), and the ends of the three tangles lie over the boundaries of the
three surfaces.  The conditions are:

* the band set of `T₁` is the preimage of the band set of `T` under `(z, h) ↦ (j₁ z, h)`, and
  likewise for `T₂` and `j₂`, so that `T` is the union of the images of `T₁` and `T₂`;
* an end of `T₁` or of `T₂` over a point that goes to the boundary of `S` carries the same
  label as the corresponding end of `T`;
* an end of `T₁` and an end of `T₂` that are glued to each other, that is, two points of the
  ends with the same height whose base points have the same image in `S`, carry the same label.

This is a building block: smoothness of the gluing maps and their compatibility with
orientations are not part of it, and are asked where the relation is used; nor are the pieces
moved by an isotopy before they are glued. -/
def StatedTangle.IsGluing (j₁ : S₁ → S) (j₂ : S₂ → S) (T : StatedTangle I (I.boundary S) L)
    (T₁ : StatedTangle I (I.boundary S₁) L) (T₂ : StatedTangle I (I.boundary S₂) L) : Prop :=
  IsBoundaryGluing I j₁ j₂ ∧
  T₁.1.1 = Prod.map j₁ id ⁻¹' T.1.1 ∧ T₂.1.1 = Prod.map j₂ id ⁻¹' T.1.1 ∧
  (∀ l, ∀ p : S₁ × ℝ, j₁ p.1 ∈ I.boundary S → (p ∈ T₁.1.2 l ↔ (j₁ p.1, p.2) ∈ T.1.2 l)) ∧
  (∀ l, ∀ p : S₂ × ℝ, j₂ p.1 ∈ I.boundary S → (p ∈ T₂.1.2 l ↔ (j₂ p.1, p.2) ∈ T.1.2 l)) ∧
  ∀ l, ∀ p₁ : S₁ × ℝ, ∀ p₂ : S₂ × ℝ, j₁ p₁.1 = j₂ p₂.1 → p₁.2 = p₂.2 →
    (p₁ ∈ T₁.1.2 l ↔ p₂ ∈ T₂.1.2 l)

/-- The stated tangle `T₁` of `S₁ × ℝ` is the stated tangle `T` of `S × ℝ` *cut open*, with
compatible states: it is the preimage of `T`, or, read the other way, `T` is glued from `T₁` as
it stands.  Here the map `j : S₁ → S` glues two boundary components of `S₁` to each other as
topological spaces (`Skein.IsBoundarySelfGluing`), and the ends of the two tangles lie over the
boundaries of the two surfaces.  The conditions are:

* the band set of `T₁` is the preimage of the band set of `T` under `(z, h) ↦ (j z, h)`;
* an end of `T₁` over a point that goes to the boundary of `S` carries the same label as the
  corresponding end of `T`;
* two ends of `T₁` that are glued to each other, that is, two points of the ends with the same
  height whose base points have the same image in `S`, carry the same label.

This is a building block: smoothness of the gluing map and its compatibility with orientations
are not part of it, and are asked where the relation is used; nor is the tangle moved by an
isotopy before it is glued. -/
def StatedTangle.IsSelfGluing (j : S₁ → S) (T : StatedTangle I (I.boundary S) L)
    (T₁ : StatedTangle I (I.boundary S₁) L) : Prop :=
  IsBoundarySelfGluing I j ∧
  T₁.1.1 = Prod.map j id ⁻¹' T.1.1 ∧
  (∀ l, ∀ p : S₁ × ℝ, j p.1 ∈ I.boundary S → (p ∈ T₁.1.2 l ↔ (j p.1, p.2) ∈ T.1.2 l)) ∧
  ∀ l, ∀ p p' : S₁ × ℝ, j p.1 = j p'.1 → p.2 = p'.2 → (p ∈ T₁.1.2 l ↔ p' ∈ T₁.1.2 l)

end Skein
