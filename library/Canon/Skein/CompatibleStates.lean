/-
Compatible states of a stated tangle of a glued surface and of the stated tangle from which it is
glued.
-/
import Canon.Manifold.Orientation
import Canon.Skein.TangleGluing

/-!
# Compatible states for a glued skein

Bonahon and Wong glue oriented surfaces along boundary components, and with them the framed
links that represent skeins: two surfaces along a boundary component of each, or one surface
along two of its boundary components.  The ends of a link carry states, the signs `+` and `-`.
The states of the glued link and of the links before gluing are *compatible* when two ends that
are glued to each other carry the same state, and every end that survives the gluing keeps its
state.  Their quantum trace of a glued link is a sum over the compatible states.

Here a link with its state is a stated tangle of the surface (`Skein.StatedSurfaceTangle`), which
records the set of the points of its bands and, for each state, the set of the points of its
ends with that state.  The gluing is a map `j : S₁ → S` from the surface before gluing onto the
glued one.  The surface `S₁` need not be connected: two surfaces glued along a boundary
component of each are the case where `S₁` is their disjoint union, a stated tangle of which is a
stated tangle of each.

## Main definition

* `Skein.AreCompatibleStates o₁ o j K K₁`: the stated tangle `K₁` of `S₁` is the stated tangle
  `K` of the glued surface `S` cut open along the gluing `j`, and their states are compatible.
-/

open Set
open scoped Manifold ContDiff

universe u

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S₁ : Type u} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]

/-- The states of the stated tangle `K` of the glued surface `S` and of the stated tangle `K₁`
of the surface `S₁` before gluing are *compatible*, where `j : S₁ → S` is the gluing map.  A
stated tangle carries its state: `K₁.1.1` is the set of the points of the bands of `K₁`, and
`K₁.1.2 l` is the set of the points of its ends with the state `l`.

The relation holds when the surfaces and the tangles are glued:

* `j` is smooth, preserves the orientations `o₁` of `S₁` and `o` of `S`, and glues two different
  boundary components of `S₁` to each other (`Skein.IsBoundarySelfGluing`): it is a quotient
  map, the two components have the same image, and two different points have the same image
  only if one lies on the first component and the other on the second;
* `K₁` is `K` cut open: the band set of `K₁` is the preimage of the band set of `K` under
  `(z, h) ↦ (j z, h)`, so that `K` is glued from `K₁` as it stands;

and the states satisfy the two conditions of compatibility:

* two ends of `K₁` that are glued to each other carry the same state: two points at the same
  height over points of `S₁` with the same image in `S` lie on ends with the same state;
* an end of `K₁` that survives the gluing, one over a point that goes to the boundary of `S`,
  carries the state of the end of `K` that it becomes.

The surface `S₁` need not be connected.  When two surfaces are glued along a boundary component
of each, `S₁` is their disjoint union and `K₁` consists of a stated tangle of each; the first
condition then compares the ends of the one over its glued component with those of the other.

See more: bonahon-wong-quantum-traces p.13
See more: bonahon-wong-representations-I p.16
See more: bonahon-wong-quantum-traces p.13
See more: bonahon-wong-representations-I p.16
Convention: S1, S2 of the first case are the one surface `S₁`, their disjoint union (not assumed connected), and K1, K2 with s1, s2 are its stated tangle `K₁`: both cases, as we read them, glue two boundary components of one surface; as we formalise it, the claim fails in Lean unless `K₁` is `K` cut open along the gluing; our version differs in being wider: any manifold over `I`, real heights, where the source has surfaces, that is the half-plane model, and heights in the unit interval. -/
structure AreCompatibleStates (o₁ : Manifold.Orientation I S₁) (o : Manifold.Orientation I S)
    (j : S₁ → S) (K : StatedSurfaceTangle I S) (K₁ : StatedSurfaceTangle I S₁) : Prop where
  /-- The gluing map is smooth. -/
  contMDiff : ContMDiff I I ∞ j
  /-- The gluing map preserves the orientations. -/
  preserves : o₁.Preserves o j
  /-- The gluing map glues two different boundary components of `S₁` to each other. -/
  gluing : IsBoundarySelfGluing I j
  /-- The tangle `K₁` is the tangle `K` cut open. -/
  bands : K₁.1.1 = Prod.map j id ⁻¹' K.1.1
  /-- Two ends of `K₁` that are glued to each other carry the same state. -/
  glued : ∀ (l : ℤˣ) (p p' : S₁ × ℝ), j p.1 = j p'.1 → p.2 = p'.2 →
    (p ∈ K₁.1.2 l ↔ p' ∈ K₁.1.2 l)
  /-- An end of `K₁` over a point that goes to the boundary of `S` carries the state of the
  corresponding end of `K`. -/
  outer : ∀ (l : ℤˣ) (p : S₁ × ℝ), j p.1 ∈ I.boundary S →
    (p ∈ K₁.1.2 l ↔ (j p.1, p.2) ∈ K.1.2 l)

end Skein
