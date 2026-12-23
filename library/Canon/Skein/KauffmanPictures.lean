/-
Kauffman skein related framed links in an oriented 3-manifold, with the local pictures.
-/
import Canon.Skein.FibreClause
import Canon.Skein.FramedLinks
import Canon.Lemmas.Topology.OrientationPreserving
import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# Kauffman skein related framed links

The Kauffman bracket skein relation compares three framed links in an oriented 3-manifold which
differ only inside a ball, where they look like a crossing and its two smoothings.  This file
fixes the three pictures as ribbons in the cube `[-1, 1]³ ⊆ ℝ³` with coordinates `(x, y, z)`, in
the normalisation of Frohman, Kania-Bartoszynska and Lê, and defines the relation.  Everything is
topological: a framed link is a union of embedded annuli, balls are compared by homeomorphisms,
and orientation is read through the local degree.

## Main definitions

* `KauffmanSkein.IsSkeinRelated.crossingRibbon`, `KauffmanSkein.IsSkeinRelated.aSmoothingRibbon`,
  `KauffmanSkein.IsSkeinRelated.bSmoothingRibbon`: the crossing and its two smoothings, as
  ribbons in the cube.
* `KauffmanSkein.IsSkeinRelated.orientedGroupoid`: the local homeomorphisms of `ℝ³` which
  preserve orientation; an oriented 3-manifold is a space with an atlas of charts in `ℝ³` whose
  coordinate changes belong to it.
* `KauffmanSkein.IsSkeinRelated.IsOrientedBall φ`: the map `φ : ℝ³ → M` restricts to an
  orientation preserving homeomorphism of the cube onto a ball of `M`.
* `KauffmanSkein.IsSkeinRelated.IsTripleAt φ K K₀ Kinf`: in the ball of `φ` the framed links `K`,
  `K₀`, `Kinf` are the three pictures, whose bands run along the annuli of the links, and outside
  it they coincide.
* `KauffmanSkein.IsSkeinRelated L L₀ Linf`: the framed links `L`, `L₀`, `Linf` are Kauffman skein
  related.
-/

open Set Topology

namespace KauffmanSkein

namespace IsSkeinRelated

/-- The crossing ribbon in the cube `[-1, 1]³`: the union of the overstrand band
`|y - x / 2| ≤ 1 / 8`, `z = (1 - |x|) / 2` and the understrand band `|y + x / 2| ≤ 1 / 8`,
`z = -(1 - |x|) / 2`, both over `|x| ≤ 1`. -/
def crossingRibbon : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1| ≤ 1 ∧ ((|p.2.1 - p.1 / 2| ≤ 1 / 8 ∧ p.2.2 = (1 - |p.1|) / 2) ∨
    (|p.2.1 + p.1 / 2| ≤ 1 / 8 ∧ p.2.2 = -((1 - |p.1|) / 2)))}

/-- The `a`-smoothing ribbon in the cube `[-1, 1]³`: the set of points `(x, y, 0)` with
`3 / 8 ≤ |x| ≤ 1` and `|y| ≤ 5 / 8`, without those that have both `|x| > 5 / 8` and
`|y| < 3 / 8`.  It is the union of a left cap and a right cap in the plane `z = 0`. -/
def aSmoothingRibbon : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.2 = 0 ∧ 3 / 8 ≤ |p.1| ∧ |p.1| ≤ 1 ∧ |p.2.1| ≤ 5 / 8 ∧
    ¬(5 / 8 < |p.1| ∧ |p.2.1| < 3 / 8)}

/-- The `b`-smoothing ribbon in the cube `[-1, 1]³`: the union of the two flat bands
`|y - 1 / 2| ≤ 1 / 8` and `|y + 1 / 2| ≤ 1 / 8` in the plane `z = 0`, over `|x| ≤ 1`. -/
def bSmoothingRibbon : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.2 = 0 ∧ |p.1| ≤ 1 ∧ (|p.2.1 - 1 / 2| ≤ 1 / 8 ∨ |p.2.1 + 1 / 2| ≤ 1 / 8)}

/-- The groupoid of the local homeomorphisms of `ℝ³` which preserve orientation: those which
have local degree one at every point of their source, and whose inverse has local degree one at
every point of their target.  A space with an atlas of charts in `ℝ³` whose coordinate changes
belong to this groupoid is an oriented 3-manifold, oriented by its charts. -/
def orientedGroupoid : StructureGroupoid (ℝ × ℝ × ℝ) :=
  Pregroupoid.groupoid
    { property := fun f s => ∀ x ∈ s, IsOrientationPreservingAt f x
      comp := fun hf hg _ _ _ x hx => (hg _ hx.2).comp (hf x hx.1)
      id_mem := fun x _ => isOrientationPreservingAt_id x
      locality := fun _ h x hx => by
        obtain ⟨v, -, hxv, hv⟩ := h x hx
        exact hv x ⟨hx, hxv⟩
      congr := fun hu h hf x hx =>
        (hf x hx).congr (Filter.eventuallyEq_of_mem (hu.mem_nhds hx) fun y hy => (h y hy).symm) }

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ × ℝ) M]

/-- The map `φ : ℝ³ → M` parametrises an oriented ball of `M`: its restriction to the cube
`[-1, 1]³` is a topological embedding, so a homeomorphism of the cube onto a ball
`B = φ '' [-1, 1]³` of `M`, and it preserves orientation: at every interior point `p` of the cube
and in every chart `e` of the atlas of `M` around `φ p`, the map `e ∘ φ` of `ℝ³` to itself has
local degree one at `p`.  The values of `φ` outside the cube play no role. -/
def IsOrientedBall (φ : ℝ × ℝ × ℝ → M) : Prop :=
  IsEmbedding ((Icc (-1 : ℝ × ℝ × ℝ) 1).domRestrict φ) ∧
    ∀ p ∈ interior (Icc (-1 : ℝ × ℝ × ℝ) 1), ∀ e ∈ atlas (ℝ × ℝ × ℝ) M, φ p ∈ e.source →
      IsOrientationPreservingAt (e ∘ φ) p

/-- The framed links `K`, `K₀`, `Kinf` of `M` are a crossing and its two smoothings in the ball
parametrised by `φ`: the map `φ` parametrises an oriented ball `B = φ '' [-1, 1]³`, the three
links coincide outside `B`, and the parts of `K`, `K₀` and `Kinf` in `B` correspond, under `φ`, to
the crossing ribbon, the `a`-smoothing ribbon and the `b`-smoothing ribbon.  The two bands of each
picture are strands of its link: each of them is the part `J × [0, 1]` of an annulus
`S¹ × [0, 1]` of the link over an arc `J` of the circle, and its two ends at the wall of the ball
are the cross-sections over the ends of `J`.  A flap at the side of an annulus which enters the
ball, or runs through it, is not a strand. -/
def IsTripleAt (φ : ℝ × ℝ × ℝ → M) (K K₀ Kinf : Canon.Skein.FramedLink M ∅) : Prop :=
  IsOrientedBall φ ∧
    K.ribbon \ φ '' Icc (-1) 1 = K₀.ribbon \ φ '' Icc (-1) 1 ∧
    K.ribbon \ φ '' Icc (-1) 1 = Kinf.ribbon \ φ '' Icc (-1) 1 ∧
    Icc (-1) 1 ∩ φ ⁻¹' K.ribbon = crossingRibbon ∧
    Icc (-1) 1 ∩ φ ⁻¹' K₀.ribbon = aSmoothingRibbon ∧
    Icc (-1) 1 ∩ φ ⁻¹' Kinf.ribbon = bSmoothingRibbon ∧
    ∃ β : C(Canon.Skein.StandardBall, M), (∀ p, β p = φ (p.1, p.2.1, p.2.2)) ∧
      Canon.Skein.Kauffman.IsFibredTriple β K K₀ Kinf

end IsSkeinRelated

/-- The framed links `L`, `L₀`, `Linf` in the oriented 3-manifold `M` are **Kauffman skein
related**: they have representatives `K`, `K₀`, `Kinf` up to isotopy, and `M` has a ball `B`,
such that `K`, `K₀`, `Kinf` coincide outside `B`, and an orientation preserving homeomorphism of
`B` onto the standard ball `[-1, 1]³` of `ℝ³` sends `B ∩ K` to the crossing ribbon, `B ∩ K₀` to
the `a`-smoothing ribbon and `B ∩ Kinf` to the `b`-smoothing ribbon.

In the coordinates `(x, y, z)` of the cube, the crossing ribbon is the union of the overstrand
band `|y - x / 2| ≤ 1 / 8`, `z = (1 - |x|) / 2` and the understrand band `|y + x / 2| ≤ 1 / 8`,
`z = -(1 - |x|) / 2`; the `a`-smoothing ribbon is the set of the `(x, y, 0)` with
`3 / 8 ≤ |x| ≤ 1`, `|y| ≤ 5 / 8`, without those with `|x| > 5 / 8` and `|y| < 3 / 8`, a left and
a right cap; the `b`-smoothing ribbon is the union of the flat bands `|y - 1 / 2| ≤ 1 / 8` and
`|y + 1 / 2| ≤ 1 / 8` of the plane `z = 0`.  The framing is the blackboard framing.

The homeomorphism is given by its inverse `φ : ℝ³ → M`, an embedding of the cube with image `B`
which has local degree one in the charts of `M` at the interior points of the cube.

See more: fkl-unicity p.11
See more: fkl-dimension-trace p.7
Convention: an oriented 3-manifold is a space with charts in `ℝ³` whose coordinate changes have local degree one, Hausdorff and second countable not assumed; one with boundary is read through its interior, where its links and the ball lie. Links and isotopy are those of `Canon.Skein.FramedLink`. -/
def IsSkeinRelated {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ × ℝ) M]
    [HasGroupoid M IsSkeinRelated.orientedGroupoid] (L L₀ Linf : Canon.Skein.FramedLink M ∅) :
    Prop :=
  ∃ K K₀ Kinf : Canon.Skein.FramedLink M ∅, K.Isotopic L ∧ K₀.Isotopic L₀ ∧ Kinf.Isotopic Linf ∧
    ∃ φ : ℝ × ℝ × ℝ → M, IsSkeinRelated.IsTripleAt φ K K₀ Kinf

end KauffmanSkein
