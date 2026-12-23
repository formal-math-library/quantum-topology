/-
Framed oriented links with coloured components as ribbon graphs of a 3-manifold.
-/
import Canon.Lasagna.FramedLink
import Canon.RibbonGraph.InManifold

/-!
# Coloured framed links as ribbon graphs

A ribbon graph without coupons and without ends is made of annuli.  Its cores form an oriented link
with a framing, and every component has a colour.  We say when a ribbon graph of an oriented
3-manifold is a given framed link with given colours; for a link with one component this is the
ribbon graph of a coloured framed knot.

## Main definition

* `Published3.RibbonGraph.IsFramedLink T K c`: the ribbon graph `T` is the framed oriented link `K`,
  coloured by `c`.
-/

open CategoryTheory RibbonGraphB
open scoped Manifold ContDiff

universe v u

namespace Published3.RibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The ribbon graph `T` of the oriented manifold `M` **is the framed oriented link `K` with the
colours `c`**: it has no coupons, and its ribbons are annuli along the components of `K`, which have
the direction of `K`, are framed by the framing field of `K`, and have at every point `x` of `K` the
colour `c x`.

The function `c` is then constant on each component of `K`; its values off the link do not matter.

See more: bcgp-non-semisimple-tqft p.7
Convention: the framing vectors of a ribbon graph are recorded up to positive multiples and multiples of the tangent vector, so that only the side of the link to which the framing field of `K` points is compared. -/
def IsFramedLink (T : InManifold C o) (K : Lasagna.OrientedFramedLink I M) (c : M → C) : Prop :=
  T.coupons = ∅ ∧
    T.strands = {z | (⟨z.1, z.2.1⟩ : TangentBundle I M) ∈ K.tangents ∧
      (∃ ν : TangentSpace I z.1, (⟨z.1, ν⟩ : TangentBundle I M) ∈ K.framing ∧
        ∃ b > (0 : ℝ), ∃ a : ℝ, z.2.2.1 = b • ν + a • z.2.1) ∧ z.2.2.2 = c z.1}

end Published3.RibbonGraph
