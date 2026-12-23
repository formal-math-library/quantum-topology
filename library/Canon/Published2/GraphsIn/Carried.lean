/-
Maps that carry one framed graph of a 3-manifold onto another.
-/
import Canon.Published2.GraphsIn.Map

/-!
# Framed graphs carried onto each other

The framing of a graph in a 3-manifold is often seen up to homotopy.  Then a map carries a framed
graph `T` onto a framed graph `T'` when `T'` is the image of `T` and its framing is homotopic to the
image of the framing of `T`.

## Main definitions

* `Published2.GraphsIn.IsFramingHomotopic T T'`: `T` and `T'` differ by a homotopy of the framing.
* `Published2.GraphsIn.IsCarriedBy f T T'`: `f(T) = T'` as framed graphs.
-/

namespace Published2.GraphsIn

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold Topology

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- The coloured ribbon graphs `T` and `T'` of the oriented 3-manifold `M` differ by a **homotopy of
the framing**: a family of ribbon graphs `G t`, `t ∈ [0, 1]`, leads from `T` to `T'`, whose ribbons,
annuli and coupons are those of `T` all the time, with their directions and colours, and which are
framed by vector fields `n t` along the ribbons and annuli that depend continuously on the time and
on the point.

See more: costantino-geer-patureau-surgery-non-semisimple p.7
Convention: the vertices of a framed graph are the coupons; each `G t` is a ribbon graph, so `n t` is nowhere tangent to the ribbons and points to the front side of a coupon at the ends of its ribbons. -/
def IsFramingHomotopic (T T' : InManifold C o) : Prop :=
  ∃ (G : ℝ → InManifold C o) (n : ℝ → ∀ x : M, TangentSpace I x), G 0 = T ∧ G 1 = T' ∧
    ContinuousOn (fun p : ℝ × M ↦ (⟨p.2, n p.1 p.2⟩ : TangentBundle I M))
      (Icc 0 1 ×ˢ (Sigma.fst '' T.strands)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, (G t).coupons = T.coupons ∧
      (G t).strands = {z | (∃ ν, ⟨z.1, z.2.1, ν, z.2.2.2⟩ ∈ T.strands) ∧
        ∃ a > (0 : ℝ), ∃ b : ℝ, z.2.2.1 = a • n t z.1 + b • z.2.1}

/-- The map `f : M → M'` between oriented 3-manifolds **carries** the coloured ribbon graph `T` of
`M` onto the coloured ribbon graph `T'` of `M'`, that is `f(T) = T'` as framed graphs: near `T` it
is an orientation-preserving embedding, and the image of `T` is `T'` up to a homotopy of the
framing.

See more: costantino-geer-patureau-surgery-non-semisimple p.29
Convention: `f` may be any map away from `T`. -/
def IsCarriedBy (f : M → M') (T : InManifold C o) (T' : InManifold C o') : Prop :=
  ∃ h : EmbedsNear o o' f T.support, IsFramingHomotopic (map T f h) T'

end Published2.GraphsIn
