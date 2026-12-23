/-
Transverse double points of maps, and the parallel copies of framed immersed spheres.
-/
import Canon.Manifold.ImmersedSurface

/-!
# Double points and parallel copies of immersed surfaces

The double points of an immersed surface in a 4-manifold are isolated when its sheets cross each
other transversely.  A sphere whose normal bundle is framed can be moved along a vector of the fibre
to a parallel copy of itself.

## Main definitions

* `Published2.ImmersedSurface.HasTransverseDoublePointsOn I J f s`: the map `f` has only transverse
  double points on the set `s`.
* `Published2.ImmersedSurface.pushoff g v`: the parallel copy of the framed immersed sphere `g` at
  the vector `v` of the fibre.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.ImmersedSurface

/-- On the set `s` the map `f : A → M` has **only transverse double points**: no point of `M` has
more than two preimages in `s`, and at two different preimages `x` and `y` of one point the images
of the differentials of `f` at `x` and at `y` together span the tangent space of `M`.

See more: fnop-foundations-four-manifolds p.14
See more: standard textbooks
Convention: smooth maps between manifolds of any dimensions; double points are isolated when the dimension of `M` is twice that of `A`, as for surfaces in 4-manifolds and curves in surfaces. -/
def HasTransverseDoublePointsOn {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') {A M : Type*} [TopologicalSpace A]
    [ChartedSpace H A] [TopologicalSpace M] [ChartedSpace H' M] (f : A → M) (s : Set A) : Prop :=
  (∀ p, (s ∩ f ⁻¹' {p}).encard ≤ 2) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x = f y → Surjective (Manifold.sumDeriv I I J f f x y)

/-- The **parallel copy**, or pushoff, of the framed immersed sphere `g` in a 4-manifold at the
vector `v` of the fibre `ℝ²`: the framing extends the immersion of the sphere to an immersion of
`S² × ℝ²`, and the parallel copy is the restriction of this extension to `S² × {v}`.

See more: standard textbooks -/
def pushoff {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] (g : Manifold.FramedImmersedSphere M) (v : EuclideanSpace ℝ (Fin 2)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M :=
  g.pushoff v

end Published2.ImmersedSurface
