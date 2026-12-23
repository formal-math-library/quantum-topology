/-
Two smooth maps of a manifold with boundary whose fibres over given points are transverse.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Transverse fibres

Submanifolds of a manifold with boundary are often given as fibres of smooth maps, for example the
surfaces in a 3-manifold that are dual to a class of degree one as fibres of maps to the circle.

## Main definitions

* `Published2.AreTransverseFibres I J K f g a b`: the fibres of `f` over `a` and of `g` over `b` are
  transverse to each other and to the boundary.
-/

open scoped ContDiff Manifold Topology

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H')
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (K : ModelWithCorners ℝ F G)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P]

/-- The smooth maps `f` and `g` from the manifold `M`, which may have a boundary, have **transverse
fibres** over the points `a` and `b`: these are regular values, also of the restrictions to the
boundary, and where the two fibres meet they cross each other transversally, in the interior as in
the boundary.

In full: at every point `x` and for any tangent vectors `v` at `f x` and `w` at `g x` there is a
tangent vector `u`, of the boundary if `x` lies in the boundary, that the differential of `f` maps
to `v` if `x` lies in the fibre of `f`, and that of `g` to `w` if `x` lies in the fibre of `g`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.315.
See more: Robbin and Salamon, Introduction to Differential Topology; Cohen, Bundles, Homotopy, and
Manifolds, Definition 3.12
See more: kitayama-survey-thurston-norm p.5
Convention: a vector `u` is tangent to the boundary if the line in its direction stays in the model near the point, in a corner it is then tangent to the corner; empty fibres are transverse to all. -/
def AreTransverseFibres (f : M → N) (g : M → P) (a : N) (b : P) : Prop :=
  ContMDiff I J ∞ f ∧ ContMDiff I K ∞ g ∧
    ∀ (x : M) (v : TangentSpace J (f x)) (w : TangentSpace K (g x)), ∃ u : E,
      (∀ᶠ t : ℝ in 𝓝 0, extChartAt I x x + t • u ∈ Set.range I) ∧
        (f x = a → mfderiv I J f x u = v) ∧ (g x = b → mfderiv I K g x u = w)

end Published2
