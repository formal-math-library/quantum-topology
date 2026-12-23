/-
The meridian and the longitude of a boundary torus as covering transformations.
-/
import Canon.Hyperbolic.UniversalCovering
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Peripheral pairs

Let `X` be the interior of a 3-manifold `N` with a boundary torus. Generators of the fundamental
group of the torus, a meridian and a longitude, give elements of the fundamental group of `X`, which
is the group of covering transformations of the universal cover of `X`.

## Main definition

* `Published2.HyperbolicDeformation.IsPeripheralPair C ι f m l`: the covering transformations `m`
  and `l` are the meridian and the longitude of the torus `f`.
-/

open Hyperbolic

namespace Published2.HyperbolicDeformation

/-- The covering transformations `m` and `l` of the universal covering `C` of `X` are the **meridian
and the longitude** of the boundary torus `f : S¹ × S¹ → N` of a manifold `N` with interior `X`,
included by `ι : X → N`: the images of the two generators of the fundamental group of the torus, the
circles `f (z, 1)` and `f (1, z)`. That is, a homotopy in `N` pushes the torus into `X`, and the
pushed torus lifts to a map `F` from the plane `ℝ²`, the universal cover of the torus, to that of
`X`, with `F (x + 1, y) = m (F (x, y))` and `F (x, y + 1) = l (F (x, y))`.

See more: thurston-gt3m-notes p.67 ; purcell-hyperbolic-knot-theory p.121
Convention: the pair is determined up to conjugation of both elements by one covering transformation; the relation is defined for all maps `ι` and `f` of topological spaces. -/
def IsPeripheralPair {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    (C : UniversalCovering X) (ι : X → N) (f : Circle × Circle → N) (m l : C.Γ) : Prop :=
  ∃ (F : C(ℝ × ℝ, C.E)) (H : C((Circle × Circle) × unitInterval, N)),
    (∀ x y, F (x + 1, y) = m • F (x, y) ∧ F (x, y + 1) = l • F (x, y)) ∧
    (∀ z, H (z, 0) = f z) ∧
    ∀ x y : ℝ, H ((Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)), 1) =
      ι (C.proj (F (x, y)))

end Published2.HyperbolicDeformation
