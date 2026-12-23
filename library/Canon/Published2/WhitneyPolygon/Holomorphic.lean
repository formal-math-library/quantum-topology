/-
Pseudo-holomorphic polygons.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Canon.Published2.WhitneyPolygon.Basic

/-!
# Holomorphic polygons

Let `X` be a manifold with subsets `T_0, …, T_m` and with a family `J` of almost complex structures
that depends on a point of the unit disk.  A holomorphic polygon is a Whitney polygon that is smooth
away from the vertices and whose derivative at every interior point `z` of the disk is complex
linear for `J z`.

## Main definition

* `Published2.IsHolomorphicPolygon I J P T x y u`: the map `u` is a holomorphic polygon with the
  vertices `P`, which connects the points `x_1, …, x_m` and `y`.
-/

open scoped Manifold ContDiff

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {m : ℕ}

/-- The continuous map `u` of the closed unit disk into the manifold `X` is a *`J`-holomorphic
polygon with `m + 1` sides*, in the polygon with the vertices `P`, for the subsets `T_0, …, T_m`
of `X`, and it connects the points `x_1, …, x_m` and `y`: it is a Whitney polygon that does so, the
`J_z` are almost complex structures on `X`, that is, they have square `-1`, the map `u` is smooth on
the closed disk without the vertices, and it satisfies the Cauchy–Riemann equation
`du (i) = J_z (du (1))` at every point `z` of the open disk.

For three sides these are the holomorphic triangles, for four the holomorphic rectangles.

See more: ozsvath-szabo-holomorphic-disks p.65 ; ozsvath-szabo-holomorphic-disks p.73
Convention: `J` is a family, indexed by the points of the disk, of endomorphisms of the tangent spaces, for one of almost complex structures; for `z` in the open disk `J_z` must have square `-1`, else there are no polygons, but no smoothness of `J` is asked; `X` is any manifold and the `T_j` any subsets; continuity at the vertices is the asymptotic condition; a rectangle of varying modulus is one with varying vertices. -/
def IsHolomorphicPolygon (J : ℂ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p)
    (P : PolygonVertices m) (T : Fin (m + 1) → Set X) (x : Fin m → X) (y : X)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) : Prop :=
  IsWhitneyPolygon P T x y u ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (p : X) (v : TangentSpace I p), J z p (J z p v) = -v) ∧
    ∃ f : ℂ → X, (∀ z : Metric.closedBall (0 : ℂ) 1, f z = u z) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ f
        (Metric.closedBall 0 1 \ Set.range fun j => Complex.exp (P.angle j * Complex.I)) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) I f z Complex.I = J z (f z) (mfderiv 𝓘(ℝ, ℂ) I f z (1 : ℂ))

end Published2
