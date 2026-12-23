/-
Isotopies of the framed tangles of a surface with boundary, given by the bands that sweep them out.
-/
import Canon.Published2.SurfaceTangle

/-!
# Parametrised isotopies of the tangles of a surface

A tangle of a surface `S` with boundary is swept out by narrow bands in the thickened surface
`S × ℝ`, one for each component. Here an isotopy of tangles is described through the maps that
parametrise these bands at each time. The tangles `Published2.SurfaceTangle` themselves keep only
the sets of points of the bands and of their ends.

## Main definition

* `Published3.IsBoundaryTangleIsotopy I c a`: the maps `c u i` and `a u j` parametrise an isotopy of
  tangles, with the time `u` in `[0, 1]`.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- The maps `c u i` and `a u j` parametrise an *isotopy of tangles* of the surface `S`, a
deformation through tangles: the points `c u i (t, s)` and `a u j (t, s)` of the bands depend
smoothly on `(u, t, s)`, and at every time `u` in `[0, 1]` the bands `c u i` of the closed
components and the bands `a u j` of the arcs present a tangle. The isotopy goes from the tangle at
the time `0` to the tangle at the time `1`.

See more: le-triangular p.5 ; bonahon-wong-quantum-traces p.9 ; costantino-le-stated-skein p.11
Convention: an isotopy is a smooth family of parametrised tangles, not a motion of the thickened surface; its time runs through the real line, but only the times in `[0, 1]` matter. -/
def IsBoundaryTangleIsotopy {n m : ℕ} (c : ℝ → Fin n → ℝ × ℝ → S × ℝ)
    (a : ℝ → Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  Skein.IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a ∧
    ∀ u ∈ Set.Icc (0 : ℝ) 1, Published2.SurfaceTangle.IsPresentation I (c u) (a u)

end Published3
