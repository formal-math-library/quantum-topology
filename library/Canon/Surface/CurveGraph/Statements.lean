/-
Hyperbolicity of curve graphs and the action of pseudo-Anosov mapping classes on them.
-/
import Canon.Surface.Punctured
import Canon.Surface.CurveGraph
import Canon.Surface.CurveGraph.MappingClassAction
import Canon.Surface.Homeotopy
import Canon.Surface.PseudoAnosovClass
import Canon.Combinatorics.SimpleGraph.Hyperbolic
import Canon.Combinatorics.SimpleGraph.MetricGraph
import Canon.Geometry.Metric.SlimTriangles
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Hyperbolicity of curve graphs

Throughout, `ι : S → Sbar` presents `S` as a closed surface of genus `g` with `n` points
removed, and `5 ≤ 3 * g + n` says `3 g - 3 + n ≥ 2`.
-/

open Filter
open scoped Manifold Topology

namespace Surface

/-- Masur–Minsky: the curve graph of a surface with `3 g - 3 + n ≥ 2` is connected, and as a
geodesic space with unit edges it has `δ`-slim triangles for some `δ ≥ 0`.

Catalogue: qt-thm-w-masurminsky-hyperbolicity-of-the-curve-complex
First proved or stated (we believe): Masur, Minsky (1999), Geometry of the complex of curves I: Hyperbolicity.
See more: masur-minsky-geometry-complex-curves p.4 -/
theorem curveGraph_isSlimHyperbolic {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
    (ι : S → Sbar) (g n : ℕ) (hS : IsPuncturedSurface ι g n) (hgn : 5 ≤ 3 * g + n) :
    (curveGraph S).Connected ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ EMetric.IsSlimHyperbolic (SimpleGraph.MetricGraph (curveGraph S)) δ := by
  sorry

/-- Hensel–Przytycki–Webb: the curve graphs of all surfaces with `3 g - 3 + n ≥ 2` are nonempty,
connected and `17`-hyperbolic for centred triangles.  This notion agrees with the slim-triangle
one up to a linear change of the constant, so their realisations have `δ`-slim triangles with one
`δ` for all genera and numbers of punctures.

Catalogue: qt-thm-w-uniform-hyperbolicity-of-curve-graphs
First proved or stated (we believe): Aougab (2013), Uniform hyperbolicity of the graphs of curves [independently Bowditch and Clay, Rafi, Schleimer]; Hensel, Przytycki, Webb (2015), Slim unicorns and uniform hyperbolicity for arc graphs and curve graphs [constant 17].
See more: hpw-slim-unicorns-uniform p.1 -/
theorem curveGraph_uniformly_hyperbolic :
    (∀ (g n : ℕ), 5 ≤ 3 * g + n → ∀ (S Sbar : Type) [TopologicalSpace S] [TopologicalSpace Sbar]
        (ι : S → Sbar), IsPuncturedSurface ι g n →
          Nonempty (EssentialCurveClass S) ∧ (curveGraph S).Connected ∧
            (curveGraph S).IsCentredHyperbolic (17 : ℝ)) ∧
      (∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (V : Type) (G : SimpleGraph V), G.Connected →
        ∀ k : ℝ, 0 ≤ k →
          (G.IsCentredHyperbolic k →
              EMetric.IsSlimHyperbolic (SimpleGraph.MetricGraph G) (A * k + B)) ∧
            (EMetric.IsSlimHyperbolic (SimpleGraph.MetricGraph G) k →
              G.IsCentredHyperbolic (A * k + B))) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ ∀ (g n : ℕ), 5 ≤ 3 * g + n →
        ∀ (S Sbar : Type) [TopologicalSpace S] [TopologicalSpace Sbar] (ι : S → Sbar),
          IsPuncturedSurface ι g n →
            EMetric.IsSlimHyperbolic (SimpleGraph.MetricGraph (curveGraph S)) δ := by
  sorry

/-- Masur–Minsky: the mapping class group acts on the connected, hyperbolic curve graph by
isometries; every mapping class `f` has a stable translation length `τ`, the limit of
`d(α, f^k α) / k` for every vertex `α`; and if `f` is pseudo-Anosov then `τ > 0`,
`d(α, f^k α) ≥ τ |k|` for all integers `k`, and `f` is loxodromic.

Catalogue: qt-thm-w-pseudo-anosov-mapping-classes-are-loxodromic-on
First proved or stated (we believe): Masur, Minsky (1999), Geometry of the complex of curves I: Hyperbolicity.
See more: masur-minsky-geometry-complex-curves p.20 -/
theorem isLoxodromic_curveGraphAction_of_isPseudoAnosovClass {S Sbar : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    [TopologicalSpace Sbar] (o : Manifold.Orientation (𝓡 2) S) (ι : S → Sbar) (g n : ℕ)
    (hS : IsPuncturedSurface ι g n) (hgn : 5 ≤ 3 * g + n) :
    (curveGraph S).Connected ∧
      (∃ δ : ℝ, 0 ≤ δ ∧ EMetric.IsSlimHyperbolic (SimpleGraph.MetricGraph (curveGraph S)) δ) ∧
      (∀ (f : HomeoMod o (∅ : Set S)) (α β : EssentialCurveClass S),
        (curveGraph S).dist (curveGraphAction o f α) (curveGraphAction o f β) =
          (curveGraph S).dist α β) ∧
      ∀ f : HomeoMod o (∅ : Set S), ∃ τ : ℝ,
        (∀ α : EssentialCurveClass S,
          Tendsto (fun k : ℕ => ((curveGraph S).dist α (curveGraphAction o (f ^ k) α) : ℝ) / k)
            atTop (𝓝 τ)) ∧
        (IsPseudoAnosovClass ι f →
          0 < τ ∧
          (∀ (α : EssentialCurveClass S) (k : ℤ),
            τ * |(k : ℝ)| ≤ (curveGraph S).dist α (curveGraphAction o (f ^ k) α)) ∧
          SimpleGraph.IsLoxodromic (curveGraphAction o f)) := by
  sorry

end Surface
