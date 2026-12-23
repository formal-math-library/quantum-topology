/-
A lower bound for the translation lengths of pseudo-Anosov classes on the curve graph.
-/
import Canon.Surface.CurveGraph
import Canon.Surface.CurveGraph.MappingClassAction
import Canon.Surface.Homeotopy
import Canon.Surface.PseudoAnosovClass
import Canon.StandardForms.CurveGraph
import Canon.Surface.Punctured

/-!
# Pseudo-Anosov classes move the curve graph at a uniform linear rate

The statement, for the surface of genus `g` with `n` punctures and `5 ≤ 3 * g + n`, of the
theorem of Masur and Minsky that one positive constant bounds below the displacement rate of
all pseudo-Anosov mapping classes on the curve graph.
-/

open scoped Manifold

namespace StandardForms.CurveGraph

open Surface

/-- **Masur–Minsky.**  For `g`, `n` with `5 ≤ 3 * g + n` there is one `c > 0` such that for every
oriented surface `S`, presented by `ι : S → Sbar` as a closed surface of genus `g` less `n`
points, the curve graph of `S` is connected and every pseudo-Anosov mapping class `h` has
`d (h ^ k γ, γ) ≥ c * |k|` for all vertices `γ` and all integers `k`; in the equivalent form,
the stable translation length `τ` of `h` on the curve graph (`IsStableTranslationLength`) exists
and has `τ ≥ c`.  So `c` depends on the surface alone and not on
the class.

Catalogue: qt-thm-w-std-pseudo-anosov-mapping-classes-are-loxodromic-on
See more: masur-minsky-geometry-complex-curves p.20 -/
theorem exists_uniform_pos_mul_abs_le_dist_curveGraphAction (g n : ℕ) (hgn : 5 ≤ 3 * g + n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S Sbar : Type) [TopologicalSpace S]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar]
      (o : Manifold.Orientation (𝓡 2) S) (ι : S → Sbar), IsPuncturedSurface ι g n →
      (curveGraph S).Connected ∧
        ∀ h : HomeoMod o (∅ : Set S), IsPseudoAnosovClass ι h →
          (∀ (γ : EssentialCurveClass S) (k : ℤ),
            c * |(k : ℝ)| ≤ ((curveGraph S).dist (curveGraphAction o (h ^ k) γ) γ : ℝ)) ∧
          ∃ τ : ℝ, c ≤ τ ∧ IsStableTranslationLength (curveGraph S) (curveGraphAction o h) τ :=
  sorry

end StandardForms.CurveGraph
