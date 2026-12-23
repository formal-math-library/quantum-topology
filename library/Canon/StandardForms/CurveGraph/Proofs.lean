/-
Proof of the uniform lower bound for the translation lengths on the curve graph.
-/
import Canon.Lemmas.Geometry.Hyperbolic.Graph.TranslationLength
import Canon.Lemmas.StandardForms.CurveGraph.DeckRank
import Canon.Lemmas.StandardForms.CurveGraph.ProngBasis
import Canon.Lemmas.StandardForms.CurveGraph.ProngBound.Count
import Canon.Lemmas.StandardForms.CurveGraph.Windows
import Canon.StandardForms.CurveGraph.Proofs.Rate
import Canon.StandardForms.CurveGraph.Statements
import Canon.Surface.CurveGraph.Proofs.SlimHyperbolic

/-!
# Pseudo-Anosov classes move the curve graph at a uniform linear rate: proof

* `StandardForms.CurveGraph.exists_uniform_pos_mul_abs_le_dist_curveGraphAction_proved`.
-/

open Filter Set
open Surface Surface.FlatCover
open scoped Manifold Topology

namespace StandardForms.CurveGraph

/-- For `g`, `n` with `5 ≤ 3 * g + n` one positive constant bounds below the displacement rates of
all pseudo-Anosov classes on the curve graphs of surfaces of genus `g` with `n` punctures.

Route: departure from Masur and Minsky, who nest train tracks and count their combinatorial types:
the square of the map stretches an irreducible flat structure on a universal cover
(`IsPuncturedSurface.exists_flatCover_stretch`); the numbers of horizontal and of vertical prongs
up to deck transformations are bounded by the rank of the deck group (`card_le_of_isProngBasis`),
so a power of the map which depends on `g` and `n` alone carries every crossing between marked
points over every window (`coversWindows`), and nesting by that power gives the rate
(`le_translationLength_of_covers`). -/
theorem exists_uniform_pos_mul_abs_le_dist_curveGraphAction_proved (g n : ℕ)
    (hgn : 5 ≤ 3 * g + n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S Sbar : Type) [TopologicalSpace S]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar]
      (o : Manifold.Orientation (𝓡 2) S) (ι : S → Sbar), IsPuncturedSurface ι g n →
      (curveGraph S).Connected ∧
        ∀ h : HomeoMod o (∅ : Set S), IsPseudoAnosovClass ι h →
          (∀ (γ : EssentialCurveClass S) (k : ℤ),
            c * |(k : ℝ)| ≤ ((curveGraph S).dist (curveGraphAction o (h ^ k) γ) γ : ℝ)) ∧
          ∃ τ : ℝ, c ≤ τ ∧ IsStableTranslationLength (curveGraph S) (curveGraphAction o h) τ := by
  set B := 6 * (2 * g + n) + 24
  obtain ⟨N, hN, hBN⟩ : ∃ N, 0 < N ∧ windowPower B B ≤ N :=
    ⟨windowPower B B + 1, Nat.succ_pos _, Nat.le_succ _⟩
  refine ⟨1 / (2 * N), by positivity, fun S Sbar _ _ _ _ o ι hS => ?_⟩
  obtain ⟨hG, -⟩ := curveGraph_isSlimHyperbolic_proved ι g n hS hgn
  refine ⟨hG, fun h hh => ?_⟩
  obtain ⟨τ, hlim, hle, -⟩ := SimpleGraph.exists_translationLength (curveGraphAction o h) hG
  have hlim' : ∀ γ : EssentialCurveClass S, Tendsto
      (fun k : ℕ => ((curveGraph S).dist γ (curveGraphAction o (h ^ k) γ) : ℝ) / k) atTop (𝓝 τ) :=
    fun γ => by simpa only [map_pow] using hlim γ
  have hτ : 1 / (2 * N : ℝ) ≤ τ := by
    refine le_translationLength_of_covers hS hgn hN (fun {G X} _ _ _ _ _ _ _ D p Φ θ c hD => ?_)
      hh hG hlim'
    have := hD.nonempty_special
    obtain ⟨S₀, hS₀, hcard⟩ := exists_finset_closure_eq_top hS (by omega) hD.covering
    obtain ⟨K, r, hr⟩ := exists_isProngBasis hD.irreducible
    obtain ⟨K', w, hw⟩ := exists_isProngBasis hD.irreducible.rotate
    refine ⟨Fin K, Fin K', r, w, inferInstance, inferInstance, hr, hw,
      coversWindows hD.irreducible hr hw hD.one_lt hD.stretch hD.stretch_symm
        ((windowPower_mono ?_ ?_).trans hBN)⟩
    · exact (card_le_of_isProngBasis hD.irreducible hr S₀ hS₀).trans (by omega)
    · exact (card_le_of_isProngBasis hD.irreducible.rotate hw S₀ hS₀).trans (by omega)
  exact ⟨fun γ k => (mul_le_mul_of_nonneg_right hτ (abs_nonneg _)).trans
    (by simpa only [map_zpow, SimpleGraph.dist_comm] using hle γ k), τ, hτ, hG, hlim⟩

end StandardForms.CurveGraph
