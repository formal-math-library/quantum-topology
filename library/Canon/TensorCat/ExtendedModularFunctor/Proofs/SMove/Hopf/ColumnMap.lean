/-
The column of the arc of a handle in the three-sphere.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.CohandleSquare
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Rod
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.ShellTracks
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Solid

/-!
# The column of the arc in the sphere

A map of a ball followed by a handle which is the ball and the shell on the cylinder over the
sphere takes the coordinates about the arc of the handle to the column of the picture.

## Main results

* `BordismPresentation.ModularFunctor.solidMap_arcMap`.
* `BordismPresentation.ModularFunctor.eventually_solidMap_arcChart`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface RibbonGraphB Metric Set Filter
open DGGPR.Spanning

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- About the column the places in arc coordinates are near the arc, away from its feet. -/
theorem eventually_arcPlace_near {x : ℝ × ℝ × ℝ} (hx : x ∈ column) :
    ∀ᶠ p in 𝓝 x, ‖(arcPlace (1 / 4) p).1‖ ≤ 3 / 50 ∧
      (arcPlace (1 / 4) p).2 ∈ Icc (3 / 16 : ℝ) (29 / 16) := by
  have hc := (contDiff_arcPlace (1 / 4)).continuous
  obtain ⟨l, r⟩ := arcPlace_height_mem (1 / 4) hx
  obtain ⟨⟨⟨x0, x1⟩, y0, y1⟩, -⟩ := hx
  have hn : ‖(arcPlace (1 / 4) x).1‖ < 3 / 50 := by
    have hn : Complex.normSq (arcPlace (1 / 4) x).1 < (3 / 50) ^ 2 := by
      simp [arcPlace, Complex.normSq_apply]
      nlinarith [mul_nonneg x0 (sub_nonneg.2 x1), mul_nonneg y0 (sub_nonneg.2 y1)]
    rw [Complex.normSq_eq_norm_sq] at hn
    exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).1 hn
  filter_upwards [(hc.fst.norm.tendsto x).eventually (Iic_mem_nhds hn),
    (hc.snd.tendsto x).eventually (Icc_mem_nhds (show (3 / 16 : ℝ) < _ by linarith)
      (show _ < (29 / 16 : ℝ) by linarith))] with p h1 h2
  exact ⟨h1, h2⟩

variable {M : CGP.UnitBall.Model} {S T : ParametrizedSurface} {P : StandardSphere S 3}
  {G : Gluing S (P.order 2) (P.order 1) T} {Y : SmoothModel T}
  {B : BordismB (wordModel P).surface Y.surface}
  {X : BordismB (ClosedOrientedManifold.empty 2) Y.surface} {jb : M.W.carrier → X.carrier}
  {jh : B.carrier → X.carrier} {q : (wordModel P).surface.carrier × ℝ → B.carrier}
  {Θ : ℝ → ℂ → ℂ} (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
  (hq : IsHandleMap G (wordModel P) Y B q (1 / 4)) (hg : BordismB.IsGluing M.W B X jb jh)
  {Ψ : X.carrier → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  (hΨ : ∀ y, ∀ t ∈ Icc (-1 : ℝ) 1,
    Ψ (halfMap M jb jh q (y, t)) = solidPoint (fullShell Θ (wordPoint y) t))
include hΘ hq hg hΨ

/-- **About the arc the map is the column.** -/
theorem solidMap_arcMap {p : ℂ × ℝ} (hw : ‖p.1‖ ≤ 3 / 50)
    (hu : p.2 ∈ Icc (3 / 16 : ℝ) (29 / 16)) :
    Ψ (arcMap (wordModel P) (P.order 2) (P.order 1) (jh ∘ q) p) = columnPoint p := by
  obtain ⟨w, u⟩ := p
  obtain ⟨hu₀, hu₁⟩ := hu
  dsimp only at hw hu₀ hu₁
  have hr : ‖seamReflection w‖ = ‖w‖ := by rw [seamReflection, norm_neg, Complex.norm_conj]
  rw [arcMap]
  split_ifs with h
  · show Ψ (jh (q ((wordModel P).disc (P.order 2) w, u))) = _
    refine (congrArg Ψ (halfMap_of_nonneg hq hg _ (by linarith : (0 : ℝ) ≤ u)).symm).trans
      ((hΨ _ u ⟨by linarith, h⟩).trans ?_)
    rw [wordPoint_disc P 2 (hw.trans (by norm_num)), fullShell_of_nonneg hΘ (by linarith),
      ← solidPoint_hopfShell_four hΘ hw hu₀]
    norm_num
  · show Ψ (jh (q ((wordModel P).disc (P.order 1) (seamReflection w), 2 - u))) = _
    refine (congrArg Ψ (halfMap_of_nonneg hq hg _ (by linarith : (0 : ℝ) ≤ 2 - u)).symm).trans
      ((hΨ _ (2 - u) ⟨by linarith, by linarith⟩).trans ?_)
    rw [wordPoint_disc P 1 (by rw [hr]; linarith), fullShell_of_nonneg hΘ (by linarith)]
    have e := solidPoint_hopfShell_two hΘ hw (t := 2 - u) (by linarith)
    rw [sub_sub_cancel] at e
    rw [← e]
    norm_num

/-- **About the column of the arc the map is the column of the picture.** -/
theorem eventually_solidMap_arcChart {x : ℝ × ℝ × ℝ} (hx : x ∈ column) :
    Ψ ∘ arcChart (wordModel P) (P.order 2) (P.order 1) (jh ∘ q) (1 / 4) =ᶠ[𝓝 x] hopfColumn :=
  (eventually_arcPlace_near hx).mono fun _ h => solidMap_arcMap hΘ hq hg hΨ h.1 h.2

end BordismPresentation.ModularFunctor

end
