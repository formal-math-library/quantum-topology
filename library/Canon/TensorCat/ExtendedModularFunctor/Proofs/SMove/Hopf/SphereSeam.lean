/-
The two pictures of the S-move agree across the common torus.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Charts
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.HalfMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Halves
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.ShellTracks
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Turned
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Torus.Coordinates
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Torus.Quarter

/-!
# The seam of the first track

The tracks of the first hole of the two balls meet on the common torus of the two halves.  The
shell about either is there a product in the radius and the coordinates of the band, and the two
products continue each other.

## Main results

* `BordismPresentation.ModularFunctor.eventually_hopfChart_eq_hopfCochart`.
-/

open scoped Topology ContDiff
open Set Filter RibbonGraphB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The two straightened discs are turned into each other by `-I`. -/
theorem torusPoint_turnedMotion_holeCoord {w : ℂ} (hw : ‖w‖ ≤ 1) :
    torusPoint (turnedMotion 1 (holeCoord w)) =
      torusPoint (-Complex.I * holeMotion 1 (holeCoord w)) := by
  have hx := mapsTo_sphereBand (mem_twoHoled_of_mem_firstDisc
    (x := ((w / 2 : ℂ) : OnePoint ℂ)) ⟨w / 2, by simp; linarith, rfl⟩)
  rw [sphereBand_coe] at hx
  have hre : |(holeCoord w).re| ≤ 1 / 2 := abs_log_norm_le hx
  have him : |(holeCoord w).im| ≤ 1 / 2 := by linarith [abs_holeCoord_im_lt hw]
  refine torusPoint_turnedMotion ⟨hre, him⟩ ⟨hre, him⟩ ?_
  have h : torusPoint (holeMotion 1 (holeCoord w)) = torusPoint (-(1 / 10 : ℝ) • w) := by
    rw [← sphereTorus_half hw, sphereTorus, sphereBand_coe,
      show bandPoint (bandMap (w / 2)) = torusPoint (holeCoord w) from rfl]
    exact (straightenTorus_torusPoint (f := holeMotion 1)
      (fun z hz => isSupportedFamily_holeMotion.eq_of_notMem 1 hz) hre him).symm
  rw [h, quarterTorus_disc hw]

/-- **The two charts agree across the common torus** along the track of the first hole. -/
theorem eventually_hopfChart_eq_hopfCochart :
    ∀ᶠ p in 𝓝 (trackPlace 0 ((0 : ℂ), (2 : ℝ))),
      hopfChart holeMotion p = hopfCochart turnedMotion (p.1, p.2.1, p.2.2 - 3) := by
  set W : ℝ × ℝ × ℝ → ℂ := fun p => 2 * holePlane (p.1, p.2.1)
  have hW : Continuous W := continuous_const.mul
    (contDiff_holePlane.continuous.comp (continuous_fst.prodMk continuous_snd.fst))
  have hW0 : W (trackPlace 0 ((0 : ℂ), (2 : ℝ))) = 0 := by
    have h := faceCoord_trackPlace (0 : Fin 3) ((0 : ℂ), (2 : ℝ))
    rw [← Placement.planeHomeo_disc _ (i := ((0 : Fin 3) : ℕ)) _ (w := 0) (by simp)] at h
    simp only [W, holePlane, Fin.val_zero] at h ⊢
    rw [h, Homeomorph.symm_apply_apply]
    simp
  have hside : ∀ {Θ : ℝ → ℂ → ℂ}, Manifold.IsSupportedFamily holeSquare Θ →
      Θ 1 (holeCoord 0) = 0 → ∀ {g : ℝ → ℝ}, Continuous g → g 2 = 1 →
      ∀ᶠ p in 𝓝 (trackPlace 0 ((0 : ℂ), (2 : ℝ))),
        hopfShell Θ (holePlane (p.1, p.2.1) : ℂ) (g p.2.2) =
          sidePoint (sideProfile (g p.2.2)) (Θ 1 (holeCoord (W p))) := by
    intro Θ hΘ hc g hg hg2
    have hT : Tendsto (fun p => (W p, g p.2.2)) (𝓝 (trackPlace 0 ((0 : ℂ), (2 : ℝ))))
        (𝓝 ((0 : ℂ), (1 : ℝ))) :=
      (hW.prodMk (hg.comp continuous_snd.snd)).tendsto' _ _ (Prod.ext hW0 hg2)
    filter_upwards [hT.eventually
      (eventually_hopfShell_first hΘ hc (by norm_num : (3 / 16 : ℝ) < 1))] with p hp
    simpa [W] using hp
  have h₁ := hside isSupportedFamily_holeMotion holeMotion_one_centre
    (g := fun z => z - 1) (continuous_id.sub continuous_const) (by norm_num)
  have h₂ := hside isSupportedFamily_turnedMotion
    (by rw [turnedMotion_centre, smoothStep_of_ge (by norm_num) (by norm_num),
      holeMotion_one_centre])
    (g := fun z => 3 - z) (continuous_const.sub continuous_id) (by norm_num)
  have h₃ : ∀ᶠ p in 𝓝 (trackPlace 0 ((0 : ℂ), (2 : ℝ))), ‖W p‖ ≤ 1 :=
    (hW.norm.tendsto' _ _ (by rw [hW0, norm_zero])).eventually (Iic_mem_nhds one_pos)
  have h₄ : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (trackPlace 0 ((0 : ℂ), (2 : ℝ))), p.2.2 ∈ Ioo (3 / 2) (5 / 2) :=
    continuous_snd.snd.continuousAt.eventually_mem
      (Ioo_mem_nhds (by norm_num [trackPlace]) (by norm_num [trackPlace]))
  filter_upwards [h₁, h₂, h₃, h₄] with p e₁ e₂ hw hz
  have hflip : CGP.UnitBall.flipHeight (p.1, p.2.1, p.2.2 - 3) = (p.1, p.2.1, 4 - p.2.2) := by
    simp only [CGP.UnitBall.flipHeight]
    congr 2
    ring
  have hprof : sideProfile (3 - p.2.2) = (sideProfile (p.2.2 - 1))⁻¹ := by
    rw [sideProfile, sideProfile, ← Real.exp_neg]
    ring_nf
  have hpos : 0 < sideProfile (p.2.2 - 1) := Real.exp_pos _
  rw [hopfCochart, hflip, hopfChart, hopfChart, hopfSpace, hopfSpace, if_neg (by linarith [hz.1]),
    if_neg (by linarith [hz.2]), e₁,
    show (4 : ℝ) - p.2.2 - 1 = 3 - p.2.2 by ring, e₂, hprof,
    (solidPoint_sidePoint_eq_iff (inv_pos.2 hpos)).2 (torusPoint_turnedMotion_holeCoord hw),
    swap_solidPoint_sidePoint hpos]

end BordismPresentation.ModularFunctor

end
