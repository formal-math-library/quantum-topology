import Canon.Other.Proofs.Lemmas.Manifold.Graph.StrandChart
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.ModifiedSum

/-!
# A strand that leaves a ball

A ribbon that meets the boundary sphere of a ball of a triple off the coupons and across the
sphere belongs to a strand with an inner point outside the ball.

## Main results

* `Canon.ColouredTriple.IsBallChart.exists_strand_off_mem`: the point lies in any given
  neighbourhood of the ribbon point.
* `Canon.ColouredTriple.IsBallChart.exists_strand_off`
-/

noncomputable section

open Set Function Metric Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon.ColouredTriple

open Skein

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {Y : ColouredTriple r} {φ : E3 → Y.manifold.carrier}

/-- Near an inner parameter a strand that runs in the ball has at the boundary sphere a velocity
tangent to it. -/
private lemma inner_eq_zero_of_mapsTo (h : Y.IsBallChart φ) {O : Set Y.manifold.carrier}
    (hO : IsOpen O) {e : Y.graph.Strand} {s : ℝ}
    (hs : s ∈ interior (Y.graph.domain e)) {v w : E3} (hv : φ v = Y.graph.curve e s)
    (hn : ‖v‖ = 4) (hw : mfderiv (𝓡 3) (𝓡 3) φ v w = Y.graph.velocity e s)
    (hsO : Y.graph.curve e s ∈ O) (hin : ∀ u ∈ interior (Y.graph.domain e),
      Y.graph.curve e u ∈ O → Y.graph.curve e u ∈ φ '' closedBall 0 4) :
    ⟪v, w⟫ = 0 := by
  obtain ⟨Φ, hvΦ, hEq⟩ := h.isLocalDiffeomorph v
  have hd : Y.graph.domain e ∈ 𝓝 s := mem_interior_iff_mem_nhds.1 hs
  have hcurve : ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ (Y.graph.curve e) s := by
    rcases e with i | i
    · exact (Y.graph.isFramedLinkBand.contMDiff_proj i) s
    · exact ((Bundle.contMDiff_proj (IB := 𝓡 3)
        (TangentSpace (𝓡 3) : Y.manifold.carrier → Type _)).comp_contMDiffOn
          (Y.graph.smooth_edge i)).contMDiffAt hd
  have hmem : Y.graph.curve e s ∈ Φ.target := by
    rw [← hv, hEq hvΦ]
    exact Φ.map_source hvΦ
  set γ : ℝ → E3 := Φ.symm ∘ Y.graph.curve e with hγ
  have hγd : MDifferentiableAt 𝓘(ℝ) (𝓡 3) γ s :=
    ((Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.symm.open_source.mem_nhds hmem)).comp s
      hcurve).mdifferentiableAt (by simp)
  have hev : φ ∘ γ =ᶠ[𝓝 s] Y.graph.curve e := by
    filter_upwards [hcurve.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds hmem)] with u hu
    exact (hEq (Φ.map_target hu)).trans (Φ.right_inv hu)
  have hγs : γ s = v := h.injective (hev.eq_of_nhds.trans hv.symm)
  have hvel : Y.graph.velocity e s =
      mfderiv (𝓡 3) (𝓡 3) φ v (mfderiv 𝓘(ℝ) (𝓡 3) γ s (1 : ℝ)) := by
    show mfderivWithin 𝓘(ℝ) (𝓡 3) (Y.graph.curve e) (Y.graph.domain e) s (1 : ℝ) = _
    rw [mfderivWithin_of_mem_nhds hd, ← hev.mfderiv_eq, mfderiv_comp s
      ((h.isLocalDiffeomorph (γ s)).mdifferentiableAt (by simp)) hγd, hγs]
    rfl
  have hwγ : w = mfderiv 𝓘(ℝ) (𝓡 3) γ s (1 : ℝ) :=
    (bijective_differential (h.isLocalDiffeomorph v) (by simp)).injective (hw.trans hvel)
  have hder : HasDerivAt γ w s := by
    rw [hwγ, mfderiv_eq_fderiv]
    exact (mdifferentiableAt_iff_differentiableAt.1 hγd).hasFDerivAt.hasDerivAt
  have hmax : IsLocalMax (fun u => ‖γ u‖ ^ 2) s := by
    filter_upwards [hev, isOpen_interior.mem_nhds hs,
      hcurve.continuousAt.preimage_mem_nhds (hO.mem_nhds hsO)] with u hu hu' huO
    obtain ⟨z, hz, hzu⟩ := hin u hu' huO
    rw [h.injective (hu.trans hzu.symm), hγs, hn]
    exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hz) 2
  have := hmax.hasDerivAt_eq_zero hder.norm_sq
  rw [hγs] at this
  linarith

/-- A ribbon of the picture in a ball that meets the boundary sphere across it, away from the
coupons, belongs to a strand of its colour with an inner point outside the ball in any
neighbourhood of the meeting point. -/
theorem IsBallChart.exists_strand_off_mem (h : Y.IsBallChart φ)
    {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hP : (RibbonPicture.ofGraph Y.graph).restrict (φ '' closedBall 0 4) = P.map φ)
    (hc : ∀ c ∈ P.coupons, ∀ p, ‖c.1 p‖ < 4) {d} (hd : d ∈ P.ribbons)
    (hdir : d.direction.proj = d.framed.proj) (hn : ‖d.framed.proj‖ = 4)
    (hcross : ⟪d.framed.proj, (d.direction.2 : E3)⟫ ≠ 0)
    {O : Set Y.manifold.carrier} (hO : IsOpen O) (hdO : φ d.framed.proj ∈ O) :
    ∃ e, Y.graph.strandColour e = d.colour ∧ ∃ s ∈ interior (Y.graph.domain e),
      Y.graph.curve e s ∈ O ∧ Y.graph.curve e s ∉ φ '' closedBall 0 4 := by
  obtain ⟨⟨e, s, hs, a, ha, hq⟩, -⟩ := (congrArg RibbonPicture.ribbons hP).superset
    (show _ ∈ (P.map φ).ribbons from ⟨d, hd, rfl⟩)
  obtain ⟨h1, h2, h3⟩ : tangentMap (𝓡 3) (𝓡 3) φ d.framed = Y.graph.band e s ∧
      tangentMap (𝓡 3) (𝓡 3) φ d.direction = ⟨Y.graph.curve e s, a • Y.graph.velocity e s⟩ ∧
      d.colour = Y.graph.strandColour e := by
    simpa [Prod.ext_iff] using hq
  have hv : φ d.framed.proj = Y.graph.curve e s := congrArg (fun q => q.proj) h1
  have hball : φ d.framed.proj ∈ φ '' closedBall 0 4 :=
    mem_image_of_mem φ (mem_closedBall_zero_iff.2 hn.le)
  -- the point is inner, as the coupons stay inside the ball
  have hint : s ∈ interior (Y.graph.domain e) := by
    rcases e with i | i
    · simp [EmbeddedRibbonGraph.domain]
    · change s ∈ interior (Icc (0 : ℝ) 1)
      rw [interior_Icc]
      by_contra hb
      obtain ⟨b, hbs⟩ : ∃ b : Fin 2, ((b : ℕ) : ℝ) = s := by
        rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from hs.1) with h0 | h0
        · exact ⟨0, by simpa using h0⟩
        · rcases eq_or_lt_of_le (show s ≤ (1 : ℝ) from hs.2) with h1 | h1
          · exact ⟨1, by simpa using h1.symm⟩
          · exact (hb ⟨h0, h1⟩).elim
      rcases hep : Y.graph.endpoint (i, b) with ⟨c, p⟩ | q
      · obtain ⟨-, -, hatt, -⟩ := Y.graph.attached i b c p hep
        have hcp : φ d.framed.proj = Y.graph.coupon c ((Y.graph.label c).portPoint p) := by
          rw [hv, ← hatt, hbs]
          rfl
        obtain ⟨c', hc', hce⟩ := (congrArg RibbonPicture.coupons hP).subset
          (show (_, _) ∈ ((RibbonPicture.ofGraph Y.graph).restrict (φ '' closedBall 0 4)).coupons
            from ⟨⟨c, rfl⟩, ⟨_, (Y.graph.label c).portPoint_mem p⟩, by simpa [← hcp] using hball⟩)
        have hcv := congrFun (congrArg Prod.fst hce) ⟨_, (Y.graph.label c).portPoint_mem p⟩
        exact (hc c' hc' _).ne ((congrArg norm (h.injective (hcv.trans hcp.symm))).trans hn)
      · exact (Fin.cast Y.isClosed q).elim0
  refine ⟨e, h3.symm, ?_⟩
  by_contra! hin
  have hwv : mfderiv (𝓡 3) (𝓡 3) φ d.framed.proj (d.direction.2 : E3) =
      a • Y.graph.velocity e s := by
    rw [← hdir]
    exact (Bundle.TotalSpace.ext_iff.1 h2).2.eq
  refine hcross ?_
  have key := inner_eq_zero_of_mapsTo h hO hint hv hn (w := a⁻¹ • (d.direction.2 : E3))
    ((map_smul _ _ _).trans ((congrArg (a⁻¹ • ·) hwv).trans (inv_smul_smul₀ ha.ne' _)))
    (hv ▸ hdO) hin
  exact (mul_eq_zero.1 ((real_inner_smul_right _ _ _).symm.trans key)).resolve_left
    (inv_ne_zero ha.ne')

/-- A ribbon of the picture in a ball that meets the boundary sphere across it, away from the
coupons, belongs to a strand of its colour with an inner point outside the ball. -/
theorem IsBallChart.exists_strand_off (h : Y.IsBallChart φ)
    {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hP : (RibbonPicture.ofGraph Y.graph).restrict (φ '' closedBall 0 4) = P.map φ)
    (hc : ∀ c ∈ P.coupons, ∀ p, ‖c.1 p‖ < 4) {d} (hd : d ∈ P.ribbons)
    (hdir : d.direction.proj = d.framed.proj) (hn : ‖d.framed.proj‖ = 4)
    (hcross : ⟪d.framed.proj, (d.direction.2 : E3)⟫ ≠ 0) :
    ∃ e, Y.graph.strandColour e = d.colour ∧
      ∃ s ∈ interior (Y.graph.domain e), Y.graph.curve e s ∉ φ '' closedBall 0 4 := by
  obtain ⟨e, he, s, hs, -, hoff⟩ :=
    h.exists_strand_off_mem hP hc hd hdir hn hcross isOpen_univ (mem_univ _)
  exact ⟨e, he, s, hs, hoff⟩

end Canon.ColouredTriple

end
