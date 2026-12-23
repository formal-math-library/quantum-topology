import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FamilyWindows
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PieceRealise
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SmoothingFamily
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ValueLemmas
import Canon.Other.Proofs.Skein.Marked.Relations

/-!
# Resolutions at a crossing frame

A crossing frame gives resolutions of the curves in its windows, and resolutions at nearby times
are isotopic: the pieces of each smoothing shape form a family of systems, which is a family of
diagrams.

## Main results

* `Canon.MarkedSurface.IsCrossingFrame.exists_resolution`;
* `Canon.MarkedSurface.IsCrossingFrame.eventually_resolution`;
* `Canon.MarkedSurface.CurveDiagram.exists_isResolution`;
* `Canon.MarkedSurface.CurveDiagram.IsFamilyFrom.eventually_isResolution`.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

open discSurface SmoothDisc CurveDiagram

variable {S : MarkedSurface}

/-- The two paths of a smoothing have no double point. -/
lemma isSimple_smoothingPairShape {η : ℝ} (hη : η ^ 2 = 1) {start stop : Fin 2 → Fin 4}
    {hstop hstart hsur} : (smoothingPairShape η hη start stop hstop hstart hsur).IsSimple := by
  intro m m' σ σ' _ _ e
  obtain ⟨ε, hε, hm⟩ : ∃ ε : ℝ, (ε = if m = 0 then 1 else -1) ∧
      (smoothingPairShape η hη start stop hstop hstart hsur).piece m = modelArc η ε := by
    fin_cases m <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨ε', hε', hm'⟩ : ∃ ε : ℝ, (ε = if m' = 0 then 1 else -1) ∧
      (smoothingPairShape η hη start stop hstop hstart hsur).piece m' = modelArc η ε := by
    fin_cases m' <;> exact ⟨_, rfl, rfl⟩
  rw [hm, hm'] at e
  have hs : σ = σ' := by rw [← modelArc_sum hη σ (ε := ε), e, modelArc_sum hη]
  subst hs
  have h := modelArc_diff (ε := ε) hη σ
  rw [e, modelArc_diff hη] at h
  have := mul_right_cancel₀ (Skein.smoothingWidth_pos σ).ne' h
  subst hε hε'
  refine ⟨?_, rfl⟩
  fin_cases m <;> fin_cases m' <;> first | rfl | norm_num at this

variable {n : ℕ} {isArc : Fin n → Bool} {Φ : Fin n → ℝ → ℝ → S.carrier}
  {φ : ℝ → EuclideanSpace ℝ (Fin 2) → S.carrier} {k : Fin 2 → Fin n} {a : Fin 2 → ℝ → ℝ} {ρ : ℝ}
  {I : Set ℝ}
  (hΦ : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun z : ℝ × ℝ => Φ i z.1 z.2) (univ ×ˢ paramDomain (isArc i)))
  (hT : ∀ s, IsTransverseMulticurve S isArc fun i => Φ i s)

/-- A frame read through a smooth change of time is a frame. -/
lemma IsCrossingFrame.comp_time (hF : IsCrossingFrame isArc Φ I φ k a ρ) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) {J : Set ℝ} (hJ : MapsTo η J I) :
    IsCrossingFrame isArc (fun i u => Φ i (η u)) J (fun u => φ (η u)) k (fun m u => a m (η u)) ρ
    where
  radius_pos := hF.radius_pos
  contMDiffOn := hF.contMDiffOn.comp (f := fun q : ℝ × EuclideanSpace ℝ (Fin 2) => (η q.1, q.2))
    ((hη.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun _ hq => ⟨hJ hq.1, hq.2⟩
  contDiffOn m := (hF.contDiffOn m).comp hη.contDiffOn hJ
  isPlanarWindow _ hs := hF.isPlanarWindow _ (hJ hs)
  mem_innerDomain _ hs := hF.mem_innerDomain _ (hJ hs)
  axis_eq _ hs := hF.axis_eq _ (hJ hs)
  exists_axis _ hs := hF.exists_axis _ (hJ hs)

include hT

include hΦ

/-- The pieces of a simple shape at a frame are a family of diagrams. -/
lemma FrameCut.exists_isIsotopic (C : FrameCut isArc k a ρ)
    (hF : IsCrossingFrame isArc Φ univ φ k a ρ) {P : PairShape} (hP : P.IsSimple) :
    ∃ E : ℝ → CurveDiagram S, (E 0).IsIsotopic (E 1) ∧
      ∀ s, (E s).image ∩ φ s '' modelSquare = φ s '' (P.shape ∩ modelSquare) ∧
        (E s).image \ φ s '' modelSquare =
          (⋃ i, Φ i s '' paramDomain (isArc i)) \ φ s '' modelSquare := by
  obtain ⟨N, A, Γ, hΓ, hsm, hD⟩ := (C.isSystem_pieces hΦ hT hF hP).exists_diagram
  refine ⟨fun s => ⟨N, A, fun i => Γ i s, hΓ s⟩,
    Relation.EqvGen.rel _ _ ⟨Γ, ⟨hsm, hΓ, fun _ _ _ => rfl⟩, rfl⟩, fun s => ?_⟩
  rw [(hD s).1]
  exact ⟨C.image_pieces_inter hT hF s, C.image_pieces_diff hT hF s⟩

/-- A frame at all times with a cut gives resolutions at the times zero and one, isotopic to
each other. -/
theorem IsCrossingFrame.exists_resolution (hF : IsCrossingFrame isArc Φ univ φ k a ρ)
    (C : FrameCut isArc k a ρ) :
    ∃ DA DB EA EB : CurveDiagram S,
      IsResolution (φ 0) ⟨n, isArc, fun i => Φ i 0, hT 0⟩ DA DB ∧
      IsResolution (φ 1) ⟨n, isArc, fun i => Φ i 1, hT 1⟩ EA EB ∧
      DA.IsIsotopic EA ∧ DB.IsIsotopic EB := by
  obtain ⟨E, hE, hA⟩ := C.exists_isIsotopic hΦ hT hF
    (P := smoothingPairShapeA) (isSimple_smoothingPairShape _)
  obtain ⟨E', hE', hB⟩ := C.exists_isIsotopic hΦ hT hF
    (P := smoothingPairShapeB) (isSimple_smoothingPairShape _)
  rw [shape_smoothingPairShapeA] at hA
  rw [shape_smoothingPairShapeB] at hB
  exact ⟨E 0, E' 0, E 1, E' 1,
    ⟨hF.isPlanarWindow 0 trivial, (hF.isCrossingWindow hT trivial).2, (hA 0).1, (hB 0).1, (hA 0).2,
      (hB 0).2⟩,
    ⟨hF.isPlanarWindow 1 trivial, (hF.isCrossingWindow hT trivial).2, (hA 1).1, (hB 1).1, (hA 1).2,
      (hB 1).2⟩, hE, hE'⟩

/-- Near each time of a frame its windows have resolutions that are isotopic to those at that
time. -/
theorem IsCrossingFrame.eventually_resolution (hF : IsCrossingFrame isArc Φ I φ k a ρ) {s₀ : ℝ}
    (hI : I ∈ 𝓝 s₀) : ∀ᶠ s in 𝓝 s₀, ∃ EA EB FA FB : CurveDiagram S,
      IsResolution (φ s₀) ⟨n, isArc, fun i => Φ i s₀, hT s₀⟩ EA EB ∧
      IsResolution (φ s) ⟨n, isArc, fun i => Φ i s, hT s⟩ FA FB ∧
      EA.IsIsotopic FA ∧ EB.IsIsotopic FB := by
  obtain ⟨δ, hδ, hcut⟩ := hF.exists_frameCut hT (mem_of_mem_nhds hI)
  have hev : ∀ᶠ s in 𝓝 s₀, s ∈ I ∧ ∀ m, |a m s - a m s₀| ≤ δ :=
    (eventually_mem_set.2 hI).and (eventually_all.2 fun m => by
      filter_upwards [((hF.contDiffOn m).continuousOn.continuousAt hI).eventually
        (Metric.closedBall_mem_nhds _ hδ)] with s hs
      simpa [Real.dist_eq] using hs)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  filter_upwards [ball_mem_nhds s₀ hε] with s hs
  set η : ℝ → ℝ := fun u => s₀ + (s - s₀) * Real.smoothTransition u with hη
  have hηd : ContDiff ℝ ∞ η := contDiff_const.add (contDiff_const.mul
      Real.smoothTransition.contDiff)
  have hηb : ∀ u, η u ∈ ball s₀ ε := fun u => by
    rw [mem_ball, Real.dist_eq, hη, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (Real.smoothTransition.nonneg u)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one u)).trans_lt
      (by rwa [← Real.dist_eq])
  have h0 : η 0 = s₀ := by simp [hη]
  have h1 : η 1 = s := by simp [hη]
  obtain ⟨z, hz, ⟨C⟩⟩ := hcut (fun m u => a m (η u)) (fun m => by rw [h0]) fun u m => by
    rw [h0]; exact (hball _ (hηb u)).2 m
  have hT' : ∀ u, IsTransverseMulticurve S isArc fun i => Φ i (η u) := fun u => hT _
  have hF' := (hF.comp_time (J := univ) hηd fun u _ => (hball _ (hηb u)).1).add_int hT' hz
  obtain ⟨EA, EB, FA, FB, hA, hB, hiA, hiB⟩ := hF'.exists_resolution (fun i =>
    (hΦ i).comp (f := fun q : ℝ × ℝ => (η q.1, q.2))
      ((hηd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      fun _ hq => ⟨trivial, hq.2⟩) hT' C
  simp only [h0] at hA
  simp only [h1] at hB
  exact ⟨EA, EB, FA, FB, hA, hB, hiA, hiB⟩

omit hΦ hT

/-- Near each time a crossing of a family has resolutions that are isotopic to its own. -/
theorem CurveDiagram.IsFamilyFrom.eventually_isResolution {D : CurveDiagram S}
    {Φ : Fin D.numCurves → ℝ → ℝ → S.carrier} (h : D.IsFamilyFrom Φ) (s₀ : ℝ) {x : S.carrier}
    (hx : x ∈ (h.stage s₀).crossingPoints) :
    ∀ᶠ s in 𝓝 s₀, ∃ φ EA EB ψ FA FB, IsResolution φ (h.stage s₀) EA EB ∧ φ 0 = x ∧
      IsResolution ψ (h.stage s) FA FB ∧ EA.IsIsotopic FA ∧ EB.IsIsotopic FB := by
  obtain ⟨ε, hε, φ, k, a, ρ, hF, h0, -⟩ := h.exists_crossingFrame hx univ_mem
  filter_upwards [hF.eventually_resolution h.1 h.2.1 (ball_mem_nhds s₀ hε)] with s hs
  obtain ⟨EA, EB, FA, FB, h1, h2, h3, h4⟩ := hs
  exact ⟨φ s₀, EA, EB, φ s, FA, FB, h1, h0, h2, h3, h4⟩

/-- Each crossing of a diagram has a window with resolutions in every neighbourhood. -/
theorem CurveDiagram.exists_isResolution {D : CurveDiagram S} {x : S.carrier}
    (hx : x ∈ D.crossingPoints) {U : Set S.carrier} (hU : U ∈ 𝓝 x) :
    ∃ φ DA DB, IsResolution φ D DA DB ∧ φ 0 = x ∧ range φ ⊆ U := by
  obtain ⟨φ, k, a, ρ, hF, h0, hr⟩ := exists_crossingFrame hx hU
  obtain ⟨EA, EB, -, -, h, -⟩ := (hF.eventually_resolution
    (fun i => (D.isTransverse.contMDiffOn i).comp contMDiff_snd.contMDiffOn fun _ hq => hq.2)
    (fun _ => D.isTransverse) (s₀ := 0) univ_mem).self_of_nhds
  exact ⟨φ, EA, EB, h, h0, hr⟩

end Canon.MarkedSurface

end
