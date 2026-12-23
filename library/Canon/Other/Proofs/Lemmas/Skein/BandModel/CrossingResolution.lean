import Canon.Other.Proofs.Lemmas.Skein.BandModel.CrossingLift

/-!
# Resolving the crossing of two neighbouring chords

Where two neighbouring chords cross, the skein of the diagram is a combination with unit
coefficients of two vertically framed links over the two smoothings of the crossing.
-/

noncomputable section

open Set Real Canon.ChordCalculus
open scoped ContDiff Manifold

namespace Canon.Skein.BandModel

open BandData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {G : BandData F}

variable [T2Space F] (R : Type*) [CommRing R] (A : Rˣ)

/-- Where two neighbouring chords cross the skein of a diagram is a combination with unit
coefficients of two vertically framed links: they are the other chords at their levels and the two
chords at the level of the lower one, smoothed in the two ways in a square at the crossing. The
coefficients are `A` and `A⁻¹` when the upper chord turns anticlockwise into the lower one. -/
theorem IsBandGraph.exists_crossing_resolution (hE : Module.finrank ℝ E = 2)
    (hG : IsBandGraph o G) {pre post : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}
    {a c b d : Port (Fin G.numEdges)} (hl : IsState G.sideDisc (pre ++ (a, c) :: (b, d) :: post))
    (hx : Cross G.sidePos (a, c) (b, d)) :
    let l := pre ++ (a, c) :: (b, d) :: post
    let Λ := G.turnLayout l
    let η := G.flatHeight l [a, c, b, d] ((G.rankLayout l).level b)
    ∃ B : CrossingBox, B.IsValid (G.foot Λ a) (G.foot Λ c) (G.foot Λ b) (G.foot Λ d) ∧
      ∃ (LA LB : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (U V : Rˣ),
        diagramSkein o R A G l =
          (U : R) • SkeinAlgebra.mk o R A LA + (V : R) • SkeinAlgebra.mk o R A LB ∧
        LA.IsVerticallyFramed ∧ LB.IsVerticallyFramed ∧
        let over := fun x => (G.disc (G.sideSquare (side a)) x, heightPoint (η B.flat b x))
        let rest := Bundle.TotalSpace.proj ''
          ((⋃ p ∈ ends l, G.strandPoint I Λ l p.1 '' Icc 0 1) ∪
            ⋃ p ∈ ends (pre ++ post),
              G.routedPoint I Λ (G.heightRouting Λ l (η B.flat)) p '' Icc 0 1)
        let traces := G.chordCurve Λ a c '' Icc 0 1 ∪ G.chordCurve Λ b d '' Icc 0 1
        LA.image = rest ∪ over '' (traces \ B.square ∪ B.arcs smoothingModelA) ∧
        LB.image = rest ∪ over '' (traces \ B.square ∪ B.arcs smoothingModelB) ∧
        (0 < area (G.foot Λ c - G.foot Λ a) (G.foot Λ d - G.foot Λ b) → U = A ∧ V = A⁻¹) := by
  intro l Λ η
  have hΛ : G.IsAdmissible Λ l := hG.isAdmissible_turnLayout hl
  have hnd : [a, c, b, d].Nodup := by
    refine hl.nodup.sublist ?_
    rw [ends_append, ends_cons, ends_cons]
    exact List.sublist_append_of_sublist_right (List.sublist_append_left [a, c, b, d] _)
  have hmem : ∀ w ∈ [a, c, b, d], w ∈ ends l := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    simp [l]; tauto
  have hsq : ∀ w ∈ [a, c, b, d], G.sideSquare (side w) = G.sideSquare (side a) := by
    have hac := hl.disc_eq (a, c) (by simp)
    have hbd := hl.disc_eq (b, d) (by simp)
    have hab := disc_eq_of_cross (fun _ _ => G.sideDisc_mono) hac hbd hx
    intro w hw
    simp only [BandData.sideDisc] at hac hbd hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact Fin.ext (by omega)
  obtain ⟨B, hB⟩ := hG.exists_crossingBox hΛ hnd hmem hsq hx
  obtain ⟨μ, hμ, hμb, hμa, hlc, hld, hlev, hgap⟩ := exists_level_gap hl
  have hS : G.IsCrossingLift l a c b d B μ := ⟨hB, hnd, hmem, hsq,
    ⟨(mate_of_mem hl.nodup (show (a, c) ∈ l by simp [l])).1,
      (mate_of_mem hl.nodup (show (a, c) ∈ l by simp [l])).2,
      (mate_of_mem hl.nodup (show (b, d) ∈ l by simp [l])).1,
      (mate_of_mem hl.nodup (show (b, d) ∈ l by simp [l])).2⟩,
    hμ, hμb, hμa, ⟨hlc, hld⟩, hlev, hgap⟩
  have hsm : ∀ p ∈ ends l, ContDiff ℝ ∞ (G.raisedHeight l a c b d B μ p) := fun p _ => by
    refine (contDiff_const.add ((contDiff_flatShare _).mul contDiff_const)).add ?_
    split_ifs
    · exact contDiff_const.mul (contDiff_bend.comp
        (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _))
    · exact contDiff_const
  obtain ⟨L, hL, hLv, hLs⟩ := exists_link_heightRouting hG hl hΛ
    (fun p hp => hS.raisedHeight_mate hl hp) (fun p _ x hx3 => hS.raisedHeight_out hx3)
    (fun p hp x => hS.raisedHeight_mem hp x) (hS.raisedHeight_order hG hl) hsm R A
  have hproj : ∀ (η' : Port (Fin G.numEdges) → Plane → ℝ) p τ,
      (∀ x, η' p x ∈ Ioo (0 : ℝ) 1) → (G.routedPoint I Λ (G.heightRouting Λ l η') p τ).proj =
        G.liftPoint η' p (G.chordCurve Λ p (mate l p) τ) := fun η' p τ h' =>
    Prod.ext rfl (Subtype.ext (by
      simp only [liftPoint]
      rw [val_heightPoint (h' _)]
      exact verticalPoint_snd _ (h' _) _))
  have hLimage : L.image = (⋃ p ∈ ends l, G.liftPoint (G.raisedHeight l a c b d B μ) p ''
      G.chordTrace l p) ∪ G.strandTraces l I := by
    show Bundle.TotalSpace.proj '' L.support = _
    rw [hL, BandData.routedSet]
    simp only [strandTraces, chordTrace, image_iUnion, image_union, image_image,
      iUnion_union_distrib]
    congr 1
  set ψ := fun q => G.disc (G.sideSquare (side a)) (B.chart q) with hψ
  have hψsm : ContMDiffOn (𝓡 2) I ∞ ψ {q | ∀ i, |q i| < 3 * B.size} :=
    (hG.disc_patch _).smooth.comp B.contDiff_chart.contMDiff.contMDiffOn
      fun q hq => hB.chart_mem_vertexBox hq
  have hψinj : InjOn ψ {q | ∀ i, |q i| < 3 * B.size} := fun q hq q' hq' e =>
    hB.chart_injective ((hG.disc_patch _).injOn (hB.chart_mem_vertexBox hq)
      (hB.chart_mem_vertexBox hq') e)
  have himm : ∀ q : Plane, (∀ i, |q i| < 3 * B.size) →
      Function.Injective (mfderiv (𝓡 2) I ψ q) := fun q hq => by
    have hm := hB.chart_mem_vertexBox hq
    have hfd := ((hG.disc_patch (G.sideSquare (side a))).smooth.contMDiffAt
      (isOpen_vertexBox.mem_nhds hm)).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hc := B.hasFDerivAt_chart q
    rw [show ψ = G.disc (G.sideSquare (side a)) ∘ B.chart from rfl,
      mfderiv_comp q hfd hc.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hc.fderiv]
    refine ((hG.disc_patch _).positive _ hm).bijective.1.comp ?_
    refine (injective_iff_map_eq_zero _).2 fun (w : Plane) hw => ?_
    obtain ⟨w₀, w₁⟩ := CrossingBox.eq_zero_of_combination hB.indep
      (show w 0 • B.dir + w 1 • B.dir' = 0 from hw)
    show w = 0
    ext i
    fin_cases i
    exacts [w₀, w₁]
  have hz4 := (hlev b (hmem b (by simp))).2
  obtain ⟨LA, LB, U, V, hmk, hAv, hBv, hA, hB', hexact⟩ :=
    exists_resolution_patchCube o R (A := A) hE hLv
    hψsm hψinj himm hB.size_pos hμ le_rfl (by linarith) (by linarith)
    (h := 1 / 2 + (G.rankLayout l).level b) (μ := μ)
    (by rw [hLimage]; exact hS.inter_crossingCube hG hl)
  refine ⟨B, hB, LA, LB, U, V, hLs.trans hmk, hAv, hBv, ?_⟩
  intro over rest traces
  have hnd' := hl.nodup
  simp only [ends_append, ends_cons] at hnd'
  have hothers : ∀ p ∈ ends (pre ++ post), p ∉ [a, c, b, d] := fun p hp hX => by
    simp only [ends_append, List.mem_append] at hp
    obtain ⟨-, h₂, h₃⟩ := List.nodup_append.1 hnd'
    rcases hp with hp | hp
    · exact h₃ p hp p (List.mem_append_left (ends post) hX) rfl
    · exact List.disjoint_of_nodup_append
        (show ([a, c, b, d] ++ ends post).Nodup from h₂) hX hp
  have hrest : rest = (⋃ p ∈ ends (pre ++ post), G.liftPoint (G.raisedHeight l a c b d B μ) p ''
      G.chordTrace l p) ∪ G.strandTraces l I := by
    simp only [rest, strandTraces, chordTrace, image_union, image_iUnion, image_image]
    rw [union_comm]
    congr 1
    refine iUnion₂_congr fun p hp => image_congr fun τ _ => ?_
    have hX : p ∉ [a, c] := fun h' => hothers p hp (by simp at h' ⊢; tauto)
    have e : ∀ x, η B.flat p x = G.raisedHeight l a c b d B μ p x := fun x => by
      simp only [raisedHeight, η, if_neg hX, add_zero]
    rw [hproj _ p τ fun x => by
      rw [e x]; exact hS.raisedHeight_mem (by simp [l] at hp ⊢; tauto) x]
    simp only [liftPoint, e]
    rfl
  have htr : traces = G.chordTrace l a ∪ G.chordTrace l b := by
    simp only [traces, chordTrace, hS.mates.1, hS.mates.2.2.1]; rfl
  have hout : L.image \ patchCube ψ (1 / 2 + (G.rankLayout l).level b) B.size μ '' modelBox =
      rest ∪ over '' (traces \ B.square) := by
    rw [hLimage, hrest, htr]
    exact hS.sdiff_crossingCube hG hl (fun p => by simp [l]; tauto) hothers
  have harcs : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), (∀ q ∈ S, q 2 = 0) →
      patchCube ψ (1 / 2 + (G.rankLayout l).level b) B.size μ '' (S ∩ modelBox) =
        over '' B.arcs S := fun S hS' => by
    simp only [CrossingBox.arcs, image_image]
    refine image_congr fun q hq => ?_
    simp only [patchCube, over, ψ, η, flatHeight, if_pos (show b ∈ [a, c, b, d] by simp)]
    rw [hS.flatShare_scaled (by linarith [hq.2 0]) (by linarith [hq.2 1]), hS' q hq.1, one_mul,
      mul_zero, add_zero]
  refine ⟨by rw [hA, hout, harcs _ fun q hq => hq.2, union_assoc, ← image_union],
    by rw [hB', hout, harcs _ fun q hq => hq.2, union_assoc, ← image_union],
    fun harea => hexact ?_⟩
  have h₀ : (0 : Plane) ∈ {q : Plane | ∀ i, |q i| < 3 * B.size} := fun i => by
    simpa using mul_pos three_pos hB.size_pos
  have hd₁ := B.hasFDerivAt_chart 0
  refine PreservesOrientationAt.comp ((hG.disc_patch _).positive _ (hB.chart_mem_vertexBox h₀))
    (preservesOrientationAt_standard_iff.2 ?_)
    (((hG.disc_patch _).smooth.contMDiffAt
      (isOpen_vertexBox.mem_nhds (hB.chart_mem_vertexBox h₀))).mdifferentiableAt (by simp))
    hd₁.differentiableAt.mdifferentiableAt
  rw [hd₁.fderiv, det_eq_area]
  simpa using hB.area_dir_pos harea

end Canon.Skein.BandModel
