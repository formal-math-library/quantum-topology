import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Descent
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.PinnedStep

/-!
# Invariants of pinned links descend along pinned steps

Let the pins have an immersed shadow without double points. Then every pinned link is a step from
one with regular shadow, all whose crossings are over the open set, and a function of such links
that does not change in moves in windows in the open set and depends only on the framed points is
a function of all pinned links that does not change in steps.
-/

noncomputable section

open Set Filter Bundle Function Topology MeasureTheory Module
open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {p : M → F} {U : Set F} {K : Set (TangentBundle J M)} {L L' : FramedLink J M}

omit [FiniteDimensional ℝ E] [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] in
/-- Where the shadow of the pins has no double points, the crossings of pinned links are over the
open set. -/
theorem IsPinned.shadowCrossings_subset (h : L.IsPinned p U K)
    (hinj : InjOn p (TotalSpace.proj '' K)) : L.shadowCrossings p ⊆ U := by
  rintro x ⟨y, hy, z, hz, hne, rfl, ez⟩
  by_contra hx
  exact hne (hinj (h.mem_image hy hx) (h.mem_image hz (ez ▸ hx)) ez.symm)

variable [FiniteDimensional ℝ E'] [T2Space F] [T2Space M] {o : ManifoldOrientation J M} {s : F → M}
  (hE : finrank ℝ E = 2) (hps : IsIntervalBundleWithZeroSection I J p s)
  (hint : ∀ y : M, J.IsInteriorPoint y) (hU : IsOpen U) (hinj : InjOn p (TotalSpace.proj '' K))
  (himm : ∀ L : FramedLink J M, L.IsPinned p U K → ∀ i t, p (L.curve i t) ∉ U →
    L.shadowVelocity I p i t ≠ 0)
include hE hps hint hU hinj himm

/-- Every pinned link is a step from one with regular shadow. -/
theorem exists_isPinnedStep_isRegularShadow (o : ManifoldOrientation J M)
    (hL : L.IsPinned p U K) :
    ∃ L' : FramedLink J M, IsPinnedStep p U L L' ∧ L'.IsRegularShadow I p := by
  have hΦ := isSmoothFamily_const L
  obtain ⟨m, G, r, hG⟩ := exists_isRestingPerturbation hE hps o hU hΦ (fun i q => hint _)
    (fun i t => .inr (Eventually.of_forall fun _ _ => rfl)) (fun i t h => himm L hL i t h)
    fun i j a b ha e hb => hinj (hL.mem_image (mem_image_iff.2 ⟨i, a, rfl⟩) ha)
      (hL.mem_image (mem_image_iff.2 ⟨j, b, rfl⟩) hb) e
  let Θ := Fin L.numComponents → Fin 3 → Fin m → E'
  let G' : Fin L.numComponents → Θ × ℝ → TangentBundle J M := fun i x => G i ((0, x.2), x.1)
  have hG's : ∀ i, ContMDiffOn 𝓘(ℝ, Θ × ℝ) J.tangent ∞ (G' i) (Metric.ball 0 r ×ˢ univ) :=
    fun i => (hG.smooth i).comp ((contDiff_const.prodMk contDiff_snd).prodMk
      contDiff_fst).contMDiff.contMDiffOn fun x hx => ⟨trivial, hx.1⟩
  have hzero : ∀ i t, G' i (0, t) = L.band i t := fun i t => hG.apply_zero i (0, t)
  obtain ⟨δ, hδ, hδr⟩ := Metric.eventually_nhds_iff_ball.1
    ((Skein.eventually_isFramedLinkBand Metric.isOpen_ball hG's (fun i θ _ => hG.periodic i 0 θ)
      (Metric.mem_ball_self hG.radius) (by simpa only [hzero] using L.isFramedLinkBand)).and
      (Metric.ball_mem_nhds (0 : Θ) hG.radius))
  let _ : MeasurableSpace Θ := borel Θ
  have : BorelSpace Θ := ⟨rfl⟩
  obtain ⟨θ, hθ, hgood⟩ := Skein.exists_mem_notMem_of_null Measure.addHaar Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self hδ⟩
    (hG.generic (fun _ _ => 0) (fun _ => ⟨contDiff_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩)
      Measure.addHaar)
  let τ := Real.smoothTransition
  have hmem : ∀ a : ℝ, τ a • θ ∈ Metric.ball 0 δ := fun a =>
    (convex_ball 0 δ).smul_mem_of_zero_mem (Metric.mem_ball_self hδ) hθ
      ⟨Real.smoothTransition.nonneg a, Real.smoothTransition.le_one a⟩
  have hΨ : IsSmoothFamily fun i (w : ℝ × ℝ) => G' i (τ w.1 • θ, w.2) :=
    ⟨fun i => (hG's i).comp_contMDiff
      (((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const).prodMk
        contDiff_snd).contMDiff fun w => ⟨(hδr _ (hmem w.1)).2, trivial⟩,
      fun a => (hδr _ (hmem a)).1⟩
  refine ⟨hΨ.member 1, ⟨_, hΨ, fun i t => by simp [τ, hzero], rfl, fun i t => ?_⟩, ?_⟩
  · by_cases h : p (L.band i t).proj ∈ U
    · refine .inl fun a => by_contra fun hout => ?_
      exact hG.mem i 0 t ⟨le_rfl, zero_le_one⟩ _ (hδr _ (hmem a)).2 hout h
    · exact .inr ((hG.rest i t h).mono fun t' ht' a => ht' 0 _)
  · by_contra hreg
    refine hgood ⟨(hδr θ hθ).2, (hδr θ hθ).1, fun hr => hreg ?_⟩
    have e : (fun i t => G' i (τ 1 • θ, t)) = fun i t => G i ((0, t), θ) := by simp [τ, G']
    simpa only [IsSmoothFamily.member, e] using hr

/-- A function of pinned links with regular shadows that does not change in moves in windows in
the open set and depends only on the framed points extends to all pinned links, not changing in
steps. -/
theorem exists_pinned_lift {α : Type*} (g : FramedLink J M → α)
    (hmove : ∀ W : FibreWindow I o p, range W.base ⊆ U → ∀ L L' : FramedLink J M,
      L.IsRegularShadow I p ∧ L.shadowCrossings p ⊆ U →
      L'.IsRegularShadow I p ∧ L'.shadowCrossings p ⊆ U → IsWindowMoveWith W L L' → g L = g L')
    (hsupp : ∀ L L' : FramedLink J M, L.IsRegularShadow I p → L.shadowCrossings p ⊆ U →
      L'.support = L.support → g L' = g L) :
    ∃ c : FramedLink J M → α,
      (∀ L L', L.IsPinned p U K → IsPinnedStep p U L L' → c L = c L') ∧
      ∀ L, L.IsPinned p U K → L.IsRegularShadow I p → c L = g L := by
  classical
  have hex := fun (L : FramedLink J M) (hL : L.IsPinned p U K) =>
    exists_isPinnedStep_isRegularShadow hE hps hint hU hinj himm o hL
  have hkey : ∀ L L' : FramedLink J M, L.IsPinned p U K → L.IsRegularShadow I p →
      L'.IsRegularShadow I p → IsPinnedStep p U L L' → g L = g L' := by
    rintro L L' hL hr hr' ⟨Φ, hΦ, h0, h1, hrest⟩
    have hc := hL.shadowCrossings_subset hinj
    have e0 : hΦ.member 0 = L := by
      obtain ⟨n, b, hb⟩ := L
      simp only [IsSmoothFamily.member, h0]
    have hr1 : (hΦ.member 1).IsRegularShadow I p :=
      hr'.of_image_eq hps.1 (congrArg (fun S => TotalSpace.proj '' S) h1)
    have hc' : L'.shadowCrossings p ⊆ U :=
      (IsPinnedStep.isPinned ⟨Φ, hΦ, h0, h1, hrest⟩ hL).shadowCrossings_subset hinj
    refine ((congrArg g e0).symm.trans ?_).trans (hsupp L' _ hr' hc' h1)
    exact eq_of_isSmoothFamily_rest hE hps hU g hmove hΦ (fun i q => hint _)
      (fun i t => (hrest i t).imp id fun h => h.mono fun t' ht' a =>
        (ht' a).trans (h0 i t').symm)
      (e0.symm ▸ hr) hr1 (e0.symm ▸ hc)
  refine ⟨fun L => if h : L.IsPinned p U K then g (hex L h).choose else g L,
    fun L L' hL hs => ?_, fun L hL hr => ?_⟩
  · have hL' := hs.isPinned hL
    simp only [dif_pos hL, dif_pos hL']
    obtain ⟨hs₁, hr₁⟩ := (hex L hL).choose_spec
    obtain ⟨hs₂, hr₂⟩ := (hex L' hL').choose_spec
    exact hkey _ _ (hs₁.isPinned hL) hr₁ hr₂ ((hs₁.symm.trans hs).trans hs₂)
  · simp only [dif_pos hL]
    obtain ⟨hs₁, hr₁⟩ := (hex L hL).choose_spec
    exact (hkey _ _ hL hr hr₁ hs₁).symm

end Canon.FramedLink

end
