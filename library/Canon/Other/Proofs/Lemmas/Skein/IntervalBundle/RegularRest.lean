import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Adapted
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.FlatModels
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.RestPerturbation
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.WindowMove

/-!
# Skein triples in general position

Over a surface every Kauffman triple and every added trivial circle is moved, link by link, to
one in a window with only the straight arms over it and with regular shadows: the rest of one link
is perturbed away from the centre of an adapted window, and the others follow on their common
points. When the chart lies over an open part `U` of the surface and the links are pinned outside
it, immersed and without double points there, all this rests outside `U`.
-/

noncomputable section

open Set Filter Bundle Function Topology Module
open scoped Manifold ContDiff

namespace Canon.FramedLink

open Classical in
/-- The map of framed points that follows new bands on the points of a link and rests elsewhere. -/
def followBand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (L : FramedLink I M)
    (g : Fin L.numComponents → ℝ → TangentBundle I M) (a : TangentBundle I M) :
    TangentBundle I M :=
  if h : ∃ i t, L.band i t = a then g h.choose h.choose_spec.choose else a

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {L : FramedLink I M} {g : Fin L.numComponents → ℝ → TangentBundle I M}

/-- On the points of the link the new bands are read. -/
lemma followBand_band (hg : ∀ i, Periodic (g i) 1) (i : Fin L.numComponents) (t : ℝ) :
    L.followBand g (L.band i t) = g i t := by
  have h : ∃ i' t', L.band i' t' = L.band i t := ⟨i, t, rfl⟩
  rw [followBand, dif_pos h]
  have key : ∀ i' t', L.band i' t' = L.band i t → g i' t' = g i t := fun i' t' e => by
    obtain ⟨rfl, k, rfl⟩ := L.isFramedLinkBand.injective i' i t' t (congrArg TotalSpace.proj e)
    simpa using ((hg i').int_mul k t').symm
  exact key _ _ h.choose_spec.choose_spec

/-- Off the link nothing moves. -/
lemma followBand_of_notMem {a : TangentBundle I M} (h : a ∉ L.support) :
    L.followBand g a = a :=
  dif_neg fun ⟨i, t, e⟩ => h (mem_iUnion.2 ⟨i, t, e⟩)

end Canon.FramedLink

namespace Canon.Skein

/-- The squash keeps the interval of radius one and its complement. -/
lemma abs_squash_lt_one_iff (x : ℝ) : |Torus.squash x| < 1 ↔ |x| < 1 := by
  have hmono : StrictMono Torus.squash := strictMono_of_deriv_pos Torus.deriv_squash_pos
  rw [abs_lt, abs_lt]
  nth_rw 1 [← Torus.squash_eq_self (x := -1) (by simp)]
  nth_rw 2 [← Torus.squash_eq_self (x := 1) (by simp)]
  rw [hmono.lt_iff_lt, hmono.lt_iff_lt]

end Canon.Skein

namespace Canon.FibreWindow

open Skein
open FramedLink (IsSmoothFamily)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {K : Set (TangentBundle J M)}
  {S S₀ T : Set (EuclideanSpace ℝ (Fin 3))} {L L₀ : FramedLink J M}

omit [T2Space M] in
/-- The framed points of the model lie near the centre. -/
lemma mem_ball_of_mem_localPiece (W : FibreWindow I o p) {a : TangentBundle J M}
    (ha : a ∈ localPiece W.space S) : p a.proj ∈ W.base '' Metric.ball 0 1 := by
  obtain ⟨q, hq, rfl⟩ := ha
  refine ⟨planeProj q, ?_, (W.proj_space q).symm⟩
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
  exact ⟨hq.2 0, hq.2 1⟩

variable [T2Space F] [FiniteDimensional ℝ E]

omit [T2Space F] in
/-- A family of perturbations of one link that rests near the centre of a window moves every link
with the same rest along, in one step that rests where the family rests. -/
theorem exists_isPinnedStep_followBand (hE : finrank ℝ E = 2) (W : FibreWindow I o p)
    (hp : ContMDiff J I ∞ p) (h₀ : AgreesWith W.space K S₀ L₀) (h : AgreesWith W.space K S L)
    {Φ : Fin L₀.numComponents → ℝ × ℝ → TangentBundle J M} (hΦ : IsSmoothFamily Φ)
    (h0 : ∀ i t, Φ i (0, t) = L₀.band i t)
    (hfix : ∀ i a t, p (L₀.curve i t) ∈ W.base '' Metric.ball 0 4 → Φ i (a, t) = L₀.band i t)
    (hfar : ∀ i a t, p (L₀.curve i t) ∉ W.base '' Metric.ball 0 4 →
      p (Φ i (a, t)).proj ∉ W.base '' Metric.closedBall 0 3)
    {U : Set F} (hkeep : ∀ i t, (∀ a, p (Φ i (a, t)).proj ∈ U) ∨
      ∀ᶠ t' in 𝓝 t, ∀ a, Φ i (a, t') = L₀.band i t') :
    ∃ L' : FramedLink J M, L.IsPinnedStep p U L' ∧
      L'.support = L₀.followBand (fun i t => Φ i (1, t)) '' L.support := by
  let f : ℝ → TangentBundle J M → TangentBundle J M :=
    fun a => L₀.followBand fun i t => Φ i (a, t)
  have hper : ∀ a i, Periodic (fun t => Φ i (a, t)) 1 := fun a => (hΦ.2 a).periodic
  have hfb : ∀ a i t, f a (L₀.band i t) = Φ i (a, t) := fun a =>
    FramedLink.followBand_band (hper a)
  -- the points over the centre rest
  have hrest : ∀ a x, p x.proj ∈ W.base '' Metric.ball 0 4 → f a x = x := fun a x hx => by
    by_cases hm : x ∈ L₀.support
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hm
      rw [hfb]
      exact hfix i a t hx
    · exact FramedLink.followBand_of_notMem hm
  have hsplit : ∀ x ∈ L.support, x ∈ L₀.support ∨ p x.proj ∈ W.base '' Metric.ball 0 1 := by
    intro x hx
    rw [h.2] at hx
    rcases hx with hx | hx
    · exact .inl (by rw [h₀.2]; exact .inl hx)
    · exact .inr (W.mem_ball_of_mem_localPiece hx)
  have hopen : IsOpen (W.base '' Metric.ball 0 4) :=
    (W.isSurfaceWindow.isOpenEmbedding hE).isOpenMap _ Metric.isOpen_ball
  have hC : IsClosed (W.space '' Metric.closedBall 0 2) :=
    ((isCompact_closedBall _ _).image W.isPositiveEmbedding.1.continuous).isClosed
  have hmem : ∀ j u, L.band j u ∈ L.support := fun j u => mem_iUnion.2 ⟨j, u, rfl⟩
  -- near each time a band rests or runs along one of the moved ones
  have hloc : ∀ j u₀, (∀ᶠ u in 𝓝 u₀, ∀ a, f a (L.band j u) = L.band j u) ∨
      ∃ (i : Fin L₀.numComponents) (v : ℝ → ℝ), ContDiffAt ℝ ∞ v u₀ ∧ deriv v u₀ ≠ 0 ∧
        ∀ᶠ u in 𝓝 u₀, ∀ a, f a (L.band j u) = Φ i (a, v u) := by
    intro j u₀
    by_cases hr : p (L.curve j u₀) ∈ W.base '' Metric.ball 0 4
    · left
      filter_upwards [(hp.continuous.comp
        (L.contMDiff_curve j).continuous).continuousAt.eventually_mem
        (hopen.mem_nhds hr)] with u hu a using hrest a _ hu
    · right
      have hnot : L.curve j u₀ ∉ W.space '' Metric.closedBall 0 2 := fun ⟨q, hq, hq'⟩ => by
        refine hr ⟨planeProj q, ?_, by rw [← W.proj_space, hq']⟩
        have hb : ∀ k, |q k| ≤ 2 := fun k =>
          (PiLp.norm_apply_le q k).trans (mem_closedBall_zero_iff.1 hq)
        rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
        exact ⟨(hb 0).trans_lt (by norm_num), (hb 1).trans_lt (by norm_num)⟩
      have hout : ∀ᶠ u in 𝓝 u₀, L.band j u ∈ L₀.support := by
        filter_upwards [(L.contMDiff_curve j).continuous.continuousAt.eventually_mem
          (hC.isOpen_compl.mem_nhds hnot)] with u hu
        rw [h₀.2]
        rcases h.2.subset (hmem j u) with hK | ⟨q, hq, hq'⟩
        · exact .inl hK
        · refine absurd ⟨q, ?_, congrArg TotalSpace.proj hq'⟩ hu
          exact Metric.ball_subset_closedBall (modelBox_subset_ball hq.2)
      obtain ⟨i, v, hv, hv', he⟩ := L₀.exists_local_reparam ((L.contMDiff_curve j) u₀)
        (L.curveVelocity_ne_zero j u₀) (hout.mono fun u hu => ⟨_, hu, rfl⟩)
      refine ⟨i, v, hv, hv', ?_⟩
      filter_upwards [he, hout] with u hu hu' a
      obtain ⟨i', t', e⟩ := mem_iUnion.1 hu'
      obtain ⟨rfl, k, rfl⟩ := L₀.isFramedLinkBand.injective i i' (v u) t'
        (hu.trans (congrArg TotalSpace.proj e).symm)
      rw [← e, hfb]
      simpa using (hper a i).int_mul k (v u)
  let G : Fin L.numComponents → ℝ × ℝ → TangentBundle J M := fun j w => f w.1 (L.band j w.2)
  have hsm : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) J.tangent ∞ (G j) := by
    rintro j ⟨a, u₀⟩
    rcases hloc j u₀ with he | ⟨i, v, hv, -, he⟩
    · refine (((L.isFramedLinkBand.smooth j).comp
        contDiff_snd.contMDiff) (a, u₀)).congr_of_eventuallyEq
        ?_
      exact (continuous_snd.tendsto (a, u₀)).eventually he |>.mono fun w hw => hw w.1
    · refine ((hΦ.1 i).contMDiffAt.comp (a, u₀)
        (f := fun w : ℝ × ℝ => (w.1, v w.2))
        (contDiffAt_fst.prodMk
          (hv.comp (a, u₀) contDiffAt_snd)).contMDiffAt).congr_of_eventuallyEq ?_
      exact (continuous_snd.tendsto (a, u₀)).eventually he |>.mono fun w hw => hw w.1
  have hG : IsSmoothFamily G := by
    refine ⟨hsm, fun a => ⟨fun j => (hsm j).comp (contDiff_const.prodMk contDiff_id).contMDiff,
      fun j u => congrArg (f a) (L.isFramedLinkBand.periodic j u), fun j k u w e => ?_,
      fun j u₀ => ?_⟩⟩
    · refine L.isFramedLinkBand.injective j k u w ?_
      replace e : (f a (L.band j u)).proj = (f a (L.band k w)).proj := e
      have main : ∀ x ∈ L.support, ∀ y ∈ L.support,
          y ∈ L₀.support ∨ p x.proj ∉ W.base '' Metric.ball 0 1 →
          (f a x).proj = (f a y).proj → p x.proj ∈ W.base '' Metric.ball 0 1 →
            x.proj = y.proj := by
        intro x hx y hy _ e hx1
        have hfx := hrest a x (image_mono (Metric.ball_subset_ball (by norm_num)) hx1)
        by_cases hy4 : p y.proj ∈ W.base '' Metric.ball 0 4
        · rwa [hfx, hrest a y hy4] at e
        · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 ((hsplit y hy).resolve_right fun h1 =>
            hy4 (image_mono (Metric.ball_subset_ball (by norm_num)) h1))
          refine absurd ?_ (hfar i a t hy4)
          rw [← hfb, ← e, hfx]
          exact image_mono (Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (by norm_num))) hx1
      have hx := hmem j u
      have hy := hmem k w
      rcases hsplit _ hx with h1 | h1
      · rcases hsplit _ hy with h2 | h2
        · obtain ⟨i, t, e1⟩ := mem_iUnion.1 h1
          obtain ⟨i', t', e2⟩ := mem_iUnion.1 h2
          rw [← e1, ← e2, hfb, hfb] at e
          obtain ⟨rfl, m, rfl⟩ := (hΦ.2 a).injective i i' t t' e
          rw [← e1, ← e2]
          simpa using (congrArg TotalSpace.proj
            ((L₀.isFramedLinkBand.periodic i).int_mul m t)).symm
        · exact (main _ hy _ hx (.inl h1) e.symm h2).symm
      · by_cases h1' : (L.band k w) ∈ L₀.support
        · exact main _ hx _ hy (.inl h1') e h1
        · rcases hsplit _ hy with h2 | h2
          · exact absurd h2 h1'
          · rwa [hrest a _ (image_mono (Metric.ball_subset_ball (by norm_num)) h1),
              hrest a _ (image_mono (Metric.ball_subset_ball (by norm_num)) h2)] at e
    · rcases hloc j u₀ with he | ⟨i, v, hv, hv', he⟩
      · have hev : (fun u => (G j (a, u)).proj) =ᶠ[𝓝 u₀] fun u => (L.band j u).proj :=
          he.mono fun u hu => congrArg TotalSpace.proj (hu a)
        have hli := L.isFramedLinkBand.independent j u₀
        show LinearIndependent ℝ (M := E')
          ![mfderiv 𝓘(ℝ) J (fun u => (G j (a, u)).proj) u₀ (1 : ℝ), (G j (a, u₀)).2]
        rw [show G j (a, u₀) = L.band j u₀ from he.self_of_nhds a, hev.mfderiv_eq]
        exact hli
      · have hev : (fun u => (G j (a, u)).proj) =ᶠ[𝓝 u₀] (fun t => (Φ i (a, t)).proj) ∘ v :=
          he.mono fun u hu => congrArg TotalSpace.proj (hu a)
        have hc : curveVelocity J ((fun t => (Φ i (a, t)).proj) ∘ v) u₀ =
            deriv v u₀ • curveVelocity J (fun t => (Φ i (a, t)).proj) (v u₀) :=
          curveVelocity_comp
            (((Bundle.contMDiff_proj (IB := J) (TangentSpace J : M → Type _)).comp
              ((hΦ.2 a).smooth i)).mdifferentiableAt (by simp)) (hv.differentiableAt (by simp))
        have hli := (hΦ.2 a).independent i (v u₀)
        show LinearIndependent ℝ (M := E')
          ![mfderiv 𝓘(ℝ) J (fun u => (G j (a, u)).proj) u₀ (1 : ℝ), (G j (a, u₀)).2]
        rw [show G j (a, u₀) = Φ i (a, v u₀) from he.self_of_nhds a, hev.mfderiv_eq]
        show LinearIndependent ℝ (M := E')
          ![curveVelocity J ((fun t => (Φ i (a, t)).proj) ∘ v) u₀, (Φ i (a, v u₀)).2]
        erw [hc]
        refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
        obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 hli (x * deriv v u₀) y (by
          rw [mul_smul]; exact hxy)
        exact ⟨(mul_eq_zero.1 hx).resolve_right hv', hy⟩
  refine ⟨hG.member 1, ⟨G, hG, fun j u => ?_, rfl, fun j u₀ => ?_⟩, ?_⟩
  · show f 0 (L.band j u) = L.band j u
    by_cases hm : L.band j u ∈ L₀.support
    · obtain ⟨i, t, e⟩ := mem_iUnion.1 hm
      rw [← e, hfb, h0]
    · exact FramedLink.followBand_of_notMem hm
  · rcases hloc j u₀ with he | ⟨i, v, hv, -, he⟩
    · exact .inr (he.mono fun u hu a => hu a)
    · rcases hkeep i (v u₀) with hU | hr
      · refine .inl fun a => ?_
        rw [show G j (a, u₀) = Φ i (a, v u₀) from he.self_of_nhds a]
        exact hU a
      · refine .inr ?_
        filter_upwards [he, hv.continuousAt.eventually hr] with u hu hu' a
        rw [show G j (a, u) = Φ i (a, v u) from hu a, hu' a, ← hu' 0, ← hu 0]
        show f 0 (L.band j u) = L.band j u
        by_cases hm : L.band j u ∈ L₀.support
        · obtain ⟨i', t', e⟩ := mem_iUnion.1 hm
          rw [← e, hfb, h0]
        · exact FramedLink.followBand_of_notMem hm
  · simp only [FramedLink.support, image_iUnion, ← range_comp]
    rfl

/-- A link in the interior with straight arms over a window within an open part `U` and regular
shadow there, immersed and without double points outside `U`, and every link with the same rest,
move in steps at rest outside `U` to links in a smaller window with straight arms, the first with
regular shadow. -/
theorem exists_regular_rest [IsManifold I ∞ F] (hE : finrank ℝ E = 2) {s : F → M}
    (hps : IsIntervalBundleWithZeroSection I J p s) (W : FibreWindow I o p)
    (hT : ∀ f : ℝ → ℝ, Injective f → f 0 = 0 → ∀ q : EuclideanSpace ℝ (Fin 3),
      !₂[f (q 0), f (q 1), q 2] ∈ T ↔ q ∈ T)
    (h₀ : AgreesWith W.space K S₀ L₀)
    (hK : ∀ q, W.space q ∈ TotalSpace.proj '' K ↔ q ∈ T ∧ q ∉ modelBox)
    (hint : TotalSpace.proj '' K ⊆ J.interior M)
    {U : Set F} (hU : IsOpen U) (hWU : range W.base ⊆ U)
    (himm : ∀ i t, p (L₀.curve i t) ∈ range W.base ∪ Uᶜ → L₀.shadowVelocity I p i t ≠ 0)
    (hinj : InjOn p (L₀.image ∩ p ⁻¹' Uᶜ))
    (htr : ∀ i j s t, p (L₀.curve i s) ∈ range W.base → p (L₀.curve i s) = p (L₀.curve j t) →
      L₀.curve i s ≠ L₀.curve j t → p (L₀.curve i s) = W.base 0 ∧
        LinearIndependent ℝ (M := E) ![L₀.shadowVelocity I p i s, L₀.shadowVelocity I p j t])
    (hno : ∀ y ∈ L₀.image, ∀ z ∈ L₀.image, ∀ w ∈ L₀.image, p y ∈ range W.base →
      p y = p z → p y = p w → y = z ∨ y = w ∨ z = w) :
    ∃ (W' : FibreWindow I o p) (K' : Set (TangentBundle J M)), range W'.base ⊆ U ∧
      (∀ q, W'.space q ∈ TotalSpace.proj '' K' ↔ q ∈ T ∧ q ∉ modelBox) ∧
      (∀ S, ∀ L : FramedLink J M, AgreesWith W.space K S L →
        ∃ L' : FramedLink J M, L.IsPinnedStep p U L' ∧ AgreesWith W'.space K' S L') ∧
      ∃ L₀' : FramedLink J M, L₀.IsPinnedStep p U L₀' ∧ AgreesWith W'.space K' S₀ L₀' ∧
        L₀'.IsRegularShadow I p := by
  have hp : ContMDiff J I ∞ p := hps.1
  have hint₀ : ∀ i t, J.IsInteriorPoint (L₀.curve i t) := fun i t => by
    have hy := L₀.proj_band_mem_image i t
    rw [FramedLink.image, h₀.2, image_union] at hy
    rcases hy with hy | ⟨_, ⟨q, -, rfl⟩, hq⟩
    · exact hint hy
    · rw [FramedLink.curve, ← hq]
      exact W.isPositiveEmbedding.range_subset_interior (mem_range_self q)
  obtain ⟨Φ, hΦ, h0, hreg, hkeep, hfix, hfar⟩ :=
    exists_perturbation hE hps W L₀ hint₀ hU himm hinj htr hno
  set f := L₀.followBand fun i t => Φ i (1, t)
  set D : Fin 3 → ℝ → ℝ := ![(1 * Torus.squash ·), (1 * Torus.squash ·), id]
  set W' := W.reparam (isCoordChange_squash one_pos)
  have hrest : ∀ x, p x.proj ∈ W.base '' Metric.ball 0 4 → f x = x := fun x hx => by
    by_cases hm : x ∈ L₀.support
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hm
      exact (FramedLink.followBand_band (hΦ.2 1).periodic i t).trans (hfix i 1 t hx)
    · exact FramedLink.followBand_of_notMem hm
  have hpiece : ∀ S, f '' localPiece W.space S = localPiece W.space S := fun S =>
    (image_congr fun x hx => hrest x (image_mono (Metric.ball_subset_ball (by norm_num))
      (W.mem_ball_of_mem_localPiece hx))).trans (image_id' _)
  have hsame : ∀ S, localPiece (I := J) W'.space S = localPiece W.space S := fun S => by
    refine image_congr fun q hq => ?_
    rw [W.tangentMap_reparam (isCoordChange_squash one_pos) rfl q]
    refine congrArg (fun u => tangentMap (𝓡 3) J W.space ⟨u, vertical⟩) ?_
    ext i
    fin_cases i <;> simp [Torus.squash_eq_self (hq.2 0).le, Torus.squash_eq_self (hq.2 1).le]
  have hsmall : ∀ q, planeProj (coordMap D q) ∈ Metric.ball (0 : ℝ × ℝ) 3 := fun q => by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    constructor
    · show ‖1 * Torus.squash (q 0)‖ < 3
      rw [one_mul, Real.norm_eq_abs]
      exact Torus.squash_abs_lt _
    · show ‖1 * Torus.squash (q 1)‖ < 3
      rw [one_mul, Real.norm_eq_abs]
      exact Torus.squash_abs_lt _
  have hDq : ∀ q, (coordMap D q ∈ T ∧ coordMap D q ∉ modelBox) ↔ (q ∈ T ∧ q ∉ modelBox) := by
    intro q
    refine and_congr ?_ (not_congr ?_)
    · rw [show coordMap D q = !₂[Torus.squash (q 0), Torus.squash (q 1), q 2] from
        PiLp.ext fun i => by fin_cases i <;> simp [D]]
      exact hT _ Torus.squash_injective (by simp [Torus.squash_eq_self]) q
    · refine forall_congr' fun i => ?_
      fin_cases i <;> simp [D, abs_squash_lt_one_iff]
  have hiff : ∀ q, W'.space q ∈ TotalSpace.proj '' (f '' K) ↔ q ∈ T ∧ q ∉ modelBox := by
    intro q
    refine Iff.trans ?_ ((hK (coordMap D q)).trans (hDq q))
    have hq : p (W'.space q) ∈ W.base '' Metric.ball 0 3 :=
      ⟨_, hsmall q, (W.proj_space (coordMap D q)).symm⟩
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
      refine ⟨x, hx, ?_⟩
      rw [show W.space (coordMap D q) = W'.space q from rfl, ← e]
      by_cases h4 : p x.proj ∈ W.base '' Metric.ball 0 4
      · rw [hrest x h4]
      · obtain ⟨i, t, rfl⟩ : ∃ i t, L₀.band i t = x :=
          mem_iUnion.1
            (by rw [← FramedLink.support, h₀.2]; exact .inl hx : x ∈ ⋃ i, range (L₀.band i))
        refine absurd (image_mono Metric.ball_subset_closedBall hq) ?_
        rw [← e, show f (L₀.band i t) = Φ i (1, t) from
          FramedLink.followBand_band (hΦ.2 1).periodic i t]
        exact hfar i 1 t h4
    · rintro ⟨x, hx, e⟩
      refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
      rw [hrest x (e ▸ image_mono (Metric.ball_subset_ball (by norm_num)) hq)]
      exact e
  have hmove : ∀ S, ∀ L : FramedLink J M, AgreesWith W.space K S L →
      ∃ L' : FramedLink J M, L.IsPinnedStep p U L' ∧ L'.support = f '' L.support ∧
        AgreesWith W'.space (f '' K) S L' := by
    intro S L hL
    obtain ⟨L', hiso, hsupp⟩ := W.exists_isPinnedStep_followBand hE hp h₀ hL hΦ h0 hfix hfar hkeep
    refine ⟨L', hiso, hsupp, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ hy ⟨q, hq, rfl⟩
      exact ((hiff q).1 hy).2 hq
    · rw [hsame, hsupp, hL.2, image_union, hpiece]
  refine ⟨W', f '' K, range_subset_iff.2 fun z => hWU ⟨_, rfl⟩, hiff, fun S L hL => ?_, ?_⟩
  · obtain ⟨L', h1, -, h2⟩ := hmove S L hL
    exact ⟨L', h1, h2⟩
  · obtain ⟨L₀', hiso, hsupp, hag⟩ := hmove S₀ L₀ h₀
    refine ⟨L₀', hiso, hag, hreg.of_image_eq hp ?_⟩
    rw [FramedLink.image, FramedLink.image, hsupp]
    refine congrArg _ ?_
    simp only [FramedLink.support, image_iUnion, ← range_comp]
    refine iUnion_congr fun i => congrArg range (funext fun t => ?_)
    exact FramedLink.followBand_band (hΦ.2 1).periodic i t

/-- Links that agree with the models of a Kauffman triple in a chart over an open part `U`, the
first pinned outside `U` where its points have immersed shadows without double points, go in one
step each, resting outside `U`, to such links in a window within `U` with only the four straight
arms over it, all three with regular shadows. -/
theorem exists_pinned_regular_triple [IsManifold I ∞ F] (hE : finrank ℝ E = 2) {s : F → M}
    (hps : IsIntervalBundleWithZeroSection I J p s) {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o φ) {U : Set F} (hU : IsOpen U) (hφU : range φ ⊆ p ⁻¹' U)
    {P : Set (TangentBundle J M)} (hP : InjOn p (TotalSpace.proj '' P))
    (himm : ∀ L : FramedLink J M, L.IsPinned p U P →
      ∀ i t, p (L.curve i t) ∉ U → L.shadowVelocity I p i t ≠ 0)
    {L LA LB : FramedLink J M} (hint : L.image ⊆ J.interior M) (hLP : L.IsPinned p U P)
    (hL : AgreesWith φ K crossingModel L) (hA : AgreesWith φ K smoothingModelA LA)
    (hB : AgreesWith φ K smoothingModelB LB) :
    ∃ (W : FibreWindow I o p) (K' : Set (TangentBundle J M)) (L' LA' LB' : FramedLink J M),
      range W.base ⊆ U ∧
      (∀ q, W.space q ∈ TotalSpace.proj '' K' ↔ q ∈ axesModel ∧ q ∉ modelBox) ∧
      L.IsPinnedStep p U L' ∧
      LA.IsPinnedStep p U LA' ∧
      LB.IsPinnedStep p U LB' ∧
      AgreesWith W.space K' crossingModel L' ∧ AgreesWith W.space K' smoothingModelA LA' ∧
      AgreesWith W.space K' smoothingModelB LB' ∧ L'.IsRegularShadow I p ∧
      LA'.IsRegularShadow I p ∧ LB'.IsRegularShadow I p := by
  have hp : ContMDiff J I ∞ p := hps.1
  obtain ⟨W, K₁, hWU, hK, hsub, hmove⟩ := exists_window_agreesWith hE hps hφ hU hφU
    mem_axesModel_congr isArmedModel_crossingModel hL
  have hKint : TotalSpace.proj '' K ⊆ J.interior M := fun y hy => hint (by
    rw [FramedLink.image, hL.2, image_union]; exact .inl hy)
  obtain ⟨L₁, i1, a1⟩ := hmove _ isArmedModel_crossingModel L hL
  obtain ⟨LA₁, i2, a2⟩ := hmove _ isArmedModel_smoothingModelA LA hA
  obtain ⟨LB₁, i3, a3⟩ := hmove _ isArmedModel_smoothingModelB LB hB
  obtain ⟨himmW, htr, hno⟩ := W.crossing_over_window isArmedModel_crossingModel a1 hK
  have hP₁ : L₁.IsPinned p U P := i1.isPinned hLP
  obtain ⟨W', K', hW'U, hK', hmove', L', j1, b1, hreg⟩ :=
    exists_regular_rest hE hps W mem_axesModel_congr a1 hK
      (hsub.trans (union_subset hKint subset_rfl)) hU hWU
      (fun i t h => h.elim (himmW i t) (himm L₁ hP₁ i t)) (hP₁.injOn_image hP) htr hno
  obtain ⟨LA', j2, b2⟩ := hmove' _ LA₁ a2
  obtain ⟨LB', j3, b3⟩ := hmove' _ LB₁ a3
  exact ⟨W', K', L', LA', LB', hW'U, hK', i1.trans j1,
    i2.trans j2, i3.trans j3, b1, b2, b3, hreg,
    W'.isRegularShadow_of_flat hp isArmedModel_smoothingModelA (fun _ hq => hq.2) b1 hreg b2 hK',
    W'.isRegularShadow_of_flat hp isArmedModel_smoothingModelB (fun _ hq => hq.2) b1 hreg b3 hK'⟩

/-- A link with a circle added in a chart over an open part `U`, pinned outside `U` where its
points have immersed shadows without double points, and the link without the circle go in one step
each, resting outside `U`, to such links in a window within `U` that has nothing of the rest over
it, both with regular shadows. -/
theorem exists_pinned_regular_circle [IsManifold I ∞ F] (hE : finrank ℝ E = 2) {s : F → M}
    (hps : IsIntervalBundleWithZeroSection I J p s) {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o φ) {U : Set F} (hU : IsOpen U) (hφU : range φ ⊆ p ⁻¹' U)
    {P : Set (TangentBundle J M)} (hP : InjOn p (TotalSpace.proj '' P))
    (himm : ∀ L : FramedLink J M, L.IsPinned p U P →
      ∀ i t, p (L.curve i t) ∉ U → L.shadowVelocity I p i t ≠ 0)
    {L L' : FramedLink J M} (hint : L.image ⊆ J.interior M) (hLP : L.IsPinned p U P)
    (hL' : AgreesWith φ L.support unknotModel L') :
    ∃ (W : FibreWindow I o p) (N N' : FramedLink J M), range W.base ⊆ U ∧
      Disjoint N.image (range W.space) ∧
      L.IsPinnedStep p U N ∧
      L'.IsPinnedStep p U N' ∧
      AgreesWith W.space N.support unknotModel N' ∧ N.IsRegularShadow I p ∧
      N'.IsRegularShadow I p := by
  have hp : ContMDiff J I ∞ p := hps.1
  have hL : AgreesWith φ L.support ∅ L := ⟨hL'.1, by simp [localPiece]⟩
  obtain ⟨W, K₁, hWU, hK, hsub, hmove⟩ := exists_window_agreesWith hE hps hφ hU hφU
    (T := (∅ : Set (EuclideanSpace ℝ (Fin 3)))) (fun _ _ _ _ => Iff.rfl) isArmedModel_empty hL
  obtain ⟨L₁, i1, a1⟩ := hmove _ isArmedModel_empty L hL
  obtain ⟨L₁', i2, a2⟩ := hmove _ isArmedModel_unknotModel L' hL'
  obtain ⟨himmW, hover⟩ := W.flat_over_window isArmedModel_unknotModel (fun _ hq => hq.2) a2 hK
  have hP' : L'.IsPinned p U P := by
    rw [FramedLink.IsPinned, ← hLP, hL'.2]
    refine Set.ext fun a => ⟨fun ⟨ha, hau⟩ => ⟨ha.resolve_right fun h => hau ?_, hau⟩,
      fun ⟨ha, hau⟩ => ⟨.inl ha, hau⟩⟩
    obtain ⟨q, -, rfl⟩ := h
    exact hφU (mem_range_self q)
  have hP₁ : L₁'.IsPinned p U P := i2.isPinned hP'
  obtain ⟨W', K', hW'U, hK', hmove', N', j2, b2, hreg⟩ :=
    exists_regular_rest hE hps W (T := ∅) (fun _ _ _ _ => Iff.rfl) a2 hK
      (hsub.trans (union_subset hint subset_rfl)) hU hWU
      (fun i t h => h.elim (himmW i t) (himm L₁' hP₁ i t)) (hP₁.injOn_image hP)
      (fun i j a b hr e hne => absurd (hover _ (L₁'.proj_band_mem_image i a) _
        (L₁'.proj_band_mem_image j b) e hr) hne)
      fun y hy z hz _ _ hr e _ => .inl (hover y hy z hz e hr)
  obtain ⟨N, j1, b1⟩ := hmove' ∅ L₁ a1
  have hsupp : N.support = K' := by rw [b1.2]; simp [localPiece]
  refine ⟨W', N, N', hW'U, ?_, i1.trans j1, i2.trans j2,
    hsupp ▸ b2,
    W'.isRegularShadow_of_flat hp isArmedModel_empty (fun _ hq => hq.elim) b2 hreg b1 hK', hreg⟩
  rw [Set.disjoint_left, FramedLink.image, hsupp]
  rintro _ hy ⟨q, rfl⟩
  exact ((hK' q).1 hy).1

/-- Every Kauffman triple is, link by link, isotopic to one in a window with only the four
straight arms over it, all three links having regular shadows. -/
theorem exists_regular_kauffmanTriple [IsManifold I ∞ F] (hE : finrank ℝ E = 2) {s : F → M}
    (hps : IsIntervalBundleWithZeroSection I J p s) {L LA LB : FramedLink J M}
    (h : IsKauffmanTriple o L LA LB) :
    ∃ (W : FibreWindow I o p) (K : Set (TangentBundle J M)) (L' LA' LB' : FramedLink J M),
      (∀ q, W.space q ∈ TotalSpace.proj '' K ↔ q ∈ axesModel ∧ q ∉ modelBox) ∧
      L.IsIsotopic L' ∧ LA.IsIsotopic LA' ∧ LB.IsIsotopic LB' ∧
      AgreesWith W.space K crossingModel L' ∧ AgreesWith W.space K smoothingModelA LA' ∧
      AgreesWith W.space K smoothingModelB LB' ∧ L'.IsRegularShadow I p ∧
      LA'.IsRegularShadow I p ∧ LB'.IsRegularShadow I p := by
  obtain ⟨L₁, LA₁, LB₁, i1, i2, i3, hint, φ, K, hφ, hL, hA, hB⟩ := h.exists_interior
  obtain ⟨W, K', L', LA', LB', -, hK', j1, j2, j3, h'⟩ := exists_pinned_regular_triple hE hps hφ
    isOpen_univ (subset_univ _) (P := ∅) (by simp) (fun _ _ _ _ h => absurd trivial h) hint
    (by simp [FramedLink.IsPinned]) hL hA hB
  exact ⟨W, K', L', LA', LB', hK', .trans _ _ _ i1 j1.isIsotopic,
    .trans _ _ _ i2 j2.isIsotopic,
    .trans _ _ _ i3 j3.isIsotopic, h'⟩

/-- Every added trivial circle is, link by link, isotopic to one in a window that has nothing of
the link over it, both links having regular shadows. -/
theorem exists_regular_trivialCircle [IsManifold I ∞ F] (hE : finrank ℝ E = 2) {s : F → M}
    (hps : IsIntervalBundleWithZeroSection I J p s) {L L' : FramedLink J M}
    (h : IsTrivialCircleExtension o L L') :
    ∃ (W : FibreWindow I o p) (N N' : FramedLink J M),
      Disjoint N.image (range W.space) ∧ L.IsIsotopic N ∧ L'.IsIsotopic N' ∧
      AgreesWith W.space N.support unknotModel N' ∧ N.IsRegularShadow I p ∧
      N'.IsRegularShadow I p := by
  obtain ⟨L₁, L₁', i1, i2, hint, φ, hφ, hL'⟩ := h.exists_interior
  obtain ⟨W, N, N', -, hd, j1, j2, h'⟩ := exists_pinned_regular_circle hE hps hφ
    isOpen_univ (subset_univ _) (P := ∅) (by simp) (fun _ _ _ _ h => absurd trivial h) hint
    (by simp [FramedLink.IsPinned]) hL'
  exact ⟨W, N, N', hd, .trans _ _ _ i1 j1.isIsotopic,
    .trans _ _ _ i2 j2.isIsotopic, h'⟩

end Canon.FibreWindow

end
