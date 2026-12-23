import Canon.Other.Proofs.Lemmas.Skein.Homotopy.NullSets
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PushWindow
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.RegularHit

/-!
# Pushing a family of curves in a window

A family of framed points is pushed inside a window of the manifold, cut off by a bump of its
parameters. The result depends smoothly on the amount of the push, and for almost every amount it
meets given curves regularly wherever the bump is one.
-/

noncomputable section

open Set Filter Bundle Function MeasureTheory
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable (I) in
/-- The family `Φ` pushed in the window `W` by `θ`, cut off by `β`. -/
def pushed (W : PushWindow I M) (β : ℝ × ℝ → ℝ) (Φ : ℝ × ℝ → TangentBundle I M)
    (r : (ℝ × E) × ℝ × ℝ) : TangentBundle I M :=
  if β r.2 = 0 then Φ r.2
  else tangentPoint I W.centre (tangentCoord I W.centre (Φ r.2) + (β r.2 • W.shift r.1, 0))

variable {W : PushWindow I M} {β : ℝ × ℝ → ℝ} {Φ : ℝ × ℝ → TangentBundle I M}
  (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ Φ) (hβ : ContDiff ℝ ∞ β)
  (hβ01 : ∀ p, β p ∈ Icc (0 : ℝ) 1) (hdom : ∀ p ∈ tsupport β, (Φ p).proj ∈ W.dom)

lemma pushed_eq_of_proj_mem {θ : ℝ × E} {p : ℝ × ℝ}
    (hp : (Φ p).proj ∈ W.dom) : pushed I W β Φ (θ, p) =
      tangentPoint I W.centre (tangentCoord I W.centre (Φ p) + (β p • W.shift θ, 0)) := by
  unfold pushed
  split_ifs with h
  · simp only at h
    simp [h, Prod.mk_zero_zero, tangentPoint_tangentCoord hp.1]
  · rfl

lemma pushed_eq_self {θ : ℝ × E} {p : ℝ × ℝ}
    (hdom : ∀ p ∈ tsupport β, (Φ p).proj ∈ W.dom) (h : β p • W.shift θ = 0) :
    pushed I W β Φ (θ, p) = Φ p := by
  unfold pushed
  split_ifs with h'
  · rfl
  · simp only at h'
    simp [h, Prod.mk_zero_zero, tangentPoint_tangentCoord (hdom p (subset_closure h')).1]

include hβ01 in
lemma tangentCoord_pushed {θ : ℝ × E} (hθ : θ ∈ W.params) {p : ℝ × ℝ} (hp : (Φ p).proj ∈ W.dom) :
    (pushed I W β Φ (θ, p)).proj ∈ (extChartAt I W.centre).source ∧
    tangentCoord I W.centre (pushed I W β Φ (θ, p)) =
      tangentCoord I W.centre (Φ p) + (β p • W.shift θ, 0) := by
  rw [pushed_eq_of_proj_mem hp]
  have hm := (W.push_mem hp hθ (hβ01 p).1 (hβ01 p).2).1
  exact ⟨(extChartAt I W.centre).map_target hm, tangentCoord_tangentPoint hm⟩

include hΦ hβ hβ01 hdom in
/-- A pushed family depends smoothly on the push and the parameters. -/
lemma contMDiffOn_pushed :
    ContMDiffOn 𝓘(ℝ, (ℝ × E) × ℝ × ℝ) I.tangent ∞ (pushed I W β Φ) (W.params ×ˢ univ) := by
  rintro ⟨θ, p⟩ ⟨hθ, -⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases hp : p ∈ tsupport β
  · set S : Set ((ℝ × E) × ℝ × ℝ) := W.params ×ˢ ((fun p => (Φ p).proj) ⁻¹' W.dom)
    have hproj : Continuous fun p => (Φ p).proj :=
      (FiberBundle.continuous_proj E _).comp hΦ.continuous
    have hS : S ∈ 𝓝 (θ, p) :=
      ((W.isOpen_params.prod (W.isOpen_dom.preimage hproj)).mem_nhds ⟨hθ, hdom p hp⟩)
    have hsm : ContMDiffAt 𝓘(ℝ, (ℝ × E) × ℝ × ℝ) 𝓘(ℝ, E × E) ∞
        (fun r => tangentCoord I W.centre (Φ r.2) + (β r.2 • W.shift r.1, 0)) (θ, p) := by
      refine contMDiffAt_iff_contDiffAt.2 (ContDiffAt.add ?_ ?_)
      · exact (contDiffAt_tangentCoord (hΦ p) (hdom p hp).1).comp (θ, p) contDiffAt_snd
      · exact (((hβ.comp contDiff_snd).smul (((contDiff_fst.comp contDiff_fst).pow 2).smul
          (contDiff_const.add (contDiff_snd.comp contDiff_fst)))).prodMk contDiff_const).contDiffAt
    have hmaps : MapsTo (fun r : (ℝ × E) × ℝ × ℝ =>
        tangentCoord I W.centre (Φ r.2) + (β r.2 • W.shift r.1, 0)) S
        ((extChartAt I W.centre).target ×ˢ univ) := fun r hr =>
      ⟨by simpa [tangentCoord] using (W.push_mem hr.2 hr.1 (hβ01 r.2).1 (hβ01 r.2).2).1, trivial⟩
    refine (((contMDiffOn_tangentPoint (I := I) W.centre _ (hmaps (mem_of_mem_nhds hS))).comp
      (θ, p) hsm.contMDiffWithinAt hmaps).contMDiffAt hS).congr_of_eventuallyEq ?_
    filter_upwards [hS] with r hr using pushed_eq_of_proj_mem hr.2
  · refine ((hΦ p).comp (θ, p) contDiff_snd.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport β).isOpen_compl.mem_nhds hp)] with r hr
    have h : β r.2 = 0 := notMem_support.1 fun h => hr (subset_closure h)
    simp [pushed, h]

section Regular

variable [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] {k : ι → ℝ → M} {core : Set (ℝ × ℝ)}

include hΦ hβ hβ01 hdom in
/-- Arbitrarily small pushes make all hits on the set where the bump is one regular. -/
lemma exists_push_isRegularHit (hE : Module.finrank ℝ E = 3) (hk : ∀ j, ContMDiff 𝓘(ℝ) I ∞ (k j))
    (hcore : IsOpen core) (hone : ∀ p ∈ core, β p = 1) {P : Set (ℝ × E)}
    (hP : P ∈ 𝓝 ((0 : ℝ), (0 : E))) :
    ∃ θ ∈ P, θ ∈ W.params ∧ ∀ (j : ι) (q : ℝ × ℝ × ℝ), (q.1, q.2.1) ∈ core →
      IsRegularHit I (fun p => pushed I W β Φ (θ, p)) (k j) q := by
  borelize E
  let μ : Measure E := Measure.addHaarMeasure (Module.finBasis ℝ E).parallelepiped
  set c := W.centre
  let bad : ι → Set (ℝ × ℝ × ℝ) := fun j => {q | (q.1, q.2.1) ∈ core ∧
    k j q.2.2 ∈ (extChartAt I c).source ∧ ¬Surjective (fderiv ℝ (hitCoord I c Φ (k j)) q)}
  have hproj : ∀ p ∈ core, (Φ p).proj ∈ W.dom := fun p hp =>
    hdom p (subset_closure (by simp [hone p hp]))
  have hfr : Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ E := by simp [hE]
  have hnull : μ (⋃ j, hitCoord I c Φ (k j) '' bad j) = 0 :=
    measure_iUnion_null fun j => null_image_of_not_surjective μ hfr.le _
      (fun q hq => (hasFDerivAt_hitCoord (hΦ _) (hk j _) (hproj _ hq.1).1 hq.2.1).choose_spec.1
        |>.differentiableAt) fun q hq => hq.2.2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem hP (W.isOpen_params.mem_nhds W.zero_mem_params))
  set lam : ℝ := ε / 2
  have hlam : lam ≠ 0 := by positivity
  obtain ⟨v, ⟨w, hw, rfl⟩, hv⟩ := exists_mem_notMem_of_null μ
    (U := (fun w : E => lam ^ 2 • (W.direction + w)) '' Metric.ball 0 ε)
    (((Homeomorph.addLeft W.direction).trans
      (Homeomorph.smulOfNeZero (lam ^ 2) (pow_ne_zero 2 hlam))).isOpenMap _ Metric.isOpen_ball)
    ((Metric.nonempty_ball.2 hε).image _) hnull
  have hmem : (lam, w) ∈ P ∩ W.params := hball (by
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.norm_eq_abs]
    exact ⟨by rw [abs_of_pos (by positivity : 0 < lam)]; simp only [lam]; linarith,
      by simpa using hw⟩)
  refine ⟨(lam, w), hmem.1, hmem.2, fun j q hq hhit => ?_⟩
  set Ψ : ℝ × ℝ → TangentBundle I M := fun p => pushed I W β Φ ((lam, w), p)
  obtain ⟨hsrc, hcoord⟩ := tangentCoord_pushed hβ01 hmem.2 (hproj _ hq)
  have hksrc : k j q.2.2 ∈ (extChartAt I c).source := hhit ▸ hsrc
  have hΨ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ Ψ (q.1, q.2.1) :=
    ((contMDiffOn_pushed hΦ hβ hβ01 hdom).contMDiffAt
      ((W.isOpen_params.prod isOpen_univ).mem_nhds
        (show ((lam, w), (q.1, q.2.1)) ∈ _ from ⟨hmem.2, trivial⟩))).comp (q.1, q.2.1)
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have heq : extChartAt I c (k j q.2.2) =
      extChartAt I c (Φ (q.1, q.2.1)).proj + (1 : ℝ) • W.shift (lam, w) := by
    rw [← hhit]
    simpa [tangentCoord, hone _ hq] using congrArg Prod.fst hcoord
  have hval : hitCoord I c Φ (k j) q = lam ^ 2 • (W.direction + w) := by
    simp only [hitCoord, tangentCoord, heq, one_smul, add_sub_cancel_left, PushWindow.shift]
  refine ⟨?_, (injective_fderiv_hitCoord_iff hΨ (hk j _) hksrc hhit).1 ?_⟩
  · rw [isInteriorPoint_iff_extChartAt hksrc, heq]
    exact (W.push_mem (hproj _ hq) hmem.2 zero_le_one le_rfl).2 (by simp [hlam])
  · have hsurj : Surjective (fderiv ℝ (hitCoord I c Φ (k j)) q) := by
      by_contra h
      exact hv (mem_iUnion.2 ⟨j, q, ⟨hq, hksrc, h⟩, hval⟩)
    have hev : hitCoord I c Ψ (k j) =ᶠ[𝓝 q]
        fun r => hitCoord I c Φ (k j) r - W.shift (lam, w) := by
      filter_upwards [(hcore.preimage (by fun_prop :
        Continuous fun r : ℝ × ℝ × ℝ => (r.1, r.2.1))).mem_nhds hq] with r hr
      simp [hitCoord, Ψ, (tangentCoord_pushed hβ01 hmem.2 (hproj _ hr)).2, hone _ hr,
        sub_add_eq_sub_sub, c]
    rw [hev.fderiv_eq, fderiv_sub_const]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).2 hsurj

end Regular

end Canon.Skein
