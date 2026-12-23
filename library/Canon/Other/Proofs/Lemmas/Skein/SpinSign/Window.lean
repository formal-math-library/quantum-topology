import Canon.Other.Proofs.Lemmas.Skein.Homotopy.EmbeddedFamily
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.CutOut
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.LinkGerm
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.RootLift
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.Strand
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# A strand of a link in a box

In coordinates `ℂ × ℝ` given by a chart and a linear map a link that crosses a box as one nearly
vertical strand is cut out there by the horizontal coordinate minus the graph of the strand, and
the derivative of this function along the framing has a continuous square root.
-/

noncomputable section

open Set Filter Function Module TopologicalSpace Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section Box

variable (I) (z : M) (π : E ≃L[ℝ] ℂ × ℝ)

/-- Box coordinates about a point. -/
def boxCoord (x : M) : ℂ × ℝ := π (extChartAt I z x - extChartAt I z z)

/-- The point with given box coordinates. -/
def boxPoint (p : ℂ × ℝ) : M := (extChartAt I z).symm (π.symm p + extChartAt I z z)

/-- The closed box of a given size. -/
def boxSet (ρ : ℝ) : Set M := (extChartAt I z).source ∩ boxCoord I z π ⁻¹' closedBall 0 ρ

/-- The open box of a given size. -/
def boxBall (ρ : ℝ) : Set M := (extChartAt I z).source ∩ boxCoord I z π ⁻¹' ball 0 ρ

/-- The box of the given size lies in the chart. -/
def IsBoxSize (η : ℝ) : Prop :=
  ∀ p : ℂ × ℝ, ‖p‖ ≤ η → π.symm p + extChartAt I z z ∈ range I →
    π.symm p + extChartAt I z z ∈ (extChartAt I z).target

omit [IsManifold I ∞ M]

lemma continuousOn_boxCoord : ContinuousOn (boxCoord I z π) (extChartAt I z).source :=
  π.continuous.comp_continuousOn ((continuousOn_extChartAt z).sub continuousOn_const)

lemma boxCoord_self : boxCoord I z π z = 0 := by simp [boxCoord]

lemma boxPoint_boxCoord {x : M} (hx : x ∈ (extChartAt I z).source) :
    boxPoint I z π (boxCoord I z π x) = x := by
  rw [boxPoint, boxCoord, π.symm_apply_apply, sub_add_cancel, (extChartAt I z).left_inv hx]

lemma boxCoord_boxPoint {p : ℂ × ℝ}
    (hp : π.symm p + extChartAt I z z ∈ (extChartAt I z).target) :
    boxCoord I z π (boxPoint I z π p) = p := by
  rw [boxPoint, boxCoord, (extChartAt I z).right_inv hp, add_sub_cancel_right, π.apply_symm_apply]

lemma symm_boxCoord_mem_range {x : M} (hx : x ∈ (extChartAt I z).source) :
    π.symm (boxCoord I z π x) + extChartAt I z z ∈ range I := by
  rw [boxCoord, π.symm_apply_apply, sub_add_cancel]
  exact extChartAt_target_subset_range z ((extChartAt I z).map_source hx)

lemma isOpen_boxBall (ρ : ℝ) : IsOpen (boxBall I z π ρ) :=
  (continuousOn_boxCoord I z π).isOpen_inter_preimage (isOpen_extChartAt_source z) isOpen_ball

lemma mem_boxBall_self {ρ : ℝ} (hρ : 0 < ρ) : z ∈ boxBall I z π ρ :=
  ⟨mem_extChartAt_source z, by simpa [boxCoord_self] using hρ⟩

lemma boxBall_subset_boxSet (ρ : ℝ) : boxBall I z π ρ ⊆ boxSet I z π ρ :=
  fun _ hx => ⟨hx.1, ball_subset_closedBall hx.2⟩

lemma boxSet_subset_boxBall {ρ σ : ℝ} (h : ρ < σ) : boxSet I z π ρ ⊆ boxBall I z π σ :=
  fun _ hx => ⟨hx.1, closedBall_subset_ball h hx.2⟩

lemma mem_boxSet_iff {ρ : ℝ} {x : M} :
    x ∈ boxSet I z π ρ ↔ x ∈ (extChartAt I z).source ∧ ‖boxCoord I z π x‖ ≤ ρ := by
  simp [boxSet]

lemma mem_boxBall_iff {ρ : ℝ} {x : M} :
    x ∈ boxBall I z π ρ ↔ x ∈ (extChartAt I z).source ∧ ‖boxCoord I z π x‖ < ρ := by
  simp [boxBall]

variable {I z π} {η : ℝ}

lemma isCompact_boxSet [FiniteDimensional ℝ E] (hη : IsBoxSize I z π η) {ρ : ℝ} (hρ : ρ ≤ η) :
    IsCompact (boxSet I z π ρ) := by
  set A : Set (ℂ × ℝ) :=
    closedBall 0 ρ ∩ (fun p => π.symm p + extChartAt I z z) ⁻¹' range I
  have hA : IsCompact A :=
    (isCompact_closedBall _ _).inter_right (I.isClosed_range.preimage (by fun_prop))
  have hmaps : ∀ p ∈ A, π.symm p + extChartAt I z z ∈ (extChartAt I z).target := fun p hp =>
    hη p ((mem_closedBall_zero_iff.1 hp.1).trans hρ) hp.2
  have heq : boxSet I z π ρ = boxPoint I z π '' A := by
    refine subset_antisymm (fun x hx => ⟨boxCoord I z π x,
      ⟨hx.2, symm_boxCoord_mem_range I z π hx.1⟩, boxPoint_boxCoord I z π hx.1⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(extChartAt I z).map_target (hmaps p hp),
      by rw [mem_preimage, boxCoord_boxPoint I z π (hmaps p hp)]; exact hp.1⟩
  rw [heq]
  exact hA.image_of_continuousOn
    ((continuousOn_extChartAt_symm z).comp (by fun_prop) hmaps)

lemma isClosed_boxSet [FiniteDimensional ℝ E] [T2Space M] (hη : IsBoxSize I z π η) {ρ : ℝ}
    (hρ : ρ ≤ η) : IsClosed (boxSet I z π ρ) :=
  (isCompact_boxSet hη hρ).isClosed

/-- An open box in the chart is contractible. -/
lemma simplyConnectedSpace_boxBall (hη : IsBoxSize I z π η) (h0 : 0 < η) :
    SimplyConnectedSpace (boxBall I z π η) := by
  set D : Set (ℂ × ℝ) := ball 0 η ∩ (fun p => π.symm p + extChartAt I z z) ⁻¹' range I
  have hmaps : ∀ p ∈ D, π.symm p + extChartAt I z z ∈ (extChartAt I z).target := fun p hp =>
    hη p (mem_ball_zero_iff.1 hp.1).le hp.2
  let e : boxBall I z π η ≃ₜ D :=
    { toFun := fun x => ⟨boxCoord I z π x, x.2.2, symm_boxCoord_mem_range I z π x.2.1⟩
      invFun := fun p => ⟨boxPoint I z π p, (extChartAt I z).map_target (hmaps p p.2), by
        rw [mem_preimage, boxCoord_boxPoint I z π (hmaps p p.2)]; exact p.2.1⟩
      left_inv := fun x => Subtype.ext (boxPoint_boxCoord I z π x.2.1)
      right_inv := fun p => Subtype.ext (boxCoord_boxPoint I z π (hmaps p p.2))
      continuous_toFun :=
        ((continuousOn_boxCoord I z π).mono inter_subset_left).domRestrict.subtype_mk _
      continuous_invFun := (((continuousOn_extChartAt_symm z).comp (by fun_prop)
        hmaps).domRestrict).subtype_mk _ }
  have hD : Convex ℝ D :=
    (convex_ball 0 η).inter
      ((I.convex_range.translate_preimage_left (extChartAt I z z)).linear_preimage
        π.symm.toLinearMap)
  have : ContractibleSpace D := hD.contractibleSpace ⟨0, mem_ball_self h0, by
    rw [mem_preimage, map_zero, zero_add]
    exact extChartAt_target_subset_range z
      ((extChartAt I z).map_source (mem_extChartAt_source z))⟩
  exact e.toHomotopyEquiv.simplyConnectedSpace

end Box

section Side

variable (I) (z : M) (π : E ≃L[ℝ] ℂ × ℝ)

/-- The box coordinates of a curve of framed points. -/
def strandCoord (g : ℝ → TangentBundle I M) (u : ℝ) : ℂ × ℝ := boxCoord I z π (g u).proj

/-- The derivative along the framing of the horizontal coordinate minus the graph of a strand. -/
def strandSlope (g : ℝ → TangentBundle I M) (u : ℝ) : ℂ :=
  (π (tangentCoord I z (g u)).2).1 - (π (tangentCoord I z (g u)).2).2 •
    ((deriv (strandCoord I z π g) u).2⁻¹ • (deriv (strandCoord I z π g) u).1)

/-- A square root of the direction of a number near `ξ`. -/
def rootNear (ξ w : ℂ) : Circle := halfTurn ξ * halfTurn (w / ξ)

/-- A framed link crosses the box of size `η` as the one strand `g`, framed near `ξ`. -/
structure IsSide (h η : ℝ) (ξ : ℂ) (L : FramedLink I M) (g : ℝ → TangentBundle I M) : Prop where
  /-- The strand is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ) I.tangent ∞ g
  /-- The strand belongs to the link. -/
  mem_support : ∀ u, g u ∈ L.support
  /-- The strand stays in the chart. -/
  mem_source : ∀ u ∈ Icc (-h) h, (g u).proj ∈ (extChartAt I z).source
  /-- It is a strand in the coordinates. -/
  isStrand : IsVerticalStrand h η (strandCoord I z π g)
  /-- Nothing else of the link meets the box. -/
  exists_eq : ∀ p ∈ L.support, p.proj ∈ boxSet I z π η → ∃ u ∈ Icc (-h) h, p = g u
  /-- The slope along the framing is near `ξ`. -/
  re_pos : ∀ u ∈ Icc (-h) h, 0 < (strandSlope I z π g u / ξ).re

/-- The horizontal coordinate minus a function of the coordinates. -/
def graphFn (b : ℂ × ℝ → ℂ) (x : M) : ℂ := (boxCoord I z π x).1 - b (boxCoord I z π x)

/-- The root along the framing that a strand gives, read off at the height. -/
def strandRoot (h : ℝ) (ξ : ℂ) (g : ℝ → TangentBundle I M) (x : M) : Circle :=
  rootNear ξ (strandSlope I z π g (strandTime h (strandCoord I z π g) (boxCoord I z π x).2))

variable {I z π} {h η : ℝ} {ξ : ℂ} {L : FramedLink I M} {g : ℝ → TangentBundle I M}

omit [IsManifold I ∞ M] in
lemma rootNear_sq {w : ℂ} (hw : 0 < (w / ξ).re) : rootNear ξ w ^ 2 = direction w := by
  have hξ : ξ ≠ 0 := fun h => by simp [h] at hw
  rw [rootNear, mul_pow, halfTurn_sq, halfTurn_sq,
    ← direction_mul hξ (fun h => by simp [h] at hw), mul_div_cancel₀ _ hξ]

omit [IsManifold I ∞ M] in
lemma abs_snd_boxCoord_lt {x : M} (hx : x ∈ boxBall I z π η) :
    |(boxCoord I z π x).2| < η := by
  rw [← Real.norm_eq_abs]
  exact (norm_snd_le _).trans_lt ((mem_boxBall_iff I z π).1 hx).2

lemma IsSide.eq_apply_strandTime (hs : IsSide I z π h η ξ L g) {p : TangentBundle I M}
    (hp : p ∈ L.support) (hx : p.proj ∈ boxBall I z π η) :
    p = g (strandTime h (strandCoord I z π g) (boxCoord I z π p.proj).2) := by
  obtain ⟨u, hu, rfl⟩ := hs.exists_eq p hp (boxBall_subset_boxSet I z π η hx)
  exact congrArg g (hs.isStrand.strandTime_apply hu).symm

lemma IsSide.mem_image_iff (hs : IsSide I z π h η ξ L g) {x : M} (hx : x ∈ boxBall I z π η) :
    x ∈ L.image ↔ (boxCoord I z π x).1 =
      strandGraph h (strandCoord I z π g) (boxCoord I z π x).2 := by
  refine ⟨?_, fun he => ?_⟩
  · rintro ⟨p, hp, rfl⟩
    conv_lhs => rw [hs.eq_apply_strandTime hp hx]
    rfl
  · refine ⟨g (strandTime h (strandCoord I z π g) (boxCoord I z π x).2), hs.mem_support _, ?_⟩
    have h1 := hs.isStrand.apply_strandTime (abs_snd_boxCoord_lt hx)
    rw [← he] at h1
    exact (boxPoint_boxCoord I z π (hs.mem_source _ (Ioo_subset_Icc_self
      (hs.isStrand.strandTime_mem (abs_snd_boxCoord_lt hx))))).symm.trans
        ((congrArg (boxPoint I z π) h1).trans (boxPoint_boxCoord I z π hx.1))

lemma IsSide.norm_fst_lt (hs : IsSide I z π h η ξ L g) {x : M} (hx : x ∈ boxBall I z π η)
    (hL : x ∈ L.image) : ‖(boxCoord I z π x).1‖ < η / 4 := by
  rw [(hs.mem_image_iff hx).1 hL]
  exact hs.isStrand.norm_strandGraph_lt (abs_snd_boxCoord_lt hx)

/-- The function `graphFn b` cuts out a strand, and its derivative along the framing is the slope
of the strand. -/
theorem IsSide.isCutOut [FiniteDimensional ℝ E] (hs : IsSide I z π h η ξ L g) {b : ℂ × ℝ → ℂ}
    (hb : ∀ p : ℂ × ℝ, ‖p‖ < η → ContDiffAt ℝ ∞ b p)
    (hbn : ∀ p : ℂ × ℝ, ‖p‖ < η → ‖b p‖ < η / 4)
    (hba : ∀ p : ℂ × ℝ, ‖p‖ < η → ‖p.1‖ < η / 2 →
      b p = strandGraph h (strandCoord I z π g) p.2) :
    IsCutOut L (boxBall I z π η) (graphFn I z π b) ∧
      IsFramingRoot L (boxBall I z π η) (graphFn I z π b) (strandRoot I z π h ξ g) ∅ := by
  set φ := extChartAt I z
  set c := strandCoord I z π g
  let τ : E → ℂ × ℝ := fun y => π (y - φ z)
  let K : E → ℂ := fun y => (τ y).1 - b (τ y)
  have hτ : ContDiff ℝ ∞ τ := π.contDiff.comp (contDiff_id.sub contDiff_const)
  have hKsmooth : ∀ x ∈ boxBall I z π η, ContDiffAt ℝ ∞ K (φ x) := fun x hx =>
    (contDiff_fst.comp hτ).contDiffAt.sub
      ((hb _ ((mem_boxBall_iff I z π).1 hx).2).comp (φ x) hτ.contDiffAt)
  have hnz : ∀ x ∈ boxBall I z π η, graphFn I z π b x = 0 →
      ‖(boxCoord I z π x).1‖ < η / 2 := fun x hx h0 => by
    rw [sub_eq_zero.1 h0]
    linarith [hbn _ ((mem_boxBall_iff I z π).1 hx).2, hs.isStrand.pos]
  -- the derivative where the strand is
  have hdiff : ∀ x ∈ boxBall I z π η, x ∈ L.image → ∀ v : TangentSpace I x,
      differential I 𝓘(ℝ, ℂ) (graphFn I z π b) x v =
        (π (mfderiv I 𝓘(ℝ, E) φ x v)).1 - (π (mfderiv I 𝓘(ℝ, E) φ x v)).2 •
          ((deriv c (strandTime h c (boxCoord I z π x).2)).2⁻¹ •
            (deriv c (strandTime h c (boxCoord I z π x).2)).1) := by
    intro x hx hL v
    have hn := ((mem_boxBall_iff I z π).1 hx).2
    have h2 : ‖(boxCoord I z π x).1‖ < η / 2 := by
      linarith [hs.norm_fst_lt hx hL, hs.isStrand.pos]
    have hev : b =ᶠ[𝓝 (boxCoord I z π x)] fun p => strandGraph h c p.2 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hn,
        (isOpen_lt continuous_fst.norm continuous_const).mem_nhds h2] with p hp hp' using
        hba p hp hp'
    have hder : HasFDerivAt K
        ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (π : E →L[ℝ] ℂ × ℝ) -
          ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (π : E →L[ℝ] ℂ × ℝ)).smulRight
            ((deriv c (strandTime h c (boxCoord I z π x).2)).2⁻¹ •
              (deriv c (strandTime h c (boxCoord I z π x).2)).1)) (φ x) := by
      have hτd : HasFDerivAt τ (π : E →L[ℝ] ℂ × ℝ) (φ x) :=
        π.toContinuousLinearMap.hasFDerivAt.comp (φ x) ((hasFDerivAt_id _).sub_const (φ z))
      have ha := (hs.isStrand.hasDerivAt_strandGraph (abs_snd_boxCoord_lt hx)).hasFDerivAt.comp
        (φ x) (hτd.snd)
      have hK : K =ᶠ[𝓝 (φ x)] fun y => (τ y).1 - strandGraph h c (τ y).2 := by
        filter_upwards [hτ.continuous.continuousAt.tendsto.eventually hev] with y hy
        simp only [K, hy]
      refine ((hτd.fst.sub ha).congr_fderiv ?_).congr_of_eventuallyEq hK
      ext w
      simp [c]
    have hsrc : x ∈ (chartAt H z).source := by rw [← extChartAt_source I]; exact hx.1
    have hcomp := mfderiv_comp x hder.hasMFDerivAt.mdifferentiableAt
      (mdifferentiableAt_extChartAt (I := I) hsrc)
    rw [hder.hasMFDerivAt.mfderiv] at hcomp
    exact DFunLike.congr_fun hcomp v
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_, fun x hx hL ζ => ?_⟩,
    ⟨by simp, fun p hp hx => ?_, fun x hx _ => ?_, by simp⟩⟩
  · have hsrc : x ∈ (chartAt H z).source := by rw [← extChartAt_source I]; exact hx.1
    exact ((((hKsmooth x hx).contMDiffAt).comp x (contMDiffAt_extChartAt' hsrc)).of_le
      (by simp)).contMDiffWithinAt
  · rw [hs.mem_image_iff hx]
    refine ⟨fun h0 => ?_, fun he => ?_⟩
    · rw [← hba _ ((mem_boxBall_iff I z π).1 hx).2 (hnz x hx h0)]
      exact sub_eq_zero.1 h0
    · refine sub_eq_zero.2 (he.trans (hba _ ((mem_boxBall_iff I z π).1 hx).2 ?_).symm)
      rw [he]
      linarith [hs.isStrand.norm_strandGraph_lt (abs_snd_boxCoord_lt hx), hs.isStrand.pos]
  · obtain ⟨v, hv⟩ := (isInvertible_mfderiv_extChartAt hx.1).surjective (π.symm (ζ, 0))
    refine ⟨v, ?_⟩
    rw [hdiff x hx hL v, hv, π.apply_symm_apply]
    simp
  · have hd := hdiff p.proj hx ⟨p, hp, rfl⟩ p.2
    set u := strandTime h c (boxCoord I z π p.proj).2
    have hu : u ∈ Icc (-h) h :=
      Ioo_subset_Icc_self (hs.isStrand.strandTime_mem (abs_snd_boxCoord_lt hx))
    rw [hd, show strandRoot I z π h ξ g p.proj ^ 2 = _ from rootNear_sq (hs.re_pos u hu)]
    have hpg : p = g u := hs.eq_apply_strandTime hp hx
    unfold strandSlope
    rw [← hpg]
    rfl
  · refine ContinuousAt.continuousWithinAt ?_
    have hv := abs_snd_boxCoord_lt hx.2
    set u := strandTime h c (boxCoord I z π x).2
    have hu : u ∈ Icc (-h) h := Ioo_subset_Icc_self (hs.isStrand.strandTime_mem hv)
    have hslope : ContinuousAt (strandSlope I z π g) u := by
      have ht : ContinuousAt (fun u => (π (tangentCoord I z (g u)).2)) u :=
        π.continuous.continuousAt.comp
          (contDiffAt_tangentCoord (hs.contMDiff u) (hs.mem_source u hu)).snd.continuousAt
      have hd : ContinuousAt (deriv c) u :=
        (((hs.isStrand.contDiffAt u hu).fderiv_right (m := ∞) le_rfl).clm_apply
          contDiffAt_const).continuousAt.congr (Eventually.of_forall fun _ => rfl)
      exact ht.fst.sub (ht.snd.smul ((hd.snd.inv₀ (by linarith [hs.isStrand.half_le u hu])).smul
        hd.fst))
    have hroot : ContinuousAt (rootNear ξ) (strandSlope I z π g u) :=
      continuousAt_const.mul ((continuousAt_halfTurn (Complex.mem_slitPlane_iff.2
        (Or.inl (hs.re_pos u hu)))).comp (f := fun w : ℂ => w / ξ)
          (continuousAt_id.div_const ξ))
    refine hroot.comp_of_eq (hslope.comp_of_eq
      ((hs.isStrand.contDiffAt_strandTime hv).continuousAt.comp_of_eq ?_ rfl) rfl) rfl
    exact continuous_snd.continuousAt.comp ((continuousOn_boxCoord I z π).continuousAt
      ((isOpen_extChartAt_source z).mem_nhds hx.2.1))

/-- Two links that each cross the box as one strand and agree outside the middle of it are cut out
by functions that agree outside a smaller box, with roots along the framing that agree there and
do not jump. -/
theorem IsSide.exists_cutOut_pair [FiniteDimensional ℝ E] {L' : FramedLink I M}
    {g' : ℝ → TangentBundle I M} (hs : IsSide I z π h η ξ L g) (hs' : IsSide I z π h η ξ L' g')
    (hnear : ∀ u ∈ Icc (-h) h, η / 2 < |(strandCoord I z π g u).2| → g =ᶠ[𝓝 u] g') :
    ∃ (F F' : M → ℂ) (q q' : M → Circle),
      IsCutOut L (boxBall I z π η) F ∧ IsCutOut L' (boxBall I z π η) F' ∧
      IsFramingRoot L (boxBall I z π η) F q ∅ ∧ IsFramingRoot L' (boxBall I z π η) F' q' ∅ ∧
      EqOn F F' (boxBall I z π η \ boxSet I z π (3 * η / 4)) ∧
      EqOn q q' ((L.image ∩ boxBall I z π η) \ boxSet I z π (3 * η / 4)) := by
  set c := strandCoord I z π g with hc_def
  set c' := strandCoord I z π g' with hc'_def
  set a := strandGraph h c
  set a' := strandGraph h c'
  have hηpos := hs.isStrand.pos
  have habs : ∀ p : ℂ × ℝ, ‖p‖ < η → |p.2| < η := fun p hp => by
    rw [← Real.norm_eq_abs]; exact (norm_snd_le p).trans_lt hp
  -- above and below the middle the strands are one
  have hhigh : ∀ v, η / 2 < |v| → |v| < η → a' v = a v ∧
      strandSlope I z π g' (strandTime h c' v) = strandSlope I z π g (strandTime h c v) := by
    intro v hv hvη
    have hu := Ioo_subset_Icc_self (hs.isStrand.strandTime_mem hvη)
    have hl := hs.isStrand.snd_strandTime hvη
    have hev : g =ᶠ[𝓝 (strandTime h c v)] g' := hnear _ hu (by rwa [hl])
    have hceq : c =ᶠ[𝓝 (strandTime h c v)] c' := hev.mono fun u hu => by
      simp only [c, c', strandCoord, hu]
    have ht : strandTime h c' v = strandTime h c v := by
      have h1 := hs'.isStrand.strandTime_apply hu
      rwa [← hc'_def, ← hceq.eq_of_nhds, hl] at h1
    refine ⟨?_, ?_⟩
    · show (c' (strandTime h c' v)).1 = (c (strandTime h c v)).1
      rw [ht, hceq.eq_of_nhds]
    · rw [ht]
      unfold strandSlope
      rw [← hc'_def, ← hc_def, ← hceq.deriv_eq, hev.eq_of_nhds]
  let χ : ContDiffBump (0 : ℂ) := ⟨η / 2, 3 * η / 4, by linarith, by linarith⟩
  let b : ℂ × ℝ → ℂ := fun p => a p.2 + χ p.1 • (a' p.2 - a p.2)
  have hb : ∀ p : ℂ × ℝ, ‖p‖ < η → ContDiffAt ℝ ∞ b p := fun p hp => by
    have h1 := (hs.isStrand.contDiffAt_strandGraph (habs p hp)).comp p contDiffAt_snd
    have h2 := (hs'.isStrand.contDiffAt_strandGraph (habs p hp)).comp p contDiffAt_snd
    exact h1.add ((χ.contDiff.contDiffAt.comp p contDiffAt_fst).smul (h2.sub h1))
  have hbn : ∀ p : ℂ × ℝ, ‖p‖ < η → ‖b p‖ < η / 4 := fun p hp =>
    mem_ball_zero_iff.1 ((convex_ball (0 : ℂ) (η / 4)).add_smul_sub_mem
      (mem_ball_zero_iff.2 (hs.isStrand.norm_strandGraph_lt (habs p hp)))
      (mem_ball_zero_iff.2 (hs'.isStrand.norm_strandGraph_lt (habs p hp)))
      ⟨χ.nonneg, χ.le_one⟩)
  obtain ⟨hF, hq⟩ := hs.isCutOut (b := fun p => a p.2)
    (fun p hp => (hs.isStrand.contDiffAt_strandGraph (habs p hp)).comp p contDiffAt_snd)
    (fun p hp => hs.isStrand.norm_strandGraph_lt (habs p hp)) fun p _ _ => rfl
  obtain ⟨hF', hq'⟩ := hs'.isCutOut hb hbn fun p hp h1 => by
    show a p.2 + χ p.1 • (a' p.2 - a p.2) = _
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h1.le), one_smul, add_sub_cancel]
  refine ⟨_, _, _, _, hF, hF', hq, hq', fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨hx, hxK⟩ := hx
    have hn := ((mem_boxBall_iff I z π).1 hx).2
    simp only [mem_boxSet_iff, hx.1, true_and, not_le] at hxK
    show _ - a _ = _ - (a _ + χ _ • (a' _ - a _))
    rcases lt_or_ge (3 * η / 4) ‖(boxCoord I z π x).1‖ with h1 | h1
    · rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact h1.le), zero_smul, add_zero]
    · have h2 : 3 * η / 4 < |(boxCoord I z π x).2| := by
        rw [Prod.norm_def, lt_max_iff] at hxK
        rcases hxK with h | h
        · exact absurd h (not_lt.2 h1)
        · rwa [Real.norm_eq_abs] at h
      rw [(hhigh _ (by linarith) (habs _ hn)).1, sub_self, smul_zero, add_zero]
  · obtain ⟨⟨hxL, hx⟩, hxK⟩ := hx
    have hn := ((mem_boxBall_iff I z π).1 hx).2
    simp only [mem_boxSet_iff, hx.1, true_and, not_le] at hxK
    have h2 : 3 * η / 4 < |(boxCoord I z π x).2| := by
      rw [Prod.norm_def, lt_max_iff] at hxK
      rcases hxK with h | h
      · linarith [hs.norm_fst_lt hx hxL]
      · rwa [Real.norm_eq_abs] at h
    exact congrArg (rootNear ξ) (hhigh _ (by linarith) (habs _ hn)).2.symm

end Side

end Canon.Skein
