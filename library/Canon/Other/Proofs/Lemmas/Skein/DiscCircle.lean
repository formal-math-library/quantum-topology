import Canon.Other.Proofs.Lemmas.Manifold.Marked.Disc
import Canon.Other.Proofs.Skein.Stated.Relations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# A trivial circle in the disc

When all marked points lie on the boundary circle, a small square in the middle of the disc is the
image of a positive plane chart; the circle of that chart, vertically framed at height `1/2`, is a
stated tangle obtained from the empty one by adding a trivial loop.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.Skein.DiscCircle

open SmoothDisc

/-- The plane squeezed onto an open square about the origin. -/
def squeeze (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Canon.planePoint (Real.arctan (v 0) / 4) (Real.arctan (v 1) / 4)

lemma norm_squeeze_lt (v : EuclideanSpace ℝ (Fin 2)) : ‖squeeze v‖ < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_plane]
  simp only [squeeze, Canon.planePoint_zero, Canon.planePoint_one]
  nlinarith [Real.arctan_lt_pi_div_two (v 0), Real.neg_pi_div_two_lt_arctan (v 0),
    Real.arctan_lt_pi_div_two (v 1), Real.neg_pi_div_two_lt_arctan (v 1), Real.pi_le_four]

lemma isOpenEmbedding_squeeze : Topology.IsOpenEmbedding squeeze := by
  have ha : Topology.IsOpenEmbedding fun x : ℝ => Real.arctan x / 4 := by
    have h1 : Topology.IsOpenEmbedding Real.arctan :=
      isOpen_Ioo.isOpenEmbedding_subtypeVal.comp Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding
    have h2 := (Homeomorph.mulRight₀ (1 / 4 : ℝ) (by norm_num)).isOpenEmbedding.comp h1
    convert h2 using 1
    funext x
    simp [div_eq_mul_inv]
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    (PiLp.homeomorph 2 fun _ : Fin 2 => ℝ).trans Homeomorph.finTwoArrow
  have h := e.symm.isOpenEmbedding.comp ((ha.prodMap ha).comp e.isOpenEmbedding)
  convert h using 1
  funext v
  exact plane_ext rfl rfl

lemma contDiff_squeeze : ContDiff ℝ ∞ squeeze := by
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  exact contDiffAt_planePoint
    ((Real.contDiff_arctan.comp (contDiff_piLp_apply 2 (i := 0))).div_const 4).contDiffAt
    ((Real.contDiff_arctan.comp (contDiff_piLp_apply 2 (i := 1))).div_const 4).contDiffAt

lemma fderiv_squeeze_apply (v w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ squeeze v w =
      Canon.planePoint (1 / (4 * (1 + v 0 ^ 2)) * w 0) (1 / (4 * (1 + v 1 ^ 2)) * w 1) := by
  have h : HasFDerivAt squeeze (fderiv ℝ squeeze v) v :=
    (contDiff_squeeze.differentiable (by simp) v).hasFDerivAt
  have q : ∀ i : Fin 2, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => Real.arctan (x i) / 4)
      ((4 : ℝ)⁻¹ • (1 / (1 + v i ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) i) v := fun i => by
    simpa [div_eq_inv_mul] using ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := v)).arctan
      |>.const_mul ((4 : ℝ)⁻¹)
  have e₀ := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp v h).unique (q 0)
  have e₁ := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp v h).unique (q 1)
  refine plane_ext ?_ ?_
  · have := DFunLike.congr_fun e₀ w
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul] at this
    change fderiv ℝ squeeze v w 0 = 4⁻¹ * (1 / (1 + v 0 ^ 2) * w 0) at this
    rw [Canon.planePoint_zero, this]
    field_simp
  · have := DFunLike.congr_fun e₁ w
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul] at this
    change fderiv ℝ squeeze v w 1 = 4⁻¹ * (1 / (1 + v 1 ^ 2) * w 1) at this
    rw [Canon.planePoint_one, this]
    field_simp

variable {P : Finset SmoothDisc}

/-- All marked points lie on the circle. -/
def OnCircle (P : Finset SmoothDisc) : Prop := ∀ z ∈ P, ‖z.val‖ = 1

/-- The chart onto the square in the middle of the disc. -/
def chart (hP : OnCircle P) (v : EuclideanSpace ℝ (Fin 2)) : (discSurface P).punctured :=
  ⟨clamp (squeeze v), fun h => (norm_squeeze_lt v).ne
    (by rw [← val_clamp (norm_squeeze_lt v).le]; exact hP _ h)⟩

lemma val_chart (hP : OnCircle P) (v : EuclideanSpace ℝ (Fin 2)) :
    SmoothDisc.val (chart hP v).1 = squeeze v := val_clamp (norm_squeeze_lt v).le

lemma contMDiff_clamp_squeeze :
    ContMDiff (𝓡 2) (𝓡∂ 2) ∞ fun v => clamp (squeeze v) := fun v => by
  refine contMDiffAt_of_plane (contDiff_squeeze.contDiffAt.congr_of_eventuallyEq ?_)
  exact Eventually.of_forall fun u => val_clamp (norm_squeeze_lt u).le

lemma contMDiff_chart (hP : OnCircle P) : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (chart hP) :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_clamp_squeeze

lemma isOpenEmbedding_chart (hP : OnCircle P) : Topology.IsOpenEmbedding (chart hP) := by
  have hc : Continuous (chart hP) := (contMDiff_chart hP).continuous
  have hv : Continuous fun p : (discSurface P).punctured => SmoothDisc.val p.1 :=
    continuous_val.comp continuous_subtype_val
  have he : (fun p : (discSurface P).punctured => SmoothDisc.val p.1) ∘ chart hP = squeeze :=
    funext (val_chart hP)
  refine ⟨Topology.IsEmbedding.of_comp hc hv (he ▸ isOpenEmbedding_squeeze.isEmbedding), ?_⟩
  have : range (chart hP) =
      (fun p : (discSurface P).punctured => SmoothDisc.val p.1) ⁻¹' range squeeze := by
    ext p
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, (val_chart hP v).symm⟩
    · rintro ⟨v, hv⟩
      exact ⟨v, Subtype.ext (val_injective ((val_chart hP v).trans hv))⟩
  rw [this]
  exact isOpenEmbedding_squeeze.isOpen_range.preimage hv

lemma mfderiv_clamp_squeeze (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) (𝓡∂ 2) (fun u => clamp (squeeze u)) v =
      (chartJac (clamp (squeeze v))).comp (fderiv ℝ squeeze v) := by
  have e : val ∘ (fun u => clamp (squeeze u)) = squeeze :=
    funext fun u => val_clamp (norm_squeeze_lt u).le
  rw [mfderiv_of_plane (by rw [e]; exact contDiff_squeeze.differentiable (by simp) v), e]

lemma isPositivePlaneChart_chart (hP : OnCircle P) :
    IsPositivePlaneChart (discSurface P).puncturedOrientation (chart hP) := by
  refine ⟨isOpenEmbedding_chart hP, contMDiff_chart hP, fun v => ?_⟩
  obtain ⟨_, hiff⟩ := (discSurface P).orientation.isOrientationPreserving_restrict
    (discSurface P).punctured (chart hP v)
  refine (hiff _).2 ?_
  have hcomp : differential (𝓡 2) (𝓡∂ 2) (fun u => clamp (squeeze u)) v =
      (differential (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : (discSurface P).punctured → SmoothDisc)
        (chart hP v)).comp (differential (𝓡 2) (𝓡∂ 2) (chart hP) v) :=
    mfderiv_comp v ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_chart hP).mdifferentiableAt (by simp))
  have key : ∀ w : Fin 2 → EuclideanSpace ℝ (Fin 2), 0 < cross (w 0) (w 1) →
      IsPositiveFrame (euclideanOrientation 2)
        (fun i => w (Fin.cast finrank_euclideanSpace_fin i)) := fun w hw => by
    have := (isPositiveFrame_euclideanOrientation (w 0) (w 1)).2 hw
    rwa [show ![w 0, w 1] = w from funext fun i => by fin_cases i <;> rfl] at this
  have h := key (fun j => differential (𝓡 2) (𝓡∂ 2) (fun u => clamp (squeeze u)) v
    (EuclideanSpace.single j (1 : ℝ))) (by
      show 0 < cross (mfderiv (𝓡 2) (𝓡∂ 2) (fun u => clamp (squeeze u)) v _)
        (mfderiv (𝓡 2) (𝓡∂ 2) (fun u => clamp (squeeze u)) v _)
      rw [mfderiv_clamp_squeeze]
      show 0 < cross (chartJac _ (fderiv ℝ squeeze v (EuclideanSpace.single 0 1)))
        (chartJac _ (fderiv ℝ squeeze v (EuclideanSpace.single 1 1)))
      rw [cross_chartJac, fderiv_squeeze_apply, fderiv_squeeze_apply]
      simp [cross]
      positivity)
  rw [hcomp] at h
  exact h

/-- The circle of radius one half in the plane of the chart. -/
def planeCircle (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Canon.planePoint (Real.cos (2 * Real.pi * t) / 2) (Real.sin (2 * Real.pi * t) / 2)

lemma contDiff_planeCircle : ContDiff ℝ ∞ planeCircle :=
  contDiff_iff_contDiffAt.2 fun _ => contDiffAt_planePoint (by fun_prop) (by fun_prop)

lemma deriv_planeCircle_ne_zero (t : ℝ) : fderiv ℝ planeCircle t 1 ≠ 0 := by
  have h : HasFDerivAt planeCircle (fderiv ℝ planeCircle t) t :=
    (contDiff_planeCircle.differentiable (by simp) t).hasFDerivAt
  have p₀ := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp t h).hasDerivAt.unique
    (((hasDerivAt_id t).const_mul (2 * Real.pi)).cos.div_const 2)
  have p₁ := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp t h).hasDerivAt.unique
    (((hasDerivAt_id t).const_mul (2 * Real.pi)).sin.div_const 2)
  intro h0
  simp [h0] at p₀ p₁
  have hp := Real.pi_pos
  have hsin : Real.sin (2 * Real.pi * t) = 0 := by nlinarith
  have hcos : Real.cos (2 * Real.pi * t) = 0 := by nlinarith
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]

lemma planeCircle_eq_iff {s t : ℝ} (h : planeCircle s = planeCircle t) : ∃ k : ℤ, t = s + k := by
  have hc : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t) := by
    simpa [planeCircle] using congrArg (· 0) h
  have hs : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) := by
    simpa [planeCircle] using congrArg (· 1) h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  refine ⟨-k, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
  push_cast
  linarith

/-- The framed circle at height `1/2`, with framing of length `1/4`. -/
def band (hP : OnCircle P) (t : ℝ) : FramedPoint (discSurface P).punctured :=
  ⟨(chart hP (planeCircle t), 1 / 2), ((0 : EuclideanSpace ℝ (Fin 2)), (1 / 4 : ℝ))⟩

lemma contMDiff_band (hP : OnCircle P) : ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ (band hP) := by
  have hh : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      fun _ : ℝ => (⟨1 / 2, (1 / 4 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ) := contMDiff_const
  exact (contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓡∂ 2)
    (M := (discSurface P).punctured) (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).comp
    (((Bundle.contMDiff_zeroSection ℝ
      (TangentSpace (𝓡∂ 2) : (discSurface P).punctured → Type _)).comp
        ((contMDiff_chart hP).comp contDiff_planeCircle.contMDiff)).prodMk hh)

lemma curveVelocity_band_fst (hP : OnCircle P) (t : ℝ) :
    ((curveVelocity thickeningModel (fun u => (band hP u).proj) t :
      TangentSpace thickeningModel (band hP t).proj) : EuclideanSpace ℝ (Fin 2) × ℝ).1 ≠ 0 := by
  have hf : ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ (fun u => chart hP (planeCircle u)) :=
    (contMDiff_chart hP).comp contDiff_planeCircle.contMDiff
  have hp := mfderiv_prodMk (hf.mdifferentiableAt (x := t) (by simp))
    (mdifferentiableAt_const (I' := 𝓘(ℝ, ℝ)) (c := (1 / 2 : ℝ)))
  intro h
  have h' : mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun u => chart hP (planeCircle u)) t (1 : ℝ) = 0 := by
    rw [curveVelocity] at h
    change (mfderiv 𝓘(ℝ) thickeningModel (fun u => (chart hP (planeCircle u), (1 / 2 : ℝ))) t
      (1 : ℝ)).1 = 0 at h
    rw [hp] at h
    exact h
  have e : val ∘ (fun u => clamp (squeeze (planeCircle u))) = squeeze ∘ planeCircle :=
    funext fun u => val_clamp (norm_squeeze_lt _).le
  have hd : DifferentiableAt ℝ (squeeze ∘ planeCircle) t :=
    (contDiff_squeeze.comp contDiff_planeCircle).differentiable (by simp) t
  have hne : fderiv ℝ (squeeze ∘ planeCircle) t 1 ≠ 0 := by
    rw [fderiv_comp t (contDiff_squeeze.differentiable (by simp) _)
      (contDiff_planeCircle.differentiable (by simp) t), ContinuousLinearMap.comp_apply,
      fderiv_squeeze_apply]
    intro h0
    apply deriv_planeCircle_ne_zero t
    refine plane_ext ?_ ?_
    · have := congrArg (· 0) h0
      simpa [ne_of_gt (by positivity : 0 < 1 + planeCircle t 0 ^ 2)] using this
    · have := congrArg (· 1) h0
      simpa [ne_of_gt (by positivity : 0 < 1 + planeCircle t 1 ^ 2)] using this
  have hinj : ∀ (z : SmoothDisc) v, chartJac z v = 0 → v = 0 := fun z v hv => by
    have hc : ∀ w, cross v w = 0 := fun w => by
      rw [← cross_chartJac z, hv]
      simp [cross]
    exact plane_ext (by simpa [cross] using hc (Canon.planePoint 0 1))
      (by simpa [cross] using hc (Canon.planePoint 1 0))
  suffices h0 : mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun u => clamp (squeeze (planeCircle u))) t (1 : ℝ) = 0 by
    rw [mfderiv_of_plane (e ▸ hd), e] at h0
    exact hne (hinj _ _ h0)
  rw [show mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun u => clamp (squeeze (planeCircle u))) t =
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : (discSurface P).punctured → SmoothDisc) _).comp
      (mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun u => chart hP (planeCircle u)) t) from
    mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))]
  exact (congrArg (fun v => mfderiv (𝓡∂ 2) (𝓡∂ 2)
    (Subtype.val : (discSurface P).punctured → SmoothDisc) _ v) h').trans
    (ContinuousLinearMap.map_zero _)

/-- The circle as a stated tangle without arcs. -/
def circle (hP : OnCircle P) : StatedTangle (discSurface P).punctured where
  numLoops := 1
  numArcs := 0
  loop _ := band hP
  arc i := i.elim0
  isTangleBand :=
    { loops :=
        { smooth := fun _ => contMDiff_band hP
          periodic := fun _ t => by
            show band hP (t + 1) = band hP t
            have e : planeCircle (t + 1) = planeCircle t := by
              simp only [planeCircle, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
            rw [band, band, e]
          injective := fun i j s t h => ⟨Subsingleton.elim i j, planeCircle_eq_iff <|
            (isOpenEmbedding_chart hP).injective (congrArg Prod.fst h)⟩
          independent := fun _ t => by
            rw [linearIndependent_fin2]
            refine ⟨fun h => (by norm_num : (1 / 4 : ℝ) ≠ 0)
                (congrArg Prod.snd h : (1 / 4 : ℝ) = 0),
              fun c h => curveVelocity_band_fst hP t ?_⟩
            have h' : c • (0 : EuclideanSpace ℝ (Fin 2)) =
              ((curveVelocity thickeningModel (fun u => (band hP u).proj) t :
                TangentSpace thickeningModel (band hP t).proj) :
                EuclideanSpace ℝ (Fin 2) × ℝ).1 := congrArg Prod.fst h
            rw [← h', smul_zero] }
      smooth := fun i => i.elim0
      injective := fun i => i.elim0
      disjoint := fun _ i => i.elim0
      loop_height := fun _ t => by
        show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1
        norm_num
      arc_height := fun i => i.elim0
      loop_interior := fun _ t => by
        have h : (clamp (squeeze (planeCircle t)) : (discSurface P).carrier) ∈
            (discSurface P).interior := by
          refine discSurface.mem_interior_iff.2 ?_
          rw [val_clamp (norm_squeeze_lt _).le]
          exact norm_squeeze_lt _
        exact h
      arc_interior := fun i => i.elim0
      end_boundary := fun i => i.elim0
      transverse := fun i => i.elim0
      independent := fun i => i.elim0
      vertical := fun i => i.elim0
      heights_ne := fun p => p.1.elim0 }
  state p := p.1.elim0

lemma isStatedTrivialLoop_circle (hP : OnCircle P) :
    IsStatedTrivialLoop (discSurface P).puncturedOrientation
      (StatedTangle.empty (discSurface P).punctured) (circle hP) := by
  have hK : (StatedTangle.empty (discSurface P).punctured).support = ∅ := by
    simp only [Tangle.support, Set.union_empty_iff, Set.iUnion_eq_empty]
    exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  refine ⟨chart hP, 1 / 2, 1 / 4, isPositivePlaneChart_chart hP,
    ⟨by norm_num, by norm_num, by norm_num, by rw [hK]; simp⟩, ?_, ?_⟩
  · rw [hK, empty_union]
    simp only [Tangle.support, circle, iUnion_of_empty, union_empty, iUnion_const]
    ext k
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨!₂[planeCircle t 0, planeCircle t 1, 0], ⟨⟨?_, rfl⟩, fun i => ?_⟩, ?_⟩
      · simp [planeCircle]
        nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
      · fin_cases i <;> simp [planeCircle, abs_lt] <;>
          constructor <;>
          linarith [Real.neg_one_le_cos (2 * Real.pi * t), Real.cos_le_one (2 * Real.pi * t),
            Real.neg_one_le_sin (2 * Real.pi * t), Real.sin_le_one (2 * Real.pi * t)]
      · refine framedPoint_ext (Prod.ext (congrArg (chart hP) (plane_ext rfl rfl)) ?_) rfl
        show (1 / 2 : ℝ) + 1 / 4 * 0 = 1 / 2
        norm_num
    · rintro ⟨p, ⟨⟨hp, hp₂⟩, -⟩, rfl⟩
      obtain ⟨θ, hc, hs⟩ : ∃ θ : ℝ, Real.cos θ = 2 * p 0 ∧ Real.sin θ = 2 * p 1 := by
        have hn : ‖(⟨2 * p 0, 2 * p 1⟩ : ℂ)‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
          linarith
        refine ⟨Complex.arg ⟨2 * p 0, 2 * p 1⟩, ?_, ?_⟩
        · rw [Complex.cos_arg (fun h0 => by rw [h0, norm_zero] at hn; norm_num at hn), hn, div_one]
        · rw [Complex.sin_arg, hn, div_one]
      have e : planeCircle (θ / (2 * Real.pi)) = planePoint p := by
        refine plane_ext ?_ ?_ <;>
          simp [planeCircle, planePoint, mul_div_cancel₀ θ Real.two_pi_pos.ne', hc, hs]
      refine ⟨θ / (2 * Real.pi), ?_⟩
      simp only [band, column, Function.comp_apply]
      exact framedPoint_ext
        (Prod.ext (congrArg (chart hP) e) (by simp [hp₂])) rfl
  · have : ∀ α : StatedTangle (discSurface P).punctured, α.numArcs = 0 → α.statedEnds = ∅ :=
      fun α h => Set.range_eq_empty_iff.2 ⟨fun p => (Fin.cast h p.1).elim0⟩
    rw [this (circle hP) rfl, this (StatedTangle.empty _) rfl, columnEnds, image_empty, union_empty]

end Canon.Skein.DiscCircle

end
