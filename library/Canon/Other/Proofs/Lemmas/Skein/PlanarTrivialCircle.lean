import Canon.Other.Proofs.Skein.SkeinModule.Lift
import Canon.Other.Proofs.Skein.Thickening
import Canon.Other.Proofs.Lemmas.Manifold.Open.Immersion
import Canon.Other.Proofs.Lemmas.Skein.PlanarCircle
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The circle in the thickened plane bounds a disc

Coordinates of space centred at the middle height of the thickened plane show that the horizontal
unit circle is a trivial circle, so that its class in the skein module is
`-(A² + A⁻²)` times that of the empty link.
-/

noncomputable section

open Module Real
open scoped Manifold ContDiff

namespace Canon.Skein.PlanarCircle

/-- The plane oriented by `(1,0), (0,1)`. -/
def planeOrientation : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  .ofVectorSpace (prodOrientation realOrientation realOrientation)

/-- The projection of space to the plane, doubled. -/
def horizontal : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
  ((2 : ℝ) • EuclideanSpace.proj (0 : Fin 3)).prod ((2 : ℝ) • EuclideanSpace.proj (1 : Fin 3))

/-- The height in the thickened plane of a point of space: `1/2` on the horizontal coordinate
plane, where the vertical vector keeps its length. -/
def height (p : EuclideanSpace ℝ (Fin 3)) : openUnitInterval :=
  ⟨1 / 2 + arctan (4 * p 2) / 4, by
    have := arctan_lt_pi_div_two (4 * p 2)
    have := neg_pi_div_two_lt_arctan (4 * p 2)
    have := pi_le_four
    constructor <;> linarith⟩

/-- Coordinates of space around the middle of the thickened plane. -/
def ballMap (p : EuclideanSpace ℝ (Fin 3)) : Space := (horizontal p, height p)

lemma contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ height := by
  refine contMDiff_iff_val.2 (ContDiff.contMDiff ?_)
  exact contDiff_const.add ((contDiff_arctan.comp
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)).div_const 4)

lemma contMDiff_ballMap : ContMDiff (𝓡 3) planeModel ∞ ballMap :=
  horizontal.contDiff.contMDiff.prodMk contMDiff_height

/-- The rate at which `height` rises at a point of space. -/
def climb (p : EuclideanSpace ℝ (Fin 3)) : ℝ := 1 / (1 + (4 * p 2) ^ 2)

lemma differential_ballMap (p : EuclideanSpace ℝ (Fin 3)) :
    differential (𝓡 3) planeModel ballMap p =
      horizontal.prod (climb p • EuclideanSpace.proj (2 : Fin 3)) := by
  have hu : mfderiv (𝓡 3) 𝓘(ℝ) height p = climb p • EuclideanSpace.proj (2 : Fin 3) := by
    have hd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => 1 / 2 + arctan (4 * q 2) / 4)
        (climb p • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p := by
      have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 2)
          (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
      have h1 := (((hasDerivAt_arctan (4 * p 2)).comp_hasFDerivAt p
        (h0.const_mul 4)).const_mul (1 / 4 : ℝ)).const_add (1 / 2 : ℝ)
      refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun q => ?_)
      · rw [smul_smul, smul_smul, climb]
        congr 1
        ring
      · simp only [Function.comp_apply]
        ring
    have hv : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) (height p)
        (ContinuousLinearMap.id ℝ ℝ) :=
      mfderiv_opens_val openUnitInterval (height p) ▸
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) (height p)).hasMFDerivAt
    have hc := hv.comp p ((contMDiff_height.mdifferentiable (by simp)) p).hasMFDerivAt
    exact hc.mfderiv.symm.trans hd.hasMFDerivAt.mfderiv
  show mfderiv (𝓡 3) planeModel (fun q => (horizontal q, height q)) p = _
  rw [((horizontal.hasFDerivAt (x := p)).hasMFDerivAt.prodMk
    ((contMDiff_height.mdifferentiable (by simp)) p).hasMFDerivAt).mfderiv, hu]
  rfl

lemma isPositiveEmbedding_ballMap :
    IsPositiveEmbedding (thickeningOrientation planeOrientation) ballMap := by
  have hpos : ∀ p, 0 < climb p := fun p => by unfold climb; positivity
  have hinj : Function.Injective ballMap := by
    intro p q h
    have h1 := congrArg (fun x : Space => x.1) h
    have h2 := congrArg (fun x : Space => (x.2 : ℝ)) h
    simp [ballMap, horizontal] at h1
    simp only [ballMap, height] at h2
    have h3 : 4 * p 2 = 4 * q 2 := arctan_injective (by linarith)
    refine PiLp.ext fun i => ?_
    fin_cases i
    · exact h1.1
    · exact h1.2
    · exact mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) h3
  refine ⟨.of_continuous_injective_isOpenMap contMDiff_ballMap.continuous hinj
    (isOpenMap_of_bijective_mfderiv (contMDiff_ballMap.of_le (by simp)) fun p => ?_),
    contMDiff_ballMap, by simp, fun p => ?_⟩
  · show Function.Bijective (differential (𝓡 3) planeModel ballMap p)
    rw [differential_ballMap]
    refine ⟨fun x y h => ?_, fun x => ⟨!₂[x.1.1 / 2, x.1.2 / 2, x.2 / climb p], ?_⟩⟩
    · simp [horizontal, (hpos p).ne'] at h
      refine PiLp.ext fun i => ?_
      fin_cases i
      exacts [h.1.1, h.1.2, h.2]
    · refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [horizontal] <;> field_simp [(hpos p).ne']
  · have hone : ∀ c : ℝ, 0 < c → IsPositiveFrame realOrientation fun _ => c := fun c hc => by
      unfold realOrientation
      rw [Basis.isPositiveFrame_orientation, Basis.det_reindex]
      simpa [Basis.det_apply, Basis.toMatrix_apply] using hc
    have hh := (isPositiveFrame_prodOrientation_iff realOrientation realOrientation
      (fun _ => (2 : ℝ)) fun _ => (2 : ℝ)).2 (Or.inl ⟨hone 2 two_pos, hone 2 two_pos⟩)
    have h := (isPositiveFrame_prodOrientation_iff (planeOrientation.orient (ballMap p).1)
      (heightOrientation.orient (ballMap p).2) _ fun _ => climb p).2
      (Or.inl ⟨hh, by rw [heightOrientation, ManifoldOrientation.real,
        ManifoldOrientation.restrict_ofVectorSpace_orient]; exact hone _ (hpos p)⟩)
    refine Eq.mpr (congrArg (IsPositiveFrame _) ?_) h
    funext i
    obtain ⟨s, rfl⟩ := (prodFrameEquiv (ℝ × ℝ) ℝ).surjective i
    rw [differential_ballMap, prodFrame, Function.comp_apply, Equiv.symm_apply_apply]
    rcases s with j | j
    · obtain ⟨r, rfl⟩ := (prodFrameEquiv ℝ ℝ).surjective j
      rw [Sum.elim_inl, prodFrame, Function.comp_apply, Equiv.symm_apply_apply]
      rcases r with k | k <;>
      · have hk : k.val = 0 := by
          have := k.isLt
          simp only [finrank_self] at this
          omega
        simp [horizontal, prodFrameEquiv, Fin.ext_iff, hk]
    · have hj : j.val = 0 := by
        have := j.isLt
        simp only [finrank_self] at this
        omega
      rw [Sum.elim_inr]
      simp [horizontal, prodFrameEquiv, Fin.ext_iff, hj]

lemma circleBand_mem_localPiece (t : ℝ) :
    circleBand half t ∈ localPiece (I := planeModel) ballMap unknotModel := by
  have := sin_sq_add_cos_sq (2 * π * t)
  refine ⟨!₂[cos (2 * π * t) / 2, sin (2 * π * t) / 2, 0],
      ⟨⟨by simp; linear_combination (1 / 4 : ℝ) * this, by simp⟩,
    fun i => ?_⟩, ?_⟩
  · have := abs_cos_le_one (2 * π * t); have := abs_sin_le_one (2 * π * t)
    fin_cases i <;> simp [abs_div] <;> linarith
  · refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_) <;>
        simp [circleBand, ballMap, horizontal, height, circleCurve, half,
          equivTangentBundleProd, tangentMap] <;> ring
    · show differential (𝓡 3) planeModel ballMap _ vertical = ((0, 0), (1 : ℝ))
      rw [differential_ballMap]
      simp [horizontal, vertical, climb]

lemma localPiece_ball_unknot :
    localPiece (I := planeModel) ballMap unknotModel = (circleKnot half).support := by
  ext v
  simp only [FramedLink.support, circleKnot, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨p, ⟨⟨h01, h2⟩, -⟩, rfl⟩
    set z : ℂ := ⟨2 * p 0, 2 * p 1⟩ with hz
    have hn : ‖z‖ = 1 := by
      rw [Complex.norm_def, hz, Complex.normSq_mk, Real.sqrt_eq_one]
      linarith
    have hc : cos (Complex.arg z) = 2 * p 0 := by
      rw [Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hn]; norm_num)), hn, div_one]
    have hs : sin (Complex.arg z) = 2 * p 1 := by rw [Complex.sin_arg, hn, div_one]
    refine ⟨0, Complex.arg z / (2 * π), ?_⟩
    have e : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by field_simp
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_) <;>
        simp [circleBand, ballMap, horizontal, height, circleCurve, half, h2, e, hc, hs,
          equivTangentBundleProd, tangentMap]
    · show ((0, 0), (1 : ℝ)) = differential (𝓡 3) planeModel ballMap p vertical
      rw [differential_ballMap]
      simp [horizontal, vertical, climb, h2]
  · rintro ⟨i, t, rfl⟩
    exact circleBand_mem_localPiece t

/-- The circle at the middle height is a trivial circle added to the empty link. -/
theorem isTrivialCircleExtension_circleKnot :
    IsTrivialCircleExtension (thickeningOrientation planeOrientation)
      (FramedLink.emptyLink planeModel Space) (circleKnot half) := by
  have he : (FramedLink.emptyLink planeModel Space).support = ∅ :=
    Set.iUnion_eq_empty.2 fun i => i.elim0
  exact ⟨ballMap, isPositiveEmbedding_ballMap, by simp [he],
    by rw [he, Set.empty_union, localPiece_ball_unknot]⟩

/-- In the skein module of the thickened plane the circle is `-(A² + A⁻²)` times the empty
link. -/
theorem mk_circleKnot (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinModule.mk (thickeningOrientation planeOrientation) R A (circleKnot half) =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • SkeinModule.mk (thickeningOrientation planeOrientation) R A
        (FramedLink.emptyLink planeModel Space) :=
  SkeinModule.mk_trivialCircleExtension isTrivialCircleExtension_circleKnot

end Canon.Skein.PlanarCircle
