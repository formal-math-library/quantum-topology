import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.RaisedLink
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding

/-!
# The loop around the ends of one arc

The loop of radius `8 / 5` about `(0, -1)` in the collar rises past the arc in `y = -1` and bounds a
disc above it, so it acts on the empty skein as `-(A² + A⁻²)`.

## Main results

* `Canon.PlatModel.markedAction_pairLoop_empty`
-/

noncomputable section

open Set Function Real MulOpposite
open scoped Manifold ContDiff Topology
open Canon.Skein (spaceFramedPoint vertical boxMap unknotModel modelBox localPiece)
open Canon.Skein.FourPuncturedSphere (pairLoop ellipsePoint contDiff_ellipsePoint
  periodic_ellipsePoint ellipsePoint_injective deriv_ellipsePoint_ne)

namespace Canon.PlatModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- A ball around the circle of radius `8 / 5` about `(0, -1)` at height `3`. -/
def topBall (u : E) : E := !₂[0, -1, 3] + boxMap (16 / 5) (1 / 16) u

lemma contDiff_topBall : ContDiff ℝ ∞ topBall :=
  contDiff_const.add (Skein.contDiff_boxMap _ _)

lemma topBall_mem (u : E) : topBall u ∈ upperHandlebody := by
  have h := (abs_lt.1 (Skein.abs_boxMap_lt (δ := 16 / 5) (μ := 1 / 16) (by norm_num) (by norm_num)
    u).2.2).1
  norm_num at h
  refine mem_upperHandlebody_of_clear ?_ fun _ => .inl ?_ <;> simp [topBall] <;> linarith

/-- The ball in the upper handlebody. -/
def topEmbedding (u : E) : upperHandlebody := ⟨topBall u, topBall_mem u⟩

lemma isPositiveEmbedding_topEmbedding :
    Skein.IsPositiveEmbedding upperOrientation topEmbedding := by
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ topEmbedding :=
    contMDiff_upperHandlebody_iff.2 contDiff_topBall.contMDiff
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving hs (fun u v e => ?_) fun u => ?_
  · exact Skein.injective_boxMap (δ := 16 / 5) (μ := 1 / 16) (by norm_num) (by norm_num)
      (add_left_cancel (congrArg Subtype.val e : topBall u = topBall v))
  · refine preservesOrientationAt_upperHandlebody hs u ?_
    show PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) topBall u
    unfold PreservesOrientationAt
    rw [Skein.Closure.differential_eq_fderiv, show fderiv ℝ topBall u =
      fderiv ℝ (boxMap (16 / 5) (1 / 16)) u from fderiv_const_add _]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, Skein.fderiv_boxMap_apply]
    have := Skein.Torus.deriv_squash_pos (u 0)
    have := Skein.Torus.deriv_squash_pos (u 1)
    have := Skein.Torus.deriv_squash_pos (u 2)
    positivity

/-- The raised circle around the ends of the arc in `y = -1`. -/
lemma isRaisedLoop_pair {h : ℝ} (h0 : 0 < h) :
    IsRaisedLoop (ellipsePoint (0, -1) (8 / 5, 0) (0, 8 / 5)) fun _ => h where
  smooth := contDiff_ellipsePoint _ _ _
  smooth_height := contDiff_const
  mem t := raisedPoint_mem h0 fun hy => .inr <| .inl <| by
    simp only [ellipsePoint, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_zero,
      add_zero, zero_add] at hy ⊢
    rcases sq_eq_one_iff.1 hy with e | e
    · nlinarith [sin_le_one (2 * π * t)]
    · have hs : sin (2 * π * t) = 0 := by linarith
      have := sin_sq_add_cos_sq (2 * π * t)
      rw [hs] at this
      nlinarith
  periodic := periodic_ellipsePoint _ _ _
  periodic_height _ := rfl
  injective := ellipsePoint_injective (by norm_num)
  immersion := deriv_ellipsePoint_ne (by norm_num)

lemma topEmbedding_framed {u : E} (hu : u ∈ modelBox) :
    tangentMap (𝓡 3) (𝓡 3) topEmbedding (spaceFramedPoint u vertical) =
      upperFramed !₂[16 / 5 * u 0, -1 + 16 / 5 * u 1, 3 + 1 / 16 * u 2] := by
  have hb : topBall u = !₂[16 / 5 * u 0, -1 + 16 / 5 * u 1, 3 + 1 / 16 * u 2] := by
    rw [topBall, Skein.boxMap_of_mem hu]
    ext i; fin_cases i <;> simp
  rw [← hb, upperFramed_eq (topBall_mem u)]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓡 3) (𝓡 3) topEmbedding u vertical = collarVertical
  refine (mfderiv_upperHandlebody_apply ((contMDiff_upperHandlebody_iff.2
    contDiff_topBall.contMDiff).mdifferentiableAt (by simp)) (g := topBall) (fun _ => rfl)
      _).trans ?_
  rw [mfderiv_eq_fderiv, show fderiv ℝ topBall u =
    fderiv ℝ (boxMap (16 / 5) (1 / 16)) u from fderiv_const_add _]
  refine (Skein.fderiv_boxMap_apply _ _ u vertical).trans ?_
  ext i
  fin_cases i <;> simp [vertical, collarVertical, Skein.Torus.deriv_squash_eq_one (hu 2)]

lemma localPiece_topEmbedding :
    localPiece (I := 𝓡 3) topEmbedding unknotModel =
      (isRaisedLoop_pair (h := 3) (by norm_num)).link.support := by
  rw [IsRaisedLoop.support_link]
  have hc : ∀ t, (!₂[cos (2 * π * t) / 2, sin (2 * π * t) / 2, 0] : E) ∈ unknotModel ∩ modelBox :=
      fun t => by
    refine ⟨⟨?_, by simp⟩, fun i => ?_⟩
    · simp
      linear_combination (1 / 4 : ℝ) * sin_sq_add_cos_sq (2 * π * t)
    · have := abs_cos_le_one (2 * π * t)
      have := abs_sin_le_one (2 * π * t)
      fin_cases i <;> simp [abs_div] <;> linarith
  have key : ∀ t, tangentMap (𝓡 3) (𝓡 3) topEmbedding
      (spaceFramedPoint !₂[cos (2 * π * t) / 2, sin (2 * π * t) / 2, 0] vertical) =
      upperFramed (raisedPoint (ellipsePoint (0, -1) (8 / 5, 0) (0, 8 / 5) t) 3) := fun t => by
    rw [topEmbedding_framed (hc t).2]
    congr 1
    ext i
    fin_cases i <;> simp [raisedPoint, ellipsePoint] <;> ring
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, ⟨⟨hr, hz⟩, -⟩, rfl⟩
    set w : ℂ := ⟨2 * u 0, 2 * u 1⟩ with hw
    have hn : ‖w‖ = 1 := by
      rw [Complex.norm_def, hw, Complex.normSq_mk, Real.sqrt_eq_one]
      linarith
    have hcos : cos (Complex.arg w) = 2 * u 0 := by
      rw [Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hn]; norm_num)), hn, div_one]
    have hsin : sin (Complex.arg w) = 2 * u 1 := by rw [Complex.sin_arg, hn, div_one]
    refine ⟨Complex.arg w / (2 * π), (key _).symm.trans (congrArg _ ?_)⟩
    have e : 2 * π * (Complex.arg w / (2 * π)) = Complex.arg w := by field_simp
    refine congrArg (spaceFramedPoint · vertical) ?_
    ext i
    fin_cases i <;> simp [e, hcos, hsin, hz]
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, hc t, key t⟩

variable (R A)

/-- **The arc slide.** The loop around the two ends of an arc acts on the empty skein as
`-(A² + A⁻²)`. -/
theorem markedAction_pairLoop_empty :
    markedAction R A (op ((pairLoop 0).skein Skein.FourPuncturedSphere.orientation R A))
        (handlebodyVacuum R A) = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • handlebodyVacuum R A := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  refine (markedAction_skein_empty _).trans ((IsRaisedLoop.skein_eq_of_family _
    (isRaisedLoop_pair h3)
    (fun _ => ellipsePoint (0, -1) (8 / 5, 0) (0, 8 / 5))
    (fun s _ => (1 - s) * (1 / 32) + s * 3)
    ((contDiff_ellipsePoint _ _ _).comp contDiff_snd) (by fun_prop)
    (fun s hs => isRaisedLoop_pair (by nlinarith [hs.1, hs.2]))
    (fun t => ⟨rfl, by simp⟩) (fun t => ⟨rfl, by simp⟩)).trans ?_)
  unfold IsRaisedLoop.skein handlebodyVacuum
  refine SkeinModule.mk_trivialCircleExtension ⟨topEmbedding, isPositiveEmbedding_topEmbedding,
    ?_, ?_⟩
  · simp [FramedLink.support, FramedLink.emptyLink]
  · rw [← localPiece_topEmbedding]
    simp [FramedLink.support, FramedLink.emptyLink]

end Canon.PlatModel

end
