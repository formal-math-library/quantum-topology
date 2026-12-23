import Canon.Manifold.Models.ClosedBallFrame
import Canon.Manifold.Models.ClosedBallOutward
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A gradient-like field on the ball with one suture

A field on the closed 3-ball that enters through the lower cap, leaves through the upper one and
is vertical on the band between them, with a height that increases along it, and the open
equatorial disc as the zero level of the height, parametrised by the plane.

## Main definitions

* `Sutured.Test.ballFlow`, `Sutured.Test.ballHeight`: the field and the height.
* `Sutured.Test.equatorDisc`: the parametrisation of the equatorial disc.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Module Set Manifold

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If the differential of a smooth map into a normed space is everywhere the isomorphism `e x`,
the tangent vectors with smoothly varying images vary smoothly. -/
theorem contMDiff_totalSpaceMk_symm_mvfderiv [CompleteSpace E] {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (e : M → E ≃L[ℝ] F)
    (he : ∀ (x : M) (v : E), e x v = mvfderiv I f x v) {W : M → F}
    (hW : ContMDiff I 𝓘(ℝ, F) ∞ W) :
    ContMDiff I I.tangent ∞ (fun x => (⟨x, (e x).symm (W x)⟩ : TangentBundle I M)) := by
  intro x₀
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  set A : M → E →L[ℝ] F := fun x => (mvfderiv I f x).comp (tangentCoordChange I x₀ x x) with hAd
  have hA : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞ A x₀ := by
    have h1 : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞
        (inTangentCoordinates I 𝓘(ℝ, F) id f (mfderiv I 𝓘(ℝ, F) f) x₀) x₀ :=
      (hf x₀).mfderiv_const (m := ∞) (le_refl _)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [chart_source_mem_nhds H x₀] with x hx
    have hy : f x ∈ (chartAt F (f x₀)).source := by rw [chartAt_self_eq]; exact Set.mem_univ _
    have h2 := inTangentCoordinates_eq (I := I) (I' := 𝓘(ℝ, F)) (id : M → M) f
      (fun x => (mfderiv I 𝓘(ℝ, F) f x : E →L[ℝ] F)) (x₀ := x₀) (x := x) hx hy
    have h3 : (tangentBundleCore 𝓘(ℝ, F) F).coordChange (achart F (f x)) (achart F (f x₀)) (f x) =
      ContinuousLinearMap.id ℝ F := tangentBundleCore_coordChange_model_space _ _ _
    rw [h3] at h2
    exact h2.symm
  have hB : ∀ x ∈ (chartAt H x₀).source, ∃ B : E ≃L[ℝ] F, A x = (B : E →L[ℝ] F) ∧
      ∀ v, B.symm v = tangentCoordChange I x x₀ x ((e x).symm v) := by
    intro x hx
    have hx0 : x ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
    have hxx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
    refine ⟨(ContinuousLinearEquiv.equivOfInverse (tangentCoordChange I x₀ x x)
      (tangentCoordChange I x x₀ x)
      (fun v => (tangentCoordChange_comp ⟨⟨hx0, hxx⟩, hx0⟩).trans (tangentCoordChange_self hx0))
      (fun v => (tangentCoordChange_comp ⟨⟨hxx, hx0⟩, hxx⟩).trans
        (tangentCoordChange_self hxx))).trans (e x),
      ?_, fun v => rfl⟩
    ext v
    exact (he x _).symm
  have hev : (fun x => ((trivializationAt E (TangentSpace I) x₀)
        (⟨x, (e x).symm (W x)⟩ : TangentBundle I M)).2) =ᶠ[𝓝 x₀]
      fun x => ContinuousLinearMap.inverse (A x) (W x) := by
    filter_upwards [chart_source_mem_nhds H x₀] with x hx
    obtain ⟨B, hB1, hB2⟩ := hB x hx
    rw [hB1, ContinuousLinearMap.inverse_equiv]
    exact (hB2 _).symm
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  obtain ⟨B, hB1, -⟩ := hB x₀ (mem_chart_source H x₀)
  have hinv : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] F) → F →L[ℝ] E) (A x₀) := by
    rw [hB1]; exact contDiffAt_map_inverse B
  exact (hinv.comp_contMDiffAt hA).clm_apply (hW x₀)

end Manifold

namespace Sutured.Test

/-- Three vectors of the ball whose images in space have positive determinant form a basis with the
standard orientation. -/
theorem exists_basis_orientation_eq {p : ClosedBall 3} (v : Fin 3 → TangentSpace (𝓡∂ 3) p)
    (h : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun i => mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) p (v i)) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) p),
      (∀ i, b i = v (Fin.cast finrank_euclideanSpace_fin i)) ∧
        b.orientation = (ClosedBall.orientation 3).toFun p := by
  obtain ⟨hli, -⟩ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det.2
    (isUnit_iff_ne_zero.2 h.ne')
  have hvli : LinearIndependent ℝ v :=
    LinearIndependent.of_comp
      (mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) p).toLinearMap hli
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨Fin.cast finrank_euclideanSpace_fin.symm 0⟩
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) p) :=
    basisOfLinearIndependentOfCardEqFinrank
      (hvli.comp (Fin.cast finrank_euclideanSpace_fin) (Fin.cast_injective _))
      (Fintype.card_fin _)
  have hb : ∀ i, b i = v (Fin.cast finrank_euclideanSpace_fin i) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
  refine ⟨b, hb, (ClosedBall.orientation_eq_iff_det_pos p b).2 ?_⟩
  convert h using 2
  funext i
  simp only [hb]
  rfl

/-! ### The field -/

/-- The weight of the radial correction: one exactly for `2 z² ≤ 1`, less than one beyond. -/
def radialWeight (u : EuclideanSpace ℝ (Fin 3)) : ℝ := 1 - expNegInvGlue (u 2 ^ 2 - 1 / 2)

/-- The vertical unit vector less a multiple of the position. -/
def ambientFlow (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 0, 1] - (radialWeight u * u 2) • u

/-- The field on the ball with those images. -/
def ballFlow (p : ClosedBall 3) : TangentSpace (𝓡∂ 3) p :=
  (ClosedBall.derivEquiv p).symm (ambientFlow p.val)

theorem mvfderiv_val_ballFlow (p : ClosedBall 3) :
    mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → EuclideanSpace ℝ (Fin 3)) p (ballFlow p) =
      ambientFlow p.val :=
  (ClosedBall.derivEquiv p).apply_symm_apply _

theorem contDiff_coord (i : Fin 3) :
    ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 3) => u i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff

theorem contDiff_ambientFlow : ContDiff ℝ ∞ ambientFlow :=
  contDiff_const.sub (((contDiff_const.sub (expNegInvGlue.contDiff.comp
    (((contDiff_coord 2).pow 2).sub contDiff_const))).mul (contDiff_coord 2)).smul contDiff_id)

theorem contMDiff_ballFlow :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun p => (⟨p, ballFlow p⟩ : TangentBundle (𝓡∂ 3) (ClosedBall 3))) :=
  Manifold.contMDiff_totalSpaceMk_symm_mvfderiv ClosedBall.contMDiff_val ClosedBall.derivEquiv
    (fun _ _ => rfl) (contDiff_ambientFlow.comp_contMDiff ClosedBall.contMDiff_val)

theorem radialWeight_le_one (u : EuclideanSpace ℝ (Fin 3)) : radialWeight u ≤ 1 := by
  simp [radialWeight, expNegInvGlue.nonneg]

theorem radialWeight_lt_one {u : EuclideanSpace ℝ (Fin 3)} (h : 1 / 2 < u 2 ^ 2) :
    radialWeight u < 1 := by
  simp only [radialWeight, sub_lt_self_iff]
  exact expNegInvGlue.pos_of_pos (by linarith)

theorem radialWeight_eq_one {u : EuclideanSpace ℝ (Fin 3)} (h : u 2 ^ 2 ≤ 1 / 2) :
    radialWeight u = 1 := by
  rw [radialWeight, expNegInvGlue.zero_of_nonpos (by linarith), sub_zero]

theorem sq_two_le_norm_sq (u : EuclideanSpace ℝ (Fin 3)) : u 2 ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

theorem radialWeight_mul_sq_lt_one {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ ≤ 1) :
    radialWeight u * u 2 ^ 2 < 1 := by
  have h := sq_two_le_norm_sq u
  have h' : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  rcases le_or_gt (u 2 ^ 2) (1 / 2) with h2 | h2
  · rw [radialWeight_eq_one h2]; linarith
  · nlinarith [radialWeight_lt_one h2]

theorem ambientFlow_apply_two (u : EuclideanSpace ℝ (Fin 3)) :
    ambientFlow u 2 = 1 - radialWeight u * u 2 ^ 2 := by
  simp [ambientFlow]
  ring_nf

theorem inner_ambientFlow (u : EuclideanSpace ℝ (Fin 3)) :
    ⟪ambientFlow u, u⟫ = u 2 * (1 - radialWeight u * ‖u‖ ^ 2) := by
  have h : ⟪(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)), u⟫ = u 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  rw [ambientFlow, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h]
  ring

theorem ballFlow_ne_zero (p : ClosedBall 3) : ballFlow p ≠ 0 := fun h => by
  have h1 := congrArg
    (fun w => mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → EuclideanSpace ℝ (Fin 3)) p w 2) h
  simp only [mvfderiv_val_ballFlow, map_zero, ambientFlow_apply_two] at h1
  have := radialWeight_mul_sq_lt_one p.norm_val_le
  simp at h1
  linarith

/-! ### The height -/

/-- The function that vanishes exactly on the upper cap, read in space. -/
def upperDefect (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 - ‖u‖ ^ 2) + expNegInvGlue ((Real.sqrt 2)⁻¹ - u 2)

/-- The function that vanishes exactly on the lower cap, read in space. -/
def lowerDefect (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 - ‖u‖ ^ 2) + expNegInvGlue ((Real.sqrt 2)⁻¹ + u 2)

/-- The height of a point of the ball. -/
def ballHeight (p : ClosedBall 3) : ℝ :=
  (lowerDefect p.val - upperDefect p.val) / (lowerDefect p.val + upperDefect p.val)

theorem defects_nonneg (p : ClosedBall 3) :
    0 ≤ lowerDefect p.val ∧ 0 ≤ upperDefect p.val := by
  have : ‖p.val‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p.val, p.norm_val_le]
  constructor <;>
    exact add_nonneg (by linarith) (expNegInvGlue.nonneg _)

theorem defects_pos (p : ClosedBall 3) :
    0 < lowerDefect p.val + upperDefect p.val := by
  have hc : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have : ‖p.val‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p.val, p.norm_val_le]
  rcases le_or_gt 0 (p.val 2) with h | h
  · have := expNegInvGlue.pos_of_pos (show 0 < (Real.sqrt 2)⁻¹ + p.val 2 by linarith)
    have := (defects_nonneg p).2
    simp only [lowerDefect] at *
    linarith
  · have := expNegInvGlue.pos_of_pos (show 0 < (Real.sqrt 2)⁻¹ - p.val 2 by linarith)
    have := (defects_nonneg p).1
    simp only [upperDefect] at *
    linarith

theorem abs_ballHeight_le (p : ClosedBall 3) : ballHeight p ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := defects_nonneg p
  have h := defects_pos p
  rw [ballHeight, mem_Icc, le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> linarith

theorem contMDiff_ballHeight : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ ballHeight := by
  have hl : ContDiff ℝ ∞ lowerDefect := (contDiff_const.sub (contDiff_norm_sq ℝ)).add
    (expNegInvGlue.contDiff.comp (contDiff_const.add (contDiff_coord 2)))
  have hu : ContDiff ℝ ∞ upperDefect := (contDiff_const.sub (contDiff_norm_sq ℝ)).add
    (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_coord 2)))
  intro p
  have h : ContDiffAt ℝ ∞
      (fun u => (lowerDefect u - upperDefect u) / (lowerDefect u + upperDefect u)) p.val :=
    ContDiffAt.div (hl.sub hu).contDiffAt (hl.add hu).contDiffAt (defects_pos p).ne'
  exact h.comp_contMDiffAt (ClosedBall.contMDiff_val p)

theorem hasDerivAt_expNegInvGlue {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) / x ^ 2) x := by
  have h : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) / x ^ 2) x := by
    refine ((hasDerivAt_inv hx.ne').neg.exp).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  simp [expNegInvGlue, not_le.2 (show (0 : ℝ) < y from hy)]

theorem exists_deriv_expNegInvGlue (x : ℝ) :
    ∃ d, HasDerivAt expNegInvGlue d x ∧ 0 ≤ d ∧ (0 < x → 0 < d) ∧ (x ≤ 0 → d = 0) := by
  rcases lt_or_ge 0 x with hx | hx
  · exact ⟨_, hasDerivAt_expNegInvGlue hx, by positivity, fun _ => by positivity,
      fun h => absurd h (not_le.2 hx)⟩
  · have hd := ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt
    have h0 : deriv expNegInvGlue x = 0 := by
      refine IsLocalMin.deriv_eq_zero ?_
      refine Filter.Eventually.of_forall fun y => ?_
      rw [expNegInvGlue.zero_of_nonpos hx]
      exact expNegInvGlue.nonneg y
    exact ⟨_, hd, h0.ge, fun h => absurd hx (not_le.2 h), fun _ => h0⟩

theorem strictMonoOn_expNegInvGlue {x y : ℝ} (hy : 0 < y) (hxy : x < y) :
    expNegInvGlue x < expNegInvGlue y := by
  rcases le_or_gt x 0 with hx | hx
  · rw [expNegInvGlue.zero_of_nonpos hx]; exact expNegInvGlue.pos_of_pos hy
  · simp only [expNegInvGlue, not_le.2 hx, not_le.2 hy, if_false]
    exact Real.exp_lt_exp.2 (neg_lt_neg (by
      rw [inv_lt_inv₀ hy hx]; exact hxy))

theorem expNegInvGlue_sub_lt {z : ℝ} (hz : 0 < z) :
    expNegInvGlue ((Real.sqrt 2)⁻¹ - z) < expNegInvGlue ((Real.sqrt 2)⁻¹ + z) :=
  have hc : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  strictMonoOn_expNegInvGlue (by linarith) (by linarith)

theorem ballHeight_eq_zero_iff (p : ClosedBall 3) : ballHeight p = 0 ↔ p.val 2 = 0 := by
  rw [ballHeight, div_eq_zero_iff, or_iff_left (defects_pos p).ne', sub_eq_zero]
  simp only [lowerDefect, upperDefect, add_right_inj]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  rcases lt_trichotomy (p.val 2) 0 with h0 | h0 | h0
  · have := expNegInvGlue_sub_lt (neg_pos.2 h0)
    rw [sub_neg_eq_add, ← sub_eq_add_neg] at this
    linarith
  · exact h0
  · have := expNegInvGlue_sub_lt h0
    linarith

/-- The derivative of a quotient `(A - B) / (A + B)` along a vector. -/
theorem mfderiv_ballHeight_ballFlow (p : ClosedBall 3) {k l : ℝ}
    (hk : HasDerivAt expNegInvGlue k ((Real.sqrt 2)⁻¹ - p.val 2))
    (hl : HasDerivAt expNegInvGlue l ((Real.sqrt 2)⁻¹ + p.val 2)) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) ballHeight p (ballFlow p)) =
      ((-(2 * ⟪p.val, ambientFlow p.val⟫) + l * ambientFlow p.val 2 -
            (-(2 * ⟪p.val, ambientFlow p.val⟫) + k * -ambientFlow p.val 2)) *
          (lowerDefect p.val + upperDefect p.val) -
        (lowerDefect p.val - upperDefect p.val) *
          (-(2 * ⟪p.val, ambientFlow p.val⟫) + l * ambientFlow p.val 2 +
            (-(2 * ⟪p.val, ambientFlow p.val⟫) + k * -ambientFlow p.val 2))) /
        (lowerDefect p.val + upperDefect p.val) ^ 2 := by
  set u := p.val with hu
  set W := ambientFlow u
  set c := (Real.sqrt 2)⁻¹ with hc
  have hcpos : 0 < c := by rw [hc]; positivity
  have hc2 : c ^ 2 = 1 / 2 := by rw [hc, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hline : HasDerivAt (fun s : ℝ => u + s • W) W 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const W).const_add u
  have hz : HasDerivAt (fun s : ℝ => (u + s • W) 2) (W 2) 0 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hline
  have hn : HasDerivAt (fun s : ℝ => 1 - ‖u + s • W‖ ^ 2) (-(2 * ⟪u, W⟫)) 0 := by
    simpa using hline.norm_sq.const_sub 1
  have e0 : u + (0 : ℝ) • W = u := by simp
  have hA : HasDerivAt (fun s : ℝ => lowerDefect (u + s • W)) (-(2 * ⟪u, W⟫) + l * W 2) 0 := by
    refine hn.add ?_
    exact HasDerivAt.comp (0 : ℝ) (by rw [e0]; exact hl) (hz.const_add c)
  have hB : HasDerivAt (fun s : ℝ => upperDefect (u + s • W)) (-(2 * ⟪u, W⟫) + k * -W 2) 0 := by
    refine hn.add ?_
    exact HasDerivAt.comp (0 : ℝ) (by rw [e0]; exact hk) (hz.const_sub c)
  have hS := defects_pos p
  rw [← hu] at hS
  have hq := (hA.sub hB).div (hA.add hB) (by simp only [Pi.add_apply, e0]; exact hS.ne')
  simp only [Pi.sub_apply, Pi.add_apply, e0] at hq
  set F : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun v => (lowerDefect v - upperDefect v) / (lowerDefect v + upperDefect v)
  have hl' : ContDiff ℝ ∞ lowerDefect := (contDiff_const.sub (contDiff_norm_sq ℝ)).add
    (expNegInvGlue.contDiff.comp (contDiff_const.add (contDiff_coord 2)))
  have hu' : ContDiff ℝ ∞ upperDefect := (contDiff_const.sub (contDiff_norm_sq ℝ)).add
    (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_coord 2)))
  have hF : DifferentiableAt ℝ F u :=
    (ContDiffAt.div (hl'.sub hu').contDiffAt (hl'.add hu').contDiffAt hS.ne').differentiableAt
      (by simp)
  have hd : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) ballHeight p (ballFlow p)) = fderiv ℝ F u W := by
    have h1 : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (F ∘ (ClosedBall.val : ClosedBall 3 → _)) p = _ :=
      mfderiv_comp p hF.mdifferentiableAt
        ((ClosedBall.contMDiff_val p).mdifferentiableAt (by simp))
    have h2 := congrArg (fun L => L (ballFlow p)) h1
    refine h2.trans ?_
    show mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) F u
      (mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) p (ballFlow p)) = _
    rw [mvfderiv_val_ballFlow, mfderiv_eq_fderiv]
    rfl
  have hd' := (hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline e0.symm).unique hq
  rw [hd, hd']

/-- The height increases along the field away from the two edges of the band. -/
theorem mfderiv_ballHeight_ballFlow_pos (p : ClosedBall 3)
    (hp : ‖p.val‖ = 1 → p.val 2 ^ 2 ≠ 1 / 2) :
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) ballHeight p (ballFlow p)) := by
  set u := p.val with hu
  set W := ambientFlow u
  set c := (Real.sqrt 2)⁻¹ with hc
  have hcpos : 0 < c := by rw [hc]; positivity
  have hc2 : c ^ 2 = 1 / 2 := by rw [hc, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨k, hk, hk0, hkpos, -⟩ := exists_deriv_expNegInvGlue (c - u 2)
  obtain ⟨l, hl, hl0, hlpos, -⟩ := exists_deriv_expNegInvGlue (c + u 2)
  rw [mfderiv_ballHeight_ballFlow p hk hl]
  refine div_pos ?_ (pow_pos (defects_pos p) 2)
  have hm : ⟪u, W⟫ = u 2 * (1 - radialWeight u * ‖u‖ ^ 2) := by
    rw [real_inner_comm, inner_ambientFlow]
  have hW : 0 < W 2 := by
    rw [ambientFlow_apply_two]; linarith [radialWeight_mul_sq_lt_one p.norm_val_le]
  have hu1 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u, p.norm_val_le]
  have hr : radialWeight u * ‖u‖ ^ 2 ≤ 1 := by
    nlinarith [radialWeight_le_one u, norm_nonneg u]
  have hA0 : 0 ≤ lowerDefect u := (defects_nonneg p).1
  have hB0 : 0 ≤ upperDefect u := (defects_nonneg p).2
  have hsign : 0 ≤ u 2 * (expNegInvGlue (c + u 2) - expNegInvGlue (c - u 2)) := by
    rcases lt_trichotomy (u 2) 0 with h0 | h0 | h0
    · have := expNegInvGlue_sub_lt (neg_pos.2 h0)
      rw [sub_neg_eq_add, ← sub_eq_add_neg] at this
      nlinarith
    · simp [h0]
    · have := expNegInvGlue_sub_lt h0
      nlinarith
  have key : (-(2 * ⟪u, W⟫) + l * W 2 - (-(2 * ⟪u, W⟫) + k * -W 2)) *
        (lowerDefect u + upperDefect u) -
      (lowerDefect u - upperDefect u) *
        (-(2 * ⟪u, W⟫) + l * W 2 + (-(2 * ⟪u, W⟫) + k * -W 2)) =
      2 * W 2 * (l * upperDefect u + k * lowerDefect u) +
        4 * (1 - radialWeight u * ‖u‖ ^ 2) *
          (u 2 * (expNegInvGlue (c + u 2) - expNegInvGlue (c - u 2))) := by
    rw [hm]; simp only [lowerDefect, upperDefect, ← hc]; ring
  rw [key]
  have hpos : 0 < l * upperDefect u + k * lowerDefect u ∨
      0 < (1 - radialWeight u * ‖u‖ ^ 2) *
        (u 2 * (expNegInvGlue (c + u 2) - expNegInvGlue (c - u 2))) := by
    by_cases hB' : upperDefect u = 0
    · refine Or.inr ?_
      simp only [upperDefect, ← hc] at hB'
      have h1 := expNegInvGlue.nonneg (c - u 2)
      have h2 : ‖u‖ ^ 2 = 1 := by linarith
      have h3 : c - u 2 ≤ 0 := by
        by_contra h
        linarith [expNegInvGlue.pos_of_pos (not_le.1 h)]
      have h4 : u 2 ^ 2 ≠ 1 / 2 := hp (by
        nlinarith [norm_nonneg u])
      have h5 : 1 / 2 < u 2 ^ 2 := lt_of_le_of_ne (by nlinarith) (Ne.symm h4)
      rw [h2, mul_one]
      refine mul_pos (by linarith [radialWeight_lt_one h5]) (mul_pos (by linarith) ?_)
      linarith [expNegInvGlue_sub_lt (show 0 < u 2 by linarith)]
    · by_cases hA' : lowerDefect u = 0
      · refine Or.inr ?_
        simp only [lowerDefect, ← hc] at hA'
        have h1 := expNegInvGlue.nonneg (c + u 2)
        have h2 : ‖u‖ ^ 2 = 1 := by linarith
        have h3 : c + u 2 ≤ 0 := by
          by_contra h
          linarith [expNegInvGlue.pos_of_pos (not_le.1 h)]
        have h4 : u 2 ^ 2 ≠ 1 / 2 := hp (by
          nlinarith [norm_nonneg u])
        have h5 : 1 / 2 < u 2 ^ 2 := lt_of_le_of_ne (by nlinarith) (Ne.symm h4)
        rw [h2, mul_one]
        refine mul_pos (by linarith [radialWeight_lt_one h5]) (mul_pos_of_neg_of_neg (by linarith) ?_)
        have := expNegInvGlue_sub_lt (show 0 < -u 2 by linarith)
        rw [sub_neg_eq_add, ← sub_eq_add_neg] at this
        linarith
      · refine Or.inl ?_
        have hA1 := lt_of_le_of_ne hA0 (Ne.symm hA')
        have hB1 := lt_of_le_of_ne hB0 (Ne.symm hB')
        rcases lt_or_ge (u 2) 0 with h0 | h0
        · nlinarith [mul_pos (hkpos (by linarith)) hA1, mul_nonneg hl0 hB0]
        · nlinarith [mul_pos (hlpos (by linarith)) hB1, mul_nonneg hk0 hA0]
  have n1 : 0 ≤ l * upperDefect u + k * lowerDefect u :=
    add_nonneg (mul_nonneg hl0 hB0) (mul_nonneg hk0 hA0)
  have n2 := mul_nonneg (sub_nonneg.2 hr) hsign
  rcases hpos with h | h <;> nlinarith [mul_nonneg hW.le n1, mul_pos hW h]

/-! ### The equatorial disc -/

/-- The point of the equatorial plane over the complex number `z`, inside the unit ball. -/
def equatorPoint (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (1 + (z.re ^ 2 + z.im ^ 2)))⁻¹ • !₂[z.re, z.im, 0]

theorem norm_sq_equatorPoint (z : ℂ) :
    ‖equatorPoint z‖ ^ 2 = (z.re ^ 2 + z.im ^ 2) / (1 + (z.re ^ 2 + z.im ^ 2)) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [equatorPoint, mul_pow, inv_pow, Real.sq_sqrt (show (0:ℝ) ≤ 1 + (z.re ^ 2 + z.im ^ 2) by positivity)]
  ring

theorem norm_equatorPoint_lt (z : ℂ) : ‖equatorPoint z‖ < 1 := by
  have h : ‖equatorPoint z‖ ^ 2 < 1 := by
    rw [norm_sq_equatorPoint, div_lt_one (by positivity)]; linarith
  nlinarith [norm_nonneg (equatorPoint z)]

/-- The equatorial disc of the ball. -/
def equatorDisc (z : ℂ) : ClosedBall 3 :=
  ClosedBall.mk (equatorPoint z) (norm_equatorPoint_lt z).le

theorem contDiff_equatorPoint : ContDiff ℝ ∞ equatorPoint := by
  have hre : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  refine ContDiff.smul (f := fun z : ℂ => (Real.sqrt (1 + (z.re ^ 2 + z.im ^ 2)))⁻¹)
    (((contDiff_const.add ((hre.pow 2).add (him.pow 2))).sqrt fun z => by positivity).inv
      fun z => by positivity) ?_
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  exacts [hre, him, contDiff_const]

theorem contMDiff_equatorDisc : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ equatorDisc :=
  ClosedBall.contMDiff_mk contDiff_equatorPoint.contMDiff _

/-- The inverse of the parametrisation of the disc. -/
def equatorInv (p : ClosedBall 3) : ℂ :=
  ((Real.sqrt (1 - ‖p.val‖ ^ 2))⁻¹ : ℝ) • (⟨p.val 0, p.val 1⟩ : ℂ)

theorem equatorInv_equatorDisc (z : ℂ) : equatorInv (equatorDisc z) = z := by
  have h : (0 : ℝ) < 1 + (z.re ^ 2 + z.im ^ 2) := by positivity
  have hs : (Real.sqrt (1 - ‖equatorPoint z‖ ^ 2))⁻¹ = Real.sqrt (1 + (z.re ^ 2 + z.im ^ 2)) := by
    rw [norm_sq_equatorPoint, one_sub_div h.ne', add_sub_cancel_right, one_div, Real.sqrt_inv,
      inv_inv]
  have hne := (Real.sqrt_pos.2 h).ne'
  rw [equatorInv, equatorDisc, ClosedBall.val_mk, hs]
  apply Complex.ext <;> simp [equatorPoint, hne]

theorem isEmbedding_equatorDisc : Topology.IsEmbedding equatorDisc := by
  have hr : ∀ p : range equatorDisc, ‖p.1.val‖ < 1 := by
    rintro ⟨_, z, rfl⟩; exact norm_equatorPoint_lt z
  let e : ℂ ≃ₜ range equatorDisc :=
    { toFun := fun z => ⟨equatorDisc z, mem_range_self z⟩
      invFun := fun p => equatorInv p.1
      left_inv := equatorInv_equatorDisc
      right_inv := by rintro ⟨_, z, rfl⟩; simp [equatorInv_equatorDisc]
      continuous_toFun := contMDiff_equatorDisc.continuous.subtype_mk _
      continuous_invFun := by
        have hv : Continuous fun p : range equatorDisc => p.1.val :=
          ClosedBall.continuous_val.comp continuous_subtype_val
        have hc : Continuous fun v : ℝ × ℝ => (⟨v.1, v.2⟩ : ℂ) :=
          Complex.equivRealProdCLM.symm.continuous
        refine Continuous.smul (f := fun p : range equatorDisc =>
          (Real.sqrt (1 - ‖p.1.val‖ ^ 2))⁻¹) ?_ (hc.comp (((contDiff_coord 0).continuous.comp hv).prodMk
          ((contDiff_coord 1).continuous.comp hv)))
        refine Continuous.inv₀ ?_ fun p => ?_
        · exact (continuous_const.sub (hv.norm.pow 2)).sqrt
        · exact (Real.sqrt_pos.2 (by nlinarith [hr p, norm_nonneg p.1.val])).ne' }
  exact Topology.IsEmbedding.subtypeVal.comp e.isEmbedding

theorem range_equatorDisc :
    range equatorDisc = {p | ‖p.val‖ < 1 ∧ p.val 2 = 0} := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨norm_equatorPoint_lt z, by simp [equatorDisc, equatorPoint]⟩
  · rintro ⟨hp, h2⟩
    refine ⟨equatorInv p, ClosedBall.ext ?_⟩
    have hs : 0 < 1 - ‖p.val‖ ^ 2 := by nlinarith [norm_nonneg p.val]
    have hn : ‖p.val‖ ^ 2 = p.val 0 ^ 2 + p.val 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [h2]
    have hsq := Real.sq_sqrt hs.le
    have e : 1 + ((equatorInv p).re ^ 2 + (equatorInv p).im ^ 2) = (1 - ‖p.val‖ ^ 2)⁻¹ := by
      simp only [equatorInv, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero, mul_pow, inv_pow, hsq]
      field_simp
      linarith
    show equatorPoint _ = _
    have hne := (Real.sqrt_pos.2 hs).ne'
    rw [equatorPoint, e, Real.sqrt_inv, inv_inv]
    ext i
    fin_cases i <;> simp [equatorInv, h2, hne]

/-- The velocity of a horizontal or vertical line through `z` in the disc, for `v = 1` or
`v = i`, is given by the derivative of the formula. -/
theorem fderiv_equatorPoint (z v : ℂ) :
    fderiv ℝ equatorPoint z v =
      (Real.sqrt (1 + (z.re ^ 2 + z.im ^ 2)))⁻¹ • !₂[v.re, v.im, 0] +
        (-((z.re * v.re + z.im * v.im) /
          (Real.sqrt (1 + (z.re ^ 2 + z.im ^ 2))) ^ 3)) • !₂[z.re, z.im, 0] := by
  have hline : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h := ((contDiff_equatorPoint.differentiable (by simp)) z).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp)
  refine h.unique ?_
  have hre : HasDerivAt (fun s : ℝ => z.re + s * v.re) v.re 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.re).const_add z.re
  have him : HasDerivAt (fun s : ℝ => z.im + s * v.im) v.im 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.im).const_add z.im
  have hq := ((hre.pow 2).add (him.pow 2)).const_add 1
  have hpos : (0 : ℝ) < 1 + (z.re ^ 2 + z.im ^ 2) := by positivity
  have hs := hq.sqrt (by simpa using hpos.ne')
  have hi := hs.inv (by simpa using (Real.sqrt_pos.2 hpos).ne')
  have hvec : HasDerivAt (fun s : ℝ => (!₂[z.re + s * v.re, z.im + s * v.im, 0] :
      EuclideanSpace ℝ (Fin 3))) !₂[v.re, v.im, 0] 0 := by
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (hasDerivAt_pi.2 fun i => ?_)
    fin_cases i
    exacts [hre, him, hasDerivAt_const _ _]
  refine ((hi.smul hvec).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_)
  · simp only [Pi.inv_apply, Pi.add_apply, Pi.pow_apply, zero_mul, add_zero]
    congr 2
    field_simp
    ring
  · simp [equatorPoint]

/-- The field and the two coordinate velocities of the disc have a positive determinant. -/
theorem det_equatorFrame_pos (z : ℂ) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![ambientFlow (equatorPoint z), fderiv ℝ equatorPoint z 1,
        fderiv ℝ equatorPoint z Complex.I] := by
  have hpos : (0 : ℝ) < 1 + (z.re ^ 2 + z.im ^ 2) := by positivity
  have hs := Real.sqrt_pos.2 hpos
  have h2 := Real.sq_sqrt hpos.le
  set s := Real.sqrt (1 + (z.re ^ 2 + z.im ^ 2)) with hsd
  have hw : ambientFlow (equatorPoint z) = !₂[0, 0, 1] := by
    simp [ambientFlow, equatorPoint]
  rw [hw, fderiv_equatorPoint, fderiv_equatorPoint, Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, ← hsd]
  have key : (0 : ℝ) < 1 / s ^ 4 := by positivity
  have e : 1 / s ^ 4 = s⁻¹ * s⁻¹ - s⁻¹ * ((z.re ^ 2 + z.im ^ 2) / s ^ 3) := by
    field_simp
    nlinarith [h2]
  linear_combination key + e

end Sutured.Test
