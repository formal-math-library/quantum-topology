/-
Tests of the projectors on the points of projective space.
-/
import Canon.Lemmas.Links2.ProjectiveSpace.Projector
import Canon.Published2.ProjectiveSpace.Projector
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Tests of the projectors on the points of projective space

The matrix is that of the orthogonal projection on the line, different points have different
matrices, and the image consists of the Hermitian idempotents of trace one.
-/

namespace Published2.ProjectiveSpaceProjectorSanity

open Matrix ProjectiveSpace
open scoped LinearAlgebra.Projectivization ComplexOrder

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- The projection fixes the vectors of the line. -/
theorem projector_mulVec_self (v : ι → 𝕜) (hv : v ≠ 0) : projector (.mk 𝕜 v hv) *ᵥ v = v :=
  projector_mk_mulVec_self v hv

/-- The matrix is that of the orthogonal projection on the line. -/
theorem toEuclideanLin_projector [DecidableEq ι] (v : ι → 𝕜) (hv : v ≠ 0)
    (w : EuclideanSpace 𝕜 ι) : toEuclideanLin (projector (.mk 𝕜 v hv)) w =
      (𝕜 ∙ (WithLp.toLp 2 v : EuclideanSpace 𝕜 ι)).starProjection w := by
  rw [Submodule.starProjection_singleton, EuclideanSpace.inner_eq_star_dotProduct]
  refine (congrArg (WithLp.toLp 2) (projector_mk_mulVec v hv w)).trans ?_
  have h : ((‖(WithLp.toLp 2 v : EuclideanSpace 𝕜 ι)‖ ^ 2 : ℝ) : 𝕜) = star v ⬝ᵥ v := by
    rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜),
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [h, dotProduct_comm]
  rfl

/-- The matrix has trace one. -/
theorem trace_projector (p : ℙ 𝕜 (ι → 𝕜)) : (projector p).trace = 1 := by
  induction p with | h v hv
  have h : projector (.mk 𝕜 v hv) = (star v ⬝ᵥ v)⁻¹ • vecMulVec v (star v) := rfl
  rw [h, trace_smul, trace_vecMulVec, dotProduct_comm v, smul_eq_mul,
    inv_mul_cancel₀ (dotProduct_star_self_eq_zero.not.2 hv)]

/-- Different points have different matrices. -/
theorem injective_projector : Function.Injective (projector (𝕜 := 𝕜) (ι := ι)) := by
  intro p q h
  induction p with | h v hv
  induction q with | h w hw
  refine (Projectivization.mk_eq_mk_iff' ..).2 ⟨(star w ⬝ᵥ v) / (star w ⬝ᵥ w), ?_⟩
  rw [← projector_mk_mulVec w hw v, ← h, projector_mk_mulVec_self]

/-- The matrices of the points are the Hermitian idempotents of trace one. -/
theorem range_projector : Set.range (projector (𝕜 := 𝕜) (ι := ι)) =
    {A | A.IsHermitian ∧ A * A = A ∧ A.trace = 1} := by
  classical
  ext A
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨?_, projector_mul_self p, trace_projector p⟩
    induction p with | h v hv
    have h : projector (.mk 𝕜 v hv) = (star v ⬝ᵥ v)⁻¹ • vecMulVec v (star v) := rfl
    rw [IsHermitian, h, conjTranspose_smul, conjTranspose_vecMulVec, star_star, star_inv₀,
      ← star_dotProduct]
  · rintro ⟨h1, h2, h3⟩
    have hp : IsIdempotentElem (toLin' A) := (toLin'_mul A A).symm.trans (congrArg toLin' h2)
    have hr : Module.finrank 𝕜 (LinearMap.range (toLin' A)) = 1 := by
      have h := (LinearMap.IsIdempotentElem.isProj_range _ hp).trace
      rw [Matrix.trace_toLin'_eq, h3] at h
      exact_mod_cast h.symm
    obtain ⟨⟨v, x, hx⟩, hv, hs⟩ := finrank_eq_one_iff'.1 hr
    have hv' : v ≠ 0 := fun h => hv (Subtype.ext h)
    refine ⟨.mk 𝕜 v hv', Matrix.ext_of_mulVec_single fun i => ?_⟩
    obtain ⟨c, hc⟩ := hs ⟨toLin' A (Pi.single i 1), _, rfl⟩
    have hc' : c • v = A *ᵥ Pi.single i 1 := congrArg Subtype.val hc
    have hAv : A *ᵥ v = v := by
      rw [← hx, toLin'_apply, mulVec_mulVec, h2]
    have h : star v ⬝ᵥ Pi.single i 1 = c * (star v ⬝ᵥ v) := by
      rw [← smul_eq_mul, ← dotProduct_smul, hc', dotProduct_mulVec, ← h1, ← star_mulVec, hAv]
    rw [projector_mk_mulVec, h,
      mul_div_cancel_right₀ _ (dotProduct_star_self_eq_zero.not.2 hv'), hc']

end Published2.ProjectiveSpaceProjectorSanity
