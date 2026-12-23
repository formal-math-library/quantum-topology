import Canon.TangleGeneral.Higher.Proofs.Members.Basis
import Mathlib.Topology.Path

/-!
# Members in a reversed basis of a plane

The frame of the plane leaves the horizontal hyperplane, so it turns into the frame with one
vector reversed: on the way that vector gets a component along the last coordinate.  So a member
is read, at a parameter, in every basis of its plane.

## Main results

* `TangleGeneral.Higher.Member.exists_basis_of_det_ne_zero`: members in every basis exist.
-/

open HigherBord Function
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher.Member

variable {k n l : ℕ}

/-- The frames from a horizontal frame to it with the first vector reversed, which gets a
component along the last coordinate on the way. -/
def reversal (D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) (t : ℝ) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  ((horizontalIncl k n).comp D).comp (ContinuousLinearMap.id ℝ _ -
      (2 * t) • (ContinuousLinearMap.proj 0).smulRight (Pi.single 0 1)) +
    (t * (1 - t)) • (ContinuousLinearMap.proj 0).smulRight (lastUnit k n)

/-- They are frames. -/
theorem injective_reversal {D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} (hD : Injective D)
    (t : ℝ) : Injective (reversal D t) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have h₁ : v - (2 * t * v 0) • Pi.single 0 1 = 0 := (injective_iff_map_eq_zero D).1 hD _ (by
    simpa [reversal, smul_smul] using congrArg (horizontal k n) hv)
  have h₂ : t * (1 - t) * v 0 = 0 := by
    have := congrFun hv (Fin.last (k + n))
    simpa [reversal, horizontalIncl, lastUnit, mul_assoc] using this
  have h₀ : v 0 - 2 * t * v 0 = 0 := by simpa using congrFun h₁ 0
  have hv0 : v 0 = 0 := by
    rcases mul_eq_zero.1 (show (1 - 2 * t) * v 0 = 0 by linarith) with h | h
    · obtain rfl : t = 1 / 2 := by linarith
      linarith
    · exact h
  simpa [hv0] using h₁

/-- **At a parameter a member is read in every basis**, with the constant plane there and any
height which corresponds at that parameter. -/
theorem exists_basis_of_det_ne_zero (M : Member k n l) (s : ExtSimplex l)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hA : A.det ≠ 0)
    (height : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ) (hheight : ContDiff ℝ ∞ height)
    (hh : ∀ τ, M.height (A.toLin' τ, s.1) = height (τ, s.1)) :
    ∃ M' : Member k n l, M'.height = height ∧
      (∀ σ τ, M'.dir σ τ = M.dir s.1 (A.toLin' τ)) ∧
      ∀ τ, M.sheet.path (A.toLin' τ, s.1) = M'.sheet.path (τ, s.1) := by
  rcases hA.lt_or_gt with hneg | hpos
  swap; · exact M.exists_basis s A hpos height hheight hh
  let F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.diagonal (Function.update (1 : Fin (n + 1) → ℝ) 0 (-1))
  have hdet : 0 < (A * F).det := by
    simpa [F, Matrix.det_diagonal, Finset.prod_update_of_mem] using hneg
  obtain ⟨M₀, -, hdir, -⟩ := M.exists_basis s (A * F) hdet
    (fun q ↦ height (F.toLin' q.1, q.2))
    (hheight.comp ((F.toLin'.toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk
      contDiff_snd)) fun τ ↦ by rw [Matrix.toLin'_mul, LinearMap.comp_apply, hh]
  let D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
    (M.dir s.1).comp A.toLin'.toContinuousLinearMap
  have hD : Injective D := ((LeftInverse.injective (M.along_dir s))).comp
    (Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 hA.isUnit))
  have hP : Continuous (reversal D) :=
    (continuous_const.clm_comp (continuous_const.sub (by fun_prop))).add (by fun_prop)
  have hP1 : reversal D 1 = M₀.turn (s, 0) := by
    rw [M₀.turn_zero]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have e : F.mulVec v = v - ((2 : ℝ) * v 0) • Pi.single 0 1 := by
      funext i
      rcases eq_or_ne i 0 with rfl | hi
      · simp [F, Matrix.mulVec_diagonal]
        ring
      · simp [F, Matrix.mulVec_diagonal, hi]
    simp [reversal, D, hdir, e, smul_smul, Matrix.mulVec_sub, Matrix.mulVec_smul]
  let p : Path (reversal D 0) (M₀.turn (s, 0)) :=
    ⟨⟨fun t ↦ reversal D t, hP.comp continuous_subtype_val⟩, rfl, hP1⟩
  let p₀ : Path (M₀.turn (s, 0)) (lastFrame k n) :=
    ⟨⟨fun t ↦ M₀.turn (s, t), M₀.continuous_turn.comp (continuous_const.prodMk continuous_id)⟩,
      rfl, M₀.turn_one s⟩
  let turn : C(ExtSimplex l × unitInterval,
      (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :=
    ⟨fun q ↦ p.trans p₀ q.2, (p.trans p₀).continuous.comp continuous_snd⟩
  have hinj : ∀ q, Injective (turn q) := fun q ↦ by
    show Injective (p.trans p₀ q.2)
    rw [Path.trans_apply]
    split_ifs
    · exact injective_reversal hD _
    · exact M₀.injective_turn _
  refine ⟨ofFrame (fun _ ↦ D) contDiff_const height hheight turn hinj (fun _ ↦ ?_)
    (fun _ ↦ (p.trans p₀).target), rfl, fun _ _ ↦ rfl, fun τ ↦ ?_⟩
  · refine (p.trans p₀).source.trans (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [reversal]
  · show horizontalIncl k n (M.dir s.1 (A.toLin' τ)) +
        M.height (A.toLin' τ, s.1) • lastUnit k n =
      horizontalIncl k n (M.dir s.1 (A.toLin' τ)) + height (τ, s.1) • lastUnit k n
    rw [hh]

end TangleGeneral.Higher.Member
