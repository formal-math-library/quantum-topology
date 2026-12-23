import Canon.Lemmas.CobordismGeneral.Sites.AxisFunction
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightProfile
import Canon.TangleGeneral.Higher.Proofs.Birth.Straight

/-!
# Straight heights are axis functions in adapted coordinates

In coordinates whose axis is that of an aligned birth form, with the earlier ones in the span of
the rows and the later ones killed by a slope which allows the form, and with the row of the
profile reading the axis alone, a straight height is a function with a fold along the axis.  So the
straight moves of forms, axes and profiles keep birth charts, with all that follows for their
critical points, their data and their boxes.

## Main results

* `TangleGeneral.Higher.fderiv_straightHeight_comp`: the differentials in coordinates.
* `TangleGeneral.Higher.IsAlignedBirthForm.isAxisFunction_straightHeight`: the fold.
* `TangleGeneral.Higher.contDiff_straightHeight_family`: joint smoothness in parameters.
-/

open Matrix Set CobordismGeneral
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {d j N : ℕ}

/-- The first two differentials of a straight height in linear coordinates. -/
theorem fderiv_straightHeight_comp {μ : ℝ → ℝ} {r : Fin d → ℝ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hμ : ContDiff ℝ 3 μ) (hH : Hᵀ = H) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] (Fin d → ℝ)) (x u w : E) :
    fderiv ℝ (fun x ↦ straightHeight μ r H (T x)) x u =
        deriv μ (r ⬝ᵥ T x) * (r ⬝ᵥ T u) + T u ⬝ᵥ H *ᵥ T x ∧
      fderiv ℝ (fderiv ℝ fun x ↦ straightHeight μ r H (T x)) x u w =
        deriv (deriv μ) (r ⬝ᵥ T x) * (r ⬝ᵥ T u) * (r ⬝ᵥ T w) + T u ⬝ᵥ H *ᵥ T w := by
  have hsm : ContDiff ℝ 3 (straightHeight μ r H) := contDiff_straightHeight hμ
  have h₁ : ∀ x, fderiv ℝ (fun x ↦ straightHeight μ r H (T x)) x =
      (fderiv ℝ (straightHeight μ r H) (T x)).comp T := fun x ↦ by
    have h := fderiv_comp x (hsm.differentiable (by simp) (T x)) T.differentiableAt
    rwa [T.fderiv] at h
  refine ⟨by rw [h₁, ContinuousLinearMap.comp_apply, fderiv_straightHeight hμ hH], ?_⟩
  have hd : Differentiable ℝ (fderiv ℝ (straightHeight μ r H)) :=
    (hsm.fderiv_right (m := 2) (by norm_num)).differentiable two_ne_zero
  have hh : HasFDerivAt (fun y ↦ (fderiv ℝ (straightHeight μ r H) (T y)).comp T) _ x :=
    ((hd (T x)).hasFDerivAt.comp x T.hasFDerivAt).clm_comp (hasFDerivAt_const T x)
  rw [funext h₁, hh.fderiv, ← fderiv_fderiv_straightHeight hμ hH]
  simp

/-- **A straight height in adapted coordinates has a fold along the axis.** -/
theorem IsAlignedBirthForm.isAxisFunction_straightHeight {B R : Matrix (Fin j) (Fin d) ℝ}
    {v : Fin d → ℝ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsAlignedBirthForm B v H)
    (hS : IsSlopeForm R B H) (hv : rowProjection B *ᵥ v = v)
    {μ : ℝ → ℝ} {x₀ : ℝ} (hμ : IsInflectedProfile μ x₀) {p : Fin N}
    {T : (Fin N → ℝ) →L[ℝ] (Fin d → ℝ)} (hT : Function.Injective T)
    (hTp : T (Pi.single p 1) = v)
    (hlow : ∀ w, (∀ i, p ≤ i → w i = 0) → rowProjection B *ᵥ T w = T w)
    (hhigh : ∀ w, (∀ i, i ≤ p → w i = 0) → R *ᵥ T w = 0) {r : Fin d → ℝ}
    (hr : ∀ w, w p = 0 → r ⬝ᵥ T w = 0) (hrv : 0 < r ⬝ᵥ v) :
    IsAxisFunction (fun x ↦ straightHeight μ r H (T x)) p := by
  have hsq : ∀ x w, w p = 0 →
      fderiv ℝ (fderiv ℝ fun x ↦ straightHeight μ r H (T x)) x w w = T w ⬝ᵥ H *ᵥ T w :=
    fun x w hw ↦ by
      rw [(fderiv_straightHeight_comp hμ.contDiff hH.symm T x w w).2, hr w hw]
      ring
  have hv0 : v ≠ 0 := fun e ↦ by simp [e] at hrv
  refine ⟨fun x w hw hz ↦ ?_, fun x w hw hz ↦ ?_, fun X w hw ↦ ?_, fun X ↦ ?_⟩
  · rw [hsq x w (hz p le_rfl)]
    set u := T w
    set a := (u ⬝ᵥ v) / (v ⬝ᵥ v)
    have hfix : Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ (u - a • v))) = u - a • v := by
      rw [mulVec_mulVec, mulVec_mulVec, ← rowProjection, mulVec_sub, mulVec_smul, hlow w hz, hv]
    have hm : u - a • v ≠ 0 := fun e ↦ hw <| by
      have hwa : w = a • Pi.single p (1 : ℝ) := hT (by rw [map_smul, hTp]; exact sub_eq_zero.1 e)
      have ha : a = 0 := by simpa [hz p le_rfl] using (congrFun hwa p).symm
      rw [hwa, ha, zero_smul]
    have hlt := hH.neg ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ (u - a • v))) (by rwa [hfix]) (by
      rw [hfix, sub_dotProduct, smul_dotProduct, smul_eq_mul,
        div_mul_cancel₀ _ (dotProduct_self_pos hv0).ne', sub_self])
    rw [hfix, mulVec_sub, mulVec_smul, hH.kernel, smul_zero, sub_zero, sub_dotProduct,
      smul_dotProduct, dotProduct_mulVec v, ← mulVec_transpose, hH.symm, hH.kernel,
      zero_dotProduct, smul_zero, sub_zero] at hlt
    exact hlt
  · rw [hsq x w (hz p le_rfl)]
    by_contra hle
    have := hS (T w) ((map_ne_zero_iff T hT).2 hw) (not_lt.1 hle)
    simp [hhigh w hz] at this
  · rw [(fderiv_straightHeight_comp hμ.contDiff hH.symm T _ w w).1, hr w hw,
      single_eq_smul, map_smul, hTp, mulVec_smul, hH.kernel]
    simp
  · have e : axisRestriction (fun x ↦ straightHeight μ r H (T x)) p =
        fun Y ↦ μ (r ⬝ᵥ v * Y) := funext fun Y ↦ by
      simp only [axisRestriction, single_eq_smul p Y, map_smul, hTp, straightHeight,
        mulVec_smul, hH.kernel, dotProduct_smul, dotProduct_zero, smul_zero, smul_eq_mul, mul_zero,
        add_zero, mul_comm Y]
    rw [e, iteratedDeriv_comp_const_mul hμ.contDiff]
    exact mul_pos (pow_pos hrv 3) (hμ.third _)

/-- **Straight heights vary smoothly** with profiles, rows, forms and coordinates. -/
theorem contDiff_straightHeight_family {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {μ : ℝ × P → ℝ} {r : P → Fin d → ℝ}
    {H : P → Matrix (Fin d) (Fin d) ℝ} {T : P → E →L[ℝ] (Fin d → ℝ)} (hμ : ContDiff ℝ ∞ μ)
    (hr : ContDiff ℝ ∞ r) (hH : ∀ a b, ContDiff ℝ ∞ fun s ↦ H s a b) (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ fun q : E × P ↦
      straightHeight (fun X ↦ μ (X, q.2)) (r q.2) (H q.2) (T q.2 q.1) := by
  have hu : ∀ a, ContDiff ℝ ∞ fun q : E × P ↦ T q.2 q.1 a := fun a ↦
    (contDiff_apply ℝ ℝ a).comp ((hT.comp contDiff_snd).clm_apply contDiff_fst)
  simp only [straightHeight, dotProduct, mulVec]
  refine (hμ.comp (ContDiff.prodMk ?_ contDiff_snd)).add (contDiff_const.mul ?_)
  · exact ContDiff.sum fun a _ ↦
      (((contDiff_apply ℝ ℝ a).comp (hr.comp contDiff_snd))).mul (hu a)
  · exact ContDiff.sum fun a _ ↦ (hu a).mul
      (ContDiff.sum fun b _ ↦ ((hH a b).comp contDiff_snd).mul (hu b))

end TangleGeneral.Higher
