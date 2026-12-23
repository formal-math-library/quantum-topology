import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Algebra.Polynomial.Roots

/-!
# The covering given by the roots of a family of cubics

Off the cuspidal curve `z³ = w²` the cubic `X³ - 3zX + 2w` has three simple roots, which form a
covering of degree three.
-/

noncomputable section

open Topology Set Filter

namespace Canon

/-- The map that sends a root `x` and the parameter `z` to the parameters `(z, w)` of the cubic
`X³ - 3zX + 2w` which has `x` as a root. -/
def cubicMap (e : ℂ × ℂ) : ℂ × ℂ := (e.2, (3 * e.2 * e.1 - e.1 ^ 3) / 2)

/-- The cuspidal curve, where the cubic has a multiple root. -/
def cuspCurve : Set (ℂ × ℂ) := range fun x : ℂ => (x ^ 2, x ^ 3)

lemma continuous_cubicMap : Continuous cubicMap := by
  unfold cubicMap; fun_prop

lemma snd_ne_sq_of_notMem {e : ℂ × ℂ} (he : cubicMap e ∉ cuspCurve) : e.2 ≠ e.1 ^ 2 := by
  intro h
  refine he ⟨e.1, ?_⟩
  simp only [cubicMap, h, Prod.mk.injEq, true_and]
  ring

/-- The derivative of `cubicMap` where the root is simple. -/
def cubicDeriv (e : ℂ × ℂ) (h : e.2 ≠ e.1 ^ 2) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (v.2, 3 / 2 * (e.2 - e.1 ^ 2) * v.1 + 3 / 2 * e.1 * v.2)
      map_add' := fun u v => by simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; ring_nf
      map_smul' := fun c v => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, Prod.smul_mk]
        ring_nf
      invFun := fun v => ((v.2 - 3 / 2 * e.1 * v.1) / (3 / 2 * (e.2 - e.1 ^ 2)), v.1)
      left_inv := fun v => by
        have := sub_ne_zero.2 h
        refine Prod.ext ?_ rfl
        simp only [add_sub_cancel_right]
        field_simp
      right_inv := fun v => by
        have := sub_ne_zero.2 h
        refine Prod.ext rfl ?_
        simp only
        field_simp
        ring }

lemma hasStrictFDerivAt_cubicMap (e : ℂ × ℂ) (h : e.2 ≠ e.1 ^ 2) :
    HasStrictFDerivAt cubicMap (cubicDeriv e h : ℂ × ℂ →L[ℂ] ℂ × ℂ) e := by
  have h₁ : HasStrictFDerivAt (Prod.fst : ℂ × ℂ → ℂ) (ContinuousLinearMap.fst ℂ ℂ ℂ) e :=
    hasStrictFDerivAt_fst
  have h₂ : HasStrictFDerivAt (Prod.snd : ℂ × ℂ → ℂ) (ContinuousLinearMap.snd ℂ ℂ ℂ) e :=
    hasStrictFDerivAt_snd
  have hd := h₂.prodMk ((((h₂.const_mul (3 : ℂ)).mul h₁).sub (h₁.pow 3)).mul_const (2 : ℂ)⁻¹)
  refine (hd.congr_fderiv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun v => ?_)
  · ext <;> simp [cubicDeriv] <;> ring
  · simp [cubicMap, div_eq_mul_inv]

lemma isLocalHomeomorphOn_cubicMap :
    IsLocalHomeomorphOn cubicMap (cubicMap ⁻¹' cuspCurveᶜ) := fun e he =>
  ⟨(hasStrictFDerivAt_cubicMap e (snd_ne_sq_of_notMem he)).toOpenPartialHomeomorph cubicMap,
    HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _, rfl⟩

lemma norm_root_le (e : ℂ × ℂ) : ‖e.1‖ ≤ 1 + 3 * ‖(cubicMap e).1‖ + 2 * ‖(cubicMap e).2‖ := by
  have hx : e.1 ^ 3 = 3 * e.2 * e.1 - 2 * (cubicMap e).2 := by simp [cubicMap]; ring
  have h : ‖e.1‖ ^ 3 ≤ 3 * ‖e.2‖ * ‖e.1‖ + 2 * ‖(cubicMap e).2‖ := by
    rw [← norm_pow, hx]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    simp
  show ‖e.1‖ ≤ 1 + 3 * ‖e.2‖ + 2 * ‖(cubicMap e).2‖
  have hz := norm_nonneg e.2
  have hw := norm_nonneg (cubicMap e).2
  rcases le_or_gt ‖e.1‖ 1 with h1 | h1
  · linarith
  · have h2 : ‖e.1‖ ^ 2 ≤ 3 * ‖e.2‖ + 2 * ‖(cubicMap e).2‖ := by
      by_contra hc
      nlinarith
    nlinarith

lemma isClosedMap_cubicMap : IsClosedMap cubicMap := by
  refine (isProperMap_iff_isCompact_preimage.2 ⟨continuous_cubicMap, fun {C} hC => ?_⟩).isClosedMap
  refine Metric.isCompact_of_isClosed_isBounded (hC.isClosed.preimage continuous_cubicMap) ?_
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.2 ⟨1 + 5 * R, fun e he => ?_⟩
  have h := hR _ he
  have h1 := norm_root_le e
  have hz : ‖e.2‖ ≤ ‖cubicMap e‖ := norm_fst_le (cubicMap e)
  have hw : ‖(cubicMap e).2‖ ≤ ‖cubicMap e‖ := norm_snd_le _
  have h0 := norm_nonneg (cubicMap e)
  exact norm_prod_le_iff.2 ⟨by linarith [show ‖(cubicMap e).1‖ = ‖e.2‖ from rfl], by linarith⟩

lemma finite_preimage_cubicMap (y : ℂ × ℂ) : (cubicMap ⁻¹' {y}).Finite := by
  open Polynomial in
  have hp : (X ^ 3 - C (3 * y.1) * X + C (2 * y.2) : ℂ[X]) ≠ 0 := fun h => by
    have := congrArg (fun p : ℂ[X] => p.coeff 3) h
    simp at this
  refine ((Polynomial.finite_setOfPred_isRoot hp).image fun x => (x, y.1)).subset fun e he => ?_
  simp only [mem_preimage, mem_singleton_iff] at he
  refine ⟨e.1, ?_, ?_⟩
  · subst he
    simp [cubicMap, Polynomial.IsRoot]
    ring
  · subst he
    rfl

theorem isCoveringMapOn_cubicMap : IsCoveringMapOn cubicMap cuspCurveᶜ :=
  isClosedMap_cubicMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => finite_preimage_cubicMap y) isLocalHomeomorphOn_cubicMap

end Canon
