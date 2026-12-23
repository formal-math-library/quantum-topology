import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Skein.FramedLink
import Canon.Other.Proofs.TQFT.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The circle over a point

In the product of a manifold with the circle the circle over a point, framed by a constant
non-zero vector of the manifold at that point, is a framed knot.

## Main definitions

* `Canon.FramedLink.verticalCircle`

## Main results

* `Canon.FramedLink.isFramedLinkBand_verticalCircle`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Canon.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The circle over a point, framed by a constant vector across it, is a framed link. -/
theorem isFramedLinkBand_verticalCircle (x : M) {v : E} (hv : v ≠ 0) :
    IsFramedLinkBand fun (_ : Fin 1) (t : ℝ) =>
      (⟨(x, Circle.exp (2 * π * t)), (v, (0 : EuclideanSpace ℝ (Fin 1)))⟩ :
        TangentBundle (I.prod (𝓡 1)) (M × Circle)) := by
  have hexp : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun t : ℝ => Circle.exp (2 * π * t) :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  refine ⟨fun _ => contMDiff_equivTangentBundleProd_symm.comp
      ((contMDiff_const (c := (⟨x, v⟩ : TangentBundle I M))).prodMk
        ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 1) : Circle → Type _)).comp hexp)),
    fun _ t => ?_, fun i j s t h => ?_, fun _ t => ?_⟩
  · exact congrArg (fun z : Circle => (⟨(x, z), (v, (0 : EuclideanSpace ℝ (Fin 1)))⟩ :
      TangentBundle (I.prod (𝓡 1)) (M × Circle)))
      (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩)
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    exact ⟨Subsingleton.elim i j, -m, by push_cast; nlinarith [Real.two_pi_pos]⟩
  · set w := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun u : ℝ => Circle.exp (2 * π * u)) t (1 : ℝ) with hw
    have hw0 : w ≠ 0 := fun h0 => by
      have hs : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => 2 * π * u) t
          (ContinuousLinearMap.toSpanSingleton ℝ (2 * π)) :=
        HasFDerivAt.hasMFDerivAt (((hasDerivAt_id t).const_mul (2 * π)).hasFDerivAt.congr_fderiv
          (ContinuousLinearMap.ext fun y => by simp; rfl))
      have h := ((contMDiff_circleExp (m := 1)) (2 * π * t)).mdifferentiableAt one_ne_zero
        |>.hasMFDerivAt.comp t hs
      rw [hw, show (fun u : ℝ => Circle.exp (2 * π * u)) = Circle.exp ∘ fun u : ℝ => 2 * π * u from
        rfl, h.mfderiv] at h0
      have h1 : differential 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (2 * π * t) (2 * π : ℝ) = 0 := by
        refine Eq.trans ?_ h0
        show _ = mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (2 * π * t)
          (ContinuousLinearMap.toSpanSingleton ℝ (2 * π) 1)
        rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
        rfl
      rw [TQFT.differential_circleExp] at h1
      exact Real.two_pi_pos.ne' (TQFT.circleVelocity_injective _ (h1.trans (map_zero _).symm))
    have hv' : curveVelocity (I.prod (𝓡 1)) (fun u => (x, Circle.exp (2 * π * u))) t =
        (((0 : E), w) : E × EuclideanSpace ℝ (Fin 1)) := by
      show mfderiv 𝓘(ℝ, ℝ) (I.prod (𝓡 1)) (fun u => (x, Circle.exp (2 * π * u))) t (1 : ℝ) = _
      rw [mfderiv_prodMk mdifferentiableAt_const (hexp.mdifferentiableAt (by simp)),
        mfderiv_const]
      rfl
    rw [hv']
    show LinearIndependent ℝ (M := E × EuclideanSpace ℝ (Fin 1))
      ![((0 : E), w), ((v, 0) : E × EuclideanSpace ℝ (Fin 1))]
    rw [LinearIndependent.pair_iff]
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.smul_fst, smul_zero, zero_add, Prod.fst_zero] at h1
    simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, Prod.snd_zero] at h2
    exact ⟨(smul_eq_zero.1 h2).resolve_right hw0, (smul_eq_zero.1 h1).resolve_right hv⟩

/-- The circle over a point, framed by a constant vector across it. -/
def verticalCircle (x : M) {v : E} (hv : v ≠ 0) : FramedLink (I.prod (𝓡 1)) (M × Circle) :=
  ⟨1, _, isFramedLinkBand_verticalCircle x hv⟩

end Canon.FramedLink

end
