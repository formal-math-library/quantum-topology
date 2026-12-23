import Canon.Other.Proofs.Skein.FramedLink
import Canon.Other.Proofs.Lemmas.Skein.Heights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# A horizontal circle in the thickened plane

The unit circle of the plane at a given height of `ℝ² × (0, 1)`, framed vertically, as a framed
knot. It is the smallest example of a link in a thickening.
-/

noncomputable section

open scoped Manifold ContDiff
open Real

namespace Canon.Skein.PlanarCircle

/-- The model with corners of the thickened plane. -/
abbrev planeModel := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)
/-- The thickened plane. -/
abbrev Space := (ℝ × ℝ) × openUnitInterval

/-- The unit circle of the plane, with period one. -/
def circleCurve (t : ℝ) : ℝ × ℝ := (cos (2 * π * t), sin (2 * π * t))

/-- The horizontal unit circle at height `h`, framed vertically. -/
def circleBand (h : openUnitInterval) (t : ℝ) : TangentBundle planeModel Space :=
  (equivTangentBundleProd 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 𝓘(ℝ) openUnitInterval).symm
    (⟨circleCurve t, 0⟩, ⟨h, (1 : ℝ)⟩)

lemma contDiff_circleCurve : ContDiff ℝ ∞ circleCurve := by
  unfold circleCurve; fun_prop

lemma hasDerivAt_circleCurve (t : ℝ) : HasDerivAt circleCurve
    (-sin (2 * π * t) * (2 * π), cos (2 * π * t) * (2 * π)) t := by
  have h : HasDerivAt (fun x => 2 * π * x) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact h.cos.prodMk h.sin

lemma isFramedLinkBand_circle (h : openUnitInterval) :
    IsFramedLinkBand (n := 1) fun _ => circleBand h := by
  refine ⟨fun _ => contMDiff_equivTangentBundleProd_symm.comp
    (((Bundle.contMDiff_zeroSection ℝ _).comp contDiff_circleCurve.contMDiff).prodMk
      contMDiff_const), fun _ t => ?_, fun i j s t hst => ⟨Subsingleton.elim i j, ?_⟩,
        fun _ t => ?_⟩
  · have : circleCurve (t + 1) = circleCurve t := by simp [circleCurve, mul_add]
    exact congrArg (fun x => (equivTangentBundleProd 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 𝓘(ℝ) openUnitInterval).symm
      (⟨x, 0⟩, ⟨h, (1 : ℝ)⟩)) this
  · have h₂ : circleCurve s = circleCurve t := congrArg Prod.fst hst
    simp only [circleCurve, Prod.mk.injEq] at h₂
    obtain ⟨k, hk⟩ := (Real.Angle.angle_eq_iff_two_pi_dvd_sub (ψ := 2 * π * s) (θ := 2 * π * t)).1
      (Real.Angle.cos_sin_inj h₂.1.symm h₂.2.symm)
    exact ⟨k, mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (by linarith)⟩
  · have hd := (hasDerivAt_circleCurve t).hasFDerivAt.hasMFDerivAt
    have hv : curveVelocity planeModel (fun u => (circleBand h u).proj) t =
        ((-sin (2 * π * t) * (2 * π), cos (2 * π * t) * (2 * π)), (0 : ℝ)) := by
      show mfderiv 𝓘(ℝ) planeModel (fun u => (circleCurve u, h)) t (1 : ℝ) = _
      rw [(hd.prodMk (hasMFDerivAt_const h t)).mfderiv]
      exact Prod.ext (one_smul ℝ _) rfl
    rw [hv]
    show LinearIndependent ℝ (M := (ℝ × ℝ) × ℝ)
      ![((-sin (2 * π * t) * (2 * π), cos (2 * π * t) * (2 * π)), (0 : ℝ)), ((0, 0), 1)]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    simp [Prod.ext_iff, Real.pi_ne_zero] at hab
    refine ⟨?_, hab.2⟩
    by_contra ha
    have := sin_sq_add_cos_sq (2 * π * t)
    simp_all

/-- The horizontal circle at height `h` as a knot. -/
def circleKnot (h : openUnitInterval) : FramedLink planeModel Space :=
  ⟨1, fun _ => circleBand h, isFramedLinkBand_circle h⟩

/-- The middle height. -/
def half : openUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The height one quarter. -/
def quarter : openUnitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

/-- The horizontal circle with the opposite framing. -/
def downBand (t : ℝ) : TangentBundle planeModel Space :=
  (equivTangentBundleProd 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 𝓘(ℝ) openUnitInterval).symm
    (⟨circleCurve t, 0⟩, ⟨half, (-1 : ℝ)⟩)

/-- The downward framed circle is a framed knot. -/
def downKnot : FramedLink planeModel Space :=
  ⟨1, fun _ => downBand,
    ⟨fun _ => contMDiff_equivTangentBundleProd_symm.comp
      (((Bundle.contMDiff_zeroSection ℝ _).comp contDiff_circleCurve.contMDiff).prodMk
        contMDiff_const),
     fun _ t => congrArg (fun x => (equivTangentBundleProd 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 𝓘(ℝ)
        openUnitInterval).symm (⟨x, 0⟩, ⟨half, (-1 : ℝ)⟩))
          (congrArg Prod.fst (congrArg Bundle.TotalSpace.proj
            ((isFramedLinkBand_circle half).periodic 0 t))),
     (isFramedLinkBand_circle half).injective,
     fun i t => by
      have h := LinearIndependent.pair_iff.1 ((isFramedLinkBand_circle half).independent i t)
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      obtain ⟨ha, hb⟩ := h a (-b) (by
        refine Eq.trans ?_ hab
        refine congrArg₂ (fun x y : (ℝ × ℝ) × ℝ => x + y) rfl ?_
        show -b • (((0 : ℝ × ℝ), (1 : ℝ))) = b • (((0 : ℝ × ℝ), (-1 : ℝ)))
        simp)
      exact ⟨ha, neg_eq_zero.1 hb⟩⟩⟩

/-- The horizontal circle framed obliquely, by the vertical vector plus a fixed horizontal one. -/
def obliqueBand (t : ℝ) : TangentBundle planeModel Space :=
  (equivTangentBundleProd 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 𝓘(ℝ) openUnitInterval).symm
    (⟨circleCurve t, ((1 : ℝ), (0 : ℝ))⟩, ⟨half, (1 : ℝ)⟩)

/-- The obliquely framed circle is a framed knot. -/
def obliqueKnot : FramedLink planeModel Space :=
  ⟨1, fun _ => obliqueBand,
    ⟨fun _ => by
      have h : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun t =>
          (⟨circleCurve t, ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) := fun t => by
        rw [Bundle.contMDiffAt_totalSpace]
        exact ⟨contDiff_circleCurve.contMDiff t, by
          simpa [TangentBundle.trivializationAt_apply] using contMDiffAt_const⟩
      exact contMDiff_equivTangentBundleProd_symm.comp (h.prodMk contMDiff_const),
     fun _ t => congrArg (fun x => (equivTangentBundleProd 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 𝓘(ℝ)
        openUnitInterval).symm (⟨x, ((1 : ℝ), (0 : ℝ))⟩, ⟨half, (1 : ℝ)⟩))
          (congrArg Prod.fst (congrArg Bundle.TotalSpace.proj
            ((isFramedLinkBand_circle half).periodic 0 t))),
     (isFramedLinkBand_circle half).injective,
     fun i t => by
      have h := LinearIndependent.pair_iff.1 ((isFramedLinkBand_circle half).independent i t)
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      have hb : b = 0 := by
        have hv : (curveVelocity planeModel (fun u => (obliqueBand u).proj) t :
            (ℝ × ℝ) × ℝ).2 = 0 := by
          show (mfderiv 𝓘(ℝ) planeModel (fun u => (circleCurve u, half)) t (1 : ℝ) :
            (ℝ × ℝ) × ℝ).2 = 0
          rw [((hasDerivAt_circleCurve t).hasFDerivAt.hasMFDerivAt.prodMk
            (hasMFDerivAt_const half t)).mfderiv]
          rfl
        have h2 : a * (curveVelocity planeModel (fun u => (obliqueBand u).proj) t :
            (ℝ × ℝ) × ℝ).2 + b * 1 = 0 := congrArg (fun v : (ℝ × ℝ) × ℝ => v.2) hab
        simpa [hv] using h2
      subst hb
      refine ⟨(h a 0 (Eq.trans ?_ hab)).1, rfl⟩
      exact congrArg₂ (fun x y : (ℝ × ℝ) × ℝ => x + y) rfl
        ((zero_smul ℝ _).trans (zero_smul ℝ _).symm)⟩⟩

/-- The horizontal circle with upward framing vectors of varying length. -/
def waveBand (t : ℝ) : TangentBundle planeModel Space :=
  (equivTangentBundleProd 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 𝓘(ℝ) openUnitInterval).symm
    (⟨circleCurve t, 0⟩, ⟨half, (2 + cos (2 * π * t) : ℝ)⟩)

/-- The circle framed upwards with varying lengths is a framed knot. -/
def waveKnot : FramedLink planeModel Space :=
  ⟨1, fun _ => waveBand,
    ⟨fun _ => by
      have h : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ fun t : ℝ =>
          (⟨half, (2 + cos (2 * π * t) : ℝ)⟩ : TangentBundle 𝓘(ℝ) openUnitInterval) := fun t => by
        rw [Bundle.contMDiffAt_totalSpace]
        refine ⟨contMDiffAt_const, ?_⟩
        have hc : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => (2 + cos (2 * π * t) : ℝ)) t :=
          (contDiff_const.add (contDiff_const.mul contDiff_id).cos).contMDiff t
        simp [TangentBundle.trivializationAt_apply]
        exact hc.mul contMDiffAt_const
      exact contMDiff_equivTangentBundleProd_symm.comp
        (((Bundle.contMDiff_zeroSection ℝ _).comp contDiff_circleCurve.contMDiff).prodMk h),
     fun _ t => by
      have h1 : circleCurve (t + 1) = circleCurve t := by simp [circleCurve, mul_add]
      show waveBand (t + 1) = waveBand t
      rw [waveBand, h1, mul_add, mul_one, cos_add_two_pi]
      rfl,
     (isFramedLinkBand_circle half).injective,
     fun i t => by
      have h := LinearIndependent.pair_iff.1 ((isFramedLinkBand_circle half).independent i t)
      have hc : (2 + cos (2 * π * t) : ℝ) ≠ 0 := by linarith [neg_one_le_cos (2 * π * t)]
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      obtain ⟨ha, hb⟩ := h a (b * (2 + cos (2 * π * t))) (by
        refine Eq.trans ?_ hab
        refine congrArg₂ (fun x y : (ℝ × ℝ) × ℝ => x + y) rfl ?_
        show (b * (2 + cos (2 * π * t))) • ((0 : ℝ × ℝ), (1 : ℝ)) =
          b • ((0 : ℝ × ℝ), (2 + cos (2 * π * t) : ℝ))
        simp [mul_comm])
      exact ⟨ha, (mul_eq_zero.1 hb).resolve_right hc⟩⟩⟩

end Canon.Skein.PlanarCircle
