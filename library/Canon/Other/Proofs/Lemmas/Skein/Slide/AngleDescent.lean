import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Wrapped angles and maps of the torus given in angles

An angle is wrapped into `(-π, π]`. A map of the plane of angles that commutes with the periods
modulo the periods descends to the torus; the descended map is smooth where the given one is and
preserves orientation where the determinant of its derivative is positive.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Filter

namespace Canon.Skein.Torus

/-- The angle in `(-π, π]` congruent to `θ` modulo `2π`. -/
def wrap (θ : ℝ) : ℝ := toIocMod two_pi_pos (-π) θ

lemma wrap_mem (θ : ℝ) : wrap θ ∈ Ioc (-π) π := by
  have h := toIocMod_mem_Ioc two_pi_pos (-π) θ
  rw [show -π + 2 * π = π by ring] at h
  exact h

lemma exists_eq_wrap_add (θ : ℝ) : ∃ n : ℤ, θ = wrap θ + n * (2 * π) :=
  ⟨toIocDiv two_pi_pos (-π) θ, (toIocMod_add_toIocDiv_mul two_pi_pos (-π) θ).symm⟩

lemma wrap_add_int (θ : ℝ) (n : ℤ) : wrap (θ + n * (2 * π)) = wrap θ :=
  toIocMod_add_intCast_mul two_pi_pos (-π) θ n

lemma wrap_eq_self {θ : ℝ} (h : θ ∈ Ioc (-π) π) : wrap θ = θ := by
  refine (toIocMod_eq_self two_pi_pos).2 ?_
  rwa [show -π + 2 * π = π by ring]

lemma wrap_eq_wrap_iff {θ η : ℝ} : wrap θ = wrap η ↔ ∃ n : ℤ, θ = η + n * (2 * π) := by
  refine ⟨fun h => ?_, fun ⟨n, hn⟩ => hn ▸ wrap_add_int η n⟩
  obtain ⟨a, ha⟩ := exists_eq_wrap_add θ
  obtain ⟨b, hb⟩ := exists_eq_wrap_add η
  exact ⟨a - b, by push_cast; linarith⟩

lemma wrap_eventuallyEq {θ : ℝ} (h : wrap θ ≠ π) :
    wrap =ᶠ[𝓝 θ] fun x => x - (θ - wrap θ) := by
  obtain ⟨n, hn⟩ := exists_eq_wrap_add θ
  obtain ⟨h₁, h₂⟩ := wrap_mem θ
  have hlt : wrap θ < π := lt_of_le_of_ne h₂ h
  filter_upwards [(continuous_id.sub
    (continuous_const (y := θ - wrap θ))).continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds (show id θ - (θ - wrap θ) ∈ Ioo (-π) π by
      simp only [id, sub_sub_cancel]; exact ⟨h₁, hlt⟩))] with x hx
  calc wrap x = wrap (x - (θ - wrap θ) + n * (2 * π)) := congrArg wrap (by linarith)
    _ = wrap (x - (θ - wrap θ)) := wrap_add_int _ _
    _ = x - (θ - wrap θ) := wrap_eq_self ⟨hx.1, hx.2.le⟩

lemma eventually_lt_abs_wrap {θ c : ℝ} (h : wrap θ = π) (hc : c < π) :
    ∀ᶠ x in 𝓝 θ, c < |wrap x| := by
  filter_upwards [Ioo_mem_nhds (show θ - (π - c) < θ by linarith)
    (show θ < θ + (π - c) by linarith)] with x hx
  by_contra hle
  obtain ⟨n, hn⟩ := exists_eq_wrap_add θ
  obtain ⟨m, hm⟩ := exists_eq_wrap_add x
  obtain ⟨h₁, h₂⟩ := abs_le.1 (not_lt.1 hle)
  have hk : |(2 * (n - m) + 1 : ℤ) * π| < π := by
    rw [abs_lt]; push_cast
    constructor <;> linarith [hx.1, hx.2, h]
  rw [abs_mul, abs_of_pos pi_pos] at hk
  have h1 : (1 : ℝ) ≤ |((2 * (n - m) + 1 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (show (2 * (n - m) + 1 : ℤ) ≠ 0 by omega)
  nlinarith [pi_pos]

lemma angleMap_one_arg (z : Torus) :
    angleMap 1 (Complex.arg z.1, Complex.arg z.2) = z :=
  Prod.ext (by simp [angleMap, Circle.exp_arg]) (by simp [angleMap, Circle.exp_arg])

/-- The map of the torus given in angles by `Γ`. -/
def descend (Γ : ℝ × ℝ → ℝ × ℝ) (z : Torus) : Torus :=
  angleMap 1 (Γ (Complex.arg z.1, Complex.arg z.2))

variable {Γ : ℝ × ℝ → ℝ × ℝ}

lemma descend_angleMap (hper : ∀ (v : ℝ × ℝ) (m n : ℤ),
      angleMap 1 (Γ (v + (m * (2 * π), n * (2 * π)))) = angleMap 1 (Γ v)) (v : ℝ × ℝ) :
    descend Γ (angleMap 1 v) = angleMap 1 (Γ v) := by
  set w : ℝ × ℝ := (Complex.arg (angleMap 1 v).1, Complex.arg (angleMap 1 v).2)
  obtain ⟨⟨m, hm⟩, n, hn⟩ := angleMap_one_eq_iff.1 (angleMap_one_arg (angleMap 1 v))
  show angleMap 1 (Γ w) = _
  rw [show w = v + ((m : ℝ) * (2 * π), (n : ℝ) * (2 * π)) from Prod.ext hm hn]
  exact hper v m n

lemma contDiffAt_arg_one : ContDiffAt ℝ ∞ Complex.arg 1 := by
  have h := Complex.imCLM.contDiff.contDiffAt.comp (1 : ℂ)
    ((Complex.contDiffAt_log (n := ∞) Complex.one_mem_slitPlane).restrict_scalars ℝ)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp [Complex.log_im]

lemma contMDiffAt_arg_mul (c : Circle) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z : Circle => Complex.arg ((c⁻¹ * z : Circle) : ℂ)) c := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  refine ContMDiffAt.comp (g := Complex.arg) (I' := 𝓘(ℝ, ℂ)) c ?_
    ((contMDiff_coe_sphere.comp
      (contMDiff_mul_left (I := 𝓡 1) (G := Circle) (a := c⁻¹))).contMDiffAt)
  simpa using contDiffAt_arg_one.contMDiffAt

lemma contMDiffAt_descend (hper : ∀ (v : ℝ × ℝ) (m n : ℤ),
      angleMap 1 (Γ (v + (m * (2 * π), n * (2 * π)))) = angleMap 1 (Γ v)) {v : ℝ × ℝ}
    (hΓ : ContDiffAt ℝ ∞ Γ v) :
    ContMDiffAt ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (descend Γ) (angleMap 1 v) := by
  set z₀ := angleMap 1 v with hz₀
  set s : Torus → ℝ × ℝ := fun z => v + (Complex.arg ((z₀.1⁻¹ * z.1 : Circle) : ℂ),
    Complex.arg ((z₀.2⁻¹ * z.2 : Circle) : ℂ)) with hs
  have hsmul : ∀ z, angleMap 1 (s z) = z := fun z => by
    simp only [hs]
    refine Prod.ext ?_ ?_
    · simp only [angleMap, Prod.fst_add, Prod.fst_one, one_mul, Circle.exp_add, Circle.exp_arg]
      simp [hz₀, angleMap]
    · simp only [angleMap, Prod.snd_add, Prod.snd_one, one_mul, Circle.exp_add, Circle.exp_arg]
      simp [hz₀, angleMap]
  have hs₀ : s z₀ = v := by simp [hs]
  have hss : ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ) ∞ s z₀ := by
    refine (contDiff_const.add contDiff_id).contMDiff.contMDiffAt.comp z₀ ?_
    exact ((contMDiffAt_arg_mul z₀.1).comp z₀ contMDiffAt_fst).prodMk_space
      ((contMDiffAt_arg_mul z₀.2).comp z₀ contMDiffAt_snd)
  have he : descend Γ = angleMap 1 ∘ Γ ∘ s := funext fun z => by
    conv_lhs => rw [← hsmul z]
    exact descend_angleMap hper _
  rw [he]
  refine (contMDiff_angleMap 1).contMDiffAt.comp z₀ (ContMDiffAt.comp z₀ ?_ hss)
  rw [hs₀]
  exact hΓ.contMDiffAt

lemma preservesOrientationAt_descend (hper : ∀ (v : ℝ × ℝ) (m n : ℤ),
      angleMap 1 (Γ (v + (m * (2 * π), n * (2 * π)))) = angleMap 1 (Γ v)) {v : ℝ × ℝ}
    (hΓ : ContDiffAt ℝ ∞ Γ v) {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hL : HasFDerivAt Γ L v)
    (hdet : 0 < LinearMap.det L.toLinearMap) :
    PreservesOrientationAt orientation orientation (descend Γ) (angleMap 1 v) := by
  have hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (angleMap 1) := contMDiff_angleMap 1
  have hP : PreservesOrientationAt planeManifoldOrientation planeManifoldOrientation Γ v := by
    show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Γ v).toLinearMap
      planeOrientation planeOrientation
    rw [show differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Γ v = L from
      (mfderiv_eq_fderiv (𝕜 := ℝ)).trans hL.fderiv]
    exact (preservesOrientation_self_iff_det_pos _ _).2 hdet
  refine PreservesOrientationAt.of_comp_right (f := angleMap 1) (o := planeManifoldOrientation)
    (isOrientationPreserving_angleMap v) ?_
    ((contMDiffAt_descend hper hΓ).mdifferentiableAt (by simp)) (hA.mdifferentiableAt (by simp))
  rw [show descend Γ ∘ angleMap 1 = angleMap 1 ∘ Γ from funext fun w => descend_angleMap hper w]
  exact PreservesOrientationAt.comp (isOrientationPreserving_angleMap (Γ v)) hP
    (hA.mdifferentiableAt (by simp)) (hΓ.contMDiffAt.mdifferentiableAt (by simp))

end Canon.Skein.Torus
