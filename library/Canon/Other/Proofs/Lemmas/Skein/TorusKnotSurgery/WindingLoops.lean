import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.ThreeTubes

/-!
# Loops that wind monotonically outside a tube

A knot outside the closed tube of radius one whose lift has angles along and about the core with a
primitive pair of turns, one integral combination of the two angles increasing along it, is framed
isotopic there to the curve of the shell with that pair, whatever its distance from the core.

## Main results

* `Canon.Skein.IsWindingLoop.mk_eq_outerMap`
-/

noncomputable section

open Real Set Function
open Canon.SolidTorus
open scoped Manifold ContDiff

namespace Canon.Skein

/-- Lifts of the angle along the core, of the logarithm of the distance and of the angle about it
of a loop outside the tube with the turns `V`, on which `α` times the angle about less `γ` times
the angle along increases by one turn. -/
structure IsWindingLoop (α γ : ℤ) (V : ℤ × ℤ) (Θ P Ψ : ℝ → ℝ) : Prop where
  smooth_angle : ContDiff ℝ ∞ Θ
  smooth_log : ContDiff ℝ ∞ P
  smooth_turn : ContDiff ℝ ∞ Ψ
  angle_add_one : ∀ t, Θ (t + 1) = Θ t + 2 * π * V.1
  log_add_one : ∀ t, P (t + 1) = P t
  turn_add_one : ∀ t, Ψ (t + 1) = Ψ t + 2 * π * V.2
  det_eq_one : α * V.2 - γ * V.1 = 1
  log_pos : ∀ t, 0 < P t
  monotone : ∀ t, 0 < α * deriv Ψ t - γ * deriv Θ t

/-- The point of a loop with given lifts. -/
def loopPoint (Θ P Ψ : ℝ → ℝ) (t : ℝ) : ℝ × ℂ :=
  (Θ t, Complex.exp ((P t : ℂ) + Ψ t * Complex.I))

/-- The framing vector that is `κ` times radial and `c` times along the turns `(α, γ)`. -/
def loopFraming (α γ : ℤ) (P Ψ : ℝ → ℝ) (c κ t : ℝ) : ℝ × ℂ :=
  (c * (2 * π * α),
    Complex.exp ((P t : ℂ) + Ψ t * Complex.I) * ((κ : ℂ) + (c * (2 * π * γ) : ℝ) * Complex.I))

/-- The velocity of a loop with given lifts. -/
lemma hasDerivAt_loopPoint {Θ P Ψ : ℝ → ℝ} {t : ℝ} (hΘ : DifferentiableAt ℝ Θ t)
    (hP : DifferentiableAt ℝ P t) (hΨ : DifferentiableAt ℝ Ψ t) :
    HasDerivAt (loopPoint Θ P Ψ) (deriv Θ t, Complex.exp ((P t : ℂ) + Ψ t * Complex.I) *
      (((deriv P t : ℝ) : ℂ) + ((deriv Ψ t : ℝ) : ℂ) * Complex.I)) t :=
  hΘ.hasDerivAt.prodMk
    (((hP.hasDerivAt.ofReal_comp).add (hΨ.hasDerivAt.ofReal_comp.mul_const Complex.I)).cexp)

namespace IsWindingLoop

variable {α γ : ℤ} {V : ℤ × ℤ} {Θ P Ψ : ℝ → ℝ}

/-- The pair of turns is primitive. -/
lemma isCoprime (h : IsWindingLoop α γ V Θ P Ψ) : IsCoprime V.1 V.2 :=
  ⟨-γ, α, by linarith [h.det_eq_one]⟩

/-- A framed loop with lifts as required is a knot in the cover. -/
lemma isCoverLink (h : IsWindingLoop α γ V Θ P Ψ) {c κ : ℝ} (hcκ : c ≠ 0 ∨ κ ≠ 0) :
    IsCoverLink (n := 1) (fun _ => loopPoint Θ P Ψ) fun _ => loopFraming α γ P Ψ c κ := by
  have hexp : ∀ t, Complex.exp ((P (t + 1) : ℂ) + Ψ (t + 1) * Complex.I) =
      Complex.exp ((P t : ℂ) + Ψ t * Complex.I) := fun t => by
    rw [h.log_add_one, h.turn_add_one, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨V.2, by push_cast; ring⟩
  have hE : ContDiff ℝ ∞ fun t => Complex.exp ((P t : ℂ) + Ψ t * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp h.smooth_log).add
      ((Complex.ofRealCLM.contDiff.comp h.smooth_turn).mul contDiff_const)).cexp
  refine ⟨fun _ => h.smooth_angle.prodMk hE,
    fun _ => contDiff_const.prodMk (hE.mul contDiff_const), fun _ t => ?_, fun _ t => ?_,
    fun i j s t hst => ⟨Subsingleton.elim i j, ?_⟩, fun _ t => ?_⟩
  · refine Prod.ext (Circle.exp_eq_exp.2 ⟨V.1, ?_⟩) (hexp t)
    show Θ (t + 1) = Θ t + V.1 * (2 * π)
    rw [h.angle_add_one]
    ring
  · exact Prod.ext rfl (congrArg (· * _) (hexp t))
  · set L : ℝ → ℝ := fun t => α * Ψ t - γ * Θ t
    have hd : ∀ t, HasDerivAt L (α * deriv Ψ t - γ * deriv Θ t) t := fun t =>
      ((h.smooth_turn.differentiable (by simp) t).hasDerivAt.const_mul _).sub
        ((h.smooth_angle.differentiable (by simp) t).hasDerivAt.const_mul _)
    have hmono : StrictMono L :=
      strictMono_of_deriv_pos fun t => by rw [(hd t).deriv]; exact h.monotone t
    have hdet : (α : ℝ) * V.2 - γ * V.1 = 1 := by exact_mod_cast h.det_eq_one
    have hper : Periodic (fun t => L t - 2 * π * t) 1 := fun t => by
      simp only [L, h.turn_add_one, h.angle_add_one]
      linear_combination 2 * π * hdet
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hst
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h₁
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h₂
    have hk' := congrArg Complex.im hk
    simp at hk'
    simp only [loopPoint] at hm
    refine ⟨-(α * k - γ * m), hmono.injective ?_⟩
    have := (hper.int_mul (-(α * k - γ * m))) s
    simp only [mul_one] at this
    push_cast at this ⊢
    simp only [L] at this ⊢
    linear_combination -this - (α : ℝ) * hk' + (γ : ℝ) * hm
  · have hd := hasDerivAt_loopPoint (h.smooth_angle.differentiable (by simp) t)
      (h.smooth_log.differentiable (by simp) t) (h.smooth_turn.differentiable (by simp) t)
    rw [hd.deriv, LinearIndependent.pair_iff]
    intro a b hab
    simp only [loopFraming, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_eq_zero, Complex.real_smul,
      smul_eq_mul] at hab
    obtain ⟨h₁, h₂⟩ := hab
    rw [mul_left_comm, mul_left_comm (b : ℂ), ← mul_add, mul_eq_zero,
      or_iff_right (Complex.exp_ne_zero _)] at h₂
    simp [Complex.ext_iff] at h₂
    obtain ⟨h₂, h₃⟩ := h₂
    have ha : a * (α * deriv Ψ t - γ * deriv Θ t) = 0 := by
      linear_combination (α : ℝ) * h₃ - (γ : ℝ) * h₁
    obtain rfl := (mul_eq_zero.1 ha).resolve_right (h.monotone t).ne'
    refine ⟨rfl, ?_⟩
    by_contra hb
    simp [hb, pi_ne_zero] at h₁ h₂ h₃
    rcases hcκ with hc | hκ
    · simp [hc] at h₁ h₃
      have := h.det_eq_one
      simp [h₁, h₃] at this
    · exact hκ h₂

/-- The loop moved linearly towards the curve of the shell. -/
lemma lerp (h : IsWindingLoop α γ V Θ P Ψ) {r s : ℝ} (hr : 1 < r) (hs : s ∈ Icc (0 : ℝ) 1) :
    IsWindingLoop α γ V (fun t => (1 - s) * Θ t + s * (2 * π * V.1 * t))
      (fun t => (1 - s) * P t + s * Real.log r)
      (fun t => (1 - s) * Ψ t + s * (2 * π * V.2 * t)) where
  smooth_angle := (contDiff_const.mul h.smooth_angle).add (by fun_prop)
  smooth_log := (contDiff_const.mul h.smooth_log).add contDiff_const
  smooth_turn := (contDiff_const.mul h.smooth_turn).add (by fun_prop)
  angle_add_one t := by rw [h.angle_add_one]; ring
  log_add_one t := by rw [h.log_add_one]
  turn_add_one t := by rw [h.turn_add_one]; ring
  det_eq_one := h.det_eq_one
  log_pos t := by
    have := Real.log_pos hr
    rcases hs.1.eq_or_lt with e | e
    · simpa [← e] using h.log_pos t
    · nlinarith [h.log_pos t, hs.2]
  monotone t := by
    have hd : ∀ (f : ℝ → ℝ), Differentiable ℝ f → ∀ c : ℝ,
        deriv (fun t => (1 - s) * f t + s * (c * t)) t = (1 - s) * deriv f t + s * c :=
      fun f hf c => (((hf t).hasDerivAt.const_mul (1 - s)).add
        (((hasDerivAt_id t).const_mul c).const_mul s)).deriv.trans (by ring)
    rw [hd Ψ (h.smooth_turn.differentiable (by simp)),
      hd Θ (h.smooth_angle.differentiable (by simp))]
    have hdet : (α : ℝ) * V.2 - γ * V.1 = 1 := by exact_mod_cast h.det_eq_one
    have e : (α : ℝ) * ((1 - s) * deriv Ψ t + s * (2 * π * V.2)) -
        γ * ((1 - s) * deriv Θ t + s * (2 * π * V.1)) =
        (1 - s) * (α * deriv Ψ t - γ * deriv Θ t) + s * (2 * π) := by
      linear_combination s * (2 * π) * hdet
    rw [e]
    rcases hs.1.eq_or_lt with e | e
    · simpa [← e] using h.monotone t
    · nlinarith [h.monotone t, hs.2, pi_pos]

/-- A framed knot outside the closed tube given by such lifts, framed along the turns `(α, γ)`, is
the curve of the shell. -/
theorem mk_eq_outerMap (h : IsWindingLoop α γ V Θ P Ψ)
    {L : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) outerSolid}
    (hL : tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) Subtype.val '' L.support =
      range fun t => coverPoint (loopPoint Θ P Ψ t) (loopFraming α γ P Ψ 1 0 t))
    (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinModule.mk outerOrientation R A L = outerShellMap R A (shearedCurve A 0 V) := by
  rw [shearedCurve, zero_mul, add_zero, Skein.Torus.threaded_of_isCoprime A _ _ h.isCoprime,
    SkeinAlgebra.mk]
  rw [outerShellMap]
  erw [SkeinModule.map_mk]
  refine SkeinModule.mk_eq_mk_of_isIsotopic ?_
  set f : ℝ → ℝ := fun z => shellRadius (z / 2)
  have hf : DifferentiableAt ℝ f (1 / 2) :=
    DifferentiableAt.comp (g := shellRadius) (f := fun z : ℝ => z / 2) (1 / 2)
      (hasDerivAt_shellRadius (h := 1 / 2 / 2) (by norm_num)).differentiableAt (by fun_prop)
  have hr : 1 < f (1 / 2) := by
    simp only [f, shellRadius]
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hκ : deriv f (1 / 2) / f (1 / 2) ≠ 0 := by
    refine div_ne_zero ?_ (by linarith)
    have hd : HasDerivAt f (deriv shellRadius (1 / 2 / 2) * (1 / 2)) (1 / 2) :=
      HasDerivAt.comp (h₂ := shellRadius) (h := fun z : ℝ => z / 2) _
        (hasDerivAt_shellRadius (h := 1 / 2 / 2) (by norm_num)).differentiableAt.hasDerivAt
        ((hasDerivAt_id (1 / 2 : ℝ)).div_const 2)
    rw [hd.deriv]
    exact mul_ne_zero (deriv_shellRadius_neg (by norm_num)).ne (by norm_num)
  set r := f (1 / 2)
  set κ := deriv f (1 / 2) / r
  let a : ℝ → ℝ := Real.smoothTransition
  have ha : ∀ s, a s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let Φ : Fin 1 → ℝ × ℝ → TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) := fun _ p =>
    coverPoint (loopPoint (fun t => (1 - a p.1) * Θ t + a p.1 * (2 * π * V.1 * t))
        (fun t => (1 - a p.1) * P t + a p.1 * Real.log r)
        (fun t => (1 - a p.1) * Ψ t + a p.1 * (2 * π * V.2 * t)) p.2)
      (loopFraming α γ (fun t => (1 - a p.1) * P t + a p.1 * Real.log r)
        (fun t => (1 - a p.1) * Ψ t + a p.1 * (2 * π * V.2 * t)) (1 - a p.1) (a p.1 * κ) p.2)
  have hΦ : FramedLink.IsSmoothFamily Φ := by
    refine ⟨fun _ => ?_, fun s =>
      ((h.lerp hr (ha s)).isCoverLink (c := 1 - a s) (κ := a s * κ) ?_).isFramedLinkBand⟩
    · have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      have h₁ := h.smooth_angle.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have h₂ := h.smooth_log.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have h₃ := h.smooth_turn.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have hΘ : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
          (1 - a p.1) * Θ p.2 + a p.1 * (2 * π * V.1 * p.2) :=
        ((contDiff_const.sub hA).mul h₁).add (hA.mul (by fun_prop))
      have hP : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - a p.1) * P p.2 + a p.1 * Real.log r :=
        ((contDiff_const.sub hA).mul h₂).add (hA.mul contDiff_const)
      have hΨ : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
          (1 - a p.1) * Ψ p.2 + a p.1 * (2 * π * V.2 * p.2) :=
        ((contDiff_const.sub hA).mul h₃).add (hA.mul (by fun_prop))
      have hE := ((Complex.ofRealCLM.contDiff.comp hP).add
        ((Complex.ofRealCLM.contDiff.comp hΨ).mul contDiff_const (g := fun _ => Complex.I))).cexp
      exact contMDiff_coverPoint (hΘ.prodMk hE) (((contDiff_const.sub hA).mul contDiff_const).prodMk
        (hE.mul ((Complex.ofRealCLM.contDiff.comp (hA.mul contDiff_const)).add
          ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub hA).mul contDiff_const)).mul
            contDiff_const))))
    · rcases eq_or_ne (1 - a s) 0 with e | e
      · exact .inr (mul_ne_zero (by linarith) hκ)
      · exact .inl e
  refine FramedLink.isIsotopic_of_family_in_range contMDiff_subtype_val Subtype.val_injective
    (ManifoldOrientation.bijective_differential_val outerSolid) hΦ (fun i p => ?_) ?_ ?_
  · refine ⟨⟨(Φ i p).proj, ?_⟩, rfl⟩
    show 1 < ‖Complex.exp _‖
    rw [Complex.norm_exp, Real.one_lt_exp_iff]
    simpa using (h.lerp hr (ha p.1)).log_pos p.2
  · rw [hL]
    show _ = ⋃ i : Fin 1, range fun t => Φ i (0, t)
    rw [Skein.Torus.iUnion_fin_one]
    simp [Φ, a, Real.smoothTransition.zero]
  · show _ = ⋃ i : Fin 1, range fun t => Φ i (1, t)
    have hv : MDifferentiable ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ))
        (Subtype.val : outerSolid → Circle × ℂ) :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)
    have hsupp := Skein.Torus.support_map_flatLift_curve (x := V.1) (y := V.2)
      SolidTorus.contMDiff_shell_lower (shell_injective.comp lower_injective)
      SolidTorus.isOrientationPreserving_shell_lower.injective_mfderiv (a₁ := 1) (a₂ := 0)
      (b₁ := 0) (b₂ := 1) (f := f) (fun v z => ?_) hf h.isCoprime
    · rw [FramedLink.support_map] at hsupp
      rw [Skein.Torus.iUnion_fin_one, FramedLink.support_map, ← image_comp,
        ← tangentMap_comp hv (contMDiff_outerShell.mdifferentiable (by simp)),
        show Subtype.val ∘ outerShell = shell ∘ lower (F := Torus) from rfl, hsupp]
      refine congrArg range (funext fun t => ?_)
      have hturn : Complex.exp ((Real.log r : ℂ) + ((2 * π * V.2 * t : ℝ) : ℂ) * Complex.I) =
          (r : ℂ) * turn V.2 t := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by linarith), turn]
        congr 2
        push_cast
        ring
      have hrr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      simp only [Φ, a, Real.smoothTransition.one, loopPoint, loopFraming, sub_self, zero_mul,
        one_mul, zero_add, add_zero, Complex.ofReal_zero, hturn, windingCurve, windingFraming]
      refine congrArg₂ coverPoint (Prod.ext ?_ ?_) (Prod.ext rfl ?_)
      · simp; ring
      · simp [r]
      · simp only [κ, r] at hrr ⊢
        push_cast
        rw [mul_comm ((f (1 / 2) : ℝ) : ℂ), mul_assoc, mul_div_cancel₀ _ hrr, mul_comm]
    · show shell (lower (Skein.Torus.angleCover (v, z))) = _
      rw [show lower (F := Torus) (Skein.Torus.angleCover (v, z)) =
        Skein.Torus.angleCover (v, (lower (F := Torus) (Skein.Torus.angleCover (v, z))).2) from rfl,
        shell_angleCover_radial]
      rfl

end IsWindingLoop

end Canon.Skein

end
