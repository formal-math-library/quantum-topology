import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.AnnulusTopCharts
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.Functoriality
import Canon.Published2.SkeinClosure

/-!
# Tests of the closure of skeins

The closure does not depend on the way in which the line of heights is wrapped around the circle,
it is not zero, and it is a trace.
-/

namespace Published2.SkeinClosureSanity

open Set Function Skein SkeinClosure Real
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

omit [TopologicalSpace F] in
private theorem injective_wrap {h : ℝ → ℝ} (hd : ∀ t, 0 < deriv h t)
    (hr : ∀ s t, h s < h t + 2 * π) :
    Injective (Prod.map id fun t ↦ Circle.exp (h t) : F × ℝ → F × Circle) := by
  refine injective_id.prodMap fun s t hst ↦ (strictMono_of_deriv_pos hd).injective ?_
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp hst
  have h₁ := hr s t
  have h₂ := hr t s
  have h₃ : (n : ℝ) < 1 := by nlinarith [pi_pos]
  have h₄ : (-1 : ℝ) < n := by nlinarith [pi_pos]
  obtain rfl : n = 0 := by
    have : n < 1 := by exact_mod_cast h₃
    have : -1 < n := by exact_mod_cast h₄
    omega
  simpa using hn

private theorem preserves_wrap (o : Manifold.Orientation I F) {h : ℝ → ℝ}
    (hd : ∀ t, 0 < deriv h t) :
    (thickenedOrientation o).Preserves (o.prod Surface.circleOrientation)
      (Prod.map id fun t ↦ Circle.exp (h t)) := by
  have hh t : DifferentiableAt ℝ h t := differentiableAt_of_deriv_ne_zero (hd t).ne'
  have he : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp :=
    (contMDiff_circleExp (m := 1)).mdifferentiable one_ne_zero
  refine (Manifold.Orientation.Preserves.id o).prodMap (fun t ↦ ?_) mdifferentiable_id fun t ↦
    (he _).comp t (hh t).mdifferentiableAt
  exact (Surface.preserves_circleExp _).comp
    (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hh t).hasDerivAt (hd t) _)
    (he _) (hh t).mdifferentiableAt

private theorem deriv_arctan_pos (t : ℝ) : 0 < deriv (fun t ↦ 2 * arctan t) t := by
  rw [((hasDerivAt_arctan t).const_mul 2).deriv]
  positivity

private theorem arctan_lt (s t : ℝ) : 2 * arctan s < 2 * arctan t + 2 * π := by
  linarith [arctan_lt_pi_div_two s, neg_pi_div_two_lt_arctan t]

variable [T2Space F] (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- The closure sends the class of a framed link to the class of its image in `F × S¹` under any
orientation preserving embedding `(x, t) ↦ (x, exp (i h(t)))`. -/
theorem closure_mk {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hd : ∀ t, 0 < deriv h t)
    (hr : ∀ s t, h s < h t + 2 * π) {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {L' : FramedLink (I.prod (𝓡 1)) (F × Circle)}
    (hL : (L' : Set (F × Circle)) = (fun p : F × ℝ ↦ (p.1, Circle.exp (h p.2))) '' L) :
    closure o R A (SkeinModule.mk _ R A L) = SkeinModule.mk _ R A L' := by
  have key : closure o R A = SkeinModule.map _ _ R A (Prod.map id fun t ↦ Circle.exp (h t)) := by
    have h₀ : ContDiff ℝ ∞ fun t ↦ 2 * arctan t := contDiff_const.mul contDiff_arctan
    have hdm := Height.deriv_mix_pos (h₀.differentiable (by simp)) (hh.differentiable (by simp))
      deriv_arctan_pos hd
    have := SkeinModule.map_eq_of_family (R := R) (A := A) (o := thickenedOrientation o)
      (o' := o.prod Surface.circleOrientation)
      (G := fun u ↦ Prod.map id fun t ↦ Circle.exp (Height.mix (fun t ↦ 2 * arctan t) h u t))
      ((contMDiff_id.prodMap contMDiff_circleExp).comp
        (Height.contMDiff_family_const (Height.contDiff_mix h₀ hh) contMDiff_id))
      (fun u _ ↦ injective_wrap (hdm u) fun s t ↦ by
        have := Height.mix_weights_pos (sub_pos.mpr (arctan_lt s t)) (sub_pos.mpr (hr s t)) u
        simp only [Height.mix]
        linarith)
      fun u _ ↦ preserves_wrap o (hdm u)
    simp only [Height.mix_zero, Height.mix_one] at this
    exact this
  rw [key]
  exact SkeinModule.map_mk_of_coe_eq
    (contMDiff_id.prodMap (contMDiff_circleExp.comp hh.contMDiff)) (injective_wrap hd hr)
    (preserves_wrap o hd) hL

/-- The closure is a trace: the upper of two factors can be moved around the circle until it is the
lower one. -/
theorem closure_mul_comm (x y : SkeinAlgebra o R A) :
    closure o R A (x * y) = closure o R A (y * x) := by
  let j : F × ℝ → F × Circle := Prod.map id fun t ↦ Circle.exp (2 * arctan t)
  let ρ (u : ℝ) : F × Circle → F × Circle := Prod.map id fun z ↦ Circle.exp (u * π) * z
  have hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod (𝓡 1)) ∞ j := contMDiff_id.prodMap
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_arctan).contMDiff)
  have hinj : Injective j := injective_wrap deriv_arctan_pos arctan_lt
  have ho := preserves_wrap o deriv_arctan_pos
  have hρ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod (𝓡 1))) (I.prod (𝓡 1)) ∞
      fun p : ℝ × F × Circle ↦ ρ p.1 p.2 :=
    (contMDiff_fst.comp contMDiff_snd).prodMk ((contMDiff_circleExp.comp
      ((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst)).mul
        (contMDiff_snd.comp contMDiff_snd))
  have hρo (u : ℝ) : (o.prod Surface.circleOrientation).Preserves
      (o.prod Surface.circleOrientation) (ρ u) :=
    (Manifold.Orientation.Preserves.id o).prodMap (Surface.preserves_circleOrientation_mul_left _)
      mdifferentiable_id ((contMDiff_mul_left (I := 𝓡 1) (n := 1)).mdifferentiable one_ne_zero)
  have hρi (u : ℝ) : Injective (ρ u) := injective_id.prodMap (mul_right_injective _)
  have hid : SkeinModule.map (o.prod Surface.circleOrientation) (o.prod Surface.circleOrientation)
      R A (ρ 1) = LinearMap.id := by
    rw [← SkeinModule.map_eq_of_family hρ (fun u _ ↦ hρi u) fun u _ ↦ hρo u]
    convert SkeinModule.map_id
    ext p <;> simp [ρ]
  have hd (t : ℝ) : 2 * arctan (Height.down t) = 2 * arctan (Height.up t) - π := by
    rw [Height.down, exp_neg, arctan_neg, arctan_inv_of_pos (exp_pos t), Height.up]
    ring
  have hup (t : ℝ) : Circle.exp (1 * π) * Circle.exp (2 * arctan (Height.up t)) =
      Circle.exp (2 * arctan (Height.down t)) := by
    rw [← Circle.exp_add, hd]
    exact Circle.exp_eq_exp.mpr ⟨1, by push_cast; ring⟩
  have hdown (t : ℝ) : Circle.exp (1 * π) * Circle.exp (2 * arctan (Height.down t)) =
      Circle.exp (2 * arctan (Height.up t)) := by
    rw [← Circle.exp_add, hd, one_mul, add_sub_cancel]
  induction x using SkeinModule.induction_on with
  | hmk L₁ =>
    induction y using SkeinModule.induction_on with
    | hmk L₂ =>
      rw [SkeinAlgebra.mk_mul_mk, SkeinAlgebra.mk_mul_mk]
      have e (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
          closure o R A (SkeinModule.mk _ R A L) = SkeinModule.mk _ R A (L.map j) :=
        SkeinModule.map_mk hj hinj ho L
      rw [e, e]
      refine (LinearMap.congr_fun hid _).symm.trans (SkeinModule.map_mk_of_coe_eq
        (hρ.comp (contMDiff_const.prodMk contMDiff_id)) (hρi 1) (hρo 1) ?_)
      rw [FramedLink.coe_map hj hinj ho, FramedLink.coe_map hj hinj ho, FramedLink.coe_stack,
        FramedLink.coe_stack, image_union, image_union, image_union, union_comm]
      simp only [image_image]
      congr 1 <;> refine image_congr fun p _ ↦ Prod.ext rfl ?_
      · exact (hup _).symm
      · exact (hdown _).symm
    | hadd y₁ y₂ h₁ h₂ => rw [mul_add, add_mul, map_add, map_add, h₁, h₂]
    | hsmul r y h => rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, h]
  | hadd x₁ x₂ h₁ h₂ => rw [mul_add, add_mul, map_add, map_add, h₁, h₂]
  | hsmul r x h => rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, h]

/-- The closure of the empty link is the empty link. -/
theorem closure_one : closure o R A 1 = SkeinModule.mk _ R A ∅ := by
  rw [SkeinAlgebra.one_def]
  exact closure_mk o R A (contDiff_const.mul contDiff_arctan) deriv_arctan_pos arctan_lt
    (image_empty _).symm

/-- The closure is not zero. -/
theorem closure_ne_zero : closure o ℤ (-1) ≠ 0 := fun h ↦ by
  have := congrArg (SkeinModule.augmentation _ ℤ (-1) (by norm_num))
    ((closure_one o ℤ (-1)).symm.trans (LinearMap.congr_fun h 1))
  rw [SkeinModule.augmentation_mk_empty, LinearMap.zero_apply, map_zero] at this
  exact one_ne_zero this

end Published2.SkeinClosureSanity
