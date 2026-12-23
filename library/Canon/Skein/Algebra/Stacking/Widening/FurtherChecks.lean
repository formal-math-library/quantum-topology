import Canon.Skein.Algebra.Stacking


noncomputable section

open Set SurfaceFramedLink unitInterval

local notation "𝕀" => Ioo (-1 : ℝ) 1
local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

namespace StackingFurtherChecks

section Core

variable {F : Type*} [TopologicalSpace F]

theorem core_eq (L : FramedLink (F × 𝕀)) (k : L.ι) (θ : Circle) :
    core L k θ = (L.toFun k (θ, ½, ½)).1 :=
  rfl

theorem multicurve_core_eq (L : FramedLink (F × 𝕀)) (k : L.ι) (θ : Circle) :
    core L k θ = (L.toFun k (θ, ½, ½)).1 :=
  rfl

example (L : FramedLink (F × 𝕀)) : L.ι → Circle → F := core L

theorem band_half : FramedLink.band ½ = ½ :=
  Subtype.ext (by simp only [FramedLink.band]; norm_num)

theorem core_mem_ribbon (L : FramedLink (F × 𝕀)) :
    ∀ k θ, ∃ t, (core L k θ, t) ∈ L.ribbon := fun k θ =>
  ⟨(L.toFun k (θ, ½, ½)).2, k, θ, ½, by rw [band_half]; rfl⟩

end Core


theorem circle_re_sq_add_im_sq (z : Circle) :
    (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
  have h := Circle.normSq_coe z
  rwa [Complex.normSq_apply] at h

theorem circle_im_mem (z : Circle) : -1 ≤ (z : ℂ).im ∧ (z : ℂ).im ≤ 1 := by
  have h := circle_re_sq_add_im_sq z
  constructor <;> nlinarith [sq_nonneg ((z : ℂ).re), sq_nonneg ((z : ℂ).im + 1),
    sq_nonneg ((z : ℂ).im - 1)]

theorem circle_re_mem (z : Circle) : -1 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 := by
  have h := circle_re_sq_add_im_sq z
  constructor <;> nlinarith [sq_nonneg ((z : ℂ).im), sq_nonneg ((z : ℂ).re + 1),
    sq_nonneg ((z : ℂ).re - 1)]

def doublePointMap (x : Circle × I × I) : ℂ × 𝕀 :=
  (((((1 + ((x.2.2 : ℝ) - 1 / 2) / 5) * (2 + (x.1 : ℂ).re) : ℝ)) : ℂ) * (x.1 : ℂ) ^ 2,
    ⟨(x.1 : ℂ).im / 4 + ((x.2.1 : ℝ) - 1 / 2) / 10, by
      obtain ⟨h₁, h₂⟩ := circle_im_mem x.1
      constructor <;> linarith [x.2.1.2.1, x.2.1.2.2]⟩)

theorem continuous_doublePointMap : Continuous doublePointMap := by
  unfold doublePointMap
  refine Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)
  · refine Continuous.mul (Complex.continuous_ofReal.comp ?_) ?_
    · exact (continuous_const.add ((continuous_subtype_val.comp
        (continuous_snd.comp continuous_snd)).sub continuous_const |>.div_const _)).mul
        (continuous_const.add (Complex.continuous_re.comp
          (continuous_subtype_val.comp continuous_fst)))
    · exact (continuous_subtype_val.comp continuous_fst).pow 2
  · exact ((Complex.continuous_im.comp
      (continuous_subtype_val.comp continuous_fst)).div_const _).add
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).sub
        continuous_const).div_const _)

theorem doublePointMap_injective : Function.Injective doublePointMap := by
  rintro ⟨z, s, u⟩ ⟨z', s', u'⟩ h
  simp only [doublePointMap, Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := h
  have hz := circle_re_sq_add_im_sq z
  have hz' := circle_re_sq_add_im_sq z'
  obtain ⟨hr₁, hr₂⟩ := circle_re_mem z
  obtain ⟨hr₁', hr₂'⟩ := circle_re_mem z'
  have hu := u.2.1; have hu' := u.2.2; have hv := u'.2.1; have hv' := u'.2.2
  have hs := s.2.1; have hs' := s.2.2; have ht := s'.2.1; have ht' := s'.2.2
  set m : ℝ := (1 + ((u : ℝ) - 1 / 2) / 5) * (2 + (z : ℂ).re) with hm
  set m' : ℝ := (1 + ((u' : ℝ) - 1 / 2) / 5) * (2 + (z' : ℂ).re) with hm'
  have hmpos : 0 < m := mul_pos (by linarith) (by linarith)
  have hmpos' : 0 < m' := mul_pos (by linarith) (by linarith)
  have hmm : m = m' := by
    have := congrArg norm h₁
    rwa [norm_mul, norm_mul, norm_pow, norm_pow, Circle.norm_coe, Circle.norm_coe, one_pow,
      mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hmpos, abs_of_pos hmpos'] at this
  rw [← hmm] at h₁
  have hsq : (z : ℂ) ^ 2 = (z' : ℂ) ^ 2 :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hmpos.ne') h₁
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with he | he
  · have hzz : z = z' := Circle.ext he
    subst hzz
    have huu : (u : ℝ) = u' := by
      have h3 : 0 < 2 + (z : ℂ).re := by linarith
      have := mul_right_cancel₀ h3.ne' hmm
      linarith
    have hss : (s : ℝ) = s' := by linarith
    rw [Subtype.ext hss, Subtype.ext huu]
  · exfalso
    have hre : (z : ℂ).re = -(z' : ℂ).re := by rw [he, Complex.neg_re]
    have him : (z : ℂ).im = -(z' : ℂ).im := by rw [he, Complex.neg_im]
    rw [hm, hm', hre] at hmm
    rw [him] at h₂
    have hx : (z' : ℂ).re ^ 2 ≤ 4 / 81 := by
      nlinarith [sq_nonneg ((z' : ℂ).re), sq_nonneg ((u : ℝ) - u'), mul_self_nonneg
        ((z' : ℂ).re * (2 + ((u : ℝ) + u' - 1) / 5))]
    have hy : (z' : ℂ).im ^ 2 ≤ 1 / 25 := by
      nlinarith [sq_nonneg ((s : ℝ) - s')]
    nlinarith

def doublePointLink : FramedLink (ℂ × 𝕀) where
  ι := Unit
  toFun _ := ⟨doublePointMap, continuous_doublePointMap⟩
  injective := by
    rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, x'⟩ h
    exact congrArg (Prod.mk ()) (doublePointMap_injective h)

def circleI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩

theorem circleI_coe : (circleI : ℂ) = Complex.I :=
  rfl

theorem doublePointLink_core_double :
    core doublePointLink () circleI = core doublePointLink () (-circleI) := by
  simp only [core, doublePointLink, doublePointMap, ContinuousMap.coe_mk, Circle.coe_neg,
    circleI_coe, Complex.neg_re, Complex.I_re, neg_zero, neg_sq]

theorem not_injective_core_doublePointLink :
    Fintype.card doublePointLink.ι = 1 ∧ IsVertical doublePointLink ∧
      ¬(Function.uncurry (core doublePointLink)).Injective :=
  ⟨Fintype.card_unit, fun _ _ _ => rfl, fun h =>
    Circle.neg_ne_self circleI (congrArg Prod.snd (h (a₁ := ((), -circleI))
      (a₂ := ((), circleI)) doublePointLink_core_double.symm))⟩

end StackingFurtherChecks
