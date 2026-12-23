import Canon.Skein.Algebra.Stacking
import Mathlib.Topology.Homotopy.Lifting


noncomputable section

open Set SurfaceFramedLink unitInterval Kauffman
open scoped Manifold ContDiff

local notation "𝕀" => Ioo (-1 : ℝ) 1
local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

namespace StackingPuncturedPlaneExample

def puncturedOpens : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

abbrev PuncturedPlane : Type := puncturedOpens

theorem fact_finrank_complex : Fact (Module.finrank ℝ ℂ = 2) :=
  ⟨Complex.finrank_real_complex⟩

attribute [local instance] fact_finrank_complex

def thickOrientation :
    ManifoldOrientation (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (PuncturedPlane × 𝕀) :=
  ManifoldOrientation.ofSingleChart (fun _ _ => rfl) (Module.finBasis ℝ (ℂ × ℝ)).orientation

def radius (u : I) : ℝ := 1 + ((u : ℝ) - 1 / 2) / 2

theorem radius_pos (u : I) : 0 < radius u := by
  unfold radius
  linarith [u.2.1]

theorem radius_half : radius ½ = 1 := by
  show 1 + ((1 / 2 : ℝ) - 1 / 2) / 2 = 1
  norm_num

theorem mul_mem_punctured (u : I) (θ : Circle) :
    ((radius u : ℝ) : ℂ) * (θ : ℂ) ∈ puncturedOpens :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (radius_pos u).ne') (Circle.coe_ne_zero θ)

def circleLink : FramedLink (PuncturedPlane × 𝕀) where
  ι := Unit
  toFun _ := ⟨fun x => (⟨((radius x.2.2 : ℝ) : ℂ) * (x.1 : ℂ), mul_mem_punctured x.2.2 x.1⟩,
    ⟨(x.2.1 : ℝ) - 1 / 2, by constructor <;> linarith [x.2.1.2.1, x.2.1.2.2]⟩), by
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
      · unfold radius
        fun_prop
      · fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, θ, s, u⟩ ⟨⟨⟩, θ', s', u'⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have h₁' : ((radius u : ℝ) : ℂ) * (θ : ℂ) = ((radius u' : ℝ) : ℂ) * (θ' : ℂ) :=
      congrArg Subtype.val h₁
    have h₂' : (s : ℝ) - 1 / 2 = (s' : ℝ) - 1 / 2 := congrArg Subtype.val h₂
    have hn := congrArg norm h₁'
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (radius_pos u), abs_of_pos (radius_pos u')] at hn
    obtain rfl : u = u' := Subtype.ext (by unfold radius at hn; linarith)
    obtain rfl : θ = θ' :=
      Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (radius_pos u).ne') h₁')
    obtain rfl : s = s' := Subtype.ext (by linarith)
    rfl

theorem coe_core_circleLink (θ : Circle) :
    ((core circleLink () θ : PuncturedPlane) : ℂ) = θ := by
  show ((radius ½ : ℝ) : ℂ) * (θ : ℂ) = θ
  rw [radius_half, Complex.ofReal_one, one_mul]

theorem uncurry_core_circleLink_injective : (Function.uncurry (core circleLink)).Injective := by
  rintro ⟨⟨⟩, θ⟩ ⟨⟨⟩, θ'⟩ h
  have h' : ((core circleLink () θ : PuncturedPlane) : ℂ) = core circleLink () θ' :=
    congrArg Subtype.val h
  rw [coe_core_circleLink, coe_core_circleLink] at h'
  exact congrArg (Prod.mk ()) (Circle.ext h')

def toCircle (p : PuncturedPlane) : Circle :=
  ⟨(p : ℂ) / ((‖(p : ℂ)‖ : ℝ) : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.2 p.2))⟩

theorem continuous_toCircle : Continuous toCircle :=
  Continuous.subtype_mk (continuous_subtype_val.div (Complex.continuous_ofReal.comp
    (continuous_norm.comp continuous_subtype_val))
    fun p => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 p.2)) _

theorem coe_toCircle_of_norm_eq_one {p : PuncturedPlane} (h : ‖(p : ℂ)‖ = 1) :
    ((toCircle p : Circle) : ℂ) = p := by
  show (p : ℂ) / ((‖(p : ℂ)‖ : ℝ) : ℂ) = p
  rw [h, Complex.ofReal_one, div_one]

theorem exists_eq_neg {g : Circle → ℝ} (hg : Continuous g) : ∃ c, g c = g (-c) := by
  have hc : Continuous fun z => g z - g (-z) := hg.sub (hg.comp continuous_neg)
  have h1 : g (-1) - g (-(-1)) = -(g 1 - g (-1)) := by rw [neg_neg, neg_sub]
  have h0 : (0 : ℝ) ∈ range fun z => g z - g (-z) := by
    rcases le_total (g 1 - g (-1)) 0 with h | h
    · exact intermediate_value_univ 1 (-1) hc ⟨h, by rw [h1]; linarith⟩
    · exact intermediate_value_univ (-1) 1 hc ⟨by rw [h1]; linarith, h⟩
  obtain ⟨c, hc0⟩ := h0
  exact ⟨c, sub_eq_zero.1 hc0⟩

def circleToClosedBall (z : Circle) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨z, by rw [Metric.mem_closedBall, dist_zero_right, Circle.norm_coe]⟩

theorem smul_mem_closedBall (r : I) (z : Circle) :
    ((r : ℝ) : ℂ) * (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.2.1]
  exact r.2.2

theorem not_isTrivialCurve_core_circleLink :
    ¬Surface.BoundsDisk (range (core circleLink ())) := by
  rintro ⟨e, he, hC⟩
  have hon : ∀ z : Circle, ‖((e (circleToClosedBall z) : PuncturedPlane) : ℂ)‖ = 1 := by
    intro z
    have hz : e (circleToClosedBall z) ∈ e '' {w | ‖(w : ℂ)‖ = 1} :=
      ⟨_, Circle.norm_coe z, rfl⟩
    rw [hC] at hz
    obtain ⟨θ, hθ⟩ := hz
    rw [← hθ, coe_core_circleLink]
    exact Circle.norm_coe θ
  let H : C(I × Circle, Circle) :=
    ⟨fun p => toCircle (e ⟨((p.1 : ℝ) : ℂ) * p.2, smul_mem_closedBall p.1 p.2⟩),
      continuous_toCircle.comp (he.continuous.comp (Continuous.subtype_mk
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp continuous_snd)) _))⟩
  obtain ⟨r₀, hr₀⟩ :=
    Circle.exp_surjective (toCircle (e ⟨0, Metric.mem_closedBall_self zero_le_one⟩))
  have H_0 : ∀ z, H (0, z) = Circle.exp (ContinuousMap.const Circle r₀ z) := by
    intro z
    rw [ContinuousMap.const_apply, hr₀]
    refine congrArg (fun w => toCircle (e w)) (Subtype.ext ?_)
    show (((0 : I) : ℝ) : ℂ) * z = 0
    rw [Set.Icc.coe_zero, Complex.ofReal_zero, zero_mul]
  set G := Circle.isCoveringMap_exp.liftHomotopy H (ContinuousMap.const Circle r₀) H_0
  have hG : ∀ z, Circle.exp (G (1, z)) = toCircle (e (circleToClosedBall z)) := by
    intro z
    have h := congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H _ H_0) (1, z)
    rw [Function.comp_apply] at h
    rw [h]
    refine congrArg (fun w => toCircle (e w)) (Subtype.ext ?_)
    show (((1 : I) : ℝ) : ℂ) * z = z
    rw [Set.Icc.coe_one, Complex.ofReal_one, one_mul]
  obtain ⟨c, hc⟩ := exists_eq_neg (g := fun z => G (1, z))
    (G.continuous.comp (continuous_const.prodMk continuous_id))
  have h1 : toCircle (e (circleToClosedBall c)) = toCircle (e (circleToClosedBall (-c))) := by
    rw [← hG, ← hG]
    exact congrArg Circle.exp hc
  have h2 : e (circleToClosedBall c) = e (circleToClosedBall (-c)) := by
    apply Subtype.ext
    calc ((e (circleToClosedBall c) : PuncturedPlane) : ℂ)
        = ((toCircle (e (circleToClosedBall c)) : Circle) : ℂ) :=
          (coe_toCircle_of_norm_eq_one (hon c)).symm
      _ = ((toCircle (e (circleToClosedBall (-c))) : Circle) : ℂ) := by rw [h1]
      _ = _ := coe_toCircle_of_norm_eq_one (hon (-c))
  have h3 : (c : ℂ) = ((-c : Circle) : ℂ) :=
    congrArg (fun w : Metric.closedBall (0 : ℂ) 1 => (w : ℂ)) (he.injective h2)
  exact Circle.neg_ne_self c (Circle.ext h3).symm

theorem isSimpleDiagram_circleLink : IsSimpleDiagram circleLink :=
  ⟨fun _ _ _ => rfl, uncurry_core_circleLink_injective,
    fun _ => not_isTrivialCurve_core_circleLink⟩

theorem offCentre_mem (u : I) (θ : Circle) :
    (2 : ℂ) + ((radius u / 2 : ℝ) : ℂ) * (θ : ℂ) ∈ puncturedOpens := by
  show (2 : ℂ) + ((radius u / 2 : ℝ) : ℂ) * (θ : ℂ) ≠ 0
  intro h
  have h' : ((radius u / 2 : ℝ) : ℂ) * (θ : ℂ) = -2 := by linear_combination h
  have hn := congrArg norm h'
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_neg,
    abs_of_pos (half_pos (radius_pos u))] at hn
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  unfold radius at hn
  linarith [u.2.2]

def offCentreLink : FramedLink (PuncturedPlane × 𝕀) where
  ι := Unit
  toFun _ := ⟨fun x => (⟨2 + ((radius x.2.2 / 2 : ℝ) : ℂ) * (x.1 : ℂ), offCentre_mem x.2.2 x.1⟩,
    ⟨(x.2.1 : ℝ) - 1 / 2, by constructor <;> linarith [x.2.1.2.1, x.2.1.2.2]⟩), by
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
      · unfold radius
        fun_prop
      · fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, θ, s, u⟩ ⟨⟨⟩, θ', s', u'⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have h₁'' : (2 : ℂ) + ((radius u / 2 : ℝ) : ℂ) * (θ : ℂ) =
        2 + ((radius u' / 2 : ℝ) : ℂ) * (θ' : ℂ) := congrArg Subtype.val h₁
    have h₁' := add_left_cancel h₁''
    have h₂' : (s : ℝ) - 1 / 2 = (s' : ℝ) - 1 / 2 := congrArg Subtype.val h₂
    have hn := congrArg norm h₁'
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (half_pos (radius_pos u)), abs_of_pos (half_pos (radius_pos u'))] at hn
    obtain rfl : u = u' := Subtype.ext (by unfold radius at hn; linarith)
    obtain rfl : θ = θ' := Circle.ext (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (half_pos (radius_pos u)).ne') h₁')
    obtain rfl : s = s' := Subtype.ext (by linarith)
    rfl

theorem coe_core_offCentreLink (θ : Circle) :
    ((core offCentreLink () θ : PuncturedPlane) : ℂ) = 2 + ((1 / 2 : ℝ) : ℂ) * (θ : ℂ) := by
  show (2 : ℂ) + ((radius ½ / 2 : ℝ) : ℂ) * (θ : ℂ) = 2 + ((1 / 2 : ℝ) : ℂ) * (θ : ℂ)
  rw [radius_half]

def smallDisc (z : Metric.closedBall (0 : ℂ) 1) : PuncturedPlane :=
  ⟨2 + ((1 / 2 : ℝ) : ℂ) * (z : ℂ), by
    show (2 : ℂ) + ((1 / 2 : ℝ) : ℂ) * (z : ℂ) ≠ 0
    intro h
    have h' : ((1 / 2 : ℝ) : ℂ) * (z : ℂ) = -2 := by linear_combination h
    have hn := congrArg norm h'
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg] at hn
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have h12 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
    rw [h12] at hn
    linarith⟩

theorem isEmbedding_smallDisc : Topology.IsEmbedding smallDisc := by
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · exact Continuous.subtype_mk (continuous_const.add (continuous_const.mul
      continuous_subtype_val)) _
  · intro z w h
    have h' : (2 : ℂ) + ((1 / 2 : ℝ) : ℂ) * (z : ℂ) = 2 + ((1 / 2 : ℝ) : ℂ) * (w : ℂ) :=
      congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by norm_num))
      (add_left_cancel h'))

theorem isTrivialCurve_core_offCentreLink : Surface.BoundsDisk (range (core offCentreLink ())) := by
  refine ⟨smallDisc, isEmbedding_smallDisc, ?_⟩
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, Subtype.ext (coe_core_offCentreLink _)⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨circleToClosedBall θ, Circle.norm_coe θ, Subtype.ext (coe_core_offCentreLink θ).symm⟩

theorem injective_core_offCentreLink_and_not_isSimpleDiagram :
    (Function.uncurry (core offCentreLink)).Injective ∧ ¬IsSimpleDiagram offCentreLink := by
  refine ⟨?_, fun h => h.2.2 () ?_⟩
  · rintro ⟨⟨⟩, θ⟩ ⟨⟨⟩, θ'⟩ h
    have h' : ((core offCentreLink () θ : PuncturedPlane) : ℂ) = core offCentreLink () θ' :=
      congrArg Subtype.val h
    rw [coe_core_offCentreLink, coe_core_offCentreLink] at h'
    exact congrArg (Prod.mk ()) (Circle.ext (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (by norm_num)) (add_left_cancel h')))
  · exact isTrivialCurve_core_offCentreLink

end StackingPuncturedPlaneExample
