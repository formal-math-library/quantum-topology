import Canon.Skein.Teichmuller.Higher.Lamination
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Canon.Topology.Surface.MarkedSurface.Triangulation

noncomputable section

open Set unitInterval CombinatorialTriangulation Real Topology
open scoped Manifold

namespace QT.Witnesses.Skein.Teichmuller.Higher.Lamination

section Winding

open Set Real

/-- The square `[0,1]²`. -/
abbrev Sq : Type := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1

/-- The point `1/2` of `[0,1]`. -/
def half : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

/-- `Circle.exp : ℝ → S¹` is a covering map. -/
theorem isCoveringMap_circleExp : IsCoveringMap Circle.exp := by
  have := (AddCircle.isCoveringMap_coe (2 * π)).homeomorph_comp AddCircle.homeomorphCircle'
  convert this using 1
  funext x
  exact (AddCircle.homeomorphCircle'_apply_mk x).symm

/-- A continuous function `I → ℝ` with values in `2πℤ` is constant. -/
theorem eq_of_forall_mem_zmul {f : I → ℝ} (hf : Continuous f)
    (h : ∀ t, ∃ m : ℤ, f t = m * (2 * π)) : f 0 = f 1 := by
  have key : ∀ a b : I, ∀ m₀ m₁ : ℤ, f a = m₀ * (2 * π) → f b = m₁ * (2 * π) → ¬m₀ < m₁ := by
    intro a b m₀ m₁ ha hb hlt
    have hπ := pi_pos
    have hm : (m₀ : ℝ) + 1 ≤ m₁ := by exact_mod_cast hlt
    obtain ⟨t, ht⟩ := intermediate_value_univ a b hf
      (show ((m₀ : ℝ) + 1 / 2) * (2 * π) ∈ Icc (f a) (f b) from
        ⟨by rw [ha]; nlinarith, by rw [hb]; nlinarith⟩)
    obtain ⟨m, hm'⟩ := h t
    have h2 : ((m₀ : ℝ) + 1 / 2) = m :=
      mul_right_cancel₀ (by positivity : (2 * π) ≠ 0) (ht.symm.trans hm')
    have h3 : (2 * m₀ + 1 : ℤ) = 2 * m := by
      have : (2 * m₀ + 1 : ℝ) = 2 * m := by linarith
      exact_mod_cast this
    omega
  obtain ⟨m₀, h₀⟩ := h 0
  obtain ⟨m₁, h₁⟩ := h 1
  rcases lt_trichotomy m₀ m₁ with hlt | rfl | hlt
  · exact (key 0 1 m₀ m₁ h₀ h₁ hlt).elim
  · rw [h₀, h₁]
  · exact (key 1 0 m₁ m₀ h₁ h₀ hlt).elim

/-- Two points of the circle which scale the same nonzero `z` to itself are equal. -/
theorem circle_eq_of_mul_norm {a b : Circle} {z : ℂ} (hz : z ≠ 0) (ha : (a : ℂ) * ‖z‖ = z)
    (hb : (b : ℂ) * ‖z‖ = z) : a = b :=
  Circle.ext (mul_right_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 hz) (ha.trans hb.symm))

/-- Lifts along `Circle.exp` of the same point differ by a multiple of `2π`. -/
theorem exists_sub_eq_zmul {a b : ℝ} (h : Circle.exp a = Circle.exp b) :
    ∃ m : ℤ, a - b = m * (2 * π) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  exact ⟨m, by rw [hm]; ring⟩

/-- The direction `z / ‖z‖` of a nowhere-zero continuous map to `ℂ`. -/
def normC {Y : Type*} [TopologicalSpace Y] (F : C(Y, ℂ)) (hF : ∀ y, F y ≠ 0) : C(Y, Circle) where
  toFun y := ⟨F y / ‖F y‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hF y))])⟩
  continuous_toFun := continuous_induced_rng.2 <|
    F.continuous.div (Complex.continuous_ofReal.comp F.continuous.norm) fun y => by
      exact_mod_cast norm_ne_zero_iff.2 (hF y)

theorem normC_mul {Y : Type*} [TopologicalSpace Y] (F : C(Y, ℂ)) (hF : ∀ y, F y ≠ 0) (y : Y) :
    (normC F hF y : ℂ) * ‖F y‖ = F y :=
  div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 (hF y))

/-- The square `[0,1]²` inside `ℂ`. -/
def toC (p : Sq) : ℂ := (p.1 : ℝ) + (p.2 : ℝ) * Complex.I

theorem continuous_toC : Continuous toC := by unfold toC; fun_prop

theorem toC_injective : Function.Injective toC := by
  intro p q h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [toC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add] at hre him
  exact Prod.ext (Subtype.ext hre) (Subtype.ext him)

/-- The angle `2πt + π/4`. -/
def circAngle (t : ℝ) : ℝ := 2 * π * t + π / 4

/-- The circle of radius `1/4` around the centre of the square, starting at angle `π/4`. -/
def circPt (t : I) : Sq :=
  (⟨1 / 2 + cos (circAngle t) / 4, by
      constructor <;> linarith [neg_one_le_cos (circAngle t), cos_le_one (circAngle t)]⟩,
    ⟨1 / 2 + sin (circAngle t) / 4, by
      constructor <;> linarith [neg_one_le_sin (circAngle t), sin_le_one (circAngle t)]⟩)

/-- The centre of the square. -/
def sqCenter : Sq := (half, half)

theorem continuous_circPt : Continuous circPt := by
  unfold circPt circAngle
  fun_prop

theorem circPt_ne_center (t : I) : circPt t ≠ sqCenter := by
  intro h
  have h1 := congrArg (fun p : Sq => (p.1 : ℝ)) h
  have h2 := congrArg (fun p : Sq => (p.2 : ℝ)) h
  simp only [circPt, sqCenter, half] at h1 h2
  have hc : cos (circAngle t) = 0 := by linarith
  have hs : sin (circAngle t) = 0 := by linarith
  have := sin_sq_add_cos_sq (circAngle t)
  rw [hc, hs] at this
  norm_num at this

theorem circPt_one : circPt 1 = circPt 0 := by
  have h : circAngle ((1 : I) : ℝ) = circAngle ((0 : I) : ℝ) + 2 * π := by
    simp only [circAngle, Icc.coe_one, Icc.coe_zero]; ring
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [circPt, h, cos_add_two_pi]
  · simp only [circPt, h, sin_add_two_pi]

theorem circPt_symm (t : I) : circPt (σ t) = (circPt t).swap := by
  have h : circAngle ((σ t : I) : ℝ) = (π / 2 - circAngle t) + 2 * π := by
    simp only [circAngle, coe_symm_eq]; ring
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [circPt, Prod.swap, h, cos_add_two_pi, cos_pi_div_two_sub]
  · simp only [circPt, Prod.swap, h, sin_add_two_pi, sin_pi_div_two_sub]

/-- The vector from the image of the centre to the image of the small circle. -/
def discDir (φ : C(I × I, Sq)) (t : I) : ℂ := toC (φ (circPt t)) - toC (φ sqCenter)

theorem discDir_ne_zero {φ : C(I × I, Sq)} (hφ : Function.Injective φ) (t : I) : discDir φ t ≠ 0 :=
  sub_ne_zero.2 fun h => circPt_ne_center t (hφ (toC_injective h))

/-- `φ` is a positive disc: an embedding along which the small circle winds positively. -/
def IsPositiveDisc (φ : C(I × I, Sq)) : Prop :=
  IsEmbedding φ ∧
    ∃ G : C(I, ℝ), (∀ t, (Circle.exp (G t) : ℂ) * ‖discDir φ t‖ = discDir φ t) ∧ G 0 < G 1

/-- The identity of the square is a positive disc. -/
theorem isPositiveDisc_id : IsPositiveDisc (ContinuousMap.id Sq) := by
  refine ⟨IsEmbedding.id, ⟨fun t => circAngle t, by unfold circAngle; fun_prop⟩, fun t => ?_, ?_⟩
  · have hd : discDir (ContinuousMap.id Sq) t = ((1 / 4 : ℝ) : ℂ) * Circle.exp (circAngle t) := by
      apply Complex.ext <;>
        simp only [discDir, toC, circPt, one_div, ContinuousMap.id_apply, Complex.ofReal_add,
          Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_cos,
          Complex.ofReal_sin, sqCenter, half, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.inv_re, Complex.inv_im, Complex.re_ofNat, Complex.im_ofNat,
          Complex.normSq_ofNat, div_self_mul_self', Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
          Complex.sin_ofReal_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul,
          neg_zero, zero_div, add_zero, zero_add, sub_self, sub_zero, add_sub_cancel_left,
          Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring
    rw [hd, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg
      (by norm_num)]
    simp only [ContinuousMap.coe_mk]
    ring
  · show circAngle ((0 : I) : ℝ) < circAngle ((1 : I) : ℝ)
    simp only [circAngle, Icc.coe_zero, Icc.coe_one]
    linarith [pi_pos]

/-- The direction `F(c_t) - F(c)` of `F : I × I → ℂ` along the small circle around the centre. -/
def windDir (F : I × I → ℂ) (t : I) : ℂ := F (circPt t) - F sqCenter

/-- `F` winds positively: its direction along the small circle has an increasing lift. -/
def WindsPos (F : I × I → ℂ) : Prop :=
  ∃ G : C(I, ℝ), (∀ t, (Circle.exp (G t) : ℂ) * ‖windDir F t‖ = windDir F t) ∧ G 0 < G 1

theorem windDir_ne_zero {F : I × I → ℂ} (hF : Function.Injective F) (t : I) : windDir F t ≠ 0 :=
  sub_ne_zero.2 fun h => circPt_ne_center t (hF h)

theorem windsPos_add_const (F : I × I → ℂ) (k : ℂ) : WindsPos (fun p => F p + k) ↔ WindsPos F := by
  have : windDir (fun p => F p + k) = windDir F := funext fun t => add_sub_add_right_eq_sub _ _ _
  rw [WindsPos, WindsPos, this]

/-- Positive winding is preserved along isotopies through injective maps. -/
theorem windsPos_isotopy (H : C(I × (I × I), ℂ)) (hH : ∀ t, Function.Injective (H.curry t))
    (h0 : WindsPos (H.curry 0)) : WindsPos (H.curry 1) := by
  obtain ⟨G, hG, hlt⟩ := h0
  let F : C(I × I, ℂ) :=
    ⟨fun x => H (x.1, circPt x.2) - H (x.1, sqCenter),
      (H.continuous.comp (continuous_fst.prodMk (continuous_circPt.comp continuous_snd))).sub
        (H.continuous.comp (continuous_fst.prodMk continuous_const))⟩
  have hF : ∀ x, F x ≠ 0 := fun x => windDir_ne_zero (F := H.curry x.1) (hH x.1) x.2
  let K := normC F hF
  have H_0 : ∀ a, K (0, a) = Circle.exp (G a) := fun a =>
    circle_eq_of_mul_norm (hF (0, a)) (normC_mul F hF (0, a)) (hG a)
  let L := isCoveringMap_circleExp.liftHomotopy K G H_0
  have hL : ∀ x, Circle.exp (L x) = K x := fun x =>
    congr_fun (isCoveringMap_circleExp.liftHomotopy_lifts K G H_0) x
  have hF1 : ∀ s : I, F (s, 1) = F (s, 0) := fun s => by
    show H (s, circPt 1) - _ = H (s, circPt 0) - _
    rw [circPt_one]
  have hK : ∀ s : I, K (s, 1) = K (s, 0) := fun s => Circle.ext (by
    show F (s, 1) / (‖F (s, 1)‖ : ℂ) = F (s, 0) / ‖F (s, 0)‖
    rw [hF1])
  let d : I → ℝ := fun s => L (s, 1) - L (s, 0)
  have hd : d 0 = d 1 := eq_of_forall_mem_zmul
    ((L.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (L.continuous.comp (continuous_id.prodMk continuous_const)))
    fun s => exists_sub_eq_zmul (by rw [hL, hL, hK])
  have hd0 : d 0 = G 1 - G 0 := by
    simp only [d, L, isCoveringMap_circleExp.liftHomotopy_zero]
  refine ⟨L.comp ⟨fun t => (1, t), continuous_const.prodMk continuous_id⟩, fun t => ?_, ?_⟩
  · show (Circle.exp (L (1, t)) : ℂ) * _ = _
    rw [hL]
    exact normC_mul F hF (1, t)
  · change L (1, 0) < L (1, 1)
    have : L (1, 1) - L (1, 0) = G 1 - G 0 := hd.symm.trans hd0
    linarith

/-- The mirror of an injective positively winding map does not wind positively. -/
theorem not_windsPos_swap {F : I × I → ℂ} (hF : Function.Injective F) (h : WindsPos F) :
    ¬WindsPos (F ∘ Prod.swap) := by
  rintro ⟨G', hG', hlt'⟩
  obtain ⟨G, hG, hlt⟩ := h
  have hdir : ∀ t, windDir (F ∘ Prod.swap) t = windDir F (σ t) := fun t => by
    simp only [windDir, Function.comp_apply, circPt_symm]
    rfl
  have hm : ∀ t, ∃ m : ℤ, G' t - G (σ t) = m * (2 * π) := fun t =>
    exists_sub_eq_zmul (circle_eq_of_mul_norm (windDir_ne_zero hF (σ t))
      (by rw [← hdir]; exact hG' t) (hG (σ t)))
  have := eq_of_forall_mem_zmul (f := fun t => G' t - G (σ t))
    (G'.continuous.sub (G.continuous.comp continuous_symm)) hm
  simp only [symm_zero, symm_one] at this
  linarith

/-- An orientation-preserving similarity `p ↦ a + w (p₁ + p₂ i)` winds positively. -/
theorem windsPos_affine (a w : ℂ) :
    WindsPos fun p : I × I => a + w * ((p.1 : ℝ) + (p.2 : ℝ) * Complex.I) := by
  obtain ⟨-, G, hG, hlt⟩ := isPositiveDisc_id
  have hd : ∀ t, windDir (fun p : I × I => a + w * ((p.1 : ℝ) + (p.2 : ℝ) * Complex.I)) t =
      w * discDir (ContinuousMap.id Sq) t := fun t => by
    simp only [windDir, discDir, toC, ContinuousMap.id_apply]
    ring
  have hw' : (Circle.exp (Complex.arg w) : ℂ) * ‖w‖ = w := by
    rw [Circle.coe_exp, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I w
  refine ⟨⟨fun t => G t + Complex.arg w, G.continuous.add continuous_const⟩, fun t => ?_, ?_⟩
  · show (Circle.exp (G t + Complex.arg w) : ℂ) * _ = _
    rw [hd, Circle.exp_add, Circle.coe_mul, norm_mul, Complex.ofReal_mul]
    calc _ = ((Circle.exp (Complex.arg w) : ℂ) * ‖w‖) *
          ((Circle.exp (G t) : ℂ) * ‖discDir (ContinuousMap.id Sq) t‖) := by ring
      _ = _ := by rw [hw', hG t]
  · show G 0 + _ < G 1 + _
    linarith

/-- A continuous function on a preconnected space with values in `2πℤ` is constant. -/
theorem eq_of_forall_mem_zmul' {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → ℝ} (hf : Continuous f) (h : ∀ x, ∃ m : ℤ, f x = m * (2 * π)) (a b : X) :
    f a = f b := by
  have key : ∀ a b : X, ∀ m₀ m₁ : ℤ, f a = m₀ * (2 * π) → f b = m₁ * (2 * π) → ¬m₀ < m₁ := by
    intro a b m₀ m₁ ha hb hlt
    have hπ := pi_pos
    have hm : (m₀ : ℝ) + 1 ≤ m₁ := by exact_mod_cast hlt
    obtain ⟨t, ht⟩ := intermediate_value_univ a b hf
      (show ((m₀ : ℝ) + 1 / 2) * (2 * π) ∈ Icc (f a) (f b) from
        ⟨by rw [ha]; nlinarith, by rw [hb]; nlinarith⟩)
    obtain ⟨m, hm'⟩ := h t
    have h2 : ((m₀ : ℝ) + 1 / 2) = m :=
      mul_right_cancel₀ (by positivity : (2 * π) ≠ 0) (ht.symm.trans hm')
    have h3 : (2 * m₀ + 1 : ℤ) = 2 * m := by
      have : (2 * m₀ + 1 : ℝ) = 2 * m := by linarith
      exact_mod_cast this
    omega
  obtain ⟨m₀, h₀⟩ := h a
  obtain ⟨m₁, h₁⟩ := h b
  rcases lt_trichotomy m₀ m₁ with hlt | rfl | hlt
  · exact (key a b m₀ m₁ h₀ h₁ hlt).elim
  · rw [h₀, h₁]
  · exact (key b a m₁ m₀ h₁ h₀ hlt).elim

end Winding

/-- The torus. -/
abbrev Torus : Type := Circle × Circle

/-- The once-punctured torus `S¹ × S¹ ∖ {(1, 1)}`. -/
def torusPunctured : PuncturedSurface ((𝓡 1).prod (𝓡 1)) Torus where
  punctures := {(1, 1)}
  meets_boundary x hx := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  finrank_eq := by simp [Module.finrank_prod]
  compactSpace := inferInstance
  t2Space := inferInstance

/-- The once-punctured torus: two faces, side `i` of each carrying the edge `i`. -/
abbrev torusΔ : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- `s ↦ e^{2πis}`. -/
def ang (s : ℝ) : Circle := Circle.exp (2 * π * s)

theorem continuous_ang : Continuous ang := Circle.exp.continuous.comp (by fun_prop)

theorem ang_zero : ang 0 = 1 := by simp [ang]

theorem ang_one : ang 1 = 1 := by simp [ang]

theorem ang_eq_iff {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    ang s = ang s' ↔ s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have e : s = s' + m := by nlinarith [pi_pos]
    have h1 : (m : ℝ) ≤ 1 := by linarith [hs.2, hs'.1]
    have h2 : -1 ≤ (m : ℝ) := by linarith [hs.1, hs'.2]
    have h1' : m ≤ 1 := by exact_mod_cast h1
    have h2' : -1 ≤ m := by exact_mod_cast h2
    interval_cases m
    · right; left; constructor <;> push_cast at e <;> linarith [hs.1, hs'.2]
    · left; simpa using e
    · right; right; constructor <;> push_cast at e <;> linarith [hs.2, hs'.1]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [ang_zero, ang_one]
    · rw [ang_zero, ang_one]

theorem ang_eq_one_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ang s = 1 ↔ s = 0 ∨ s = 1 := by
  rw [← ang_zero, ang_eq_iff hs ⟨le_rfl, zero_le_one⟩]
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact absurd h zero_ne_one
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h, rfl⟩)

theorem exists_ang (a : Circle) : ∃ s ∈ Ico (0 : ℝ) 1, ang s = a := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective a
  refine ⟨Int.fract (θ / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * π)⌋, ?_⟩⟩
  rw [Int.fract]
  push_cast
  field_simp
  ring

/-- The point of the square hit by the point `x` of face `f`. -/
def sq (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) : ℝ × ℝ :=
  if f = 0 then (x.1 1 + x.1 2, x.1 2) else (x.1 0, 1 - x.1 2)

theorem sq_zero (x : stdSimplex ℝ (Fin 3)) : sq 0 x = (x.1 1 + x.1 2, x.1 2) := rfl

theorem sq_one (x : stdSimplex ℝ (Fin 3)) : sq 1 x = (x.1 0, 1 - x.1 2) := rfl

theorem sum_three (x : stdSimplex ℝ (Fin 3)) : x.1 0 + x.1 1 + x.1 2 = 1 := by
  have := x.2.2
  rwa [Fin.sum_univ_three] at this

/-- The gluing of the two faces onto the torus, vertices included. -/
def torusMap : C(Σ _ : Fin 2, stdSimplex ℝ (Fin 3), Torus) where
  toFun p := (ang (sq p.1 p.2).1, ang (sq p.1 p.2).2)
  continuous_toFun := by
    refine continuous_sigma fun f => ?_
    have hc : ∀ j, Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 j :=
      fun j => (continuous_apply j).comp continuous_subtype_val
    fin_cases f
    · exact (continuous_ang.comp ((hc 1).add (hc 2))).prodMk (continuous_ang.comp (hc 2))
    · exact (continuous_ang.comp (hc 0)).prodMk
        (continuous_ang.comp (continuous_const.sub (hc 2)))

theorem torusMap_apply (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) :
    torusMap ⟨f, x⟩ = (ang (sq f x).1, ang (sq f x).2) := rfl

/-- A vertex of a face is sent to the puncture. -/
theorem torusMap_vertex (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) {j : Fin 3} (hj : x.1 j = 1) :
    torusMap ⟨f, x⟩ = (1, 1) := by
  have h0 := x.2.1 0
  have h1 := x.2.1 1
  have h2 := x.2.1 2
  have hs := sum_three x
  rw [torusMap_apply]
  fin_cases f <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢ <;>
    simp only [sq_zero, sq_one] <;>
    first
    | (rw [show x.1 1 + x.1 2 = 0 by linarith, show x.1 2 = 0 by linarith, ang_zero])
    | (rw [show x.1 1 + x.1 2 = 1 by linarith, show x.1 2 = 0 by linarith, ang_zero, ang_one])
    | (rw [show x.1 1 + x.1 2 = 1 by linarith, hj, ang_one])
    | (rw [hj, show (1 : ℝ) - x.1 2 = 1 by linarith, ang_one])
    | (rw [show x.1 0 = 0 by linarith, show (1 : ℝ) - x.1 2 = 1 by linarith, ang_zero, ang_one])
    | (rw [show x.1 0 = 0 by linarith, hj, sub_self, ang_zero])

/-- Only the vertices of the faces are sent to the puncture. -/
theorem torusMap_ne (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) (hx : ∀ j, x.1 j ≠ 1) :
    torusMap ⟨f, x⟩ ≠ (1, 1) := by
  have h0 := x.2.1 0
  have h1 := x.2.1 1
  have h2 := x.2.1 2
  have hs := sum_three x
  rw [torusMap_apply]
  intro h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  fin_cases f
  · simp only [Fin.zero_eta, sq_zero] at ha hb
    rw [ang_eq_one_iff ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hx 0 (by linarith)
    · exact hx 2 hb
    · exact hx 1 (by linarith)
    · exact hx 2 hb
  · simp only [Fin.mk_one, sq_one] at ha hb
    rw [ang_eq_one_iff ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hx 2 (by linarith)
    · exact hx 1 (by linarith)
    · exact hx 0 ha
    · exact hx 0 ha

theorem ang_eq_of {s s' : ℝ} (h : s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0)) :
    ang s = ang s' := by
  rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [ang_zero, ang_one]
  · rw [ang_zero, ang_one]

/-- The point `(a, b, c)` of the triangle. -/
def mk3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    stdSimplex ℝ (Fin 3) :=
  ⟨![a, b, c], fun j => by fin_cases j <;> simpa, by simpa [Fin.sum_univ_three] using h⟩

theorem ext3 {x y : stdSimplex ℝ (Fin 3)} (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1)
    (h2 : x.1 2 = y.1 2) : x = y :=
  Subtype.ext (funext fun j => by fin_cases j <;> assumption)

theorem mem_carrier {z : Torus} : z ∈ torusPunctured.carrier ↔ z ≠ (1, 1) := by
  simp [PuncturedSurface.carrier, torusPunctured]

/-- The faces minus their vertices inside the faces. -/
def incl : torusΔ.CutSurface → Σ _ : Fin 2, stdSimplex ℝ (Fin 3) :=
  Sigma.map id fun _ => Subtype.val

theorem isInducing_incl : IsInducing incl :=
  (isInducing_sigmaMap Function.injective_id).2 fun _ => IsInducing.subtypeVal

theorem mem_range_incl {k : Σ _ : Fin 2, stdSimplex ℝ (Fin 3)} (hk : torusMap k ≠ (1, 1)) :
    k ∈ range incl :=
  ⟨⟨k.1, k.2, fun _ hj => hk (torusMap_vertex k.1 k.2 hj)⟩, rfl⟩

/-- The gluing map of the two ideal triangles onto the once-punctured torus. -/
def realMap : C(torusΔ.CutSurface, torusPunctured.carrier) where
  toFun p := ⟨torusMap (incl p), mem_carrier.2 (torusMap_ne p.1 p.2.1 p.2.2)⟩
  continuous_toFun := (torusMap.continuous.comp
    (continuous_sigma_map.2 fun _ => continuous_subtype_val)).subtype_mk _

theorem isClosedMap_realMap : IsClosedMap realMap := by
  intro C hC
  have hCK : C = incl ⁻¹' closure (incl '' C) := by
    rw [← isInducing_incl.closure_eq_preimage_closure_image, hC.closure_eq]
  have e : realMap '' C = Subtype.val ⁻¹' (torusMap '' closure (incl '' C)) := by
    ext z
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨incl c, (Set.ext_iff.1 hCK c).1 hc, rfl⟩
    · rintro ⟨k, hk, hkz⟩
      obtain ⟨c, rfl⟩ := mem_range_incl (hkz ▸ mem_carrier.1 z.2)
      exact ⟨c, (Set.ext_iff.1 hCK c).2 hk, Subtype.ext hkz⟩
  rw [e]
  exact (isClosed_closure.isCompact.image torusMap.continuous).isClosed.preimage
    continuous_subtype_val

theorem realMap_surjective : Function.Surjective realMap := by
  rintro ⟨⟨a, b⟩, hz⟩
  rw [mem_carrier] at hz
  obtain ⟨s, hs, rfl⟩ := exists_ang a
  obtain ⟨t, ht, rfl⟩ := exists_ang b
  have hst : ¬ (s = 0 ∧ t = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hz (by rw [ang_zero])
  rcases le_or_gt t s with h | h
  · refine ⟨⟨0, mk3 (1 - s) (s - t) t (by linarith [hs.2]) (by linarith) ht.1 (by ring), ?_⟩,
      ?_⟩
    · intro j
      fin_cases j <;> simp [mk3] <;> intro hj
      · exact hst ⟨by linarith, by linarith [ht.1]⟩
      · linarith [hs.2, ht.1]
      · linarith [ht.2]
    · refine Subtype.ext ?_
      change torusMap ⟨0, _⟩ = _
      rw [torusMap_apply, sq_zero]
      simp [mk3]
  · refine ⟨⟨1, mk3 s (t - s) (1 - t) hs.1 (by linarith) (by linarith [ht.2]) (by ring), ?_⟩,
      ?_⟩
    · intro j
      fin_cases j <;> simp [mk3] <;> intro hj
      · linarith [hs.2]
      · linarith [ht.2, hs.1]
      · linarith [hs.1]
    · refine Subtype.ext ?_
      change torusMap ⟨1, _⟩ = _
      rw [torusMap_apply, sq_one]
      simp [mk3]

theorem eq_of_torusMap_eq {f : Fin 2} {x y : stdSimplex ℝ (Fin 3)} (hx : ∀ j, x.1 j ≠ 1)
    (hy : ∀ j, y.1 j ≠ 1) (h : torusMap ⟨f, x⟩ = torusMap ⟨f, y⟩) : x = y := by
  have := x.2.1 0; have := x.2.1 1; have := x.2.1 2; have := sum_three x
  have := y.2.1 0; have := y.2.1 1; have := y.2.1 2; have := sum_three y
  rw [torusMap_apply, torusMap_apply] at h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  fin_cases f
  · simp only [Fin.zero_eta, sq_zero] at ha hb
    rw [ang_eq_iff ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ⟨ha, -⟩ | ⟨-, ha⟩
    · rcases hb with hb | ⟨-, hb⟩ | ⟨hb, -⟩
      · exact ext3 (by linarith) (by linarith) hb
      · exact absurd hb (hy 2)
      · exact absurd hb (hx 2)
    · exact absurd (by linarith) (hx 0)
    · exact absurd (by linarith) (hy 0)
  · simp only [Fin.mk_one, sq_one] at ha hb
    rw [ang_eq_iff ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ⟨-, ha⟩ | ⟨ha, -⟩
    · rcases hb with hb | ⟨hb, -⟩ | ⟨-, hb⟩
      · exact ext3 ha (by linarith) (by linarith)
      · exact absurd (by linarith) (hx 2)
      · exact absurd (by linarith) (hy 2)
    · exact absurd ha (hy 0)
    · exact absurd ha (hx 0)

theorem glue_of_torusMap_eq {x y : stdSimplex ℝ (Fin 3)} (hx : ∀ j, x.1 j ≠ 1)
    (h : torusMap ⟨0, x⟩ = torusMap ⟨1, y⟩) :
    ∃ i t, x = triangleEdge i t ∧ y = triangleEdge i (σ t) := by
  have := x.2.1 0; have := x.2.1 1; have := x.2.1 2; have := sum_three x
  have := y.2.1 0; have := y.2.1 1; have := y.2.1 2; have := sum_three y
  rw [torusMap_apply, torusMap_apply, sq_zero, sq_one] at h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  rw [ang_eq_iff ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at ha hb
  rcases ha with ha | ⟨ha, -⟩ | ⟨ha, ha'⟩
  · rcases hb with hb | ⟨hb, hb'⟩ | ⟨hb, -⟩
    · refine ⟨2, ⟨x.1 0, by linarith, by linarith⟩, ?_, ?_⟩ <;>
        refine ext3 ?_ ?_ ?_ <;> simp [triangleEdge] <;> linarith
    · refine ⟨0, ⟨x.1 1, by linarith, by linarith⟩, ?_, ?_⟩ <;>
        refine ext3 ?_ ?_ ?_ <;> simp [triangleEdge] <;> linarith
    · exact absurd hb (hx 2)
  · exact absurd (by linarith) (hx 0)
  · rcases hb with hb | ⟨hb, -⟩ | ⟨hb, -⟩
    · refine ⟨1, ⟨x.1 2, by linarith, by linarith⟩, ?_, ?_⟩ <;>
        refine ext3 ?_ ?_ ?_ <;> simp [triangleEdge] <;> linarith
    · exact absurd (by linarith) (hx 1)
    · exact absurd hb (hx 2)

/-- Glued sides have one image on the torus. -/
theorem torusMap_triangleEdge (i : Fin 3) (t : I) :
    torusMap ⟨0, triangleEdge i t⟩ = torusMap ⟨1, triangleEdge i (σ t)⟩ := by
  rw [torusMap_apply, torusMap_apply, sq_zero, sq_one, Prod.mk.injEq]
  refine ⟨ang_eq_of ?_, ang_eq_of ?_⟩ <;> fin_cases i <;> simp [triangleEdge]

/-- The once-punctured torus is glued from two ideal triangles along three edges. -/
def torusRealization : torusΔ.IdealRealization torusPunctured.carrier where
  toFun := realMap
  isQuotientMap := isClosedMap_realMap.isQuotientMap realMap.continuous realMap_surjective
  apply_eq_iff p q := by
    constructor
    · intro h
      have h' : torusMap (incl p) = torusMap (incl q) := congrArg Subtype.val h
      obtain ⟨f, x, hx⟩ := p
      obtain ⟨g, y, hy⟩ := q
      change torusMap ⟨f, x⟩ = torusMap ⟨g, y⟩ at h'
      fin_cases f <;> fin_cases g
      · obtain rfl := eq_of_torusMap_eq hx hy h'
        exact .refl _
      · obtain ⟨i, t, hxi, hyi⟩ := glue_of_torusMap_eq hx h'
        exact .rel _ _ ⟨0, 1, i, i, t, fun e => zero_ne_one (congrArg Prod.fst e), rfl,
          rfl, hxi, rfl, hyi⟩
      · obtain ⟨i, t, hyi, hxi⟩ := glue_of_torusMap_eq hy h'.symm
        exact .symm _ _ (.rel _ _ ⟨0, 1, i, i, t, fun e => zero_ne_one (congrArg Prod.fst e),
          rfl, rfl, hyi, rfl, hxi⟩)
      · obtain rfl := eq_of_torusMap_eq hx hy h'
        exact .refl _
    · intro h
      induction h with
      | rel a b hab =>
        obtain ⟨f, g, i, j, t, hne, hs, ha, hta, hb, htb⟩ := hab
        change i = j at hs
        subst hs
        obtain ⟨f', a⟩ := a
        obtain ⟨g', b⟩ := b
        obtain rfl : f' = f := ha
        obtain rfl : g' = g := hb
        refine Subtype.ext ?_
        change torusMap ⟨f', a.1⟩ = torusMap ⟨g', b.1⟩
        rw [hta, htb]
        fin_cases f' <;> fin_cases g'
        · exact absurd rfl hne
        · exact torusMap_triangleEdge i t
        · rw [← symm_symm t, symm_symm (σ t)]
          exact (torusMap_triangleEdge i (σ t)).symm
        · exact absurd rfl hne
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The ideal triangulation of the once-punctured torus by two triangles and three edges. -/
def torusIdealTriangulation : torusPunctured.IdealTriangulation := ⟨torusΔ, torusRealization⟩

/-- A map to the torus read in `ℂ` through lifts `Θ₁, Θ₂` of its two angles: `Θ₁ + iΘ₂`. -/
def torusLift (Θ₁ Θ₂ : I × I → ℝ) (p : I × I) : ℂ := Θ₁ p + Θ₂ p * Complex.I

/-- A positive disc of the punctured torus: an embedding `φ` whose two circle coordinates have
continuous real lifts `Θ₁`, `Θ₂` through `Circle.exp`, such that the combined lift
`torusLift Θ₁ Θ₂` winds positively in `ℂ`. -/
def IsPositiveTorusDisc (φ : C(I × I, torusPunctured.carrier)) : Prop :=
  IsEmbedding φ ∧ ∃ Θ₁ Θ₂ : C(I × I, ℝ), (∀ p, Circle.exp (Θ₁ p) = (φ p : Torus).1) ∧
    (∀ p, Circle.exp (Θ₂ p) = (φ p : Torus).2) ∧ WindsPos (torusLift Θ₁ Θ₂)

theorem torusLift_injective {φ : I × I → torusPunctured.carrier} (hφ : Function.Injective φ)
    {Θ₁ Θ₂ : I × I → ℝ} (h₁ : ∀ p, Circle.exp (Θ₁ p) = (φ p : Torus).1)
    (h₂ : ∀ p, Circle.exp (Θ₂ p) = (φ p : Torus).2) : Function.Injective (torusLift Θ₁ Θ₂) := by
  intro p q h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [torusLift, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add] at hre him
  exact hφ (Subtype.ext (Prod.ext (by rw [← h₁ p, ← h₁ q, hre]) (by rw [← h₂ p, ← h₂ q, him])))

theorem isPositiveTorusDisc_isotopy (H : C(I × (I × I), torusPunctured.carrier))
    (hH : ∀ t, IsEmbedding (H.curry t)) (h0 : IsPositiveTorusDisc (H.curry 0)) :
    IsPositiveTorusDisc (H.curry 1) := by
  obtain ⟨-, Θ₁, Θ₂, h₁, h₂, hw⟩ := h0
  let K₁ : C(I × (I × I), Circle) := ⟨fun x => (H x : Torus).1,
    continuous_fst.comp (continuous_subtype_val.comp H.continuous)⟩
  let K₂ : C(I × (I × I), Circle) := ⟨fun x => (H x : Torus).2,
    continuous_snd.comp (continuous_subtype_val.comp H.continuous)⟩
  have K₁_0 : ∀ p, K₁ (0, p) = Circle.exp (Θ₁ p) := fun p => (h₁ p).symm
  have K₂_0 : ∀ p, K₂ (0, p) = Circle.exp (Θ₂ p) := fun p => (h₂ p).symm
  let L₁ := isCoveringMap_circleExp.liftHomotopy K₁ Θ₁ K₁_0
  let L₂ := isCoveringMap_circleExp.liftHomotopy K₂ Θ₂ K₂_0
  have hL₁ : ∀ x, Circle.exp (L₁ x) = K₁ x := fun x =>
    congr_fun (isCoveringMap_circleExp.liftHomotopy_lifts K₁ Θ₁ K₁_0) x
  have hL₂ : ∀ x, Circle.exp (L₂ x) = K₂ x := fun x =>
    congr_fun (isCoveringMap_circleExp.liftHomotopy_lifts K₂ Θ₂ K₂_0) x
  let F : C(I × (I × I), ℂ) := ⟨fun x => L₁ x + L₂ x * Complex.I,
    (Complex.continuous_ofReal.comp L₁.continuous).add
      ((Complex.continuous_ofReal.comp L₂.continuous).mul continuous_const)⟩
  have hF : ∀ t, Function.Injective (F.curry t) := fun t =>
    torusLift_injective (φ := H.curry t) (Θ₁ := fun p => L₁ (t, p)) (Θ₂ := fun p => L₂ (t, p))
      (hH t).injective (fun p => hL₁ (t, p)) fun p => hL₂ (t, p)
  have hF0 : (F.curry 0 : I × I → ℂ) = torusLift Θ₁ Θ₂ := funext fun p => by
    simp only [ContinuousMap.curry_apply, ContinuousMap.coe_mk, F, torusLift, L₁, L₂,
      isCoveringMap_circleExp.liftHomotopy_zero]
  exact ⟨hH 1, L₁.comp ⟨fun p => (1, p), continuous_const.prodMk continuous_id⟩,
    L₂.comp ⟨fun p => (1, p), continuous_const.prodMk continuous_id⟩, fun p => hL₁ (1, p),
    fun p => hL₂ (1, p), windsPos_isotopy F hF (hF0 ▸ hw)⟩

/-- Two lifts along `Circle.exp` of `θ` and `θ ∘ swap` differ by a constant. -/
theorem exists_lift_swap (Θ Θ' : C(I × I, ℝ))
    (h : ∀ p, Circle.exp (Θ' p) = Circle.exp (Θ p.swap)) : ∃ c : ℝ, ∀ p, Θ' p = Θ p.swap + c := by
  refine ⟨Θ' (0, 0) - Θ (Prod.swap (0, 0)), fun p => ?_⟩
  have : Θ' p - Θ p.swap = Θ' (0, 0) - Θ (Prod.swap (0, 0)) :=
    eq_of_forall_mem_zmul' (f := fun p => Θ' p - Θ p.swap)
      (Θ'.continuous.sub (Θ.continuous.comp continuous_swap))
      (fun p => exists_sub_eq_zmul (h p)) p (0, 0)
  linarith

theorem not_isPositiveTorusDisc_swap {φ : C(I × I, torusPunctured.carrier)}
    (h : IsPositiveTorusDisc φ) : ¬IsPositiveTorusDisc (φ.comp ⟨Prod.swap, continuous_swap⟩) := by
  rintro ⟨-, Θ₁', Θ₂', h₁', h₂', hw'⟩
  obtain ⟨hφ, Θ₁, Θ₂, h₁, h₂, hw⟩ := h
  obtain ⟨c₁, hc₁⟩ := exists_lift_swap Θ₁ Θ₁' fun p => (h₁' p).trans (h₁ p.swap).symm
  obtain ⟨c₂, hc₂⟩ := exists_lift_swap Θ₂ Θ₂' fun p => (h₂' p).trans (h₂ p.swap).symm
  have he : torusLift Θ₁' Θ₂' =
      fun p => (torusLift Θ₁ Θ₂ ∘ Prod.swap) p + ((c₁ : ℂ) + c₂ * Complex.I) := funext fun p => by
    simp only [torusLift, hc₁, hc₂, Function.comp_apply, Complex.ofReal_add]
    ring
  rw [he, windsPos_add_const] at hw'
  exact not_windsPos_swap (torusLift_injective hφ.injective h₁ h₂) hw hw'

/-- A sheared similarity `p ↦ c + w ((p₁ + p₂) + p₂ i)` winds positively: it is isotopic through
injective affine maps to `p ↦ c + w (p₁ + p₂ i)`. -/
theorem windsPos_shear (c w : ℂ) (hw : w ≠ 0) :
    WindsPos fun p : I × I =>
      c + w * ((((p.1 : ℝ) + (p.2 : ℝ) : ℝ) : ℂ) + (p.2 : ℝ) * Complex.I) := by
  let H : C(I × (I × I), ℂ) :=
    ⟨fun x => c + w * ((((x.2.1 : ℝ) + (x.1 : ℝ) * (x.2.2 : ℝ) : ℝ) : ℂ) +
      (x.2.2 : ℝ) * Complex.I), by fun_prop⟩
  have hH : ∀ t, Function.Injective (H.curry t) := fun t p q h => by
    have h' := mul_left_cancel₀ hw (add_left_cancel h)
    have hre := congrArg Complex.re h'
    have him := congrArg Complex.im h'
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at hre him
    have h2 : (p.2 : ℝ) = q.2 := him
    exact Prod.ext (Subtype.ext (by rw [h2] at hre; linarith)) (Subtype.ext h2)
  have e0 : (H.curry 0 : I × I → ℂ) = fun p => c + w * ((p.1 : ℝ) + (p.2 : ℝ) * Complex.I) :=
    funext fun p => by simp [H]
  have e1 : (H.curry 1 : I × I → ℂ) =
      fun p => c + w * ((((p.1 : ℝ) + (p.2 : ℝ) : ℝ) : ℂ) + (p.2 : ℝ) * Complex.I) :=
    funext fun p => by simp [H]
  exact e1 ▸ windsPos_isotopy H hH (e0 ▸ windsPos_affine c w)

/-- The two-triangle ideal triangulation with the trivial decoration. -/
abbrev torusDecorated : torusPunctured.DecoratedIdealTriangulation :=
  ⟨torusIdealTriangulation, fun _ => 0⟩

theorem faceDisc_injective (f : Fin 2) : Function.Injective (torusDecorated.faceDisc f) := by
  intro p q h
  have h' : torusMap ⟨f, (idealTriangleDisc p).1⟩ = torusMap ⟨f, (idealTriangleDisc q).1⟩ :=
    congrArg Subtype.val h
  have e := eq_of_torusMap_eq (idealTriangleDisc p).2 (idealTriangleDisc q).2 h'
  have e1 := congrArg (fun x : stdSimplex ℝ (Fin 3) => x.1 1) e
  have e2 := congrArg (fun x : stdSimplex ℝ (Fin 3) => x.1 2) e
  simp [idealTriangleDisc] at e1 e2
  exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith))

/-- An injective disc whose angles are `2π (a + b (p₁ + p₂))` and `2π (a' + b p₂)`, `b ≠ 0`, is
positive. -/
theorem isPositiveTorusDisc_of (φ : C(I × I, torusPunctured.carrier)) (hφ : Function.Injective φ)
    (a a' b : ℝ) (hb : b ≠ 0) (h₁ : ∀ p : I × I, (φ p : Torus).1 = ang (a + b * (p.1 + p.2)))
    (h₂ : ∀ p : I × I, (φ p : Torus).2 = ang (a' + b * p.2)) : IsPositiveTorusDisc φ := by
  have : T2Space torusPunctured.carrier := inferInstance
  refine ⟨(φ.continuous.isClosedEmbedding hφ).isEmbedding,
    ⟨fun p => 2 * π * (a + b * (p.1 + p.2)), by fun_prop⟩,
    ⟨fun p => 2 * π * (a' + b * p.2), by fun_prop⟩, fun p => (h₁ p).symm, fun p => (h₂ p).symm, ?_⟩
  have he : torusLift (fun p : I × I => 2 * π * (a + b * (p.1 + p.2)))
      (fun p : I × I => 2 * π * (a' + b * p.2)) = fun p : I × I =>
        ((2 * π * a : ℝ) + (2 * π * a' : ℝ) * Complex.I) +
          ((2 * π * b : ℝ) : ℂ) * ((((p.1 : ℝ) + (p.2 : ℝ) : ℝ) : ℂ) + (p.2 : ℝ) * Complex.I) :=
    funext fun p => by
      simp only [torusLift]
      push_cast
      ring
  change WindsPos (torusLift (fun p : I × I => 2 * π * (a + b * (p.1 + p.2)))
    (fun p : I × I => 2 * π * (a' + b * p.2)))
  rw [he]
  exact windsPos_shear _ _ (by exact_mod_cast mul_ne_zero (by positivity) hb)

theorem idealTriangleDisc_zero (p : I × I) :
    (idealTriangleDisc p).1.1 0 = (2 - (p.1 : ℝ) - p.2) / 4 := rfl

theorem idealTriangleDisc_one (p : I × I) : (idealTriangleDisc p).1.1 1 = (1 + (p.1 : ℝ)) / 4 :=
  rfl

theorem idealTriangleDisc_two (p : I × I) : (idealTriangleDisc p).1.1 2 = (1 + (p.2 : ℝ)) / 4 :=
  rfl

theorem isPositiveTorusDisc_faceDisc (f : Fin 2) :
    IsPositiveTorusDisc (torusDecorated.faceDisc f) := by
  fin_cases f
  · refine isPositiveTorusDisc_of _ (faceDisc_injective 0) (1 / 2) (1 / 4) (1 / 4) (by norm_num)
      (fun p => ?_) fun p => ?_
    · show ang (sq 0 (idealTriangleDisc p).1).1 = _
      congr 1
      simp only [sq_zero, idealTriangleDisc_one, idealTriangleDisc_two]
      ring
    · show ang (sq 0 (idealTriangleDisc p).1).2 = _
      congr 1
      simp only [sq_zero, idealTriangleDisc_two]
      ring
  · refine isPositiveTorusDisc_of _ (faceDisc_injective 1) (1 / 2) (3 / 4) (-(1 / 4))
      (by norm_num) (fun p => ?_) fun p => ?_
    · show ang (sq 1 (idealTriangleDisc p).1).1 = _
      congr 1
      simp only [sq_one, idealTriangleDisc_zero]
      ring
    · show ang (sq 1 (idealTriangleDisc p).1).2 = _
      congr 1
      simp only [sq_one, idealTriangleDisc_two]
      ring

theorem le_one_of_mem (x : stdSimplex ℝ (Fin 3)) (j : Fin 3) : x.1 j ≤ 1 := by
  have := x.2.1 0; have := x.2.1 1; have := x.2.1 2; have := sum_three x
  fin_cases j <;> simp <;> linarith

/-- Two points of one face are joined in the punctured torus (a face minus its vertices is
convex). -/
theorem joined_face (f : Fin 2) (y z : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) :
    Joined (realMap ⟨f, y⟩) (realMap ⟨f, z⟩) := by
  let γ : Path y z :=
    { toFun := fun t => ⟨⟨fun j => (1 - t) * y.1.1 j + t * z.1.1 j,
          fun j => add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) (y.1.2.1 j))
            (mul_nonneg t.2.1 (z.1.2.1 j)), by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, y.1.2.2, z.1.2.2]
          ring⟩, fun j h => by
          have hy := lt_of_le_of_ne (le_one_of_mem y.1 j) (y.2 j)
          have hz := lt_of_le_of_ne (le_one_of_mem z.1 j) (z.2 j)
          have h' : (1 - (t : ℝ)) * y.1.1 j + t * z.1.1 j = 1 := h
          have ht0 := t.2.1
          have ht1 := t.2.2
          nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hy.le),
            mul_nonneg ht0 (sub_nonneg.2 hz.le)]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
        fun_prop
      source' := Subtype.ext (Subtype.ext (funext fun j => by simp))
      target' := Subtype.ext (Subtype.ext (funext fun j => by simp)) }
  exact ⟨γ.map (realMap.continuous.comp continuous_sigmaMk)⟩

/-- The orientation of the once-punctured torus lifted from its universal cover `ℝ² = ℂ`
(`(s, t) ↦ (e^{is}, e^{it})`): its positive discs are the embedded discs (`IsPositiveTorusDisc`)
whose lifts to the cover wind counter-clockwise in `ℂ`. -/
def torusOrientation : DiscOrientation torusPunctured.carrier where
  discs := {φ | IsPositiveTorusDisc φ}
  isEmbedding _ h := h.1
  isotopy_mem H hH h0 := isPositiveTorusDisc_isotopy H hH h0
  covers x := by
    obtain ⟨⟨f, y⟩, rfl⟩ := realMap_surjective x
    exact ⟨torusDecorated.faceDisc f, isPositiveTorusDisc_faceDisc f, joined_face f y _⟩
  swap_notMem _ h := not_isPositiveTorusDisc_swap h

/-- The two-triangle ideal triangulation is positive for `torusOrientation`: both faces are
counter-clockwise. -/
theorem torusDecorated_isPositive : torusDecorated.IsPositive torusOrientation :=
  isPositiveTorusDisc_faceDisc

theorem ang_half : ang (1 / 2) = -1 := by
  refine Subtype.ext ?_
  rw [ang, Circle.coe_exp, show (2 * π * (1 / 2) : ℝ) = π by ring]
  simp [Complex.exp_pi_mul_I]

theorem meridian_mem (z : Circle) : (ang (1 / 2), z) ∈ torusPunctured.carrier := by
  rw [mem_carrier, ang_half]
  intro h
  have h1 := congrArg (fun w : Circle => (w : ℂ)) (congrArg Prod.fst h)
  norm_num at h1

/-- The meridian `z ↦ (-1, z)` of the punctured torus. -/
def meridianMap : C(Circle, torusPunctured.carrier) where
  toFun z := ⟨(ang (1 / 2), z), meridian_mem z⟩
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _

theorem isEmbedding_meridianMap : IsEmbedding meridianMap := by
  have : T2Space torusPunctured.carrier := inferInstance
  refine (meridianMap.continuous.isClosedEmbedding fun z w h => ?_).isEmbedding
  exact congrArg Prod.snd (congrArg Subtype.val h)

/-- The meridian `{-1} × S¹`, a simple closed curve in the punctured torus. -/
def meridian : Set torusPunctured.carrier := range meridianMap

theorem isSimpleClosedCurve_meridian : Surface.IsSimpleClosedCurve meridian :=
  ⟨meridianMap, isEmbedding_meridianMap, rfl⟩

/-- The finite X-lamination of the once-punctured torus with the one leaf `{-1} × S¹` of weight `1`
and the induced orientation of the hole (FG §14.3). -/
def meridianLamination : torusPunctured.FiniteXLamination where
  leaves := {meridian}
  weight := 1
  orientation := 1
  isLeaf C hC := by
    rw [Finset.mem_singleton.1 hC]
    exact Or.inr isSimpleClosedCurve_meridian
  weight_pos C _ := by simp
  pairwiseDisjoint := by simp

/-- The meridian run upwards at unit speed: `s ↦ (-1, e^{2πis})`. -/
def meridianCurve (s : ℝ) : torusPunctured.carrier := meridianMap (ang s)

/-- The faces and entry sides of the meridian: bottom of face `0`, diagonal of face `1`. -/
def meridianEntry (k : ℤ) : Fin 2 × Fin 3 := if k % 2 = 0 then (0, 0) else (1, 2)

/-- Left in face `0`, right in face `1`. -/
def meridianTurn (k : ℤ) : Bool := decide (k % 2 = 0)

/-- The crossings happen at the half-integers. -/
def meridianTime (k : ℤ) : ℝ := k / 2

theorem dualPairing_torus (f : Fin 2) (i : Fin 3) : torusΔ.dualPairing (f, i) = (1 - f, i) := by
  unfold CombinatorialTriangulation.dualPairing
  have hex : ∃ q : Fin 2 × Fin 3, q ≠ (f, i) ∧ torusΔ.side q.1 q.2 = torusΔ.side f i :=
    ⟨(1 - f, i), by fin_cases f <;> simp, rfl⟩
  rw [dif_pos hex]
  obtain ⟨hne, hs⟩ := hex.choose_spec
  generalize hex.choose = q at hne hs ⊢
  obtain ⟨g, j⟩ := q
  change j = i at hs
  subst hs
  fin_cases f <;> fin_cases g <;> simp_all

/-- The clamped parameter in a face, from `0` to `1/2`. -/
def clampHalf (u : ℝ) : ℝ := max 0 (min (1 / 2) u)

theorem clampHalf_nonneg (u : ℝ) : 0 ≤ clampHalf u := le_max_left _ _

theorem clampHalf_le (u : ℝ) : clampHalf u ≤ 1 / 2 :=
  max_le (by norm_num) (min_le_left _ _)

theorem clampHalf_eq {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) : clampHalf u = u := by
  rw [clampHalf, min_eq_right h1, max_eq_right h0]

theorem continuous_clampHalf : Continuous clampHalf := by
  unfold clampHalf; fun_prop

/-- The point `(1/2, 1/2 - u, u)` of face `0`. -/
def pt0 (u : ℝ) : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨mk3 (1 / 2) (1 / 2 - clampHalf u) (clampHalf u) (by norm_num)
    (by linarith [clampHalf_le u]) (clampHalf_nonneg u) (by ring), fun j => by
      have := clampHalf_nonneg u; have := clampHalf_le u
      fin_cases j <;> simp [mk3] <;> linarith⟩

/-- The point `(1/2, u, 1/2 - u)` of face `1`. -/
def pt1 (u : ℝ) : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨mk3 (1 / 2) (clampHalf u) (1 / 2 - clampHalf u) (by norm_num) (clampHalf_nonneg u)
    (by linarith [clampHalf_le u]) (by ring), fun j => by
      have := clampHalf_nonneg u; have := clampHalf_le u
      fin_cases j <;> simp [mk3] <;> linarith⟩

theorem continuous_pt0 : Continuous pt0 := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  refine continuous_pi fun j => ?_
  fin_cases j <;>
    first
    | exact continuous_const
    | exact continuous_clampHalf
    | exact continuous_const.sub continuous_clampHalf

theorem continuous_pt1 : Continuous pt1 := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  refine continuous_pi fun j => ?_
  fin_cases j <;>
    first
    | exact continuous_const
    | exact continuous_clampHalf
    | exact continuous_const.sub continuous_clampHalf

theorem clampHalf_pos {u : ℝ} (h0 : 0 < u) (h1 : u < 1 / 2) : 0 < clampHalf u := by
  rw [clampHalf_eq h0.le h1.le]; exact h0

theorem clampHalf_lt {u : ℝ} (h0 : 0 < u) (h1 : u < 1 / 2) : clampHalf u < 1 / 2 := by
  rw [clampHalf_eq h0.le h1.le]; exact h1

theorem pt0_zero_mem : (pt0 0).1 ∈ idealTriangleSide 0 :=
  ⟨(pt0 0).2, by simp [pt0, mk3, clampHalf]⟩

theorem pt0_half_mem : (pt0 (1 / 2)).1 ∈ idealTriangleSide 2 :=
  ⟨(pt0 _).2, by
    simp only [pt0, mk3, clampHalf_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl, sub_self]
    rfl⟩

theorem pt1_zero_mem : (pt1 0).1 ∈ idealTriangleSide 2 :=
  ⟨(pt1 0).2, by simp [pt1, mk3, clampHalf]⟩

theorem pt1_half_mem : (pt1 (1 / 2)).1 ∈ idealTriangleSide 0 :=
  ⟨(pt1 _).2, by
    simp only [pt1, mk3, clampHalf_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl, sub_self]
    rfl⟩

theorem pt0_notMem {u : ℝ} (h0 : 0 < u) (h1 : u < 1 / 2) (j : Fin 3) :
    (pt0 u).1 ∉ idealTriangleSide j := by
  rintro ⟨-, h⟩
  have := clampHalf_pos h0 h1; have := clampHalf_lt h0 h1
  fin_cases j <;> simp [pt0, mk3] at h <;> linarith

theorem pt1_notMem {u : ℝ} (h0 : 0 < u) (h1 : u < 1 / 2) (j : Fin 3) :
    (pt1 u).1 ∉ idealTriangleSide j := by
  rintro ⟨-, h⟩
  have := clampHalf_pos h0 h1; have := clampHalf_lt h0 h1
  fin_cases j <;> simp [pt1, mk3] at h <;> linarith

theorem torusMap_pt0 (u : ℝ) : torusMap ⟨0, (pt0 u).1⟩ = (ang (1 / 2), ang (clampHalf u)) := by
  rw [torusMap_apply, sq_zero]
  simp [pt0, mk3]

theorem torusMap_pt1 (u : ℝ) :
    torusMap ⟨1, (pt1 u).1⟩ = (ang (1 / 2), ang (1 / 2 + clampHalf u)) := by
  rw [torusMap_apply, sq_one]
  simp [pt1, mk3]
  ring_nf

theorem ang_add_int (s : ℝ) (m : ℤ) : ang (s + m) = ang s := by
  unfold ang
  rw [Circle.exp_eq_exp]
  exact ⟨m, by ring⟩

/-- The meridian `{-1} × S¹`, wound (trivially: it is closed) and read in the dual graph of the
two-triangle ideal triangulation: a period-`2` path, left in face `0`, right in face `1`
(FG §14.3). -/
def meridianWoundPath : torusPunctured.WoundPath torusIdealTriangulation 1 meridian where
  period := 2
  entry := meridianEntry
  turn := meridianTurn
  curve := meridianCurve
  time := meridianTime
  next k := by
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · have h' : (k + 1) % 2 = 1 := by omega
      simp only [meridianEntry, meridianTurn, h, h', if_true, decide_true]
      show ((1 : Fin 2), (2 : Fin 3)) = torusΔ.dualPairing ((0 : Fin 2), (0 : Fin 3) + 2) ∧
        ((1 : Fin 2), (2 : Fin 3)) ≠ ((0 : Fin 2), (0 : Fin 3) + 2)
      rw [dualPairing_torus]
      decide
    · have h' : (k + 1) % 2 = 0 := by omega
      simp only [meridianEntry, meridianTurn, h, h', if_true, one_ne_zero, if_false,
        decide_false]
      show ((0 : Fin 2), (0 : Fin 3)) = torusΔ.dualPairing ((1 : Fin 2), (2 : Fin 3) + 1) ∧
        ((0 : Fin 2), (0 : Fin 3)) ≠ ((1 : Fin 2), (2 : Fin 3) + 1)
      rw [dualPairing_torus]
      decide
  periodic k := by
    have h : (k + 2) % 2 = k % 2 := by omega
    simp only [meridianEntry, meridianTurn, Nat.cast_ofNat, h]
    exact ⟨rfl, trivial⟩
  strictMono_time := fun a b h => by
    unfold meridianTime
    have : (a : ℝ) < b := by exact_mod_cast h
    linarith
  normal k := by
    have hstep : meridianTime (k + 1) = meridianTime k + 1 / 2 := by
      simp only [meridianTime]; push_cast; ring
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · have he : (2 * m) % 2 = 0 := by omega
      have hm : meridianTime (2 * m) = m := by simp only [meridianTime]; push_cast; ring
      simp only [meridianEntry, meridianTurn, he, if_true, decide_true]
      refine ⟨fun s => pt0 (s - meridianTime (2 * m)),
        (continuous_pt0.comp (continuous_id.sub continuous_const)).continuousOn,
        fun s hs => ?_, by simpa using pt0_zero_mem, ?_, fun s hs j => ?_⟩
      · rw [hstep] at hs
        refine Subtype.ext ?_
        change (ang (1 / 2), ang s) = torusMap ⟨0, (pt0 _).1⟩
        rw [torusMap_pt0, clampHalf_eq (by linarith [hs.1]) (by linarith [hs.2]), hm,
          sub_eq_add_neg, ← Int.cast_neg, ang_add_int]
      · show (pt0 (meridianTime (2 * m + 1) - meridianTime (2 * m))).1 ∈ idealTriangleSide 2
        rw [hstep, add_sub_cancel_left]
        exact pt0_half_mem
      · rw [hstep] at hs
        exact pt0_notMem (by linarith [hs.1]) (by linarith [hs.2]) j
    · have he : (2 * m + 1) % 2 = 1 := by omega
      have hm : meridianTime (2 * m + 1) = m + 1 / 2 := by
        simp only [meridianTime]; push_cast; ring
      simp only [meridianEntry, meridianTurn, he, one_ne_zero, if_false, decide_false]
      refine ⟨fun s => pt1 (s - meridianTime (2 * m + 1)),
        (continuous_pt1.comp (continuous_id.sub continuous_const)).continuousOn,
        fun s hs => ?_, by simpa using pt1_zero_mem, ?_, fun s hs j => ?_⟩
      · rw [hstep] at hs
        refine Subtype.ext ?_
        change (ang (1 / 2), ang s) = torusMap ⟨1, (pt1 _).1⟩
        rw [torusMap_pt1, clampHalf_eq (by linarith [hs.1]) (by linarith [hs.2]), hm,
          show 1 / 2 + (s - (m + 1 / 2)) = s + ((-m : ℤ) : ℝ) by push_cast; ring, ang_add_int]
      · show (pt1 (meridianTime (2 * m + 1 + 1) - meridianTime (2 * m + 1))).1 ∈
          idealTriangleSide 0
        rw [hstep, add_sub_cancel_left]
        exact pt1_half_mem
      · rw [hstep] at hs
        exact pt1_notMem (by linarith [hs.1]) (by linarith [hs.2]) j
  winds := by
    rw [if_neg (by norm_num)]
    refine ⟨fun s => ?_, fun s hs t ht h => ?_, ?_, fun k => ?_⟩
    · simp only [meridianCurve]
      rw [show s + 1 = s + ((1 : ℤ) : ℝ) by norm_num, ang_add_int]
    · have h' := congrArg (fun z : torusPunctured.carrier => z.1.2) h
      simp only [meridianCurve, meridianMap, ContinuousMap.coe_mk] at h'
      rcases (ang_eq_iff ⟨hs.1, hs.2.le⟩ ⟨ht.1, ht.2.le⟩).1 h' with e | ⟨-, e⟩ | ⟨e, -⟩
      · exact e
      · exact absurd e ht.2.ne
      · exact absurd e hs.2.ne
    · ext z
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨ang s, rfl⟩
      · rintro ⟨w, rfl⟩
        obtain ⟨s, -, rfl⟩ := exists_ang w
        exact ⟨s, rfl⟩
    · simp only [meridianTime]
      push_cast
      ring

/-- On the once-punctured torus the meridian runs diagonally along the diagonal
edge `2` of the two-triangle ideal triangulation: turning left in face `0` and right in face `1`,
it crosses the diagonal between the two turns.
Catalogue: qt-def-incidence-correspondence-between-edges-of-the-dual-graph-and. -/
theorem mem_incidence_meridian :
    ((2 : Fin 3), (⟨meridian, Finset.mem_singleton_self _⟩ : meridianLamination.leaves)) ∈
      meridianLamination.incidence torusIdealTriangulation :=
  ⟨_, ⟨1, one_mem _, image_id _⟩, meridianWoundPath, 0, rfl, by decide⟩

end QT.Witnesses.Skein.Teichmuller.Higher.Lamination
