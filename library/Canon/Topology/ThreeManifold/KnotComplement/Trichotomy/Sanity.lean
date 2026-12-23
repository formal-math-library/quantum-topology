import Canon.Topology.ThreeManifold.KnotComplement.Trichotomy
import Canon.Topology.Knot.Sphere.Equivalence.Sanity
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

noncomputable section

open Function Set Topology unitInterval Real

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
local notation "𝕍" => Circle × Metric.closedBall (0 : ℂ) 1

namespace SphereKnot.IsSatellitePattern.Sanity

theorem unitInterval_coe_zero : ((0 : I) : ℝ) = 0 := rfl

theorem unitInterval_coe_one : ((1 : I) : ℝ) = 1 := rfl

/-- Two continuous real functions on a connected space with `exp ∘ u = exp ∘ v` differ by a
constant (a multiple of `2π`). -/
theorem sub_eq_sub_of_exp_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ x, Circle.exp (u x) = Circle.exp (v x)) (a b : X) : u a - v a = u b - v b := by
  have hd : Continuous fun x => u x - v x := hu.sub hv
  have hint : ∀ x, ∃ m : ℤ, u x - v x = m * (2 * π) := fun x => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h x)
    exact ⟨m, by rw [hm]; ring⟩
  have key : ∀ a b : X, ¬u a - v a < u b - v b := by
    intro a b hab
    obtain ⟨m, hm⟩ := hint a
    obtain ⟨n, hn⟩ := hint b
    have hmn : m < n := by
      by_contra hc
      have : (n : ℝ) ≤ m := by exact_mod_cast not_lt.1 hc
      rw [hm, hn] at hab
      nlinarith [pi_pos]
    have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
    obtain ⟨x, hx⟩ := intermediate_value_univ a b hd
      (show ((m : ℝ) + 1 / 2) * (2 * π) ∈ Icc (u a - v a) (u b - v b) by
        rw [hm, hn]; constructor <;> nlinarith [pi_pos])
    have hx' : u x - v x = ((m : ℝ) + 1 / 2) * (2 * π) := hx
    obtain ⟨k, hk⟩ := hint x
    have hk' : (k : ℝ) = m + 1 / 2 := by
      have h2 : ((k : ℝ) - (m + 1 / 2)) * (2 * π) = 0 := by linear_combination hk.symm.trans hx'
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · linarith [pi_pos]
    have h4 : ((2 * k : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h5 : 2 * k = 2 * m + 1 := by exact_mod_cast h4
    omega
  exact le_antisymm (not_lt.1 (key b a)) (not_lt.1 (key a b))

/-- Homotopy invariance of the displacement of a lift: if `F` is a homotopy of maps `S¹ → S¹`,
lifts `Γ₀`, `Γ₁` of the loops `s ↦ F (0, e^{2πis})`, `s ↦ F (1, e^{2πis})` have the same
displacement. -/
theorem displacement_eq (F : I × Circle → Circle) (hF : Continuous F) (Γ₀ Γ₁ : C(I, ℝ))
    (h₀ : ∀ s : I, Circle.exp (Γ₀ s) = F (0, Circle.exp (2 * π * (s : ℝ))))
    (h₁ : ∀ s : I, Circle.exp (Γ₁ s) = F (1, Circle.exp (2 * π * (s : ℝ)))) :
    Γ₀ 1 - Γ₀ 0 = Γ₁ 1 - Γ₁ 0 := by
  let H : C(I × I, Circle) := ⟨fun p => F (p.1, Circle.exp (2 * π * (p.2 : ℝ))), by fun_prop⟩
  have hH : ∀ t, H (t, 0) = H (t, 1) := fun t => by
    show F (t, Circle.exp (2 * π * ((0 : I) : ℝ))) = F (t, Circle.exp (2 * π * ((1 : I) : ℝ)))
    rw [unitInterval_coe_zero, unitInterval_coe_one, mul_zero, mul_one, Circle.exp_zero,
      Circle.exp_two_pi]
  have h₀' : ∀ s, H (0, s) = Circle.exp (Γ₀ s) := fun s => (h₀ s).symm
  let L := Circle.isCoveringMap_exp.liftHomotopy H Γ₀ h₀'
  have hlift : ∀ p, Circle.exp (L p) = H p := fun p =>
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H Γ₀ h₀') p
  have hzero : ∀ s, L (0, s) = Γ₀ s := Circle.isCoveringMap_exp.liftHomotopy_zero H Γ₀ h₀'
  have hd := sub_eq_sub_of_exp_eq (X := I) (u := fun t => L (t, 1)) (v := fun t => L (t, 0))
    (by fun_prop) (by fun_prop) (fun t => by simp only [hlift, hH]) 0 1
  have he := sub_eq_sub_of_exp_eq (X := I) (u := fun s => Γ₁ s) (v := fun s => L (1, s))
    (by fun_prop) (by fun_prop) (fun s => by simp only [hlift]; exact h₁ s) 0 1
  have hd' : L (0, 1) - L (0, 0) = L (1, 1) - L (1, 0) := hd
  have he' : Γ₁ 0 - L (1, 0) = Γ₁ 1 - L (1, 1) := he
  rw [hzero, hzero] at hd'
  linarith

/-- Every loop `γ : I → S¹` lifts through `Circle.exp`. -/
theorem exists_lift (γ : C(I, Circle)) : ∃ Γ : C(I, ℝ), ∀ s, Circle.exp (Γ s) = γ s := by
  obtain ⟨e, he⟩ := Circle.exp_surjective (γ 0)
  exact ⟨Circle.isCoveringMap_exp.liftPath γ e he.symm,
    fun s => congr_fun (Circle.isCoveringMap_exp.liftPath_lifts γ e he.symm) s⟩

theorem exp_four_pi_mul (s : ℝ) : Circle.exp (4 * π * s) = Circle.exp (2 * π * s) ^ 2 := by
  rw [show 4 * π * s = 2 * π * s + 2 * π * s by ring, Circle.exp_add, pow_two]

/-- A map of the circle whose lift has displacement `4π` is not injective. -/
theorem not_injective_of_lift {g : Circle → Circle} (Γ : C(I, ℝ))
    (hΓ : ∀ s : I, Circle.exp (Γ s) = g (Circle.exp (2 * π * (s : ℝ))))
    (h : Γ 1 - Γ 0 = 4 * π) : ¬Injective g := by
  intro hg
  obtain ⟨s, hs⟩ := intermediate_value_univ (0 : I) 1 Γ.continuous
    (show Γ 0 + 2 * π ∈ Icc (Γ 0) (Γ 1) from ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
  have h1 : g (Circle.exp (2 * π * (s : ℝ))) = g (Circle.exp (2 * π * ((0 : I) : ℝ))) := by
    rw [← hΓ, ← hΓ, hs, Circle.exp_add_two_pi]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hg h1)
  rw [unitInterval_coe_zero] at hm
  have hsm : (s : ℝ) = m := by
    have h2 : 2 * π * ((s : ℝ) - m) = 0 := by linear_combination hm
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith [pi_pos]
    · linarith
  have a : (0 : ℝ) ≤ m := by rw [← hsm]; exact s.2.1
  have b : (m : ℝ) ≤ 1 := by rw [← hsm]; exact s.2.2
  have a' : 0 ≤ m := by exact_mod_cast a
  have b' : m ≤ 1 := by exact_mod_cast b
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · have hs0 : s = 0 := Subtype.ext (by rw [hsm]; simp)
    rw [hs0] at hs
    linarith [pi_pos]
  · have hs1 : s = 1 := Subtype.ext (by rw [hsm]; simp)
    rw [hs1] at hs
    linarith [pi_pos]

/-- `z ↦ z²` is not homotopic to a constant map of the circle. -/
theorem false_of_homotopy_sq_const (F : I × Circle → Circle) (hF : Continuous F)
    (h0 : ∀ z, F (0, z) = z ^ 2) (c : Circle) (h1 : ∀ z, F (1, z) = c) : False := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective c
  have h := displacement_eq F hF ⟨fun s => 4 * π * (s : ℝ), by fun_prop⟩ (ContinuousMap.const I θ)
    (fun s => by rw [h0]; exact exp_four_pi_mul s) (fun s => by rw [h1]; exact hθ)
  have h' : 4 * π * ((1 : I) : ℝ) - 4 * π * ((0 : I) : ℝ) = θ - θ := h
  rw [unitInterval_coe_zero, unitInterval_coe_one] at h'
  linarith [pi_pos]

/-- `z ↦ z²` is not homotopic to an injective map of the circle. -/
theorem false_of_homotopy_sq_injective (F : I × Circle → Circle) (hF : Continuous F)
    (h0 : ∀ z, F (0, z) = z ^ 2) (h1 : Injective fun z => F (1, z)) : False := by
  obtain ⟨Γ, hΓ⟩ := exists_lift ⟨fun s : I => F (1, Circle.exp (2 * π * (s : ℝ))), by fun_prop⟩
  have h := displacement_eq F hF ⟨fun s => 4 * π * (s : ℝ), by fun_prop⟩ Γ
    (fun s => by rw [h0]; exact exp_four_pi_mul s) hΓ
  have h' : 4 * π * ((1 : I) : ℝ) - 4 * π * ((0 : I) : ℝ) = Γ 1 - Γ 0 := h
  rw [unitInterval_coe_zero, unitInterval_coe_one] at h'
  exact not_injective_of_lift (g := fun z => F (1, z)) Γ hΓ (by linarith) h1

/-- The open arc chart `t ↦ e^{i arctan t}` of the circle. -/
def arcChart (t : ℝ) : Circle := Circle.exp (Real.arctan t)

theorem isOpenEmbedding_arcChart : IsOpenEmbedding arcChart := by
  refine .of_continuous_injective_isOpenMap (by unfold arcChart; fun_prop) ?_ ?_
  · intro a b h
    have ha := Real.arctan_mem_Ioo a
    have hb := Real.arctan_mem_Ioo b
    apply Real.arctan_injective
    exact Circle.exp_injOn_Icc (a := -(π / 2)) (b := π / 2) (by linarith [pi_pos])
      ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ h
  · have h1 : IsOpenMap Real.arctan :=
      (isOpen_Ioo (a := -(π / 2)) (b := π / 2)).isOpenMap_subtype_val.comp
        Real.tanOrderIso.symm.toHomeomorph.isOpenMap
    exact isLocalHomeomorph_circleExp.isOpenMap.comp h1

/-- The disc chart `ℂ ≅ ball 0 1 ⊆ closedBall 0 1`. -/
def diskChart (v : ℂ) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨Homeomorph.unitBall v, Metric.ball_subset_closedBall (Homeomorph.unitBall v).2⟩

theorem isOpenEmbedding_diskChart : IsOpenEmbedding diskChart := by
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (continuous_subtype_val.comp (Homeomorph.unitBall (E := ℂ)).continuous).subtype_mk _
  · intro a b h
    have h' : ((Homeomorph.unitBall a : Metric.ball (0 : ℂ) 1) : ℂ) = Homeomorph.unitBall b :=
      congrArg (fun p : Metric.closedBall (0 : ℂ) 1 => (p : ℂ)) h
    exact Homeomorph.unitBall.injective (Subtype.ext h')
  · intro U hU
    have hV : IsOpen ((Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) '' (Homeomorph.unitBall '' U)) :=
      Metric.isOpen_ball.isOpenMap_subtype_val _ (Homeomorph.unitBall.isOpenMap U hU)
    have : diskChart '' U = (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) ⁻¹'
        ((Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) '' (Homeomorph.unitBall '' U)) := by
      ext p
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      · rintro ⟨q, ⟨v, hv, rfl⟩, hq⟩
        exact ⟨v, hv, Subtype.ext hq⟩
    rw [this]
    exact hV.preimage continuous_subtype_val

/-- `ℝ³ ≅ ℝ × ℂ`, `x ↦ (x₀, x₁ + i x₂)`. -/
def e3 : EuclideanSpace ℝ (Fin 3) ≃ₜ ℝ × ℂ where
  toFun x := (x 0, (x 1 : ℂ) + (x 2 : ℂ) * Complex.I)
  invFun p := !₂[p.1, p.2.re, p.2.im]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv p := Prod.ext (by simp) (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- An open ball chart `ℝ³ → V`: an arc of the circle times the open disc. -/
def ballChart : EuclideanSpace ℝ (Fin 3) → 𝕍 := Prod.map arcChart diskChart ∘ e3

theorem isOpenEmbedding_ballChart : IsOpenEmbedding ballChart :=
  (isOpenEmbedding_arcChart.prodMap isOpenEmbedding_diskChart).comp e3.isOpenEmbedding

theorem div_two_mem (z : Circle) : (z : ℂ) / 2 ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_div, Circle.norm_coe]; norm_num

theorem sq_div_two_mem (z : Circle) : (z : ℂ) ^ 2 / 2 ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_div, norm_pow, Circle.norm_coe]; norm_num

theorem im_div_ten_mem (z : Circle) :
    (((z : ℂ).im / 10 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h1 := Complex.abs_im_le_norm (z : ℂ)
  rw [Circle.norm_coe, abs_le] at h1
  obtain ⟨h2, h3⟩ := h1
  constructor <;> linarith

/-- The `(2, 1)` curve `z ↦ (z², z/2)` in `V`. -/
def cable : C(Circle, 𝕍) where
  toFun z := (z ^ 2, ⟨(z : ℂ) / 2, div_two_mem z⟩)
  continuous_toFun := (continuous_pow 2).prodMk
    ((by fun_prop : Continuous fun z : Circle => (z : ℂ) / 2).subtype_mk div_two_mem)

theorem cable_apply_fst (z : Circle) : (cable z).1 = z ^ 2 := rfl

theorem cable_injective : Injective cable := by
  intro z w h
  have h2 : (z : ℂ) / 2 = (w : ℂ) / 2 := congrArg (fun p : 𝕍 => (p.2 : ℂ)) h
  exact Circle.ext (by linear_combination 2 * h2)

/-- The core `z ↦ (z, 0)` of `V`. -/
def core : C(Circle, 𝕍) where
  toFun z := (z, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  continuous_toFun := by fun_prop

/-- A small circle `z ↦ (e^{i Re z/10}, Im z/10)` in `V`. -/
def smallCircle : C(Circle, 𝕍) where
  toFun z := (Circle.exp ((z : ℂ).re / 10), ⟨(((z : ℂ).im / 10 : ℝ) : ℂ), im_div_ten_mem z⟩)
  continuous_toFun := (by fun_prop : Continuous fun z : Circle => Circle.exp ((z : ℂ).re / 10)).prodMk
    ((by fun_prop : Continuous fun z : Circle => (((z : ℂ).im / 10 : ℝ) : ℂ)).subtype_mk
      im_div_ten_mem)

/-- The curve `z ↦ (z⁴, z²/2)`, with the range of `cable`. -/
def quarticCurve : C(Circle, 𝕍) where
  toFun z := (z ^ 4, ⟨(z : ℂ) ^ 2 / 2, sq_div_two_mem z⟩)
  continuous_toFun := (continuous_pow 4).prodMk
    ((by fun_prop : Continuous fun z : Circle => (z : ℂ) ^ 2 / 2).subtype_mk sq_div_two_mem)

/-- The curve `z ↦ (z², z)`, on the boundary torus of `V`. -/
def boundaryCurve : C(Circle, 𝕍) where
  toFun z := (z ^ 2, ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩)
  continuous_toFun := (continuous_pow 2).prodMk (Continuous.subtype_mk (by fun_prop) _)

/-- The `(2, 1)` curve `z ↦ (z², z/2)` is a satellite pattern. -/
theorem isSatellitePattern_cable : IsSatellitePattern cable := by
  refine ⟨cable_injective, fun z => ?_, ?_, ?_⟩
  · show ‖(z : ℂ) / 2‖ < 1
    rw [norm_div, Circle.norm_coe]
    norm_num
  · rintro ⟨β, hβ, hsub⟩
    choose γ hγ using fun z => hsub (mem_range_self z)
    have hγc : Continuous γ := hβ.isEmbedding.continuous_iff.2 (by
      have : β ∘ γ = cable := funext hγ
      rw [this]
      exact cable.continuous)
    have hβc := hβ.continuous
    exact false_of_homotopy_sq_const (fun p : I × Circle => (β ((1 - (p.1 : ℝ)) • γ p.2)).1)
      (by fun_prop)
      (fun z => by
        show (β ((1 - ((0 : I) : ℝ)) • γ z)).1 = z ^ 2
        rw [unitInterval_coe_zero, sub_zero, one_smul, hγ, cable_apply_fst])
      (β 0).1
      (fun z => by
        show (β ((1 - ((1 : I) : ℝ)) • γ z)).1 = (β 0).1
        rw [unitInterval_coe_one, sub_self, zero_smul])
  · rintro ⟨φ, ⟨F⟩, hφ⟩
    have hinj : Injective φ := by
      obtain ⟨e, he⟩ := (F.prop 1).1
      have hx : ∀ x, e x = φ x := fun x => by
        rw [congr_fun he x, ContinuousMap.Homotopy.curry_apply, ContinuousMap.Homotopy.apply_one]
      intro x y hxy
      apply e.injective
      rw [hx, hx, hxy]
    have hcore : ∀ z, ((φ (cable z)).2 : ℂ) = 0 := fun z => by
      have : φ (cable z) ∈ φ '' range cable := mem_image_of_mem φ (mem_range_self z)
      rw [hφ] at this
      exact this
    have hg : Injective fun z => (φ (cable z)).1 := by
      intro z w h
      apply cable_injective
      apply hinj
      exact Prod.ext h (Subtype.ext ((hcore z).trans (hcore w).symm))
    have hFc : Continuous F := F.continuous
    refine false_of_homotopy_sq_injective (fun p : I × Circle => (F (p.1, cable p.2)).1)
      (by fun_prop) (fun z => ?_) ?_
    · show (F (0, cable z)).1 = z ^ 2
      rw [F.apply_zero, ContinuousMap.id_apply, cable_apply_fst]
    · intro z w h
      simp only [F.apply_one] at h
      exact hg h

/-- Test (the core is not a pattern): the core `z ↦ (z, 0)` is ambient isotopic to itself. -/
theorem not_isSatellitePattern_core : ¬IsSatellitePattern core := by
  intro h
  apply h.2.2.2
  refine ⟨ContinuousMap.id 𝕍, ContinuousMap.HomotopicWith.refl _ ⟨⟨Homeomorph.refl 𝕍, rfl⟩,
    fun x hx => hx.elim⟩, ?_⟩
  ext p
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    rfl
  · intro hp
    exact ⟨p, ⟨p.1, Prod.ext rfl (Subtype.ext (Eq.symm hp))⟩, rfl⟩

/-- Test (a small circle is not a pattern): `z ↦ (e^{i Re z/10}, Im z/10)` lies in an open
ball chart of `V`. -/
theorem not_isSatellitePattern_smallCircle : ¬IsSatellitePattern smallCircle := by
  intro h
  apply h.2.2.1
  refine ⟨ballChart, isOpenEmbedding_ballChart, ?_⟩
  rintro _ ⟨z, rfl⟩
  have hre := Complex.abs_re_le_norm (z : ℂ)
  have him := Complex.abs_im_le_norm (z : ℂ)
  rw [Circle.norm_coe, abs_le] at hre him
  obtain ⟨hre1, hre2⟩ := hre
  obtain ⟨him1, him2⟩ := him
  have hw : (((z : ℂ).im / 10 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  refine ⟨e3.symm (Real.tan ((z : ℂ).re / 10), (Homeomorph.unitBall.symm ⟨_, hw⟩ : ℂ)), ?_⟩
  change Prod.map arcChart diskChart (e3 (e3.symm _)) = smallCircle z
  rw [Homeomorph.apply_symm_apply]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show Circle.exp (Real.arctan (Real.tan ((z : ℂ).re / 10))) = Circle.exp ((z : ℂ).re / 10)
    rw [Real.arctan_tan (by linarith [two_le_pi]) (by linarith [two_le_pi])]
  · show ((Homeomorph.unitBall (Homeomorph.unitBall.symm ⟨_, hw⟩) : Metric.ball (0 : ℂ) 1) : ℂ) =
      (((z : ℂ).im / 10 : ℝ) : ℂ)
    rw [Homeomorph.apply_symm_apply]

/-- Test (injectivity is needed): `z ↦ (z⁴, z²/2)`, with the range of the `(2, 1)` curve, is
not a pattern: it identifies `1` and `-1`. -/
theorem not_isSatellitePattern_quarticCurve : ¬IsSatellitePattern quarticCurve := by
  intro h
  have hm1 : (Circle.exp π : ℂ) = -1 := by rw [Circle.coe_exp]; exact Complex.exp_pi_mul_I
  have heq : quarticCurve (Circle.exp π) = quarticCurve 1 :=
    Prod.ext (Circle.ext (by
        show ((Circle.exp π ^ 4 : Circle) : ℂ) = ((1 ^ 4 : Circle) : ℂ)
        rw [Circle.coe_pow, Circle.coe_pow, hm1]
        norm_num))
      (Subtype.ext (by
        show (Circle.exp π : ℂ) ^ 2 / 2 = ((1 : Circle) : ℂ) ^ 2 / 2
        rw [hm1]
        norm_num))
  exact Circle.exp_pi_ne_one (h.1 heq)

/-- Test (the interior clause is needed): `z ↦ (z², z)` lies on `∂V` and is not a pattern. -/
theorem not_isSatellitePattern_boundaryCurve : ¬IsSatellitePattern boundaryCurve := fun h =>
  absurd (h.2.1 1) (by simp [boundaryCurve])

end SphereKnot.IsSatellitePattern.Sanity

namespace SphereKnot.IsSatelliteOf.Sanity

open SphereKnot.IsSatellitePattern.Sanity

/-- For every nontrivial knot `g` and every tube `T` of `g`, the `(2, 1)` cable `T ∘ k₂₁`
is a satellite of `g`. -/
theorem isSatelliteOf_cable {g : Circle → 𝕊³} (T : KnotTube g) (hg : ¬IsUnknot g) :
    IsSatelliteOf (fun z => T.toFun (cable z)) g :=
  ⟨hg, T, cable, isSatellitePattern_cable, fun _ => rfl⟩

/-- A `(2, 1)` cable of the trefoil is a satellite of the trefoil. -/
theorem isSatelliteOf_trefoilCable :
    ∃ T : KnotTube Knot.SphereTrefoil.curve,
      IsSatelliteOf (fun z => T.toFun (cable z)) Knot.SphereTrefoil.curve := by
  obtain ⟨⟨φ, hφ, hφ0⟩, h⟩ := exists_tube_trefoil_and_not_isUnknot
  exact ⟨⟨φ, hφ, hφ0⟩, isSatelliteOf_cable ⟨φ, hφ, hφ0⟩ h⟩

/-- The unknot is the companion of no knot. -/
theorem not_isSatelliteOf_greatCircle (f : Circle → 𝕊³) : ¬IsSatelliteOf f greatCircle :=
  fun h => h.1 isUnknot_greatCircle

theorem not_isSatelliteOf_const_right (f : Circle → 𝕊³) (x : 𝕊³) :
    ¬IsSatelliteOf f (fun _ => x) := by
  rintro ⟨-, T, -, -, -⟩
  have h := T.isEmbedding.injective ((T.toFun_zero 1).trans (T.toFun_zero (Circle.exp π)).symm)
  exact Circle.exp_pi_ne_one (congrArg Prod.fst h).symm

/-- A constant map is a satellite of nothing: a pattern is injective. -/
theorem not_isSatelliteOf_const_left (x : 𝕊³) (g : Circle → 𝕊³) :
    ¬IsSatelliteOf (fun _ => x) g := by
  rintro ⟨-, T, k, hk, hf⟩
  have h := hk.1 (T.isEmbedding.injective ((hf 1).symm.trans (hf (Circle.exp π))))
  exact Circle.exp_pi_ne_one h.symm

end SphereKnot.IsSatelliteOf.Sanity

