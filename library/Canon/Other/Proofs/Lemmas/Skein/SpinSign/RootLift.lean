import Canon.Other.Proofs.Lemmas.Skein.SpinSign.RootAtlas
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Algebra.Field

/-!
# Lifts of linear maps of the plane to square roots of directions

An injective real linear map of the plane carries directions to directions, and this map of the
circle lifts through squaring to an odd map of the circle. Square roots of
directions that differ by a ratio tending to `1` are compared here uniformly in the root.
-/

noncomputable section

open Set Filter Function
open scoped Topology Real

namespace Canon.Skein

/-- The principal square root of the direction of a complex number. -/
def halfTurn (z : ℂ) : Circle := Circle.exp (z.arg / 2)

lemma halfTurn_sq (z : ℂ) : halfTurn z ^ 2 = direction z := by
  rw [sq, halfTurn, ← Circle.exp_add, add_halves]
  rfl

@[simp]
lemma halfTurn_one : halfTurn 1 = 1 := by simp [halfTurn]

lemma continuousAt_halfTurn {z : ℂ} (hz : z ∈ Complex.slitPlane) : ContinuousAt halfTurn z :=
  Circle.exp.continuous.continuousAt.comp ((Complex.continuousAt_arg hz).div_const 2)

lemma direction_ofReal_mul {r : ℝ} (hr : 0 < r) (z : ℂ) : direction (r * z) = direction z := by
  rw [direction, direction, Complex.arg_real_mul z hr]

lemma direction_div {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    direction (z / w) = direction z / direction w := by
  rw [eq_div_iff_mul_eq', ← direction_mul (div_ne_zero hz hw) hw, div_mul_cancel₀ z hw]

/-- Two points of the circle with one square are equal or opposite. -/
lemma circle_eq_or_eq_neg {a b : Circle} (h : a ^ 2 = b ^ 2) : a = b ∨ a = -b := by
  rcases eq_or_eq_neg_of_sq_eq_sq (a : ℂ) b (by rw [← Circle.coe_pow, h, Circle.coe_pow]) with e | e
  · exact Or.inl (Circle.ext e)
  · exact Or.inr (Circle.ext (by rw [e, Circle.coe_neg]))

/-- Continuous maps to the circle from a preconnected space with one square are equal or
opposite. -/
lemma eq_or_eq_neg_of_forall_sq_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (f g : C(X, Circle)) (h : ∀ x, f x ^ 2 = g x ^ 2) : (∀ x, f x = g x) ∨ ∀ x, f x = -g x := by
  rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq (f := fun x => (f x : ℂ))
      (g := fun x => (g x : ℂ)) (by fun_prop) (by fun_prop)
      (fun x _ => by simp [← Circle.coe_pow, h x]) (fun {x} _ => Circle.coe_ne_zero _) with e | e
  · exact Or.inl fun x => Circle.ext (e (mem_univ x))
  · exact Or.inr fun x => Circle.ext (by rw [Circle.coe_neg]; exact e (mem_univ x))

/-- An even map of the circle is continuous in a square: it takes near values on roots with near
squares. -/
lemma tendsto_even_comp {X Y : Type*} [TopologicalSpace Y] {l : Filter X} {s : X → Circle}
    {b : Circle} {Φ : Circle → Y} (hΦ : ContinuousAt Φ b) (heven : ∀ x, Φ (-x) = Φ x)
    (hs : Tendsto (fun x => s x ^ 2) l (𝓝 (b ^ 2))) :
    Tendsto (fun x => Φ (s x)) l (𝓝 (Φ b)) := by
  let t : X → Circle := fun x => b * halfTurn ((s x ^ 2 / b ^ 2 : Circle) : ℂ)
  have ht : Tendsto t l (𝓝 b) := by
    have h1 : Tendsto (fun x => ((s x ^ 2 / b ^ 2 : Circle) : ℂ)) l (𝓝 1) := by
      have := (continuous_subtype_val.tendsto _).comp (hs.div_const' (b ^ 2))
      rwa [div_self', Circle.coe_one] at this
    have h2 := ((continuousAt_halfTurn Complex.one_mem_slitPlane).tendsto.comp h1).const_mul b
    rwa [halfTurn_one, mul_one] at h2
  refine (hΦ.tendsto.comp ht).congr fun x => ?_
  have hsq : t x ^ 2 = s x ^ 2 := by
    rw [mul_pow, halfTurn_sq, direction_coe, mul_div_cancel]
  rcases circle_eq_or_eq_neg hsq with e | e <;> simp [e, heven]

/-- A map of two points of the circle that is `y₀` where the first is `1` tends to `y₀` when the
first tends to `1`, whatever the second does. -/
lemma tendsto_of_forall_continuousAt {X Y : Type*} [TopologicalSpace Y] {l : Filter X}
    {f : Circle × Circle → Y} {y₀ : Y} (hf : ∀ b, ContinuousAt f (1, b))
    (h1 : ∀ b, f (1, b) = y₀) {a : X → Circle} (ha : Tendsto a l (𝓝 1)) (s : X → Circle) :
    Tendsto (fun x => f (a x, s x)) l (𝓝 y₀) := by
  intro N hN
  have key : ∀ᶠ u in 𝓝 (1 : Circle), ∀ b ∈ (univ : Set Circle), f (u, b) ∈ N :=
    isCompact_univ.eventually_forall_of_forall_eventually fun b _ =>
      hf b (by rw [h1]; exact hN)
  exact mem_map.2 ((ha.eventually key).mono fun x hx => hx _ trivial)

/-- An injective real linear map of the plane has an odd lift to roots of directions. -/
theorem exists_odd_lift (T : ℂ →L[ℝ] ℂ) (hT : Injective T) :
    ∃ Q : C(Circle, Circle), (∀ b, Q (-b) = -Q b) ∧
      ∀ b : Circle, Q b ^ 2 = direction (T ((b : ℂ) ^ 2)) := by
  set α : ℂ := (T 1 - Complex.I * T Complex.I) / 2
  set β : ℂ := (T 1 + Complex.I * T Complex.I) / 2
  have hTw : ∀ w, T w = α * w + β * (starRingEnd ℂ) w := fun w => by
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by simp
    have h2 : T w = w.re • T 1 + w.im • T Complex.I := by
      conv_lhs => rw [hw]
      rw [map_add, map_smul, map_smul]
    rw [h2]
    apply Complex.ext <;> simp [α, β] <;> ring
  -- the shape of a lift
  have key : ∀ (a : ℂ), a ≠ 0 → ∀ (k : C(Circle, Circle)), (∀ b, k (-b) = -k b) →
      ∀ u : C(Circle, ℂ), (∀ b, u (-b) = u b) → (∀ b, 0 < (u b).re) →
      (∀ b : Circle, T ((b : ℂ) ^ 2) = a * (k b : ℂ) ^ 2 * u b) →
      ∃ Q : C(Circle, Circle), (∀ b, Q (-b) = -Q b) ∧
        ∀ b : Circle, Q b ^ 2 = direction (T ((b : ℂ) ^ 2)) := fun a ha k hk u hu hre hfac => by
    have hc : Continuous fun b => halfTurn (u b) := continuous_iff_continuousAt.2 fun b =>
      (continuousAt_halfTurn (Complex.mem_slitPlane_iff.2 (Or.inl (hre b)))).comp
        u.continuous.continuousAt
    refine ⟨⟨fun b => halfTurn a * k b * halfTurn (u b), by fun_prop⟩, fun b => ?_, fun b => ?_⟩
    · simp only [ContinuousMap.coe_mk, hk, hu, mul_neg, neg_mul]
    · have hk0 : (k b : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Circle.coe_ne_zero _)
      have hu0 : u b ≠ 0 := fun h => (hre b).ne' (by rw [h]; simp)
      rw [hfac, direction_mul (mul_ne_zero ha hk0) hu0, direction_mul ha hk0]
      simp only [ContinuousMap.coe_mk, mul_pow, halfTurn_sq, ← Circle.coe_pow, direction_coe]
  have hinv : ∀ b : Circle, (starRingEnd ℂ) ((b : ℂ) ^ 2) = ((b⁻¹ : Circle) : ℂ) ^ 2 := fun b => by
    rw [map_pow, Circle.coe_inv_eq_conj]
  have hre : ∀ z : ℂ, ‖z‖ < 1 → 0 < (1 + z).re := fun z hz => by
    have := Complex.abs_re_le_norm z
    rw [Complex.add_re, Complex.one_re]
    linarith [abs_le.1 this]
  have hbn : ∀ b : Circle, ‖((b⁻¹ : Circle) : ℂ)‖ = 1 := fun b => Circle.norm_coe _
  rcases lt_trichotomy ‖β‖ ‖α‖ with h | h | h
  · have ha : α ≠ 0 := norm_pos_iff.1 ((norm_nonneg β).trans_lt h)
    refine key α ha (.id _) (fun _ => rfl)
      ⟨fun b => 1 + β / α * ((b⁻¹ : Circle) : ℂ) ^ 4, by fun_prop⟩
      (fun b => by simp [Circle.coe_inv, Even.neg_pow (show Even 4 by decide)])
      (fun b => hre _ ?_) fun b => ?_
    · rw [norm_mul, norm_div, norm_pow, hbn, one_pow, mul_one, div_lt_one (norm_pos_iff.2 ha)]
      exact h
    · rw [hTw, hinv]
      simp only [ContinuousMap.id_apply, ContinuousMap.coe_mk, Circle.coe_inv]
      field_simp [Circle.coe_ne_zero b]
  · exfalso
    rcases eq_or_ne α 0 with ha | ha
    · have hb : β = 0 := norm_eq_zero.1 (by rw [h, ha, norm_zero])
      exact one_ne_zero (α := ℂ) (hT (by rw [map_zero, hTw, ha, hb]; simp))
    · let θ : Circle := halfTurn (-(β / α))
      have hb0 : β ≠ 0 := norm_ne_zero_iff.1 (by rw [h]; exact norm_ne_zero_iff.2 ha)
      have hn : ‖-(β / α)‖ = 1 := by
        rw [norm_neg, norm_div, h, div_self (norm_ne_zero_iff.2 ha)]
      have hθ : (θ : ℂ) ^ 2 = -(β / α) := by
        rw [← Circle.coe_pow, halfTurn_sq,
          coe_direction (neg_ne_zero.2 (div_ne_zero hb0 ha)), hn]
        simp
      refine Circle.coe_ne_zero θ (hT ?_)
      rw [map_zero, hTw, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
      field_simp [Circle.coe_ne_zero θ]
      rw [hθ]
      field_simp
      ring
  · have hb : β ≠ 0 := norm_pos_iff.1 ((norm_nonneg α).trans_lt h)
    refine key β hb ⟨fun b => b⁻¹, continuous_inv⟩
      (fun b => Circle.ext (by simp [Circle.coe_inv, Circle.coe_neg, inv_neg]))
      ⟨fun b => 1 + α / β * (b : ℂ) ^ 4, by fun_prop⟩
      (fun b => by simp [Even.neg_pow (show Even 4 by decide)]) (fun b => hre _ ?_) fun b => ?_
    · rw [norm_mul, norm_div, norm_pow, Circle.norm_coe, one_pow, mul_one,
        div_lt_one (norm_pos_iff.2 hb)]
      exact h
    · rw [hTw, hinv]
      simp only [ContinuousMap.coe_mk, Circle.coe_inv]
      field_simp [Circle.coe_ne_zero b]
      ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A lift of a linear map of the plane is a lift for the maps that it intertwines. -/
lemma isRootLift_of_comp {A B : E →L[ℝ] ℂ} {T : ℂ →L[ℝ] ℂ} (hAB : A = T.comp B)
    {Q : C(Circle, Circle)} (hQ : ∀ b : Circle, Q b ^ 2 = direction (T ((b : ℂ) ^ 2))) :
    IsRootLift A B Q := fun v hv b hb => by
  rw [hQ, ← Circle.coe_pow, hb, hAB, ContinuousLinearMap.comp_apply]
  conv_rhs => rw [← norm_mul_direction (B v), ← Complex.real_smul, map_smul, Complex.real_smul,
    direction_ofReal_mul (norm_pos_iff.2 hv)]

/-- A lift for intertwined maps, the second onto, is a lift of the linear map. -/
lemma IsRootLift.sq_eq {A B : E →L[ℝ] ℂ} {T : ℂ →L[ℝ] ℂ} (hAB : A = T.comp B)
    (hB : Surjective B) {Q : C(Circle, Circle)} (hQ : IsRootLift A B Q) (b : Circle) :
    Q b ^ 2 = direction (T ((b : ℂ) ^ 2)) := by
  obtain ⟨v, hv⟩ := hB ((b : ℂ) ^ 2)
  rw [hQ v (by rw [hv]; exact pow_ne_zero 2 (Circle.coe_ne_zero b)) b
    (by rw [hv, ← Circle.coe_pow, direction_coe]), hAB, ContinuousLinearMap.comp_apply, hv]

end Canon.Skein
