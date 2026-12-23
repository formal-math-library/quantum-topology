/-
Tests for orbit maps of a homeomorphism.
-/
import Canon.Topology.OrbitMap
import Canon.Lemmas.Topology.OrbitMap
import Canon.Lemmas.Topology.OrbitSpaceMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Tests for `Homeomorph.IsOrbitMap`

* Link with Mathlib: an orbit map is a map that a homeomorphism of the orbit space
  `MulAction.orbitRel.Quotient (Subgroup.zpowers τ) S` onto the target carries the projection to.
* Properties: an orbit map is invariant, two orbit maps differ by a homeomorphism of the targets,
  for the identity they are the homeomorphisms, for an involution the fibres are `{x, τ x}`.
* Examples: `Circle.exp` for the translation by `2π`; the absolute value onto `[0, ∞)` for `-`.
* Non-examples: `Circle.exp` for the translations by `π` and by `4π`, the identity for `-`, a
  continuous bijection that is not a homeomorphism.
-/

namespace Homeomorph.OrbitMapSanity

open Topology Function Real

section General

variable {S X Y : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
  {τ : S ≃ₜ S} {q : S → X}

/-- The projection to Mathlib's orbit space of the generated group is an orbit map. -/
theorem isOrbitMap_mk (τ : S ≃ₜ S) :
    IsOrbitMap τ (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers τ) S)) :=
  isOrbitMap_quotientMk τ

/-- Two orbit maps differ by a homeomorphism of the targets. -/
theorem exists_homeomorph {q' : S → Y} (h : IsOrbitMap τ q) (h' : IsOrbitMap τ q') :
    ∃ e : X ≃ₜ Y, ∀ x, e (q x) = q' x := by
  choose s hs using h.isQuotientMap.surjective
  choose s' hs' using h'.isQuotientMap.surjective
  have hqq : ∀ x y, q x = q y ↔ q' x = q' y := fun x y =>
    (h.apply_eq_iff x y).trans (h'.apply_eq_iff x y).symm
  have he : ∀ x, q' (s (q x)) = q' x := fun x => (hqq _ _).1 (hs (q x))
  have he' : ∀ x, q (s' (q' x)) = q x := fun x => (hqq _ _).2 (hs' (q' x))
  refine ⟨{
    toFun := fun z => q' (s z)
    invFun := fun z => q (s' z)
    left_inv := fun z => (he' (s z)).trans (hs z)
    right_inv := fun z => (he (s' z)).trans (hs' z)
    continuous_toFun := h.isQuotientMap.continuous_iff.2 (by
      rw [show (fun z => q' (s z)) ∘ q = q' from funext he]
      exact h'.isQuotientMap.continuous)
    continuous_invFun := h'.isQuotientMap.continuous_iff.2 (by
      rw [show (fun z => q (s' z)) ∘ q' = q from funext he']
      exact h.isQuotientMap.continuous) }, he⟩

/-- The link with Mathlib's orbit space. -/
theorem isOrbitMap_iff_exists_homeomorph :
    IsOrbitMap τ q ↔ ∃ e : MulAction.orbitRel.Quotient (Subgroup.zpowers τ) S ≃ₜ X,
      ∀ x, e (Quotient.mk _ x) = q x := by
  refine ⟨exists_homeomorph (isOrbitMap_mk τ), fun ⟨e, he⟩ => ?_⟩
  rw [show q = e ∘ Quotient.mk _ from funext fun x => (he x).symm]
  exact ⟨e.isQuotientMap.comp (isOrbitMap_mk τ).isQuotientMap,
    fun x y => e.injective.eq_iff.trans ((isOrbitMap_mk τ).apply_eq_iff x y)⟩

/-- An orbit map is invariant. -/
theorem apply_deck (h : IsOrbitMap τ q) (x : S) : q (τ x) = q x :=
  ((h.apply_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm

/-- The orbit maps of the identity are the homeomorphisms. -/
theorem isOrbitMap_one_iff : IsOrbitMap (1 : S ≃ₜ S) q ↔ IsHomeomorph q := by
  have hfib : ∀ x y, (∃ k : ℤ, ((1 : S ≃ₜ S) ^ k) x = y) ↔ x = y := fun x y => by simp
  refine ⟨fun h => ?_, fun h => ⟨h.isQuotientMap, fun x y => h.injective.eq_iff.trans (hfib x y).symm⟩⟩
  have hinj : Injective q := fun x y hxy => (hfib x y).1 ((h.apply_eq_iff x y).1 hxy)
  refine ⟨h.isQuotientMap.continuous, fun U hU => ?_, hinj, h.isQuotientMap.surjective⟩
  rw [← h.isQuotientMap.isOpen_preimage, hinj.preimage_image]
  exact hU

/-- The fibres of the orbit map of an involution have at most two points. -/
theorem apply_eq_iff_involutive (h : IsOrbitMap τ q) (hτ : ∀ x, τ (τ x) = x) (x y : S) :
    q x = q y ↔ y = x ∨ y = τ x :=
  h.apply_eq_iff_of_involutive hτ x y

end General

section Examples

/-- Powers of a translation. -/
theorem addRight_zpow_apply (a : ℝ) (k : ℤ) (x : ℝ) :
    (Homeomorph.addRight a ^ k) x = x + k * a := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Homeomorph.mul_apply, ih]
    simp
    ring
  | pred n ih =>
    rw [zpow_sub_one, Homeomorph.mul_apply, ih, show (Homeomorph.addRight a)⁻¹ x = x + -a from rfl]
    push_cast
    ring

/-- Example with a homeomorphism of infinite order: the circle is the quotient of the line by the
translation by `2π`. -/
theorem isOrbitMap_exp : IsOrbitMap (Homeomorph.addRight (2 * π)) Circle.exp :=
  ⟨Circle.isAddQuotientCoveringMap_exp.toIsQuotientMap, fun x y => by
    simp only [addRight_zpow_apply]
    rw [Circle.exp_eq_exp]
    constructor <;> rintro ⟨m, hm⟩ <;> exact ⟨-m, by push_cast; linarith⟩⟩

/-- Non-example: too few identifications for the translation by `π`. -/
theorem not_isOrbitMap_exp_pi : ¬ IsOrbitMap (Homeomorph.addRight π) Circle.exp := fun h => by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (apply_deck h 0)
  simp only [Homeomorph.coe_addRight, zero_add] at hm
  have h1 : ((2 * m : ℤ) : ℝ) = (1 : ℤ) := by
    push_cast
    exact mul_right_cancel₀ pi_ne_zero (by linarith)
  have h2 := Int.cast_inj.1 h1
  omega

/-- Non-example: too many identifications for the translation by `4π`. -/
theorem not_isOrbitMap_exp_four_pi : ¬ IsOrbitMap (Homeomorph.addRight (4 * π)) Circle.exp :=
  fun h => by
    obtain ⟨k, hk⟩ := (h.apply_eq_iff 0 (2 * π)).1 (by simp)
    rw [addRight_zpow_apply, zero_add] at hk
    have h1 : ((2 * k : ℤ) : ℝ) = (1 : ℤ) := by
      push_cast
      exact mul_right_cancel₀ pi_ne_zero (by linarith)
    have h2 := Int.cast_inj.1 h1
    omega

/-- Example with a fixed point: the closed half line is the quotient of the line by `-`. -/
theorem isOrbitMap_abs :
    IsOrbitMap (Homeomorph.neg ℝ) fun x : ℝ => (⟨|x|, abs_nonneg x⟩ : Set.Ici (0 : ℝ)) := by
  refine ⟨IsQuotientMap.of_inverse continuous_subtype_val (by fun_prop)
    (fun x => Subtype.ext (abs_of_nonneg x.2)), fun x y => ?_⟩
  rw [exists_zpow_apply_eq_iff_of_involutive fun z => neg_neg z, Subtype.ext_iff]
  change |x| = |y| ↔ y = x ∨ y = -x
  rw [abs_eq_abs, eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero, eq_comm, add_comm x y]

/-- Non-example: the identity is no orbit map of `-`. -/
theorem not_isOrbitMap_neg_id : ¬ IsOrbitMap (Homeomorph.neg ℝ) (id : ℝ → ℝ) := fun h => by
  have h1 := apply_deck h 1
  norm_num at h1

/-- Non-example: a continuous bijection that is not a homeomorphism is no orbit map of the
identity. -/
theorem not_isOrbitMap_discrete :
    ¬ IsOrbitMap (1 : WithTopology ℝ ⊥ ≃ₜ WithTopology ℝ ⊥)
      (WithTopology.ofTopology : WithTopology ℝ ⊥ → ℝ) := fun h => by
  have h1 := h.isQuotientMap.isOpen_preimage (s := ({0} : Set ℝ))
  refine not_isOpen_singleton (0 : ℝ) (h1.1 ?_)
  rw [WithTopology.isOpen_iff]
  trivial

end Examples

end Homeomorph.OrbitMapSanity
