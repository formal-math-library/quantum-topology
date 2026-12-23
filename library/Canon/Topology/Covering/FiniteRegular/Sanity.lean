/-
Tests for finite regular coverings.
-/
import Canon.Topology.Covering.FiniteRegular
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.Quotient
import Canon.Topology.Covering.Deck.Sanity
import Canon.Lemmas.Topology.UnequalSheets

/-!
# Tests for `IsFiniteRegularCovering`

* Examples: the identity, the coverings `z ↦ zⁿ` of the circle and the quotient covering of a
  free action of a finite group.
* Non-examples: the universal covering of the circle, whose fibres are infinite; the covering of
  the circle by two circles, one mapping by the identity and one by `z ↦ z²`, which is finite but
  not regular; the empty covering of a point.
* Property: with connected total space the deck transformations form a finite group with as many
  elements as each fibre.
-/

namespace FiniteRegularCoveringSanity

open Topology DeckTransformationsSanity

/-- Example: the identity is a finite regular covering. -/
theorem isFiniteRegularCovering_id {X : Type*} [TopologicalSpace X] :
    IsFiniteRegularCovering (id : X → X) where
  isCoveringMap := isCoveringMap_id X
  exists_deck e e' h := ⟨1, one_mem _, by simpa using h⟩
  surjective := Function.surjective_id
  finite_fibre x := by simp

/-- Example: the `n`-sheeted covering `z ↦ zⁿ` of the circle is finite and regular. -/
theorem isFiniteRegularCovering_pow {n : ℕ} (hn : n ≠ 0) :
    IsFiniteRegularCovering (fun z : Circle ↦ z ^ n) where
  isCoveringMap := isCoveringMap_pow hn
  exists_deck e e' h := by
    refine ⟨Homeomorph.mulLeft (e' / e), (mulLeft_mem_deckTransformations_pow_iff n _).2 ?_,
      div_mul_cancel e' e⟩
    rw [div_pow, div_eq_one]
    exact h.symm
  surjective z := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨Circle.exp (t / n), by
      change Circle.exp (t / n) ^ n = _
      rw [← Circle.exp_natCast_mul, mul_div_cancel₀ t (Nat.cast_ne_zero.2 hn)]⟩
  finite_fibre x := by
    have h := Circle.card_zpow_preimage (Nat.pos_of_ne_zero hn) x
    refine Nat.finite_of_card_ne_zero (α := ((fun z : Circle ↦ z ^ n) ⁻¹' {x} : Set Circle)) ?_
    simpa only [zpow_natCast] using h.trans_ne hn

/-- Example: the quotient map of a free action of a finite group with evenly covered orbits is a
finite regular covering. -/
theorem isFiniteRegularCovering_of_isQuotientCoveringMap {E X G : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [Finite G] [MulAction G E] {f : E → X}
    (hf : IsQuotientCoveringMap f G) : IsFiniteRegularCovering f where
  isCoveringMap := hf.isCoveringMap
  exists_deck e e' h := by
    obtain ⟨g, rfl⟩ := hf.apply_eq_iff_mem_orbit.1 h.symm
    have := hf.toContinuousConstSMul
    exact ⟨Homeomorph.smul g, funext fun x => hf.map_smul g, rfl⟩
  surjective := hf.surjective
  finite_fibre x := by
    obtain ⟨e, rfl⟩ := hf.surjective x
    exact (Set.finite_range fun g : G => g • e).subset fun y hy =>
      hf.apply_eq_iff_mem_orbit.1 hy

/-- Non-example: the universal covering of the circle is regular but not finite. -/
theorem not_isFiniteRegularCovering_exp :
    ¬ IsFiniteRegularCovering (Circle.exp : ℝ → Circle) := by
  intro h
  have hinj : Function.Injective fun k : ℤ => (k : ℝ) * (2 * Real.pi) :=
    fun a b hab => by
      simpa [Real.pi_ne_zero] using hab
  refine (Set.infinite_range_of_injective hinj).mono ?_ (h.finite_fibre 1)
  rintro _ ⟨k, rfl⟩
  simp

/-- The covering by two unequal circles is a covering map with finite fibres. -/
theorem isCoveringMap_unequalSheets :
    IsCoveringMap (Sum.elim id fun z : Circle => z ^ 2) :=
  Circle.isCoveringMap_sumElim_sq

/-- Non-example: a finite covering that is not regular. -/
theorem not_isFiniteRegularCovering_unequalSheets :
    IsCoveringMap (Sum.elim id fun z : Circle => z ^ 2) ∧
      (∀ x, ((Sum.elim id fun z : Circle => z ^ 2) ⁻¹' {x}).Finite) ∧
      ¬ IsFiniteRegularCovering (Sum.elim id fun z : Circle => z ^ 2) := by
  refine ⟨isCoveringMap_unequalSheets, fun x => ?_, fun h => ?_⟩
  · refine (((Set.finite_singleton x).image Sum.inl).union
      (((isFiniteRegularCovering_pow two_ne_zero).finite_fibre x).image Sum.inr)).subset ?_
    rintro (z | z) hz
    · exact Or.inl ⟨z, hz, rfl⟩
    · exact Or.inr ⟨z, hz, rfl⟩
  · obtain ⟨f, hf, hf1⟩ := h.exists_deck (Sum.inl 1) (Sum.inr 1) (by simp)
    exact Circle.not_exists_deck_sumElim_sq ⟨f, hf, hf1⟩

/-- Non-example: the empty covering of a point is not surjective. -/
theorem not_isFiniteRegularCovering_empty :
    ¬ IsFiniteRegularCovering (fun e : Empty => (e.elim : Unit)) :=
  fun h => (h.surjective ()).choose.elim

/-- Property: with connected total space the deck transformations form a finite group with as
many elements as the fibre over any point. -/
theorem natCard_deckTransformations {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [ConnectedSpace E] {p : E → X} (h : IsFiniteRegularCovering p) (x : X) :
    Finite (deckTransformations p) ∧
      Nat.card (deckTransformations p) = Nat.card (p ⁻¹' {x}) := by
  obtain ⟨e, he⟩ := h.surjective x
  let F : deckTransformations p → p ⁻¹' {x} := fun f =>
    ⟨(f : E ≃ₜ E) e, (congrFun f.2 e).trans he⟩
  have hF : Function.Bijective F := by
    refine ⟨fun f g hfg => Subtype.ext
      (eq_of_apply_eq h.isCoveringMap f.2 g.2 e (congrArg Subtype.val hfg)), fun y => ?_⟩
    obtain ⟨f, hf, hfe⟩ := h.exists_deck e y (he.trans y.2.symm)
    exact ⟨⟨f, hf⟩, Subtype.ext hfe⟩
  have := (h.finite_fibre x).to_subtype
  exact ⟨Finite.of_injective F hF.1, Nat.card_congr (Equiv.ofBijective F hF)⟩

end FiniteRegularCoveringSanity
