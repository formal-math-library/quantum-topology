import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The crossing function of a sphere

Where a space is another one less two balls with the collars glued by the turn, it maps to the
circle: once round across the collar, constantly elsewhere. Read on the other space the map has a
continuous logarithm, a step from `-1` to `0` about the first ball and from `1` to `0` about the
second.

## Main definitions

* `Canon.crossingStep`

## Main results

* `Canon.exists_crossing`
-/

noncomputable section

open Set Function Metric Filter Topology
open scoped Real

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The step from `0` at `3/2` to `1` at `5/2`. -/
def crossingStep (u : ℝ) : ℝ := max 0 (min 1 (u - 3 / 2))

@[fun_prop]
lemma continuous_crossingStep : Continuous crossingStep := by unfold crossingStep; fun_prop

lemma crossingStep_of_le {u : ℝ} (h : u ≤ 3 / 2) : crossingStep u = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 h))

lemma crossingStep_of_ge {u : ℝ} (h : 5 / 2 ≤ u) : crossingStep u = 1 := by
  rw [crossingStep, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- A continuous function that vanishes off a ball, extended by zero along an open embedding. -/
private lemma continuous_extend_zero {Y : Type*} [TopologicalSpace Y] [T2Space Y] {φ : E3 → Y}
    (hφ : IsOpenEmbedding φ) {g : E3 → ℝ} (hg : Continuous g) {c : ℝ}
    (h0 : ∀ v, c < ‖v‖ → g v = 0) : Continuous (Function.extend φ g 0) := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  by_cases hp : p ∈ range φ
  · obtain ⟨v, rfl⟩ := hp
    rw [ContinuousAt, ← hφ.map_nhds_eq v, tendsto_map'_iff, hφ.injective.extend_apply]
    exact (hg.tendsto v).congr fun w ↦ (hφ.injective.extend_apply g 0 w).symm
  · have hK : IsClosed (φ '' closedBall 0 c) :=
      ((isCompact_closedBall _ _).image hφ.continuous).isClosed
    refine continuousAt_const.congr (f := fun _ ↦ (0 : ℝ)) ?_
    filter_upwards [hK.isOpen_compl.mem_nhds fun h ↦ hp (image_subset_range _ _ h)] with q hq
    by_cases hq' : q ∈ range φ
    · obtain ⟨w, rfl⟩ := hq'
      rw [hφ.injective.extend_apply, h0 w (not_le.1 fun h ↦ hq ⟨w, by simpa using h, rfl⟩)]
    · exact (Function.extend_apply' g (0 : Y → ℝ) q hq').symm

/-- **The crossing function.** It is the exponential of `2πi L` read outside the small balls. -/
theorem exists_crossing {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {φ₁ φ₂ : E3 → Y} {e : Y → X} (h₁ : IsOpenEmbedding φ₁) (h₂ : IsOpenEmbedding φ₂)
    (hd : Disjoint (φ₁ '' closedBall 0 4) (φ₂ '' closedBall 0 4))
    (he : ∀ p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1, map e (𝓝 p) = 𝓝 (e p))
    (hs : e '' (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)ᶜ = univ)
    (heq : ∀ p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1,
      ∀ q ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1, e p = e q →
        p = q ∨ ∃ v ∈ collarShell, (p = φ₁ v ∧ q = φ₂ (sphereTurn v)) ∨
          (q = φ₁ v ∧ p = φ₂ (sphereTurn v))) :
    ∃ (L : C(Y, ℝ)) (F : C(X, {z : ℂ // z ≠ 0})),
      (∀ p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1,
        (F (e p) : ℂ) = Complex.exp (2 * π * Complex.I * L p)) ∧
      (∀ v ∈ closedBall (0 : E3) 4, L (φ₁ v) = crossingStep ‖v‖ - 1) ∧
      (∀ w ∈ closedBall (0 : E3) 4, L (φ₂ w) = crossingStep (4 / max ‖w‖ 1)) ∧
      ∀ p, p ∉ φ₁ '' closedBall 0 4 → p ∉ φ₂ '' closedBall 0 4 → L p = 0 := by
  set g₁ : E3 → ℝ := fun v ↦ crossingStep ‖v‖ - 1 with hg₁
  set g₂ : E3 → ℝ := fun w ↦ crossingStep (4 / max ‖w‖ 1) with hg₂
  have hc₂ : Continuous g₂ := continuous_crossingStep.comp (continuous_const.div₀ (by fun_prop)
    fun w ↦ (lt_max_of_lt_right one_pos).ne')
  have h0₁ : ∀ v, (5 / 2 : ℝ) < ‖v‖ → g₁ v = 0 := fun v hv ↦ by
    rw [hg₁]; simp only [crossingStep_of_ge hv.le, sub_self]
  have h0₂ : ∀ w, (3 : ℝ) < ‖w‖ → g₂ w = 0 := fun w hw ↦ by
    refine crossingStep_of_le ?_
    rw [max_eq_left (by linarith), div_le_iff₀ (by linarith)]
    linarith
  let L₁ := Function.extend φ₁ g₁ 0
  let L₂ := Function.extend φ₂ g₂ 0
  let L : C(Y, ℝ) := ⟨fun p ↦ L₁ p + L₂ p, (continuous_extend_zero h₁ (by fun_prop) h0₁).add
    (continuous_extend_zero h₂ hc₂ h0₂)⟩
  have hz₁ : ∀ p ∉ φ₁ '' closedBall 0 4, L₁ p = 0 := fun p hp ↦ by
    by_cases h : p ∈ range φ₁
    · obtain ⟨v, rfl⟩ := h
      exact (h₁.injective.extend_apply g₁ 0 v).trans
        (h0₁ v (by linarith [not_le.1 fun h : ‖v‖ ≤ 4 ↦ hp ⟨v, by simpa using h, rfl⟩]))
    · exact Function.extend_apply' _ _ _ h
  have hz₂ : ∀ p ∉ φ₂ '' closedBall 0 4, L₂ p = 0 := fun p hp ↦ by
    by_cases h : p ∈ range φ₂
    · obtain ⟨v, rfl⟩ := h
      exact (h₂.injective.extend_apply g₂ 0 v).trans
        (h0₂ v (by linarith [not_le.1 fun h : ‖v‖ ≤ 4 ↦ hp ⟨v, by simpa using h, rfl⟩]))
    · exact Function.extend_apply' _ _ _ h
  have hL₁ : ∀ v ∈ closedBall (0 : E3) 4, L (φ₁ v) = g₁ v := fun v hv ↦ by
    show L₁ (φ₁ v) + L₂ (φ₁ v) = _
    rw [hz₂ _ (disjoint_left.1 hd ⟨v, hv, rfl⟩), add_zero]
    exact h₁.injective.extend_apply g₁ 0 v
  have hL₂ : ∀ w ∈ closedBall (0 : E3) 4, L (φ₂ w) = g₂ w := fun w hw ↦ by
    show L₁ (φ₂ w) + L₂ (φ₂ w) = _
    rw [hz₁ _ (disjoint_right.1 hd ⟨w, hw, rfl⟩), zero_add]
    exact h₂.injective.extend_apply g₂ 0 w
  set E : ℝ → {z : ℂ // z ≠ 0} :=
    fun u ↦ ⟨Complex.exp (2 * π * Complex.I * u), Complex.exp_ne_zero _⟩ with hE
  have hpair : ∀ v ∈ collarShell, E (L (φ₁ v)) = E (L (φ₂ (sphereTurn v))) := fun v hv ↦ by
    have hw := sphereTurn_mem_collarShell hv
    rw [hL₁ v (mem_closedBall_zero_iff.2 hv.2.le),
      hL₂ _ (mem_closedBall_zero_iff.2 hw.2.le)]
    simp only [hg₁, hg₂, hE]
    rw [max_eq_left hw.1.le, norm_sphereTurn, div_div_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)]
    refine Subtype.ext ?_
    show Complex.exp _ = Complex.exp _
    push_cast
    rw [mul_sub, mul_one, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hwell : ∀ p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1,
      ∀ q ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1, e p = e q → E (L p) = E (L q) := by
    intro p hp q hq h
    rcases heq p hp q hq h with rfl | ⟨v, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [rfl, hpair v hv, (hpair v hv).symm]
  choose p hpB hpe using fun x : X ↦ hs.ge (mem_univ x)
  have hF : ∀ q ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1, E (L (p (e q))) = E (L q) :=
    fun q hq ↦ hwell _ (hpB _) q hq (hpe _)
  have hEc : Continuous E := (by fun_prop : Continuous fun u : ℝ ↦
    Complex.exp (2 * π * Complex.I * u)).subtype_mk _
  have hB : IsClosed (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1) :=
    (((isCompact_closedBall _ _).image h₁.continuous).isClosed).union
      ((isCompact_closedBall _ _).image h₂.continuous).isClosed
  refine ⟨L, ⟨fun x ↦ E (L (p x)), continuous_iff_continuousAt.2 fun x ↦ ?_⟩,
    fun q hq ↦ congrArg Subtype.val (hF q hq), hL₁, hL₂,
    fun q hq₁ hq₂ ↦ by show L₁ q + L₂ q = 0; rw [hz₁ q hq₁, hz₂ q hq₂, add_zero]⟩
  rw [ContinuousAt, ← hpe x, ← he _ (hpB x), tendsto_map'_iff]
  show Tendsto (fun q ↦ E (L (p (e q)))) (𝓝 (p x)) (𝓝 (E (L (p (e (p x))))))
  rw [hF _ (hpB x)]
  exact ((hEc.comp L.continuous).tendsto (p x)).congr'
    (Filter.mem_of_superset (hB.isOpen_compl.mem_nhds (hpB x)) fun q hq ↦ (hF q hq).symm)

end Canon

end
