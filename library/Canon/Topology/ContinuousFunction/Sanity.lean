import Canon.Topology.ContinuousFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences

/-!
# Tests for `IsContinuousFunction`
-/

namespace IsContinuousFunction

open Filter Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The open-preimage definition is Mathlib's `Continuous`. -/
theorem iff_continuous (p : X → Y) : IsContinuousFunction p ↔ Continuous p :=
  ⟨fun h => ⟨h⟩, fun h => h.isOpen_preimage⟩

/-- Equivalently, preimages of closed sets are closed. -/
theorem iff_isClosed_preimage (p : X → Y) :
    IsContinuousFunction p ↔ ∀ F : Set Y, IsClosed F → IsClosed (p ⁻¹' F) :=
  (iff_continuous p).trans continuous_iff_isClosed

/-- The identity of the real line is continuous. -/
theorem id_real : IsContinuousFunction (fun x : ℝ => x) :=
  fun _ hU => hU

/-- A constant real function is continuous. -/
theorem const_real : IsContinuousFunction (fun _ : ℝ => (0 : ℝ)) :=
  (iff_continuous _).mpr continuous_const

/-- The squaring map of the real line is continuous. -/
theorem sq_real : IsContinuousFunction (fun x : ℝ => x ^ 2) :=
  (iff_continuous _).mpr (continuous_pow 2)

/-- The step function, `0` on negative reals and `1` elsewhere, is not continuous: the
preimage of the open interval `(1/2, 3/2)` is the half-line `[0, ∞)`, which is not open. -/
theorem not_step_real : ¬ IsContinuousFunction (fun x : ℝ => if x < 0 then (0 : ℝ) else 1) := by
  intro h
  have hopen := h (Set.Ioo (1 / 2) (3 / 2)) isOpen_Ioo
  have hpre : (fun x : ℝ => if x < 0 then (0 : ℝ) else 1) ⁻¹' Set.Ioo (1 / 2) (3 / 2) =
      Set.Ici 0 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioo, Set.mem_Ici]
    by_cases hx : x < 0
    · simp only [hx, if_true]
      constructor
      · rintro ⟨h1, -⟩; norm_num at h1
      · intro h0; exact absurd h0 (not_le.mpr hx)
    · simp only [hx, if_false]
      exact ⟨fun _ => not_lt.mp hx, fun _ => by norm_num⟩
  rw [hpre] at hopen
  have h0 : (0 : ℝ) ∈ interior (Set.Ici (0 : ℝ)) := by
    rw [hopen.interior_eq]; exact Set.mem_Ici.mpr le_rfl
  rw [interior_Ici] at h0
  exact lt_irrefl _ (Set.mem_Ioi.mp h0)

/-- The inclusion `ℚ → ℝ` is continuous, but the map to `Bool` telling whether a real number
is non-negative is not: the preimage of the open point `true` is `[0, ∞)`. -/
theorem not_decide_nonneg : ¬ IsContinuousFunction (fun x : ℝ => decide (0 ≤ x)) := by
  intro h
  have hopen := h {true} (isOpen_discrete _)
  have hpre : (fun x : ℝ => decide (0 ≤ x)) ⁻¹' {true} = Set.Ici 0 := by
    ext x; simp
  rw [hpre] at hopen
  have h0 : (0 : ℝ) ∈ interior (Set.Ici (0 : ℝ)) := by
    rw [hopen.interior_eq]; exact Set.mem_Ici.mpr le_rfl
  rw [interior_Ici] at h0
  exact lt_irrefl _ (Set.mem_Ioi.mp h0)

/-- Continuous functions compose. -/
theorem comp {p : X → Y} {q : Y → Z} (hq : IsContinuousFunction q)
    (hp : IsContinuousFunction p) : IsContinuousFunction (q ∘ p) :=
  fun U hU => hp _ (hq U hU)

/-- A continuous function sends convergent sequences to convergent sequences: points close to
`x` go to points close to `p x`. -/
theorem tendsto_seq {p : X → Y} (hp : IsContinuousFunction p) (u : ℕ → X) (x : X)
    (hu : Tendsto u atTop (𝓝 x)) : Tendsto (fun n => p (u n)) atTop (𝓝 (p x)) :=
  (((iff_continuous p).mp hp).tendsto x).comp hu

/-- Every function out of a discrete space is continuous. -/
theorem of_discrete [DiscreteTopology X] (p : X → Y) : IsContinuousFunction p :=
  fun _ _ => isOpen_discrete _

/-- Continuity depends on the topologies: the identity from the real line with its usual
topology to the real line with the discrete topology is not continuous, while the one in the
other direction is. -/
theorem not_id_to_discrete :
    ¬ @IsContinuousFunction ℝ ℝ inferInstance ⊥ (fun x : ℝ => x) := by
  intro h
  have hopen : IsOpen ({0} : Set ℝ) := h {0} (@isOpen_discrete ℝ ⊥ (@DiscreteTopology.mk ℝ ⊥ rfl) {0})
  have hmem : (0 : ℝ) ∈ interior ({0} : Set ℝ) := by rw [hopen.interior_eq]; rfl
  rw [interior_singleton] at hmem
  exact hmem

end IsContinuousFunction
