/-
Tests of good pairs.
-/
import Canon.Published3.Topology.GoodPair
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Instances.RatLemmas

/-!
# Tests of good pairs

* The pair of a point `x` is good if and only if `x` is closed and has a neighbourhood with a
  homotopy from the identity to the constant map with value `x` that does not move `x`.
* In a totally disconnected space the good pairs are those of the nonempty sets that are open and
  closed. So no point of the rational line gives a good pair.
* A real normed space forms good pairs with its points and with its unit sphere.
-/

namespace Published3.GoodPairSanity

open Topology unitInterval

variable {X : Type*} [TopologicalSpace X]

/-- Property. The pair of a space and a point. -/
theorem isGoodPair_singleton_iff (x : X) :
    IsGoodPair {x} ↔ IsClosed {x} ∧ ∃ (U : Set X) (hU : U ∈ 𝓝 x), ∃ F : C(I × U, U),
      (∀ y, F (0, y) = y) ∧ (∀ y, F (1, y) = ⟨x, mem_of_mem_nhds hU⟩) ∧
        ∀ t, F (t, ⟨x, mem_of_mem_nhds hU⟩) = ⟨x, mem_of_mem_nhds hU⟩ := by
  simp only [IsGoodPair, nhdsSet_singleton]
  constructor
  · rintro ⟨-, h, U, hU, r, hr, ⟨H⟩⟩
    exact ⟨h, U, hU, H.toContinuousMap, H.apply_zero,
      fun y => (H.apply_one y).trans (Subtype.ext (hr y)), fun t => H.eq_fst t rfl⟩
  · rintro ⟨h, U, hU, F, h0, h1, h2⟩
    refine ⟨⟨x, rfl⟩, h, U, hU, .const _ ⟨x, mem_of_mem_nhds hU⟩, fun _ => rfl, ⟨⟨F, h0, h1⟩, ?_⟩⟩
    rintro t ⟨_, _⟩ rfl
    exact h2 t

/-- Property. In a totally disconnected space the subsets that form good pairs are the nonempty sets
that are open and closed. -/
theorem isGoodPair_iff_isClopen [TotallyDisconnectedSpace X] (A : Set X) :
    IsGoodPair A ↔ A.Nonempty ∧ IsClopen A := by
  constructor
  · rintro ⟨h, hA, U, hU, r, hr, ⟨H⟩⟩
    refine ⟨h, hA, ?_⟩
    have h1 : U ⊆ A := fun y hy => by
      have h2 : H (0, ⟨y, hy⟩) = H (1, ⟨y, hy⟩) :=
        (isPreconnected_range (f := fun t => H (t, ⟨y, hy⟩)) (by fun_prop)).subsingleton
          ⟨0, rfl⟩ ⟨1, rfl⟩
      rw [H.apply_zero, H.apply_one] at h2
      exact Set.mem_of_eq_of_mem (congrArg Subtype.val h2) (hr _)
    rw [← subset_interior_iff_isOpen]
    exact (subset_interior_iff_mem_nhdsSet.2 hU).trans (interior_mono h1)
  · rintro ⟨h, hA⟩
    exact ⟨h, hA.1, A, hA.2.mem_nhdsSet_self, .id A, fun x => x.2, .refl _⟩

/-- Example. No point of the rational line forms a good pair with it. -/
theorem not_isGoodPair_rat (x : ℚ) : ¬ IsGoodPair {x} := fun h =>
  not_isOpen_singleton x ((isGoodPair_iff_isClopen _).1 h).2.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Example. A real normed space and a point of it form a good pair. -/
theorem isGoodPair_singleton (x : E) : IsGoodPair {x} :=
  (isGoodPair_singleton_iff x).2 ⟨isClosed_singleton, .univ, Filter.univ_mem,
    ⟨fun p => ⟨(1 - (p.1 : ℝ)) • (p.2 : E) + (p.1 : ℝ) • x, trivial⟩, by fun_prop⟩,
    fun y => by simp, fun y => by simp, fun t => by simp [← add_smul]⟩

/-- Example. A real normed space that is not `0` and its unit sphere form a good pair. -/
theorem isGoodPair_sphere [Nontrivial E] : IsGoodPair (Metric.sphere (0 : E) 1) := by
  have h : ∀ p : I × ({0}ᶜ : Set E), ‖(p.2 : E)‖ ≠ 0 := fun p => norm_ne_zero_iff.2 p.2.2
  let c : I × ({0}ᶜ : Set E) → ℝ := fun p => 1 - p.1 + p.1 * ‖(p.2 : E)‖⁻¹
  have hc : Continuous c := by fun_prop (disch := assumption)
  have hc' : ∀ p, c p ≠ 0 := fun p => by
    have h1 : 0 < ‖(p.2 : E)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 p.2.2)
    obtain h2 | h2 := p.1.2.1.eq_or_lt
    · simp [c, ← h2]
    · exact (add_pos_of_nonneg_of_pos (sub_nonneg.2 p.1.2.2) (mul_pos h2 h1)).ne'
  let F : C(I × ({0}ᶜ : Set E), ({0}ᶜ : Set E)) :=
    ⟨fun p => ⟨c p • (p.2 : E), smul_ne_zero (hc' p) p.2.2⟩, by fun_prop⟩
  refine ⟨NormedSpace.sphere_nonempty.2 zero_le_one, Metric.isClosed_sphere, {0}ᶜ,
    isOpen_compl_singleton.mem_nhdsSet.2 ?_, ⟨fun y => F (1, y), by fun_prop⟩, fun y => ?_,
    ⟨⟨F, fun y => ?_, fun _ => rfl⟩, fun t y hy => ?_⟩⟩
  · rintro x hx rfl
    simp at hx
  · simp [F, c, norm_smul, h (1, y)]
  · simp [F, c]
  · have h1 : ‖(y : E)‖ = 1 := by simpa using hy
    simp [F, c, h1]

end Published3.GoodPairSanity
