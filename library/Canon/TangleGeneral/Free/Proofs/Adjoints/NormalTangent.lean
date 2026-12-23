import Canon.TangleGeneral.Free.Proofs.Adjoints.ChangeMember
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# The directions of times in which a normal member is flat

A normal member with labels does not change with the times in directions from its level on, nor,
where a time in a lower direction is outside the middle third, with the times from that direction
on.  So vectors supported on these directions are tangent to it and are killed by the planes at
which its labels start.

## Main results

* `TangleGeneral.Free.IsNormalMember.mem_Ioo`: the times lie in the open unit interval.
* `TangleGeneral.Free.IsNormalMember.timeVector_mem`: **the starting planes kill flat vectors.**
-/

open Set HigherBord Canon.Bordism TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (PathSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

attribute [local instance] Canon.TopologicalSimplex.uniqueZero

namespace TangleGeneral.Free

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K : Fin (k + n) → ℕ} {L : ℕ} {μ : TangMember π K}

/-- The times of a normal member lie in the open unit interval. -/
theorem IsNormalMember.mem_Ioo (h : IsNormalMember L μ) {e : Ambient (k + n)}
    (he : e ∈ μ.base.union) (i : Fin (k + n)) : e.2 i ∈ Ioo (0 : ℝ) 1 := by
  have := Labels.union_subset_timesInside h.isMember.isMemberFamily default he i
  rw [h.lo_eq, h.hi_eq, if_pos rfl] at this
  rw [if_neg fun h' ↦ h'.2 (by simpa [Fin.ext_iff] using h'.1)] at this
  exact this

/-- The direction of a time from `L` on, or from one outside the middle third on, is tangent to a
normal member. -/
theorem IsNormalMember.single_mem_tangent (h : IsNormalMember L μ) {e : Ambient (k + n)}
    (he : e ∈ μ.base.union) {m : Fin (k + n)}
    (hm : L ≤ (m : ℕ) ∨ ∃ i ≤ m, (i : ℕ) < L ∧ (e.2 i ≤ 1 / 3 ∨ 2 / 3 ≤ e.2 i)) :
    ((0, Pi.single m 1) : Ambient (k + n)) ∈
      Submodule.span ℝ (tangentConeAt ℝ μ.base.union e) := by
  obtain ⟨h₀, h₁⟩ := h.mem_Ioo he m
  -- move the time halfway towards the nearer end of the unit interval
  set δ : ℝ := if e.2 m ≤ 1 / 2 then -(e.2 m / 2) else (1 - e.2 m) / 2 with hδ
  have hδ0 : δ ≠ 0 := by rw [hδ]; split_ifs <;> linarith
  have hmoved : ∀ θ ∈ Icc (0 : ℝ) 1, e.2 m + θ * δ ∈ Ioo (0 : ℝ) 1 ∧
      (e.2 m ≤ 1 / 3 ∨ 2 / 3 ≤ e.2 m → SameSide (e.2 m) (e.2 m + θ * δ)) := fun θ hθ ↦ by
    rw [hδ]
    split_ifs with hle
    · exact ⟨⟨by nlinarith [hθ.2], by nlinarith [hθ.1]⟩,
        fun ho ↦ Or.inl ⟨ho.resolve_right (by linarith),
          by nlinarith [hθ.1, ho.resolve_right (by linarith)]⟩⟩
    · exact ⟨⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩,
        fun ho ↦ Or.inr ⟨ho.resolve_left (by linarith),
          by nlinarith [hθ.1, ho.resolve_left (by linarith)]⟩⟩
  have hseg : segment ℝ e (e + ((0, Pi.single m δ) : Ambient (k + n))) ⊆ μ.base.union := by
    rw [segment_eq_image']
    rintro _ ⟨θ, hθ, rfl⟩
    have heq : e + θ • (e + ((0, Pi.single m δ) : Ambient (k + n)) - e) =
        (e.1, Function.update e.2 m (e.2 m + θ * δ)) :=
      Prod.ext (by simp) (funext fun i ↦ by rcases eq_or_ne i m with rfl | hi <;> simp [*])
    beta_reduce
    rw [heq]
    refine h.mem_of_rel e.1 e.2 _ ⟨fun i ↦ ⟨h.mem_Ioo he i, ?_⟩, fun i hi ↦ ?_⟩ he
    · rcases eq_or_ne i m with rfl | hne
      · simpa using (hmoved θ hθ).1
      · simpa [Function.update_of_ne hne] using h.mem_Ioo he i
    · rcases eq_or_ne i m with rfl | hne
      · obtain hm | ⟨i', hi', -, hs⟩ := hm
        · exact absurd hi hm.not_gt
        · refine Or.inr ⟨i', hi', ?_⟩
          rcases eq_or_ne i' i with rfl | hne'
          · simpa using (hmoved θ hθ).2 hs
          · simpa [SameSide, Function.update_of_ne hne'] using hs
      · exact Or.inl (Function.update_of_ne hne _ _).symm
  have := (Submodule.span ℝ (tangentConeAt ℝ μ.base.union e)).smul_mem δ⁻¹
    (Submodule.subset_span (mem_tangentConeAt_of_segment_subset hseg))
  simpa [← Pi.single_smul, hδ0] using this

/-- **The plane at which a label of a normal member starts kills vectors of times** supported on
directions from `L` on and on those after a time outside the middle third. -/
theorem IsNormalMember.timeVector_mem (h : IsNormalMember L μ) {x : ℕ → ℝ}
    {t : Fin (k + n) → ℝ} {z : PathSpace π} (hz : μ.label (x, t) = some z)
    {v : Fin (k + n) → ℝ}
    (hv : ∀ m : Fin (k + n), v m = 0 ∨ L ≤ (m : ℕ) ∨
      ∃ i ≤ m, (i : ℕ) < L ∧ (t i ≤ 1 / 3 ∨ 2 / 3 ≤ t i)) :
    (z.1.2 0).1 (timeVector (k + n) v) = 0 := by
  have he := h.isMember.mem_union (s := default) hz
  obtain ⟨w, -, hw⟩ := h.isMember.exists_label
  obtain ⟨hwz, hpath⟩ := hw ⟨((x, t), default), he⟩
  obtain rfl : w ⟨((x, t), default), he⟩ = z :=
    Option.some_injective _ (hwz.symm.trans hz)
  refine hpath.start_apply_eq_zero.2 ⟨(0, v), ?_, rfl⟩
  rw [show ((0, v) : Ambient (k + n)) = ∑ m, v m • ((0, Pi.single m 1) : Ambient (k + n)) from
    Prod.ext (by simp [Prod.fst_sum])
      (funext fun i ↦ by simp [Prod.snd_sum, Pi.single_apply, Finset.sum_apply])]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  rcases hv m with h0 | hm
  · simp [h0]
  · exact Submodule.smul_mem _ _ (h.single_mem_tangent he hm)

end TangleGeneral.Free

end
