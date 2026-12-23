import Canon.Published2.Coxeter.ParabolicSubgroup
import Canon.Lemmas.Coxeter.GeometricLiftable
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Tests for parabolic subgroups

The parabolic subgroup of a set of vertices contains the generators of these vertices and no others.
That of one vertex is the symmetric group on two letters, that of all vertices is the whole group.
-/

namespace Published2.Coxeter.ParabolicSubgroupSanity

open CoxeterMatrix

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)

/-- The notion is that of the library. -/
theorem parabolicSubgroup_eq : parabolicSubgroup cs = cs.parabolicSubgroup := rfl

/-- The parabolic subgroup of `J` is the least subgroup that contains the elements of `J`. -/
theorem parabolicSubgroup_le_iff {J : Set S} {H : Subgroup W} :
    parabolicSubgroup cs J ≤ H ↔ ∀ s ∈ J, cs.simple s ∈ H := by
  simp [parabolicSubgroup, CoxeterSystem.parabolicSubgroup, Set.subset_def]

/-- A generator lies in the parabolic subgroup of `J` only if it is one of `J`. -/
theorem simple_mem_parabolicSubgroup_iff {J : Set S} {s : S} :
    cs.simple s ∈ parabolicSubgroup cs J ↔ s ∈ J := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure ⟨s, h, rfl⟩⟩
  by_contra hs
  let ρ := M.geometricRepresentation cs M.isLiftable_geometricReflection
  have hρ (t : S) : ρ (cs.simple t) = M.geometricReflection t :=
    cs.lift_apply_simple M.isLiftable_geometricReflection t
  have key : ∀ w ∈ cs.parabolicSubgroup J, ∀ v : S →₀ ℝ, ρ w v s = v s := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem w hw =>
      obtain ⟨t, ht, rfl⟩ := hw
      intro v
      have hts : t ≠ s := fun h => hs (h ▸ ht)
      simp [hρ, geometricReflection, Module.preReflection_apply, hts]
    | one => simp
    | mul a b _ _ ha hb => intro v; rw [map_mul, Module.End.mul_apply, ha, hb]
    | inv a _ ha =>
      intro v
      have := ha (ρ a⁻¹ v)
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at this
      simpa using this.symm
  have h1 := key _ h (Finsupp.single s 1)
  have h2 : M.geometricCartanMatrix s s = 2 := by simp [geometricCartanMatrix]
  norm_num [hρ, geometricReflection, Module.preReflection_apply, geometricRoot, h2] at h1

/-- No vertices give the trivial group. -/
theorem parabolicSubgroup_empty : parabolicSubgroup cs ∅ = ⊥ := by
  simp [parabolicSubgroup, CoxeterSystem.parabolicSubgroup]

/-- All vertices give the whole group. -/
theorem parabolicSubgroup_univ : parabolicSubgroup cs Set.univ = ⊤ := by
  simp [parabolicSubgroup, CoxeterSystem.parabolicSubgroup, cs.subgroup_closure_range_simple]

/-- **One vertex.**  The parabolic subgroup of one vertex is the symmetric group on two letters. -/
theorem nonempty_mulEquiv_perm (s : S) :
    Nonempty (parabolicSubgroup cs {s} ≃* Equiv.Perm (Fin 2)) := by
  have h : parabolicSubgroup cs {s} = Subgroup.zpowers (cs.simple s) := by
    simp [parabolicSubgroup, CoxeterSystem.parabolicSubgroup, Subgroup.zpowers_eq_closure]
  have hs : cs.simple s ≠ 1 := fun h1 =>
    (simple_mem_parabolicSubgroup_iff cs (J := ∅) (s := s)).1 (h1 ▸ one_mem _)
  have h2 : orderOf (cs.simple s) = 2 := orderOf_eq_prime (by simp) hs
  have hc : Nat.card (Equiv.Perm (Fin 2)) = 2 := by simp [Fintype.card_perm]
  have : IsCyclic (Equiv.Perm (Fin 2)) := isCyclic_of_prime_card hc
  rw [h]
  exact ⟨mulEquivOfCyclicCardEq (by rw [Nat.card_zpowers, h2, hc])⟩

end Published2.Coxeter.ParabolicSubgroupSanity
