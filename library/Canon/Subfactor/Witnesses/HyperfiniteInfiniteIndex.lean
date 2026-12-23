import Canon.Subfactor.Witnesses.EvenPermutations
import Canon.Subfactor.Witnesses.InfiniteIndex
import Canon.VonNeumann.Hyperfinite

/-!
# A subfactor of infinite index of the hyperfinite factor of type II₁

In the group `S_∞` of finitary permutations of `ℕ` the stabiliser of a point has infinitely many
cosets, and each of its nontrivial elements has infinitely many conjugates under it. So its group
von Neumann algebra is a factor of type II₁ of infinite index in `L(S_∞)`, which is hyperfinite.

## Main results

* `GroupVonNeumann.isHyperfinite_groupVN_top_finitaryPerm`: `L(S_∞)` is hyperfinite.
* `GroupVonNeumann.jonesIndex_groupVN_finitaryStabilizer`: the subfactor and its index.
-/

namespace GroupVonNeumann

/-- The stabiliser of the point `0` in the group of finitary permutations of `ℕ`. -/
def finitaryStabilizer : Subgroup ↥finitaryPerm :=
  (MulAction.stabilizer (Equiv.Perm ℕ) (0 : ℕ)).subgroupOf finitaryPerm

/-- A finitary permutation is in the stabiliser exactly when it fixes `0`. -/
theorem mem_finitaryStabilizer {σ : ↥finitaryPerm} :
    σ ∈ finitaryStabilizer ↔ (σ : Equiv.Perm ℕ) 0 = 0 := by
  simp [finitaryStabilizer, Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff]

/-- The von Neumann algebra of the group of finitary permutations of `ℕ`, on `ℓ²` of that group,
is hyperfinite. -/
theorem isHyperfinite_groupVN_top_finitaryPerm :
    (groupVN (⊤ : Subgroup ↥finitaryPerm)).IsHyperfiniteB :=
  ⟨fun n => groupSpan ((permBelow n).subgroupOf finitaryPerm),
    groupSpan_subgroupOf_permBelow_mono, finiteDimensional_groupSpan_subgroupOf_permBelow,
    image_ofCLM_groupVN_top_finitaryPerm⟩

/-- Every nontrivial element of the stabiliser of `0` has infinitely many conjugates under
it. -/
theorem finitaryStabilizer_conjClass_infinite (σ : ↥finitaryPerm) (hσ : σ ∈ finitaryStabilizer)
    (hσ1 : σ ≠ 1) :
    {τ : ↥finitaryPerm | ∃ ρ ∈ finitaryStabilizer, τ = ρ * σ * ρ⁻¹}.Infinite := by
  have hσ0 : (σ : Equiv.Perm ℕ) 0 = 0 := mem_finitaryStabilizer.1 hσ
  obtain ⟨b, hb⟩ : ∃ b, (σ : Equiv.Perm ℕ) b ≠ b := by
    by_contra h
    refine hσ1 (Subtype.ext (Equiv.ext fun x => ?_))
    by_contra hx
    exact h ⟨x, hx⟩
  set e := (σ : Equiv.Perm ℕ) b with he
  have he0 : e ≠ 0 := fun h => by
    have hb0 : b = 0 := (σ : Equiv.Perm ℕ).injective ((he.symm.trans h).trans hσ0.symm)
    exact hb (h.trans hb0.symm)
  have hinf : ({0, b, e} : Set ℕ)ᶜ.Infinite := (Set.toFinite _).infinite_compl
  refine Set.Infinite.of_image (fun τ : ↥finitaryPerm => (τ : Equiv.Perm ℕ) b) (hinf.mono ?_)
  intro c hc
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
  let ρ : ↥finitaryPerm := ⟨Equiv.swap e c, swap_mem_finitaryPerm _ _⟩
  refine ⟨ρ * σ * ρ⁻¹, ⟨ρ, mem_finitaryStabilizer.2 ?_, rfl⟩, ?_⟩
  · exact Equiv.swap_apply_of_ne_of_ne (Ne.symm he0) (Ne.symm hc.1)
  · show (Equiv.swap e c * (σ : Equiv.Perm ℕ) * (Equiv.swap e c)⁻¹) b = c
    rw [Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hb) (Ne.symm hc.2.1), ← he, Equiv.swap_apply_left]

/-- **A subfactor of infinite index of the hyperfinite factor.** The von Neumann algebra of the
stabiliser of a point is a factor of type II₁ inside the hyperfinite factor `L(S_∞)` of type II₁,
and its Jones index is `∞`. -/
theorem jonesIndex_groupVN_finitaryStabilizer :
    (groupVN finitaryStabilizer).IsIIOneFactor ∧
      (groupVN (⊤ : Subgroup ↥finitaryPerm)).IsIIOneFactor ∧
      groupVN finitaryStabilizer ≤ groupVN (⊤ : Subgroup ↥finitaryPerm) ∧
      VonNeumannAlgebra.jonesIndex (groupVN finitaryStabilizer)
        (groupVN (⊤ : Subgroup ↥finitaryPerm)) = ⊤ := by
  refine ⟨isIIOneFactor_groupVN _ ⟨⟨Equiv.swap 1 2, swap_mem_finitaryPerm _ _⟩,
      mem_finitaryStabilizer.2 ?_, fun h => ?_⟩ finitaryStabilizer_conjClass_infinite,
    isIIOneFactor_groupVN_top_finitaryPerm, groupVN_mono le_top,
    jonesIndex_groupVN_eq_top _ isIIOneFactor_groupVN_top_finitaryPerm.1 fun m =>
      ⟨fun k => ⟨Equiv.swap 0 (k.val + 1), swap_mem_finitaryPerm _ _⟩, fun k l hkl hmem => ?_⟩⟩
  · exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  · have := congrArg (fun τ : ↥finitaryPerm => (τ : Equiv.Perm ℕ) 1) h
    simp at this
  · have h : (Equiv.swap 0 (k.val + 1))⁻¹ ((Equiv.swap 0 (l.val + 1)) 0) = 0 :=
      mem_finitaryStabilizer.1 hmem
    rw [Equiv.swap_inv, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Nat.succ_ne_zero _)
        (fun h' => hkl (Fin.ext (Nat.succ_injective h')).symm)] at h
    exact Nat.succ_ne_zero _ h

end GroupVonNeumann
