/-
The weight lattice of a realization.
-/
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Canon.QuantumGroup.Realization

/-!
# The weight lattice of a realization

For a realization of a generalized Cartan matrix on `h`, the weight lattice `P` is the group of
linear forms on `h` with integer values on the simple coroots.

## Main definitions

* `QuantumGroup.Realization.weightLattice`: the weight lattice `P`, a subgroup of the dual
  of `h`.
-/

namespace QuantumGroup

namespace Realization

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- The weight lattice `P` of a realization: the additive group of all linear forms `γ` on `h`
whose value `γ (coroot i)` on every simple coroot is an integer.

See more: berenstein-zelevinsky-quantum-cluster p.30 -/
def weightLattice (Rz : Realization C h) : AddSubgroup (Module.Dual ℂ h) where
  carrier := {γ | ∀ i, ∃ n : ℤ, γ (Rz.coroot i) = n}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    rintro a b ha hb i
    obtain ⟨m, hm⟩ := ha i
    obtain ⟨n, hn⟩ := hb i
    refine ⟨m + n, ?_⟩
    rw [LinearMap.add_apply, Int.cast_add, ← hm, ← hn]
  neg_mem' := by
    rintro a ha i
    obtain ⟨m, hm⟩ := ha i
    refine ⟨-m, ?_⟩
    rw [LinearMap.neg_apply, Int.cast_neg, ← hm]

end Realization

end QuantumGroup
