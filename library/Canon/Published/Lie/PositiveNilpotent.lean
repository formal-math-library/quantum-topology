/-
The sum of the root spaces of the positive roots of a semisimple Lie algebra.
-/
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# The positive nilpotent subalgebra of a semisimple Lie algebra

Let `L` be a Lie algebra with nondegenerate Killing form over a field of characteristic zero, `H`
a splitting Cartan subalgebra and `b` a base of the root system of `L` with respect to `H`.  The
root spaces of the positive roots span a subalgebra `𝔫₊` of `L`.

## Main definition

* `Published.Lie.positiveNilpotent`: the subalgebra `𝔫₊`.
-/

open LieAlgebra LieModule

namespace Published.Lie

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- The positive nilpotent subalgebra `𝔫₊` of `L` for a base `b` of its root system: the sum of
the root spaces of the roots that are positive with respect to `b`.

See more: amm-lie-group-valued p.25 -/
def positiveNilpotent (b : (IsKilling.rootSystem H).Base) : LieSubalgebra K L where
  __ := ⨆ α : {α : H.root // b.IsPos α}, (rootSpace H (α.1.1 : H → K)).toSubmodule
  lie_mem' {x y} hx hy := by
    induction hx using Submodule.iSup_induction' with
    | zero => rw [zero_lie]; exact Submodule.zero_mem _
    | add x₁ x₂ _ _ h₁ h₂ => rw [add_lie]; exact Submodule.add_mem _ h₁ h₂
    | mem α x hx =>
      induction hy using Submodule.iSup_induction' with
      | zero => rw [lie_zero]; exact Submodule.zero_mem _
      | add y₁ y₂ _ _ h₁ h₂ => rw [lie_add]; exact Submodule.add_mem _ h₁ h₂
      | mem β y hy =>
        have hxy : ⁅x, y⁆ ∈ rootSpace H ((α.1.1 : H → K) + (β.1.1 : H → K)) :=
          lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
        by_cases h0 : ⁅x, y⁆ = 0
        · rw [h0]; exact Submodule.zero_mem _
        let γ : Weight K H L := ⟨(α.1.1 : H → K) + (β.1.1 : H → K), fun h ↦
          h0 ((LieSubmodule.mem_bot _).1 (h.le hxy))⟩
        have hγ : γ.IsNonZero := fun h ↦ by
          let := (IsKilling.rootSystem H).indexNeg
          have hβ : β.1 = -α.1 := (IsKilling.rootSystem H).root_eq_neg_iff.1 <| by
            ext z; exact (neg_eq_of_add_eq_zero_right (congrFun h z)).symm
          exact (RootPairing.Base.IsPos.neg_iff_not b α.1).1 (hβ ▸ β.2) α.2
        exact Submodule.mem_iSup_of_mem (⟨⟨γ, by simpa using hγ⟩,
          RootPairing.Base.IsPos.add α.2 β.2 (by ext z; rfl)⟩ : {α : H.root // b.IsPos α}) hxy

end Published.Lie
