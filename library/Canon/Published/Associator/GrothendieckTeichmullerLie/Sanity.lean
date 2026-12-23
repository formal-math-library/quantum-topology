/-
Tests for the Grothendieck–Teichmüller Lie algebra.
-/
import Canon.Lemmas.Links.Associator.GrothendieckTeichmullerLie
import Canon.Published.Associator.GrothendieckTeichmuller.Sanity
import Canon.Published.Associator.GrothendieckTeichmullerLie

/-!
# Tests for the Grothendieck–Teichmüller Lie algebra

* The bracket of `(0, ψ)` and `(0, φ)` is `(0, χ)` for the Ihara bracket `χ` of `ψ` and `φ`.
* The elements are tangential derivations.
* For a homogeneous Lie polynomial `ψ`, the derivation `(0, ψ)` is an element exactly when `ψ`
  satisfies the defining equations.
* The derivation `(0, [x + y, [x, y]])` is an element and `(0, [x, y])` is none.
-/

namespace Published.Associator.GrothendieckTeichmullerLieSanity

open FreeLieAlgebra GoldmanTuraev GrothendieckTeichmullerSanity KV

variable {K : Type*} [Field K]

/-- The bracket of `(0, ψ)` and `(0, φ)` is `(0, χ)` for the Ihara bracket `χ` of the series. -/
theorem lie_eq (ψ φ : Ass K (Fin 2)) :
    letI : LieRing (Fin 2 → Ass K (Fin 2)) := tderLieRing
    ⁅![0, ψ], ![0, φ]⁆ = ![0, tupleDer ![0, ψ] φ - tupleDer ![0, φ] ψ + (ψ * φ - φ * ψ)] := by
  funext i
  fin_cases i <;> simp [Bracket.bracket]

variable [CharZero K]

/-- The elements are tangential derivations. -/
theorem mem_tangentialDerivations {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ grt K) :
    u ∈ tangentialDerivations K 2 := by
  obtain ⟨h0, ψ, -, h⟩ := hu
  refine (Submodule.mem_iInf _).2 fun k => ?_
  fin_cases k
  · change u 0 ∈ lie K (Fin 2)
    rw [h0]
    exact zero_mem _
  · refine (Submodule.mem_iInf _).2 fun n => ?_
    exact ⟨ψ n, (h n).symm⟩

/-- For a Lie polynomial `ψ`, homogeneous of degree `n`, the derivation `(0, ψ)` is an element
exactly when `ψ` satisfies the defining equations. -/
theorem mem_grt_iff {n : ℕ} {ψ : FreeLieAlgebra K (Fin 2)}
    (hψ : ψ ∈ FreeLieAlgebra.gradedPart K (Fin 2) n) :
    ![0, FreeAlgebra.lift K Ass.gen (toFreeAlgebra K (Fin 2) ψ)] ∈ grt K ↔ ψ ∈ grtPart K n := by
  rw [pair_mem_grt_iff (toFreeAlgebra_mem_gradedPart hψ)]
  exact ⟨fun ⟨φ, hφ, h⟩ => toFreeAlgebra_injective h ▸ hφ, fun h => ⟨ψ, h, rfl⟩⟩

/-- Example. The derivation `(0, [x + y, [x, y]])` is an element. -/
theorem exists_mem_grt : ![0, FreeAlgebra.lift K Ass.gen
    (toFreeAlgebra K (Fin 2) ⁅x K + y K, ⁅x K, y K⁆⁆)] ∈ grt K :=
  (mem_grt_iff sigma_mem_gradedPart).2 sigma_mem_grtPart

/-- Non-example. The derivation `(0, [x, y])` is no element. -/
theorem lie_notMem_grt :
    ![0, FreeAlgebra.lift ℚ Ass.gen (toFreeAlgebra ℚ (Fin 2) ⁅x ℚ, y ℚ⁆)] ∉ grt ℚ := by
  rw [mem_grt_iff (n := 2) (lie_mem_gradedPart (p := 1) (q := 1) (of_mem_gradedPart_one 0)
    (of_mem_gradedPart_one 1)), grtPart_two, Submodule.mem_bot]
  exact lie_of_of_ne_zero zero_ne_one

end Published.Associator.GrothendieckTeichmullerLieSanity
