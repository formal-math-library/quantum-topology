/-
Proof that SU_q(2) is a compact matrix quantum group.
-/
import Canon.Lemmas.QuantumGroup.SUqRelations
import Canon.QuantumGroup.Woronowicz.Statements

/-!
# Proof that `SU_q(2)` is a compact matrix quantum group

The comultiplication is that of the quantum group `CompactMatrixQuantumGroup.SUq`; it is fixed by
its values on the two generators of the universal C*-algebra.
-/

noncomputable section

open MultiplierAlgebra CStarMinTensor

universe u

namespace CompactMatrixQuantumGroup

/-- Proof of `CompactMatrixQuantumGroup.suq_isCompactMatrixQuantumGroup`.

Route: the source gives no proof and refers to Woronowicz. The relations are the entries of the two
unitarity equations (`SUq.mem_unitary_iff_relations`), and the bounds are those of the entries of a
unitary matrix (`Matrix.norm_entry_le_one`). The product of the two legs of the fundamental matrix
satisfies the relations again (`SUq.legProduct_spec`), which gives the comultiplication. The
transpose is invertible since the conjugate matrix is similar to the fundamental one
(`SUq.isUnit_transpose_fundMatrix`), and `*`-homomorphisms that agree on the generators are equal
(`UniversalCStarAlgebra.hom_ext`). -/
theorem suq_isCompactMatrixQuantumGroup_proved (q : ℝ) (h₀ : q ≠ 0) (h₁ : -1 ≤ q) (h₂ : q ≤ 1) :
    (∀ (B : Type u) [CStarAlgebra B] (a c : B),
      (!![a, -((q : ℂ) • star c); c, star a] ∈ unitary (Matrix (Fin 2) (Fin 2) B) ↔
        star a * a + star c * c = 1 ∧ a * star a + (q : ℂ) ^ 2 • (c * star c) = 1 ∧
        star c * c = c * star c ∧ a * c = (q : ℂ) • (c * a) ∧
        a * star c = (q : ℂ) • (star c * a)) ∧
      (!![a, -((q : ℂ) • star c); c, star a] ∈ unitary (Matrix (Fin 2) (Fin 2) B) →
        ‖a‖ ≤ 1 ∧ ‖c‖ ≤ 1)) ∧
    ∃ Δ : SUqAlgebra q →⋆ₐ[ℂ] CStarMinTensor (SUqAlgebra q) (SUqAlgebra q),
      IsCompactMatrixQuantumGroup Δ (SUqAlgebra.fund q) ∧ SUqAlgebra.HasComulFormulas q Δ ∧
        ∀ Δ' : SUqAlgebra q →⋆ₐ[ℂ] CStarMinTensor (SUqAlgebra q) (SUqAlgebra q),
          SUqAlgebra.HasComulFormulas q Δ' → Δ' = Δ := by
  refine ⟨fun B _ a c => ⟨SUq.mem_unitary_iff_relations q a c, fun h =>
    ⟨Matrix.norm_entry_le_one h 0 0, Matrix.norm_entry_le_one h 1 0⟩⟩, ?_⟩
  have hf : SUqAlgebra.HasComulFormulas q (SUq q h₀).comul := by
    constructor
    · refine ((SUq q h₀).comul_fund 0 0).trans ?_
      rw [Fin.sum_univ_two, show (SUq q h₀).fund 0 1 = -((q : ℂ) • star ((SUq q h₀).fund 1 0))
        from rfl, CStarMinTensor.neg_tmul, CStarMinTensor.smul_tmul, ← sub_eq_add_neg]
      rfl
    · refine ((SUq q h₀).comul_fund 1 0).trans ?_
      rw [Fin.sum_univ_two, show (SUq q h₀).fund 1 1 = star ((SUq q h₀).fund 0 0) from rfl]
      rfl
  exact ⟨(SUq q h₀).comul,
    ⟨two_pos, inferInstanceAs (Nontrivial (SUq q h₀).carrier), (SUq q h₀).dense_adjoin,
      (SUq q h₀).comul_fund, Unitary.isUnit_coe (U := ⟨_, (SUq q h₀).fund_mem_unitary⟩),
      (SUq q h₀).isUnit_transpose⟩,
    hf, fun Δ' hΔ' => UniversalCStarAlgebra.hom_ext (SUq.isBoundedRelations q)
      (Fin.forall_fin_two.2 ⟨hΔ'.1.trans hf.1.symm, hΔ'.2.trans hf.2.symm⟩)⟩

end CompactMatrixQuantumGroup

end
