import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AntipodeDescent
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Relations

/-!
# The antipode at the `K γ`

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 5.2.

## Main statements

* `Canon.FormalQuantumGroup.antipodeHom_K`: `S (K γ) = K (-γ)`.
-/

open PowerSeries MulOpposite

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] {k : Type*} [CommRing k] [Algebra ℚ k] {D : CartanDatum I}
  {d : I → kˣ} (hsym : ∀ i j, (d i : k) * (D.a i j : k) = (d j : k) * (D.a j i : k))
  (hoff : ∀ i j, i ≠ j → D.a i j ≤ 0)

/-- `S (K γ) = K (-γ)`. -/
theorem antipodeHom_K (γ : I →₀ ℤ) :
    (antipodeHom hsym hoff (K D.a d γ)).unop = K D.a d (-γ) := by
  rw [K_eq_mk, K_eq_mk]
  refine antipodeHom_mk_expSeries hsym hoff ?_
  simp only [cartanSymbol, map_sum, map_smul, antipode_freeH_eq_C, smul_constant, Finsupp.neg_apply,
    Int.cast_neg, neg_mul, neg_smul, ← smul_neg, Finset.op_sum, op_smul, map_sum]

end Canon.FormalQuantumGroup

end
