/-
The proof that the order of the antipode of a finite-dimensional Hopf algebra divides four times
its dimension.
-/
import Canon.RingTheory.HopfAlgebra.AntipodeOrder.Statements
import Canon.Lemmas.Hopf.RadfordOrder

/-!
# Finite order of the antipode: proof

The fourth power of the antipode is the composite of three commuting maps whose orders divide
the dimension.
-/

universe u v

namespace HopfAlgebra

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The antipode of a finite-dimensional Hopf algebra over a field has finite order, dividing
four times the dimension.

Route: As in the source, from Radford's `S⁴` formula and the orders of the two distinguished
group-like elements, which divide the dimension by the Nichols–Zoeller theorem. Radford's formula
is `Hopf.antipode_fourth_of_leftIntegralOn` (proved here from the Nakayama automorphisms of a left
and a right integral, `Hopf.leftIntegralOn_mul_comm` and `Hopf.rightIntegralOn_mul_comm`, instead
of from the Drinfeld double as on the page), iterated in `Hopf.antipode_iterate_four_mul_eq_id`;
the orders are `Hopf.pow_finrank_eq_one_of_isGroupLikeElem`, from
`HopfAlgebra.IsHopfSubalgebra.finrank_dvd_finrank`, and, on the dual,
`Hopf.convPow_finrank_eq_one`. -/
theorem exists_antipode_iterate_eq_id_proved :
    ∃ n : ℕ, 0 < n ∧ n ∣ 4 * Module.finrank k H ∧ (antipode k : H →ₗ[k] H)^[n] = id :=
  have : Nontrivial H := (Bialgebra.counitAlgHom k H).toRingHom.domain_nontrivial
  ⟨4 * Module.finrank k H, Nat.mul_pos (Nat.succ_pos 3) Module.finrank_pos, dvd_rfl,
    Hopf.antipode_iterate_four_mul_finrank k H⟩

end HopfAlgebra
