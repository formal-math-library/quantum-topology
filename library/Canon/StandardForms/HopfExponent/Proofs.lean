/-
The exponent of a triangular semisimple Hopf algebra in characteristic zero: proof.
-/
import Canon.StandardForms.HopfExponent.Statements
import Canon.Lemmas.StandardForms.HopfExponent.BaseChange
import Canon.Lemmas.StandardForms.HopfExponent.ExponentDvd

/-!
# The exponent in the triangular case

The proof of the theorem of Etingof and Gelaki that the exponent of a triangular semisimple Hopf
algebra over a field of characteristic zero divides its dimension.
-/

open Coalgebra TensorProduct WithConv

namespace StandardForms.HopfExponent

/-- Over a field of characteristic zero, a finite-dimensional semisimple Hopf algebra with a
triangular universal R-matrix has a positive Sweedler power map equal to `h ↦ ε h • 1`, and the
least such index, the exponent, divides the dimension.

Route: departs from the published proof, which twists the Hopf algebra into a group algebra by the
theorem of Etingof–Gelaki on triangular semisimple Hopf algebras, for which twists have to keep the
exponent; neither result is used. Extending the base field keeps the Sweedler powers by
`convPow_id_baseChange`. The cited Larson–Radford result is `isInvolutory_of_isSemisimpleRing`,
descended from the algebraic closure. A trivial Sweedler power comes from `convPow_id_finrank_cube`,
descended the same way. The dimension count with invariant idempotent forms in the transmuted
coalgebra, `convPow_id_finrank_eq_one`, then makes the `dim H`-th Sweedler power trivial; it needs
`mul_eq_self_of_pow_eq_one_of_trace_mul_eq`, the trace criterion for endomorphisms of finite
order. -/
theorem exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank_proved
    {k H : Type*} [Field k] [CharZero k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [IsSemisimpleRing H] (R : H ⊗[k] H) (hR : Hopf.IsTriangular k R) :
    (∃ n : ℕ, 1 ≤ n ∧
        ∀ h : H, Hopf.sweedlerPower k H n h = counit (R := k) h • (1 : H)) ∧
      Hopf.exponent k H ∣ Module.finrank k H := by
  have : Nontrivial H := nontrivial_of_ne 1 0 (Hopf.one_ne_zero_of_hopfAlgebra k H)
  have h := convPow_id_finrank_eq_one hR (isInvolutory_of_isSemisimpleRing k H)
    (pow_pos Module.finrank_pos 3) (convPow_id_finrank_cube k H)
  refine ⟨⟨_, Module.finrank_pos, (Hopf.convPow_id_eq_one_iff _).1 h⟩, ?_⟩
  have hexp : Hopf.exponent k H = orderOf (toConv (LinearMap.id : H →ₗ[k] H)) := by
    simp only [Hopf.exponent, Hopf.sweedlerPower]
    exact Hopf.sInf_convPow_id_eq_orderOf
  rw [hexp]
  exact orderOf_dvd_of_pow_eq_one h

end StandardForms.HopfExponent
