/-
The exponent of a triangular semisimple complex Hopf algebra divides its dimension: proof.
-/
import Canon.RingTheory.HopfAlgebra.SweedlerPower.Statements
import Canon.Lemmas.Hopf.ExponentCube
import Canon.Lemmas.Hopf.Triangular.ExponentDvd
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The exponent in the triangular case

The proof of the theorem of Etingof and Gelaki that the exponent of a triangular semisimple
complex Hopf algebra divides its dimension, by counting dimensions in the transmuted coalgebra.
-/

open Coalgebra TensorProduct WithConv

namespace Hopf

/-- **The triangular case of Etingof and Gelaki.** The exponent of a triangular semisimple
complex Hopf algebra of finite dimension is finite and divides the dimension.

Route: not the published one, which extends the field, twists the Hopf algebra into a group algebra
by Deligne's theorem on Tannakian categories and uses that twists keep the exponent. Larson–Radford
(`Hopf.isInvolutory_of_isSemisimpleRing`) gives `S² = id`, and the bound by the cube of the
dimension (`Hopf.convPow_id_finrank_cube`) gives some trivial power. The Sweedler powers are carried
to the powers of the identity of the transmuted coalgebra (`Hopf.Triangular.compare_convPow_id`),
which are coalgebra maps as it is cocommutative for the symmetry
(`Hopf.Triangular.dualBraidedComul_pow_apply`). The invariant idempotent forms
`Hopf.Triangular.powForm` then act on iterated tensor products with natural traces, which gives
`Hopf.Triangular.dvd_finrank_of_powForm` and so `Hopf.Triangular.convPow_id_finrank_eq_one`. -/
theorem exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank_of_isTriangular_proved
    {H : Type*} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
    (R : H ⊗[ℂ] H) (hR : IsTriangular ℂ R) :
    (∃ n : ℕ, 1 ≤ n ∧ ∀ h : H, sweedlerPower ℂ H n h = counit (R := ℂ) h • (1 : H)) ∧
      exponent ℂ H ∣ Module.finrank ℂ H := by
  have hS := isInvolutory_of_isSemisimpleRing ℂ H
  have : Nontrivial H := nontrivial_of_ne 1 0 (one_ne_zero_of_hopfAlgebra ℂ H)
  have h := Triangular.convPow_id_finrank_eq_one hR hS (pow_pos Module.finrank_pos 3)
    (convPow_id_finrank_cube hS)
  refine ⟨⟨_, Module.finrank_pos, (convPow_id_eq_one_iff _).1 h⟩, ?_⟩
  have hexp : exponent ℂ H = orderOf (toConv (LinearMap.id : H →ₗ[ℂ] H)) := by
    simp only [exponent, sweedlerPower]
    exact sInf_convPow_id_eq_orderOf
  rw [hexp]
  exact orderOf_dvd_of_pow_eq_one h

end Hopf
