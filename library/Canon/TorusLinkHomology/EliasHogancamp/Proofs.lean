/-
Proof of the existence and uniqueness of the Elias–Hogancamp family.
-/
import Canon.TorusLinkHomology.EliasHogancamp.Statements
import Canon.Lemmas.TorusLinkHomology.ShuffleRules
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Proof of the existence and uniqueness of the Elias–Hogancamp family
-/

namespace EliasHogancamp

/-- Exactly one assignment of power series in `q` over `ℤ[a, t]` to binary sequences satisfies the
three rules of Elias and Hogancamp.

Route: the proof of Proposition 4.21 of Elias and Hogancamp, which cites no other result, carried
out in any commutative ring in which `1 - q` has an inverse (`EliasHogancamp.existsUnique_rules`).
Existence: the rules are read as a recursion (`EliasHogancamp.solution`), the third rule being
solved on zero sequences as in their equation (4.10) (`EliasHogancamp.solution_append_false`); the
recursion ends along their order on sequences (length, then zeroes, then inversions). Uniqueness
(`EliasHogancamp.eq_of_rules`): induction along the same order (`EliasHogancamp.append_induction`),
again with (4.10) on zero sequences, where `1 - q` is cancelled. Departure: their functions are
rational in `q`, `a` and `t`; here the ring is that of power series in `q` over `ℤ[a, t]`, where the
inverse of `1 - q` is the geometric series (`PowerSeries.mk_one_mul_one_sub_eq_one`). -/
theorem existsUnique_family_proved :
    ∃! f : List Bool → PowerSeries (MvPolynomial (Fin 2) ℤ),
      f [] = 1 ∧
      (∀ v : List Bool, f (v ++ [true]) =
        PowerSeries.C (MvPolynomial.X 1 ^ v.count true + MvPolynomial.X 0) * f v) ∧
      (∀ v : List Bool, f (v ++ [false]) = PowerSeries.X * f (false :: v) + f (true :: v)) :=
  existsUnique_rules (fun v => PowerSeries.C (MvPolynomial.X 1 ^ v.count true + MvPolynomial.X 0))
    PowerSeries.X (PowerSeries.mk 1)
    (PowerSeries.mk_one_mul_one_sub_eq_one (MvPolynomial (Fin 2) ℤ))

end EliasHogancamp
