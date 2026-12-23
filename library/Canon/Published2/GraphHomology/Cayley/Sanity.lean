import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.Links2.GraphHomology.CayleyChain
import Canon.Published2.GraphHomology.Cayley
import Mathlib.Data.ZMod.Basic

/-!
# Tests of the chains of the Cayley graph traced by elements of a free group
-/

namespace Published2.GraphHomology.CayleySanity

open Graph

variable {ι G : Type*} [Group G] {ν : ι → G}

/-- A generator traces a single edge. -/
theorem cayleyChain_of_apply [DecidableEq G] [DecidableEq ι] (g : G) (a : ι) (e : G × ι × Bool) :
    (cayleyChain ν g (.of a)).1 e =
      if (g, a, true) = e then 1 else if (g, a, false) = e then -1 else 0 :=
  cayleyChain_of ν g a e

/-- In the cyclic group of order three, a generator traces from `1` the edge at `1`, once. -/
theorem cayleyChain_zmod_three :
    (cayleyChain (fun _ : Unit => Multiplicative.ofAdd (1 : ZMod 3)) (.ofAdd 1) (.of ())).1
      (.ofAdd 1, (), true) = 1 := by
  rw [cayleyChain_of, if_pos rfl]

/-- The boundary of the chain that a generator `a` traces from `g`, a single edge, is `g * ν a - g`.
-/
theorem boundary_cayleyChain_of [DecidableEq G] (g : G) (a : ι) :
    boundary ℤ (cayley ν) (cayleyChain ν g (.of a)) = Pi.single (g * ν a) 1 - Pi.single g 1 := by
  rw [boundary_cayleyChain, FreeGroup.lift_apply_of]

/-- The coefficients of the chain of `w` from the unit are those of the Fox derivatives of `w`, read
in the group ring of `G`. -/
theorem cayleyChain_eq_foxRow [DecidableEq ι] (g h : G) (w : FreeGroup ι) (a : ι) :
    (cayleyChain ν g w).1 (h, a, true) =
      (Alexander.foxRow (FreeGroup.lift ν) w a).coeff (g⁻¹ * h) := by
  classical
  induction w using FreeGroup.induction_on generalizing g with
  | C1 => simp [Alexander.foxRow_one]
  | of b =>
    rw [cayleyChain_of, Alexander.foxRow_of]
    by_cases hb : b = a
    · subst hb
      simp [MonoidAlgebra.one_def, Finsupp.single_apply, eq_inv_mul_iff_mul_eq]
    · simp [hb, Ne.symm hb]
  | inv_of b ih =>
    have h1 := cayleyChain_inv ν (g * (ν b)⁻¹) (.of b)
    rw [FreeGroup.lift_apply_of, inv_mul_cancel_right] at h1
    rw [h1, Alexander.foxRow_inv]
    simp [ih, mul_assoc]
  | mul v w hv hw =>
    rw [cayleyChain_mul, Alexander.foxRow_mul]
    simp [hv, hw, mul_assoc]

end Published2.GraphHomology.CayleySanity
