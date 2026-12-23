/-
Torus links as closed braids.
-/
import Canon.Published3.Braid.ClosedBraid
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The closed torus braids

When the points of a regular polygon with `p` vertices turn about its centre, by `q / p` of a full
turn, they trace a closed braid, whose link is the torus link `T(p, q)`.

## Main definition

* `Published3.ClosedBraid.torus p q`: this closed braid.
-/

open scoped ContDiff

namespace Published3.ClosedBraid

/-- After `q` steps of the rotation the number of a strand has grown by `q`, up to a multiple of
`p`. -/
theorem exists_finRotate_zpow (p : ℕ) (q : ℤ) (k : Fin p) :
    ∃ m : ℤ, (((finRotate p ^ q) k : ℕ) : ℤ) = k + q + m * p := by
  have h1 : ∀ k : Fin p, ∃ m : ℤ, ((finRotate p k : ℕ) : ℤ) = k + 1 + m * p := fun k => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k.pos.ne'
    rw [coe_finRotate]
    split_ifs with hk
    · exact ⟨-1, by rw [hk, Fin.val_last]; push_cast; ring⟩
    · exact ⟨0, by push_cast; ring⟩
  induction q using Int.induction_on generalizing k with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨m, hm⟩ := h1 k
    obtain ⟨m', hm'⟩ := ih (finRotate p k)
    rw [zpow_add_one, Equiv.Perm.mul_apply]
    exact ⟨m + m', by rw [hm', hm]; ring⟩
  | pred i ih =>
    obtain ⟨m, hm⟩ := h1 ((finRotate p)⁻¹ k)
    obtain ⟨m', hm'⟩ := ih ((finRotate p)⁻¹ k)
    rw [show finRotate p ((finRotate p)⁻¹ k) = k from (finRotate p).apply_symm_apply k] at hm
    rw [zpow_sub_one, Equiv.Perm.mul_apply]
    exact ⟨m' - m, by rw [hm']; linear_combination -hm⟩

/-- The **closed torus braid** with `p` strands and `q` steps: the `p` points `e^{2πik/p}` turn
about the origin, counterclockwise, by `q / p` of a full turn while the parameter runs once around
the circle.  The `k`-th point arrives where the point number `k + q` modulo `p` started.  In space
this closed braid is the torus link `T(p, q)`.

Original citation: Murasugi, Knot Theory and Its Applications.
See more: Birman and Kofman, A new twist on Lorenz links, arXiv:0707.4331, §1
Convention: `q` may be any integer; for negative `q` the points turn clockwise. -/
noncomputable def torus (p : ℕ) (q : ℤ) : ClosedBraid p where
  perm := finRotate p ^ q
  strand k s := Complex.exp ((q * s + 2 * Real.pi * (k : ℕ)) / p * Complex.I)
  contDiff_strand k := Complex.contDiff_exp.comp ((((contDiff_const.mul
    Complex.ofRealCLM.contDiff).add contDiff_const).div_const _).mul contDiff_const)
  injective_strand s k l h := by
    have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.pos.ne'
    obtain ⟨i, hi⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have e : ((k : ℕ) : ℂ) = (l : ℕ) + i * p := by
      refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
      field_simp at hi
      linear_combination Complex.I * hi
    have e' : ((k : ℕ) : ℤ) = (l : ℕ) + i * p := by exact_mod_cast e
    have h1 : (k : ℕ) % p = (l : ℕ) % p := by
      zify
      rw [e', Int.add_mul_emod_self_right]
    exact Fin.ext (by rwa [Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt l.isLt] at h1)
  strand_add_two_pi k s := by
    have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.pos.ne'
    obtain ⟨m, hm⟩ := exists_finRotate_zpow p q k
    have hm' : (((finRotate p ^ q) k : ℕ) : ℂ) = k + q + m * p := by exact_mod_cast hm
    rw [Complex.exp_eq_exp_iff_exists_int, hm']
    refine ⟨-m, ?_⟩
    push_cast
    field_simp
    ring

end Published3.ClosedBraid
