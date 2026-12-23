/-
Tests for the combing of pure braids.
-/
import Canon.Braid.PureCombing
import Canon.Published2.PureBraid.Combing

/-!
# Tests for `Published2.PureBraid.combingEquiv`

The combing is computed on the generators of the last strand and on the pure braids with a straight
strand added, the action of `P_n` on `F_n` becomes conjugation, and the first component is the last
factor of the combing of the library.
-/

namespace Published2.PureBraid.CombingSanity

open Braid

variable {n : ℕ}

/-- The letter `x_k` is the braid in which the last strand makes a full twist round the strand
`k`. -/
theorem combingEquiv_symm_inl_of (k : Fin n) :
    ((combingEquiv n).symm (SemidirectProduct.inl (FreeGroup.of k)) : BraidGroup (n + 1)) =
      PureBraidGroup.A k.castSucc (Fin.last n) :=
  combing_symm_inl_of n k

/-- A pure braid on `n` strands goes to the same braid with a straight strand added. -/
theorem combingEquiv_symm_inr (p : ↥(PureBraidGroup n)) :
    (combingEquiv n).symm (SemidirectProduct.inr p) = PureBraidGroup.inclSucc n p :=
  Subtype.ext (combing_symm_inr n p)

/-- The action is conjugation in the pure braid group with one more strand. -/
theorem combingEquiv_symm_inl_loopAction (p : ↥(PureBraidGroup n)) (x : FreeGroup (Fin n)) :
    (combingEquiv n).symm (SemidirectProduct.inl (loopAction n p x)) =
      PureBraidGroup.inclSucc n p * (combingEquiv n).symm (SemidirectProduct.inl x) *
        (PureBraidGroup.inclSucc n p)⁻¹ := by
  rw [← combingEquiv_symm_inr, SemidirectProduct.inl_aut, map_mul, map_mul, map_inv, map_inv]

/-- The free component of the combing gives the factor of the last strand in the combing of the
library. -/
theorem combing_last (β : ↥(PureBraidGroup (n + 1))) :
    PureBraidGroup.combing (n + 1) β (Fin.last n) =
      (combingEquiv n).symm (SemidirectProduct.inl (combingEquiv n β).left) := by
  rw [PureBraidGroup.combing, combedForm_last]
  refine Subtype.ext ?_
  rw [PureBraidGroup.strandHom_last]
  exact (combing_symm_inl n _).symm

end Published2.PureBraid.CombingSanity
