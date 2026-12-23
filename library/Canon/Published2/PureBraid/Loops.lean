/-
Pure braids in which the last strand winds round the others, and full twists of two strands.
-/
import Canon.Lemmas.Braid.Pure

/-!
# The free subgroup of the last strand

The pure braids on `n + 1` strands in which only the last strand moves form a free group on the `n`
braids in which it makes a full twist round one of the others. Each of these is a conjugate of the
square of an Artin generator, as are all full twists of two strands.

## Main definitions

* `Published2.PureBraid.lastStrandHom n`: the homomorphism from the free group on `n` letters to the
  pure braid group on `n + 1` strands whose image is this free subgroup.
* `Published2.PureBraid.conjSquare u i`: the pure braid `u σ_i² u⁻¹`.
-/

namespace Published2.PureBraid

open Braid

/-- The free subgroup of the last strand in the pure braid group on `n + 1` strands, as the
homomorphism from the free group on `n` letters that sends the letter `x_k` to the braid
`A_{k, n}`, in which the last strand makes a full twist round the strand `k`.

See more: birman-brendle-braids-survey p.5
Convention: strands and letters are numbered from 0, so that the last strand has the number `n`. -/
def lastStrandHom (n : ℕ) : FreeGroup (Fin n) →* ↥(PureBraidGroup (n + 1)) :=
  FreeGroup.lift fun k =>
    ⟨PureBraidGroup.A k.castSucc (Fin.last n), PureBraidGroup.A_mem _ _⟩

/-- The pure braid `u σ_i² u⁻¹` on `n` strands, for a braid `u` and an Artin generator `σ_i`: the
braid `u` brings two strands to the neighbouring places `i` and `i + 1`, where they make a full
twist, and goes back.

See more: standard textbooks -/
def conjSquare {n : ℕ} (u : BraidGroup n) (i : Fin (n - 1)) : ↥(PureBraidGroup n) :=
  ⟨u * BraidGroup.σ i ^ 2 * u⁻¹,
    (PureBraidGroup.instNormal n).conj_mem _ (PureBraidGroup.σ_sq_mem i) u⟩

end Published2.PureBraid
