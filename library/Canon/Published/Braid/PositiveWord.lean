/-
Garside's form of a braid word: a power of the half twist, followed by a positive word.
-/
import Canon.Braid.Positive

/-!
# Positive words for braids

Each generator `σ i` of the braid group divides the half twist `Δ` on the left, with a positive
quotient: there are positive words `R i` with `σ i R i = Δ`. Garside puts `R i Δ⁻¹` in the place
of every inverse generator of a braid word and moves the powers of `Δ` to the front. What is left
behind them is a word in the generators alone.

## Main definitions

* `Published.Braid.positiveWord R hR w`: the power of `Δ` and the positive word that belong to the
  braid word `w` and to a choice of positive words `R i` with `σ i R i = Δ ^ k`.
-/

namespace Published.Braid

open _root_.Braid

/-- The form `Δ ^ r T` of the braid word `w` on `n` strands, with a positive word `T`, for positive
words `R i` with `σ i R i = Δ ^ k`; it is given as the pair of `r` and `T`. Every inverse generator
`σ i⁻¹` is written as `R i Δ⁻ᵏ`, and the powers of the half twist `Δ` are moved to the front. When
a factor `Δ⁻¹` passes a generator `σ i`, this becomes the generator `σ (n - 2 - i)`.

See more: birman-brendle-braids-survey p.62
Convention: the source has k = 1. A braid word is the list of its letters with a flag, which is true for a generator and false for an inverse; letters are numbered from 0. -/
def positiveWord {n k : ℕ} (R : Fin (n - 1) → List (Fin (n - 1)))
    (_hR : ∀ i, BraidGroup.σ i * ((R i).map BraidGroup.σ).prod = garside n ^ k)
    (w : List (Fin (n - 1) × Bool)) : ℤ × List (Fin (n - 1)) :=
  w.foldl (fun a p => if p.2 then (a.1, a.2 ++ [p.1])
    else (a.1 - k, (a.2 ++ R p.1).map Fin.rev^[k])) (0, [])

end Published.Braid
