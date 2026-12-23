/-
Jones' normal form of the words in the generators of a Temperley–Lieb algebra.
-/
import Mathlib.Data.Nat.Notation
import Mathlib.Data.List.Basic

/-!
# Jones' normal form

The relations of the Temperley–Lieb algebra bring every word in its generators `u₁, u₂, …` into the
form of a product of descending runs `u_j u_{j-1} ⋯ u_k` whose first and last indices increase from
run to run.  The words of this kind are a basis of the algebra.

## Main definition

* `Published2.JonesNormalForm.IsNormalForm m w`: the word `w` in `m` generators has this form.
-/

namespace Published2.JonesNormalForm

/-- The word `w` in the `m` generators of a Temperley–Lieb algebra, given by the list of its
indices, is in **Jones' normal form**: it is a product of runs `u_j u_{j-1} ⋯ u_k`, one for each
member `(j, k)` of a list `r`, and along this list both the first indices `j` and the last indices
`k` are strictly increasing.

See more: ridout-saint-aubin-temperley-lieb p.7
Convention: the generators are numbered from 0 to `m - 1`; the empty word is in normal form. -/
def IsNormalForm (m : ℕ) (w : List ℕ) : Prop :=
  ∃ r : List (ℕ × ℕ), (∀ p ∈ r, p.2 ≤ p.1 ∧ p.1 < m) ∧
    r.Pairwise (fun p q => p.1 < q.1 ∧ p.2 < q.2) ∧
    w = r.flatMap fun p => (List.range' p.2 (p.1 + 1 - p.2)).reverse

end Published2.JonesNormalForm
