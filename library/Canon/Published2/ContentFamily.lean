/-
Content vectors, in the approach of Okounkov and Vershik to the representations of the symmetric
groups.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Int.Basic

/-!
# Content vectors

The Jucys–Murphy elements of the symmetric group commute, and their joint eigenvalues on a
representation are sequences of integers.  Okounkov and Vershik show that every such sequence is a
content vector, that is, the sequence of contents of the boxes of a standard Young tableau, and that
two neighbours in it may be exchanged if they do not differ by `1`.

## Main definitions

* `Published2.IsContentVector a`: the sequence `a` of integers is a content vector.
* `Published2.IsContentFamily S`: the set `S` of content vectors is closed under admissible
  transpositions.
-/

namespace Published2

/-- The sequence `(a_1, …, a_n)` of integers is a **content vector**, an element of the set
`Cont(n)` of Okounkov and Vershik:

* `a_1 = 0`;
* for `q > 1` one of the numbers `a_q - 1` and `a_q + 1` is among `a_1, …, a_{q-1}`;
* if `a_p = a_q = a` for some `p < q`, both `a - 1` and `a + 1` are among `a_{p+1}, …, a_{q-1}`.

See more: standard notion (A. Okounkov and A. Vershik, A new approach to representation theory of symmetric groups)
Convention: the entries are numbered from `0`. -/
structure IsContentVector {n : ℕ} (a : Fin n → ℤ) : Prop where
  /-- The first entry is `0`. -/
  first_eq_zero : ∀ q : Fin n, (q : ℕ) = 0 → a q = 0
  /-- Before every other entry there is one that differs from it by `1`. -/
  exists_before : ∀ q : Fin n, (q : ℕ) ≠ 0 → ∃ p < q, a p = a q - 1 ∨ a p = a q + 1
  /-- Between two equal entries there are the number before and the number after them. -/
  exists_between : ∀ p q : Fin n, p < q → a p = a q →
    (∃ r, p < r ∧ r < q ∧ a r = a q - 1) ∧ ∃ r, p < r ∧ r < q ∧ a r = a q + 1

/-- The set `S` of sequences of integers is a **family of content vectors** closed under admissible
transpositions: if two neighbours `a_i` and `a_{i+1}` in a sequence in `S` do not differ by `1`, the
sequence in which they are exchanged belongs to `S` as well.  The joint spectrum of the Jucys–Murphy
elements on a representation of the symmetric group is such a family.

See more: standard notion (A. Okounkov and A. Vershik, A new approach to representation theory of symmetric groups)
Convention: the entries are numbered from `0`. -/
structure IsContentFamily {n : ℕ} (S : Set (Fin n → ℤ)) : Prop where
  /-- The sequences are content vectors. -/
  isContentVector : ∀ a ∈ S, IsContentVector a
  /-- Neighbouring entries that do not differ by `1` may be exchanged. -/
  swap_mem : ∀ a ∈ S, ∀ i j : Fin n, (i : ℕ) + 1 = j → a j ≠ a i + 1 → a i ≠ a j + 1 →
    a ∘ Equiv.swap i j ∈ S

end Published2
