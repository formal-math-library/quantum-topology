import Canon.RepresentationTheory.FiniteReductive.Symbol

namespace LusztigSymbol.Sanity

open LusztigSymbol

/-- For `(a, b) = (2, 3)`, `t = 2`: the complement of `{0, 1, 5}` is `{1, 2, 3}`
(`{0, 2, 4, 1, 3, 5}` minus `{5, 4, 0}`).
Catalogue: rt-con-complement-multiset-z-mn-b-n. -/
theorem complementMultiset_two_three :
    complementMultiset 2 3 2 {0, 1, 5} = {1, 2, 3} := by
  decide

/-- For `(a, b) = (1, 0)` (`b' = 0`), `t = 2`: the box is `{0, 0, 1, 1, 2, 2}` with each entry
doubled, and the complement of `{0, 0, 1, 2}` is `{0, 1}`.
Catalogue: rt-con-complement-multiset-z-mn-b-n. -/
theorem complementMultiset_doubles :
    complementMultiset 1 0 2 {0, 0, 1, 2} = {0, 1} := by
  decide

/-- Raising `t` by one applies the stabilization map `Z ↦ {0, b'} + (Z + a)` to the complement:
for `(a, b) = (2, 3)` the complement of `{0, 3, 5}` is `{1, 3, 4}` at `t = 2` and
`{0, 1, 3, 5, 6}` at `t = 3`.
Catalogue: rt-con-complement-multiset-z-mn-b-n. -/
theorem complementMultiset_succ_t :
    complementMultiset 2 3 2 {0, 3, 5} = {1, 3, 4} ∧
      complementMultiset 2 3 3 {0, 3, 5} = {0, 1, 3, 5, 6} := by
  decide

/-- The complement is an involution on the multisets in the box: for `(a, b) = (2, 3)`, `t = 2`,
taking the complement of `{0, 1, 5}` twice returns `{0, 1, 5}`.
Catalogue: rt-con-complement-multiset-z-mn-b-n. -/
theorem complementMultiset_involutive :
    complementMultiset 2 3 2 (complementMultiset 2 3 2 {0, 1, 5}) = {0, 1, 5} := by
  decide

/-- The symbol `Λ = ({1, 5} / {0})`: for `(a, b) = (2, 3)` (`r = 1`, `b' = 1`) and `N = 1`, a top
row of `N + r = 2` odd entries and a bottom row of `N = 1` even entry, lying over `{0, 1, 5}`
(see `symbolTwoThree_mem_fibre`). -/
def symbolTwoThree : LusztigSymbol := ⟨{1, 5}, {0}⟩

/-- `symbolTwoThree` is a symbol of shape `(a, b) = (2, 3)`, `N = 1`, over `{0, 1, 5}`.
Catalogue: rt-con-bijection-between-symbol-fibres-multiset-complement. -/
theorem symbolTwoThree_mem_fibre : symbolTwoThree ∈ fibre 2 3 1 {0, 1, 5} := by
  rw [fibre, Set.mem_ofPred_eq]; decide

/-- For `(a, b) = (2, 3)`, `t = 2`: `Λ = ({1, 5} / {0})` lies over `{0, 1, 5}` for `N = 1`, and
`Λ‾ = ({1, 3} / {2})` lies over the complement `{1, 2, 3}` for `t + 1 - N - r = 1`.
Catalogue: rt-con-bijection-between-symbol-fibres-multiset-complement. -/
theorem complement_two_three :
    (⟨{1, 5}, {0}⟩ : LusztigSymbol) ∈ fibre 2 3 1 {0, 1, 5} ∧
      complement 2 3 2 ⟨{1, 5}, {0}⟩ = ⟨{1, 3}, {2}⟩ ∧
      complement 2 3 2 ⟨{1, 5}, {0}⟩ ∈ fibre 2 3 1 (complementMultiset 2 3 2 {0, 1, 5}) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fibre, Set.mem_ofPred_eq]; decide
  · rw [LusztigSymbol.ext_iff]; decide
  · rw [fibre, Set.mem_ofPred_eq]; decide

/-- For `(a, b) = (1, 0)` (`b' = 0`), `t = 2`: `Λ = ({0, 1} / {0, 2})`, with the double `0` in
both rows, lies over `{0, 0, 1, 2}` for `N = 2`, and `Λ‾ = ({1} / {0})` lies over the
complement `{0, 1}` for `t + 1 - N - r = 1`.
Catalogue: rt-con-bijection-between-symbol-fibres-multiset-complement. -/
theorem complement_doubles :
    (⟨{0, 1}, {0, 2}⟩ : LusztigSymbol) ∈ fibre 1 0 2 {0, 0, 1, 2} ∧
      complement 1 0 2 ⟨{0, 1}, {0, 2}⟩ = ⟨{1}, {0}⟩ ∧
      complement 1 0 2 ⟨{0, 1}, {0, 2}⟩ ∈ fibre 1 0 1 (complementMultiset 1 0 2 {0, 0, 1, 2}) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fibre, Set.mem_ofPred_eq]; decide
  · rw [LusztigSymbol.ext_iff]; decide
  · rw [fibre, Set.mem_ofPred_eq]; decide

/-- The degenerate case `t + 1 = N + r`: for `(a, b) = (2, 3)`, `t = 1`, `N = 1`, the symbol
`({1, 3} / {0})` over `{0, 1, 3}` goes to `({1} / ∅)`, a symbol with `N = 0` over the
complement `{1}`.
Catalogue: rt-con-bijection-between-symbol-fibres-multiset-complement. -/
theorem complement_minimal_t :
    (⟨{1, 3}, {0}⟩ : LusztigSymbol) ∈ fibre 2 3 1 {0, 1, 3} ∧
      complement 2 3 1 ⟨{1, 3}, {0}⟩ = ⟨{1}, ∅⟩ ∧
      complement 2 3 1 ⟨{1, 3}, {0}⟩ ∈ fibre 2 3 0 (complementMultiset 2 3 1 {0, 1, 3}) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fibre, Set.mem_ofPred_eq]; decide
  · rw [LusztigSymbol.ext_iff]; decide
  · rw [fibre, Set.mem_ofPred_eq]; decide

/-- A tableau with the right row lengths and the right single row is not in the fibre when its
rows have the wrong congruences: `({0, 1} / {5})` is not over `{0, 1, 5}` for `(a, b) = (2, 3)`.
Catalogue: rt-con-bijection-between-symbol-fibres-multiset-complement. -/
theorem not_mem_fibre_wrong_parity :
    (⟨{0, 1}, {5}⟩ : LusztigSymbol) ∉ fibre 2 3 1 {0, 1, 5} := by
  rw [fibre, Set.mem_ofPred_eq]; decide

end LusztigSymbol.Sanity
