/-
The inversion sequence of a periodic word in a Coxeter group.
-/
import Mathlib.GroupTheory.Coxeter.Inversion

/-!
# The inversion sequence of a periodic word

For a Coxeter element `c = s₀ ⋯ sₙ₋₁` the inversions of the infinite word `s₀ ⋯ sₙ₋₁ s₀ ⋯ sₙ₋₁ ⋯`
are the reflections `s₀`, `s₀ s₁ s₀`, and so on; the next `n` of them are always the conjugates by
`c`.  Continued to negative indices, this is a sequence indexed by the integers.  In an irreducible
affine Coxeter group it lists the vertical reflections, whose hyperplanes cross the axis of `c`,
each once.  The place of a vertical reflection in the sequence is its index.

## Main definitions

* `Published3.Coxeter.periodicInvSeq cs l k`: the term of index `k` of the inversion sequence of the
  word `l` repeated without end in both directions.
-/

namespace Published3.Coxeter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The **inversion sequence of the periodic word** `⋯ s₀ ⋯ sₙ₋₁ s₀ ⋯ sₙ₋₁ ⋯` of a word `l` of
`n` letters with the product `c`: its term of index `k : ℤ` is `t_k = s₀ ⋯ s_{k-1} s_k s_{k-1} ⋯ s₀`
for `0 ≤ k < n`, and `t_{k+n} = c t_k c⁻¹` for all `k`.  If `l` contains each generator of an
irreducible affine Coxeter group once, these are the vertical reflections of the Coxeter element `c`
in their order.

See more: standard notion (N. Reading and D. E. Speyer, Sortable elements in infinite Coxeter groups: the inversions of the word c c c ⋯)
Convention: the indices begin at zero; for the empty word all terms are `1`. -/
def periodicInvSeq (l : List B) (k : ℤ) : W :=
  cs.wordProd l ^ (k / l.length) * (cs.leftInvSeq l).getD (k % l.length).toNat 1 *
    (cs.wordProd l ^ (k / l.length))⁻¹

end Published3.Coxeter
