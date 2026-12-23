/-
The subspaces of a quantized enveloping algebra spanned by the ordered monomials in a range of
root vectors.
-/
import Canon.QuantumGroup.PBW

/-!
# Ranged monomial subspaces

Let `w` be a word of length `t` in the index set of a Cartan datum, in the sources a reduced word
of the longest element of the Weyl group, with root vectors `e_r` and `f_r` in `U_q(𝔤)`, and let
`i`, `j` be two positions of `w`.

## Main definitions

* `QuantumGroup.Uq.negRangedSpan k q C w j i`: the subspace `U⁻[j, i]` spanned by the ordered
  monomials `f_j^(n_j) ⋯ f_i^(n_i)` in the root vectors `f_r` with `i ≤ r ≤ j`.
* `QuantumGroup.Uq.posRangedSpan k q C w i j`: the subspace `U⁺[i, j]` spanned by the ordered
  monomials `e_i^(n_i) ⋯ e_j^(n_j)` in the root vectors `e_r` with `i ≤ r ≤ j`.

Both are zero when the range is empty, that is when `j < i`.
-/

namespace QuantumGroup

/-- The ranged monomial subspace `U⁻[j, i]` of the quantized enveloping algebra `U = U_q(𝔤)`,
for two positions `i`, `j` of a word `w` with root vectors `f_r`: for `i ≤ j` the vector subspace
of `U` spanned by all ordered monomials `f_j^(n_j) f_(j-1)^(n_(j-1)) ⋯ f_i^(n_i)`, the indices
going down from `j` to `i` and the exponents running over all tuples of natural numbers; these
are the monomials `f^n = Uq.negPBWMonomial k q C w n` whose exponents `n r` vanish for the
positions `r` outside the range.  For an empty range, `j < i`, the subspace is zero, not the
span of `1`.

See more: garoufalidis-le-q-holonomic p.27
See more: garoufalidis-le-q-holonomic p.28
Convention: positions are counted from `0`, so the source's `U⁻[j, i]` is taken at the positions `j - 1`, `i - 1`; the subspace is defined for every word, as the root vectors are; the source takes a reduced word of the longest element of the Weyl group. -/
noncomputable def Uq.negRangedSpan {I : Type*} [DecidableEq I] (k : Type*) [Field k] (q : kˣ)
    (C : CartanDatum I) (w : List I) (j i : Fin w.length) :
    Submodule k (Uq k q (RootDatum.rootLattice C)) :=
  if i ≤ j then
    Submodule.span k (Uq.negPBWMonomial k q C w '' {n | ∀ r, n r ≠ 0 → i ≤ r ∧ r ≤ j})
  else ⊥

/-- The ranged monomial subspace `U⁺[i, j]` of the quantized enveloping algebra `U = U_q(𝔤)`,
for two positions `i`, `j` of a word `w` with root vectors `e_r`: for `i ≤ j` the vector subspace
of `U` spanned by all ordered monomials `e_i^(n_i) e_(i+1)^(n_(i+1)) ⋯ e_j^(n_j)`, the indices
going up from `i` to `j` and the exponents running over all tuples of natural numbers; these are
the monomials `e^m = Uq.posPBWMonomial k q C w m` whose exponents `m r` vanish for the positions
`r` outside the range.  For an empty range, `j < i`, the subspace is zero, not the span of `1`.

See more: garoufalidis-le-q-holonomic p.27
See more: garoufalidis-le-q-holonomic p.28
Convention: positions are counted from `0`, so the source's `U⁺[i, j]` is taken at the positions `i - 1`, `j - 1`; the subspace is defined for every word, as the root vectors are; the source takes a reduced word of the longest element of the Weyl group. -/
noncomputable def Uq.posRangedSpan {I : Type*} [DecidableEq I] (k : Type*) [Field k] (q : kˣ)
    (C : CartanDatum I) (w : List I) (i j : Fin w.length) :
    Submodule k (Uq k q (RootDatum.rootLattice C)) :=
  if i ≤ j then
    Submodule.span k (Uq.posPBWMonomial k q C w '' {m | ∀ r, m r ≠ 0 → i ≤ r ∧ r ≤ j})
  else ⊥

end QuantumGroup
