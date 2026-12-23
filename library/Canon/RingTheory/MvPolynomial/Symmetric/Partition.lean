import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

namespace Nat.Partition

/-- The *sum* (juxtaposition) `IJ` of a partition `I = i₁, …, i_r` of `k` and a partition
`J = j₁, …, j_s` of `ℓ`: the partition `i₁, …, i_r, j₁, …, j_s` of `k + ℓ`, whose multiset of
parts is the sum of the two multisets of parts. The operation is associative and commutative with
the vacuous partition of `0` as identity; the partitions of all `n ≥ 0` form the free commutative
monoid on `1, 2, 3, …`.

Original citation: Milnor, Stasheff, Characteristic Classes, §16.
See more: Cohen, Bundles, Homotopy, and Manifolds, Lemma 11.18.
Catalogue: ht-def-sum-of-partitions. -/
def add {k l : ℕ} (I : k.Partition) (J : l.Partition) : (k + l).Partition where
  parts := I.parts + J.parts
  parts_pos hi := by
    rcases Multiset.mem_add.mp hi with h | h
    exacts [I.parts_pos h, J.parts_pos h]
  parts_sum := by rw [Multiset.sum_add, I.parts_sum, J.parts_sum]

/-- A partition `J` of `n` is a *refinement* of a partition `I = i₁, …, i_r` of `n` if it can be
written as a juxtaposition `I₁ ⋯ I_r` in which each `I_j` is a partition of `i_j`: there is a
multiset `B` of blocks whose sums are the parts of `I` and whose juxtaposition (`Multiset.join`)
is the multiset of parts of `J`. Every partition refines itself, and a refinement of a partition
with `r` parts has at least `r` parts.

Original citation: Milnor, Stasheff, Characteristic Classes, §16.
See more: Cohen, Bundles, Homotopy, and Manifolds, Lemma 11.18.
Catalogue: ht-def-refinement-order-on-partitions. -/
def Refines {n : ℕ} (J I : n.Partition) : Prop :=
  ∃ B : Multiset (Multiset ℕ), B.map Multiset.sum = I.parts ∧ B.join = J.parts

end Nat.Partition

namespace MvPolynomial

/-- The *universal polynomial* `s_I` of a partition `I = i₁, …, i_r` of `k`: the unique
polynomial in `k` variables with `Σ t₁^{i₁} ⋯ t_r^{i_r} = s_I(a₁, …, a_k)`, where the left side is
the monomial symmetric function (`MvPolynomial.msymm`) and `a_j` is the `j`-th elementary
symmetric function (`MvPolynomial.esymm`). It is computed in `k` indeterminates `t₁, …, t_k`,
where `a₁, …, a_k` are algebraically independent, by inverting the fundamental theorem of
symmetric polynomials (`MvPolynomial.esymmAlgEquiv`); the variable `X i` stands for `a_{i+1}`.

Original citation: Milnor, Stasheff, Characteristic Classes, §16.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 11.3 and the text after it; Cohen,
Bundles, Homotopy, and Manifolds, Definition 11.4.
Catalogue: ht-con-universal-polynomial-si-expressing-a-monomial-symmetric-func. -/
noncomputable def msymmEsymmPoly (R : Type*) [CommRing R] {k : ℕ} (I : k.Partition) :
    MvPolynomial (Fin k) R :=
  (esymmAlgEquiv (Fin k) R (Fintype.card_fin k)).symm
    ⟨msymm (Fin k) R I, msymm_isSymmetric (Fin k) R I⟩

end MvPolynomial
