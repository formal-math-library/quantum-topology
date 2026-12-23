import Canon.Hopf.FRT.Classical.Datum

/-!
# Dynkin labels of the weights of the vector representation

The weights of the vector representation of a classical Lie algebra are given in `ClassicalSeries`
by their coordinates in the standard basis `ε l`. Here they are written in the basis of the
fundamental weights.

## Main definitions

* `Published3.vectorDynkinLabel S n a i`: the coordinate at the `i`-th fundamental weight of the
  weight of the `a`-th basis vector of the vector representation.
-/

namespace Published3

/-- The Dynkin labels of the weights of the vector representation of a classical Lie algebra: the
coordinate at the fundamental weight `ϖ_i` of the weight `λ_a` of the `a`-th basis vector. It is the
pairing `⟨λ_a, α_i^∨⟩ = 2 (λ_a, α_i) / (α_i, α_i)` with the `i`-th simple coroot, computed as the
quotient of `(α_i, λ_a)` by the symmetrizer `d i = (α_i, α_i) / 2`, both in the form of the series,
the standard one times `scale`; the division is exact.

Original citation: Humphreys, Introduction to Lie Algebras and Representation Theory.
See more: standard notion (Etingof, Lie groups and Lie algebras, arXiv:2201.09397, Section 21.6)
Convention: the basis vectors and the simple roots are numbered as in `ClassicalSeries`, from `0`, the vector of highest weight last and the exceptional node last; below `n = minParam` the values are defaults. -/
def vectorDynkinLabel (S : ClassicalSeries) (n : ℕ) (a : Fin (S.dim n)) (i : Fin (S.rank n)) : ℤ :=
  S.rootWeightPairing n i a / (S.cartanDatum n).d i

end Published3
