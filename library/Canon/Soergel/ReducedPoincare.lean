/-
The Poincaré series of reduced triply graded homology.
-/
import Canon.Lemmas.Soergel.InternalDegreeBound
import Canon.Soergel.ReducedHomology
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.LaurentSeries

/-!
# The Poincaré series of reduced triply graded homology

The Poincaré series `∑ a^i q^j t^k dim H^{i,j,k}` of the reduced HOMFLY-PT homology of a braid
word is read as a series in `q`: its coefficient of `q^j` is a Laurent polynomial in `t` over the
Laurent polynomials in `a`.

## Main definitions

* `Soergel.reducedPoincareSeries k n w r`: the series.
-/

open LaurentPolynomial (T C)

namespace Soergel

/-- The Poincaré series `∑ a^i q^j t^l dim H^{i,j,l}` of the reduced HOMFLY-PT homology of the
braid word `w` on `n` strands at the base point `r`, in the grading of `Soergel.reducedPiece`: a
Laurent series in `q` with coefficients in `ℤ[a, a⁻¹][t, t⁻¹]`, the pieces vanishing for `j` far
below zero.

See more: ors-hilbert-scheme-plane p.7
See more: ghm-tautological-classes-symmetry p.2
Convention: the reduced homology at a marked strand, with the unknot at `(0, 0, 0)`, taken for any braid word; for each `j` the sum runs over the pairs `(i, l)`, finitely many of them non-zero, and an infinite sum or rank would count as zero. -/
noncomputable def reducedPoincareSeries (k : Type) [Field k] (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) (r : Fin n) :
    LaurentSeries (LaurentPolynomial (LaurentPolynomial ℤ)) :=
  HahnSeries.ofSuppBddBelow
    (fun j => ∑ᶠ x : ℤ × ℤ,
      Module.finrank k (reducedPiece k n w r x.1 j x.2) • (C (T x.1) * T x.2))
    ((bddBelow_reducedPiece_ne_bot w r).mono fun j hj => by
      by_contra hne
      simp only [Set.mem_ofPred_eq, not_exists, not_not] at hne
      exact hj (finsum_eq_zero_of_forall_eq_zero fun x => by
        rw [hne x.1 x.2, finrank_bot, zero_smul]))

end Soergel
