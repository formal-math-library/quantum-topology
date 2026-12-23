/-
Quotients of the Birman–Murakami–Wenzl algebras by the annihilator ideals of the Markov trace.
-/
import Canon.BMW.MinusTrace
import Canon.Published2.TraceFunctional.Annihilator
import Mathlib.RingTheory.Congruence.Basic

/-!
# Quotients of the Birman–Murakami–Wenzl algebras by their Markov trace

The Markov trace of the algebras `D_n(r, q)` becomes nondegenerate on the quotients by its
annihilator ideals. The quotients form a tower, from which Wenzl's subfactors are built.

## Main definitions

* `Published2.BMW.MarkovQuotient h n`: the quotient of the algebra on `n` strands.
-/

namespace Published2.BMW

open BWMAlgebra

/-- The quotient `D̄_n(r, q)` of the Birman–Murakami–Wenzl algebra `D_n(r, q)` on `n` strands by the
annihilator ideal of its Markov trace, the elements `a` with `tr (a * b) = 0` for every `b`.

See more: tuba-wenzl-braided p.22
Convention: `D_n(r, q)` is `BWMAlgebra K r d (q⁻¹ - q) n`, as in `BWMAlgebra.IsMarkovTrace`. -/
abbrev MarkovQuotient {K : Type*} [Field K] {r q : Kˣ}
    {tr : ∀ n, BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n →ₗ[K] K}
    (h : IsMarkovTrace r q tr) (n : ℕ) : Type _ :=
  (TraceFunctional.annihilator (tr n) (h.map_mul_comm n)).ringCon.Quotient

end Published2.BMW
