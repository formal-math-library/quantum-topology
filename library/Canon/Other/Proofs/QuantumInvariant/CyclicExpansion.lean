import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyColour
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Complex.Basic

/-!
# Cyclic expansions of sequences in cyclotomic fields

Marché and Santharoubane read the large level behaviour of normalised quantum traces from a
cyclic expansion: a Laurent polynomial in the parameter, plus sums over the integers weighted by
profiles, up to an error that is small in the coefficients.

## Main definitions

* `Canon.IsExpansionProfile`: continuous compactly supported piecewise polynomial functions;
* `Canon.IsCyclicExpansion`: the Laurent polynomial of a cyclic expansion of a sequence.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon

/-- A profile of a cyclic expansion: a continuous function on the real line with compact support
that is piecewise polynomial, with finitely many pieces.


-/
def IsExpansionProfile (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ HasCompactSupport f ∧
    ∃ S : Finset ℝ, ∀ a b : ℝ, Disjoint (Set.Ioo a b) (S : Set ℝ) →
      ∃ q : Polynomial ℝ, Set.EqOn f (fun x => q.eval x) (Set.Ioo a b)

/-- The term `(1/p) ∑_α ∑_(n ∈ ℤ) a ^ (2βn + α) f_α (n/p)` of a cyclic expansion. -/
def cyclicTerm (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ) (p : ℕ) (a : ℂˣ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ α : Fin (2 * β), ∑ᶠ n : ℤ,
    ((a ^ (2 * (β : ℤ) * n + (α : ℕ)) : ℂˣ) : ℂ) * (f α (n / p) : ℂ)

/-- The sequence `t` has a cyclic expansion with Laurent polynomial `P`. A term `t p` stands for an
element of the cyclotomic field of the primitive `2p`-th roots of unity tensored with `ℝ`, given
by its value `t p a` at each such root `a`. For large even `p` it is `P(A)` plus a profile term
plus an error `∑_(n ≤ p) c_n A ^ n` with all `|c_n| ≤ C / p`.


-/
def IsCyclicExpansion (t : ℕ → ℂˣ → ℂ) (P : ℤ[T;T⁻¹]) : Prop :=
  ∃ (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ), (∀ α, IsExpansionProfile (f α)) ∧
    ∃ (C : ℝ) (p₀ : ℕ), ∀ p ≥ p₀, Even p → ∃ c : Fin (p + 1) → ℝ, (∀ n, |c n| ≤ C / p) ∧
      ∀ a : ℂˣ, IsPrimitiveRoot a (2 * p) →
        t p a = bracketEval a P + cyclicTerm β f p a +
          ∑ n : Fin (p + 1), (c n : ℂ) * (a : ℂ) ^ (n : ℕ)

end Canon

end
