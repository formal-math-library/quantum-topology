/-
The algorithm of Frenkel and Mukhin for q-characters.
-/
import Canon.Lemmas.QuantumAffine.MonomialWeight
import Canon.QuantumGroup.CartanSlTwo
import Canon.QuantumGroup.QuantumAffineColouring
import Canon.QuantumGroup.QuantumAffineQCharacter
import Canon.QuantumGroup.QuantumAffineRepGroup
import Canon.Skein.Spider.Weight
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.RelClasses

/-!
# The expansion algorithm

Expanding an admissible monomial `m` at a node with `c j m < s m` adds `s m - c j m` copies of
the `𝔰𝔩₂`-expansion of `m` at `j`, apart from `m` itself, to the colours.  A total order of the
weights that extends their partial order is chosen; the algorithm expands the monomials weight by
weight from the top down and fails where a monomial to be expanded is not admissible.

## Main definitions

* `QuantumAffine.MonomialBelow`: the partial order of monomials by their weights.
* `QuantumAffine.IsWeightOrder`: the total orders of weights that the algorithm may use.
* `QuantumAffine.IsSl2Expansion`: the expansion `L_j(m)`.
* `QuantumAffine.Algorithm.State.process`: the polynomial with a monomial expanded.
* `QuantumAffine.IsExpansion`: expanding a monomial in all directions.
* `QuantumAffine.CanExpand`: the monomials that may be processed next.
* `QuantumAffine.Algorithm.State.FailsAt`: the failures.
* `QuantumAffine.Algorithm.State.IsFinished`: the algorithm stops.
* `QuantumAffine.AlgorithmReaches`: the states that runs of the algorithm reach.
-/

namespace QuantumGroup

namespace QuantumAffine

open _root_.QuantumAffine (monomialWeight)

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The exponent vector of `∏ A_{i,a}^{β(i,a)}`. -/
noncomputable def aProduct (β : I × ℂˣ →₀ ℕ) : I × ℂˣ →₀ ℤ :=
  β.sum fun x k => k • aExponent C q x.1 x.2

/-- `n < m`: the weight of `n` is lower than the weight of `m` in the partial order of the weight
lattice, that is, they differ and `wt m - wt n` is a combination of simple roots with non-negative
integer coefficients.

See more: frenkel-mukhin-combinatorics-q-characters p.17
See more: frenkel-mukhin-combinatorics-q-characters p.26
Convention: the weight of a monomial has at each node the sum of the exponents there as its coordinate in the fundamental weights, in which the partial order is `CartanMatrix.DominanceLE`. -/
def MonomialBelow (n m : I × ℂˣ →₀ ℤ) : Prop :=
  monomialWeight n ≠ monomialWeight m ∧
    CartanMatrix.DominanceLE C.cartan (monomialWeight n) (monomialWeight m)

/-- An order in which the algorithm may go through the weights: a strict total order `r` of the
weights, `r μ ν` meaning `μ < ν`, compatible with their partial order.

See more: frenkel-mukhin-combinatorics-q-characters p.26
Convention: the order is given on the whole weight lattice, the source's on the weights below the first one; each of those extends. Compatibility is asked through monomials, whose weights are all the weights. -/
def IsWeightOrder (r : (I → ℤ) → (I → ℤ) → Prop) : Prop :=
  IsStrictTotalOrder (I → ℤ) r ∧
    ∀ n m : I × ℂˣ →₀ ℤ, MonomialBelow C n m → r (monomialWeight n) (monomialWeight m)

/-- The part of a monomial in the variables of the node `j`, in one set of variables `Y_a`. -/
noncomputable def nodePart (j : I) (m : I × ℂˣ →₀ ℤ) : Fin 1 × ℂˣ →₀ ℤ :=
  m.comapDomain (fun x => (j, x.2)) fun x _ y _ h =>
    Prod.ext (Subsingleton.elim _ _) (congrArg (fun z : I × ℂˣ => z.2) h :)

open Polynomial in
/-- The polynomial `∏_a (1 - a u)^{m_a}` of a dominant monomial in one set of variables. -/
noncomputable def nodePolynomial (m : Fin 1 × ℂˣ →₀ ℤ) : ℂ[X] :=
  m.prod fun x n => (1 - Polynomial.C (x.2 : ℂ) * Polynomial.X) ^ n.toNat

open Classical in
/-- `L` is the expansion `L_j(m)` of a `j`-dominant monomial `m`: for the simple module of
`U_{q_j}` of `𝔰𝔩₂` whose highest monomial `P` is the part of `m` at the node `j`, the q-character
is a sum of terms `t · P · ∏ A_b⁻¹`, and `L` is the sum of the terms `t · m · ∏ A_{j,b}⁻¹`.

See more: frenkel-mukhin-combinatorics-q-characters p.25
See more: frenkel-mukhin-combinatorics-q-characters p.26
Convention: `q` is not a root of unity, as throughout the source; then there is exactly one expansion at each node where `m` is dominant. -/
def IsSl2Expansion (j : I) (m : I × ℂˣ →₀ ℤ) (L : (I × ℂˣ →₀ ℤ) →₀ ℕ) : Prop :=
  IsDominantAt j m ∧
  ∃ W : TypeOneModule CartanDatum.slTwo (qPow C q j),
    IsSimpleModule (QuantumAffine CartanDatum.slTwo (qPow C q j)) W ∧
    (∃ v : W, IsHighestLWeightVector CartanDatum.slTwo (qPow C q j) W
      (fun _ => nodePolynomial (nodePart j m)) v) ∧
    ∃ T : (ℂˣ →₀ ℕ) →₀ ℕ,
      qCharacter CartanDatum.slTwo (qPow C q j) W = T.sum (fun β t => AddMonoidAlgebra.single
        (nodePart j m - β.sum fun b k => k • aExponent CartanDatum.slTwo (qPow C q j) 0 b)
          (t : ℤ)) ∧
      L = T.sum fun β t => Finsupp.single (m - β.sum fun b k => k • aExponent C q j b) t

/-- The colours after expanding `m` along `L`: at every node `m` gets its coefficient, and every
other monomial gains `s m - c i m` times its coefficient in `L i`. -/
noncomputable def _root_.QuantumAffine.Algorithm.State.newColour
    (S : _root_.QuantumAffine.Algorithm.State I) (L : I → (I × ℂˣ →₀ ℤ) →₀ ℕ)
    (m : I × ℂˣ →₀ ℤ) (i : I) (n : I × ℂˣ →₀ ℤ) : ℕ :=
  if n = m then S.s m else S.c i n + (S.s m - S.c i m) * L i n

/-- The state with the occurring monomial `m` expanded in all directions. At each node `i` with
`c i m < s m` the data `L i` are `μ = L_i(m)`, made from the q-character of the simple module
over `U_{q_i}` of `𝔰𝔩₂` with highest monomial the part of `m` at `i`. The colour at `i` of a
monomial of coefficient `t` in `μ` grows by `t (s m - c i m)`, its coefficient grows to its
largest colour where that is larger, and `m` counts as expanded.

See more: frenkel-mukhin-combinatorics-q-characters p.25
See more: frenkel-mukhin-combinatorics-q-characters p.26
Convention: all nodes at once, as the expansions at different nodes commute; `L i` is not used at a node with full colour. -/
noncomputable def _root_.QuantumAffine.Algorithm.State.process
    (S : _root_.QuantumAffine.Algorithm.State I) (L : I → (I × ℂˣ →₀ ℤ) →₀ ℕ)
    (m : I × ℂˣ →₀ ℤ) (hm : S.s m ≠ 0)
    (_hL : ∀ i, S.c i m < S.s m → IsSl2Expansion C q i m (L i)) :
    _root_.QuantumAffine.Algorithm.State I where
  s := Finsupp.onFinset (S.s.support ∪ Finset.univ.biUnion fun i => (L i).support)
    (fun n => if n = m then S.s m else max (S.s n) (Finset.univ.sup fun i => S.newColour L m i n))
    fun n hn => by
      by_contra h
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, Finsupp.mem_support_iff,
        true_and, not_or, not_exists, not_not] at h
      have hc : ∀ i, S.c i n = 0 := fun i => Nat.eq_zero_of_le_zero (h.1 ▸ S.c_le i n)
      by_cases hnm : n = m
      · exact hn (by rw [if_pos hnm, ← hnm, h.1])
      · refine hn ?_
        rw [if_neg hnm, h.1, Nat.max_eq_right (Nat.zero_le _)]
        exact Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ => by
          simp [_root_.QuantumAffine.Algorithm.State.newColour, hnm, hc, h.2 i])
  c := S.newColour L m
  c_le i n := by
    rw [Finsupp.onFinset_apply]
    by_cases hnm : n = m
    · simp [_root_.QuantumAffine.Algorithm.State.newColour, hnm]
    · rw [if_neg hnm]
      exact le_max_of_le_right
        (Finset.le_sup (f := fun i => S.newColour L m i n) (Finset.mem_univ i))
  done := insert m S.done
  done_occurs n hn := by
    rw [Finsupp.onFinset_apply]
    by_cases hnm : n = m
    · simpa [hnm] using hm
    · rw [if_neg hnm]
      exact fun e => S.done_occurs n (Finset.mem_of_mem_insert_of_ne hn hnm)
        (Nat.max_eq_zero_iff.1 e).1

/-- The expansion of `m` in all directions: `m` occurs and is admissible, and at each node `j`
where its colour is short `s m - c j m` copies of the expansion `L_j(m)` are added to the colours.

See more: frenkel-mukhin-combinatorics-q-characters p.25
See more: frenkel-mukhin-combinatorics-q-characters p.26 -/
def IsExpansion (S : _root_.QuantumAffine.Algorithm.State I) (m : I × ℂˣ →₀ ℤ)
    (S' : _root_.QuantumAffine.Algorithm.State I) : Prop :=
  S.IsAdmissibleAt m ∧
    ∃ (hm : S.s m ≠ 0) (L : I → (I × ℂˣ →₀ ℤ) →₀ ℕ)
      (hL : ∀ j, S.c j m < S.s m → IsSl2Expansion C q j m (L j)),
      S' = S.process C q L m hm hL

variable (r : (I → ℤ) → (I → ℤ) → Prop)

/-- With `r` an order in which the algorithm may go through the weights, a monomial is to be
expanded next when it occurs, has not been expanded and every monomial of higher weight that
occurs has been expanded.

See more: frenkel-mukhin-combinatorics-q-characters p.26
Convention: `r` is the chosen total order, and that it is one is part of the notion; any one of the monomials of the highest weight left may come next. -/
def CanExpand (S : _root_.QuantumAffine.Algorithm.State I) (m : I × ℂˣ →₀ ℤ) : Prop :=
  IsWeightOrder C r ∧ m ∉ S.done ∧ S.s m ≠ 0 ∧
    ∀ m', r (monomialWeight m) (monomialWeight m') → S.s m' ≠ 0 → m' ∈ S.done

/-- The algorithm, going through the weights in the order `r`, fails at `m` in the state `S` when
`m` is to be expanded next and is not admissible.

See more: frenkel-mukhin-combinatorics-q-characters p.26
Convention: a failed monomial is never expanded, so every monomial expanded before it was admissible. -/
def _root_.QuantumAffine.Algorithm.State.FailsAt
    (S : _root_.QuantumAffine.Algorithm.State I) (m : I × ℂˣ →₀ ℤ) : Prop :=
  CanExpand C r S m ∧ ¬ S.IsAdmissibleAt m

/-- The algorithm stops in a state when all monomials that occur have been expanded.

See more: frenkel-mukhin-combinatorics-q-characters p.26 -/
def _root_.QuantumAffine.Algorithm.State.IsFinished
    (S : _root_.QuantumAffine.Algorithm.State I) : Prop :=
  ∀ m, S.s m ≠ 0 → m ∈ S.done

/-- The states reached by the runs of the algorithm from the monomial `top` with the weights in
the order `r`, with the number of steps: each step expands in all directions a monomial that is to
be expanded next and at which the algorithm does not fail.

See more: frenkel-mukhin-combinatorics-q-characters p.26
Convention: one step for each monomial, so a weight takes as many steps as monomials. -/
inductive AlgorithmReaches (top : I × ℂˣ →₀ ℤ) :
    _root_.QuantumAffine.Algorithm.State I → ℕ → Prop
  | start : AlgorithmReaches top (_root_.QuantumAffine.Algorithm.start top) 0
  | step {S S' : _root_.QuantumAffine.Algorithm.State I} {k : ℕ} {m : I × ℂˣ →₀ ℤ} :
      AlgorithmReaches top S k → CanExpand C r S m → IsExpansion C q S m S' →
      AlgorithmReaches top S' (k + 1)

end QuantumAffine

end QuantumGroup
