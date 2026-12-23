import Canon.QHolonomic.ColoredJonesSimpleLie.Statements
import Canon.Lemmas.QHolonomic.SimpleLie.Main

/-!
# The coloured Jones function of a simple Lie algebra is `q`-holonomic: proof

The proof follows the plan of Garoufalidis and Lê.  A framed knot is the closure of a braid word
with its blackboard framing (`QuantumInvariant.exists_word_forall_isLinkValue_eq_wordTrace`), and
its quantum invariant is the value of a long knot times the quantum dimension
(`QuantumInvariant.exists_longKnot`, `QuantumGroup.exists_quantumDim`).  The braiding and its
inverse are sums of tensors of monomials in the root vectors and the Cartan part, presented by
data that do not depend on the module (`QuantumGroup.exists_scheme_braiding`); along the long
knot these monomials multiply, and the coefficient of the product on the highest weight vector
is a multisum of a `q`-proper function of the highest weight and of the summation parameters
(`QuantumGroup.exists_vev`, `QuantumGroup.exists_strandSum`).  So the state sums are the values
of a function on the weight lattice whose spaces of shifts grow like those of a `q`-holonomic
function (`QuantumGroup.exists_hasGrowth_wordTrace`), which gives `q`-holonomicity
(`QHolonomic.isQHolonomic_of_hasGrowth_ratFunc`) and the determination by the recursion ideal and
finitely many values (`QHolonomic.Orthant.exists_finset_forall_eq_ratFunc_of_recursionIdeal`);
the assembled statement is `QHolonomic.coloredJones_simpleLie`.
-/

open scoped Manifold

namespace QHolonomic

set_option linter.unusedVariables false in
open LaurentPolynomial in
/-- Garoufalidis–Lê, Theorem 6: the quantum invariants of a knot coloured by the simple modules
of a simple Lie algebra exist, are Laurent polynomials, form a `q`-holonomic function of the
highest weight, and are determined by their recursion relations and finitely many values.

Route: the proof follows Section 7 of the source.  The knot is the closure of a braid and its
invariant is that of the long knot times the quantum dimension (its Section 7.3.3, here
`QuantumInvariant.exists_word_forall_isLinkValue_eq_wordTrace`, `QuantumInvariant.exists_longKnot`
and `QuantumGroup.exists_quantumDim`); the braiding and its inverse are sums of tensors of words in
the divided powers of the generators, with `q`-proper coefficients (its Sections 7.3.1 and 7.3.2,
here `QuantumGroup.exists_scheme_braiding`; the braid operators of its Proposition 7.12, with which
the root vectors are made, act on a module as sums of such words by
`QuantumGroup.braidElt_eq_finsum_monoOp`); the value of such words on a highest weight vector is a
multisum of a `q`-proper function of the weight and the exponents (`QuantumGroup.exists_vev` and
`QuantumGroup.exists_strandSum`, where the source has its Theorem 7 and Proposition 7.4); and
summation keeps the growth of the spaces of shifts (the last part of its Fact 0, here
`QHolonomic.HasGrowth.finsum_sumElim` inside `QuantumGroup.exists_hasGrowth_wordTrace`).  The
integrality is `QuantumInvariant.IsLinkValue.exists_eval₂_eq`, and the existence of the invariants
`QuantumInvariant.exists_isLinkValue`.
Departure: the braiding acts on the finite-dimensional simple modules throughout, not on Verma
modules, so the partial trace is a finite sum without the source's Lemma 7.7.  The values on a
highest weight vector are computed by commuting the generators past each other with the relations of
the quantum group, one letter at a time, in place of the structure constants and the changes of the
Poincaré–Birkhoff–Witt basis (the source's Theorem 7 and Proposition 7.3), so the hypothesis that
the Lie algebra is not of type `G₂` is not used.  Holonomicity is handled through the dimension
count of Definition 2.1 for the spans of shifted functions over the fraction field, not through
Sabbah's theory of `q`-holonomic modules.  The determination by finitely many values, which the
source states as a consequence of holonomicity, is proved from the same growth: along every
direction of every flat of the weight lattice the function, extended by zero, has a recursion whose
leading coefficient vanishes on finitely many hyperplanes only
(`QHolonomic.Orthant.hasRelationsAlongFlats_of_hasGrowth`, by elimination in a module of
Gelfand–Kirillov dimension at most the rank,
`QHolonomic.Orthant.exists_polynomial_sum_smul_eq_zero`), and an induction on the dimension of the
flats recovers the function from finitely many values
(`QHolonomic.Orthant.exists_finset_forall_eq_zero_of_hasRelationsAlongFlats`,
`QHolonomic.Orthant.exists_finset_forall_eq_ratFunc_of_recursionIdeal`). -/
theorem coloredJones_simpleLie_isQHolonomic_proved {I : Type*} [Fintype I] [DecidableEq I]
    (C : QuantumGroup.CartanDatum I) (hC : C.IsSimple) (hG : ¬ C.IsTypeG2)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : L.framing 0 = 0) :
    let qAction : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) :=
      (eval₂ (Int.castRingHom (RatFunc ℚ))
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ (2 * C.index))).toAlgebra
    (∃ J : (I → ℕ) → RatFunc ℚ, ∀ n : I → ℕ,
      QuantumInvariant.IsLinkValue C (Units.mk0 RatFunc.X RatFunc.X_ne_zero) L
        (fun _ i => (n i : ℤ)) (J n)) ∧
    ∀ J : (I → ℕ) → RatFunc ℚ,
      (∀ n : I → ℕ, QuantumInvariant.IsLinkValue C (Units.mk0 RatFunc.X RatFunc.X_ne_zero) L
        (fun _ i => (n i : ℤ)) (J n)) →
      (∀ n, ∃ p : ℤ[T;T⁻¹],
        J n = eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) p) ∧
      IsQHolonomic (T 1 : ℤ[T;T⁻¹]) J ∧
      ∃ F : Finset (I → ℕ), ∀ g : (I → ℕ) → RatFunc ℚ,
        recursionIdeal (T 1 : ℤ[T;T⁻¹]) J ≤ recursionIdeal (T 1 : ℤ[T;T⁻¹]) g →
          (∀ n ∈ F, g n = J n) → g = J := by
  intro _
  exact coloredJones_simpleLie C hC L

end QHolonomic
