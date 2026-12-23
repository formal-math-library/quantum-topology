import Canon.QHolonomic.ColoredJonesHolonomic.Statements
import Canon.Braid.FramedAlexander.Proofs
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.ColoredJones.ColouredBraidRep
import Canon.Lemmas.ColoredJones.Existence
import Canon.Lemmas.ColoredJones.QHolonomic

/-!
# The coloured Jones function is `q`-holonomic: proofs

The quantum trace of a coloured braid word is a multisum of a `q`-proper function, so its spaces
of shifts grow like those of a `q`-holonomic function
(`ColoredJones.exists_hasGrowth_quantumTrace`), and such growth gives `q`-holonomicity over the
`q`-Weyl algebra with coefficients in `ℤ[q, q⁻¹]` (`QHolonomic.isQHolonomic_eval₂_of_hasGrowth`).
The statements read the quantum trace in the inverse of its variable; the growth condition does
not see this inversion (`QHolonomic.HasGrowth.inv`), and the two steps are combined in
`ColoredJones.isQHolonomic_quantumTrace` and `ColoredJones.recursionIdeal_quantumTrace_ne_bot`.
-/

namespace QHolonomic

open LaurentPolynomial in
/-- Garoufalidis–Lê, Theorem 1: a framed knot has a coloured Jones function, and the recursion
ideal of each of its coloured Jones functions is not zero.

Route: the proof follows the source (Sections 2–3): the entries of the braiding matrices are
`q`-proper hypergeometric (its Fact 1 and Lemma 3.1, here `ColoredJones.isQProper_letterZ`);
products, multisums and restrictions to diagonals lead from them to the quantum trace (its Fact 0,
here `QHolonomic.IsQMultisum.finsum_mul` and `QHolonomic.IsQMultisum.comp_reindex` inside
`ColoredJones.exists_isQMultisum_quantumTrace`).  That such a multisum is `q`-holonomic, which the
source quotes from Wilf and Zeilberger, follows from the growth of its spaces of shifts
(`QHolonomic.IsQMultisum.hasGrowth` and `QHolonomic.isQHolonomic_eval₂_of_hasGrowth`); in one
variable this gives a nonzero recursion ideal (`QHolonomic.IsQHolonomic.recursionIdeal_ne_bot`).
That the knot has a coloured Jones function, which the source takes from the presentation of a
framed link as a closed braid, is Alexander's theorem for framed links
(`Braid.exists_isBlackboardClosure_proved`, through
`ColoredJones.exists_isColoredJonesFunction_of_isBlackboardClosure`).
Departure: holonomicity is handled through the dimension count of Definition 2.1 for the spans
of shifted functions over the fraction field, not through Sabbah's theory of `q`-holonomic
modules; for the recursion only the braid word of a coloured Jones function is used, not that
its closed braid is the knot, nor that its matrices are the braidings of quantum `sl₂`. -/
theorem coloredJones_recursionIdeal_ne_bot_proved {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
    (s : Rˣ) (hs : (s : R) ^ 4 = algebraMap ℤ[T;T⁻¹] R (T 1))
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ J : (Fin 1 → ℕ) → ℤ[T;T⁻¹], ColoredJones.IsColoredJonesFunction K J) ∧
      ∀ J : (Fin 1 → ℕ) → ℤ[T;T⁻¹], ColoredJones.IsColoredJonesFunction K J →
        recursionIdeal (T 1 : ℤ[T;T⁻¹])
          (fun n : Fin 1 → ℕ => eval₂ (Int.castRingHom R) s⁻¹ (J n)) ≠ ⊥ := by
  obtain ⟨n, β, hβ⟩ := Braid.exists_isBlackboardClosure_proved K
  refine ⟨ColoredJones.exists_isColoredJonesFunction_of_isBlackboardClosure hβ, fun J hJ => ?_⟩
  obtain ⟨m, w, K', c, -, -, -, -, -, hJn⟩ := hJ
  have h := ColoredJones.recursionIdeal_quantumTrace_ne_bot s hs c w
  have hfun : (fun n : Fin 1 → ℕ => eval₂ (Int.castRingHom R) s⁻¹ (J n)) =
      fun n : Fin 1 → ℕ => eval₂ (Int.castRingHom R) s⁻¹
        (ColoredJones.quantumTraceB w fun k => n (c k)) := by
    funext n
    rw [hJn n]
  rw [hfun]
  exact h

open LaurentPolynomial in
/-- Garoufalidis–Lê, Theorem 3: a framed link with `p` components has a coloured Jones function,
and each of its coloured Jones functions is a `q`-holonomic function of `p` variables.

Route: the proof follows Section 3.1 of the source.  The entries of the braiding matrices are
`q`-proper hypergeometric (its Fact 1 and Lemma 3.1, here `ColoredJones.isQProper_letterZ`), and
products, multisums and restrictions to diagonals lead from them to the quantum trace of a coloured
braid word (its Fact 0, here `QHolonomic.IsQMultisum.finsum_mul` and
`QHolonomic.IsQMultisum.comp_reindex` inside `ColoredJones.exists_isQMultisum_quantumTrace`).  That
such a multisum is `q`-holonomic, which the source quotes from Wilf and Zeilberger, follows from the
growth of its spaces of shifts (`QHolonomic.IsQMultisum.hasGrowth` and
`QHolonomic.isQHolonomic_eval₂_of_hasGrowth`).  That the framed link is the closure of a braid, so
that it has a coloured Jones function, is Alexander's theorem for framed links
(`Braid.exists_isBlackboardClosure_proved`, through
`ColoredJones.exists_isColoredJonesFunction_of_isBlackboardClosure`).
Departure: Sabbah's theory of `q`-holonomic modules is replaced by the dimension count for spans of
shifted functions; for holonomicity only the braid word and the colouring of its strands in a
coloured Jones function are used, not that its closed braid is the link.  So two facts that the
source quotes are not needed, that its matrices are the braidings of quantum `sl₂` and that they
satisfy the braid relations: a coloured Jones function is the quantum trace of a word. -/
theorem coloredJones_isQHolonomic_proved {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
    (s : Rˣ) (hs : (s : R) ^ 4 = algebraMap ℤ[T;T⁻¹] R (T 1))
    (p : ℕ) (hp : 1 ≤ p) (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p) :
    (∃ J : (Fin p → ℕ) → ℤ[T;T⁻¹], ColoredJones.IsColoredJonesFunction L J) ∧
      ∀ J : (Fin p → ℕ) → ℤ[T;T⁻¹], ColoredJones.IsColoredJonesFunction L J →
        IsQHolonomic (T 1 : ℤ[T;T⁻¹])
          (fun n : Fin p → ℕ => eval₂ (Int.castRingHom R) s⁻¹ (J n)) := by
  obtain ⟨n, β, hβ⟩ := Braid.exists_isBlackboardClosure_proved L
  refine ⟨ColoredJones.exists_isColoredJonesFunction_of_isBlackboardClosure hβ, fun J hJ => ?_⟩
  obtain ⟨m, w, L', c, -, -, -, hc, -, hJn⟩ := hJ
  have hcol : ColoredJones.colourAfter w c = c := by
    rw [ColoredJones.colourAfter_eq_comp_toPerm, ← Braid.strandPerm_eq_toPerm_inv]
    exact funext fun k => ((hc k (Braid.strandPerm w k)).2 ⟨1, by rw [zpow_one]⟩).symm
  have h := ColoredJones.isQHolonomic_quantumTrace s hs c w hcol
  have hfun : (fun n : Fin p → ℕ => eval₂ (Int.castRingHom R) s⁻¹ (J n)) =
      fun n : Fin p → ℕ => eval₂ (Int.castRingHom R) s⁻¹
        (ColoredJones.quantumTraceB w fun k => n (c k)) := by
    funext n
    rw [hJn n]
  rw [hfun]
  exact h

end QHolonomic
