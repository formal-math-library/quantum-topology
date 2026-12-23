/-
Proofs of the classification of associators up to twisting and of the existence of an associator
with rational coefficients.
-/
import Canon.StrandChord.Associator.Statements
import Canon.StrandChord.Associator.Proofs.KnizhnikZamolodchikov
import Canon.Lemmas.StrandChord.RationalPart

/-!
# Twisting and the set of all associators, and a rational associator: proofs

The twist of an associator by a suitable invertible element is an associator, and any two
associators are related by the twist by an invertible symmetric element.  A rational associator
is obtained from the Knizhnik–Zamolodchikov associator by the same induction on the degree.
-/

namespace StrandChord

open CompletedChordAlgebra

/-- Twisting and the set of all associators, over a field `K` of characteristic zero: the twist
of an associator by an invertible symmetric element that becomes a scalar when either strand is
deleted is an associator; any two associators are related by the twist by an invertible element,
which can be taken symmetric.

Route: the source refers to Le and Murakami, Theorem 8, for the proof.  Part 1 is
`isAssociator_twist`; it rests on the fact that a cabled element commutes with the elements
placed on the strands of one cable (`CompletedChordAlgebra.commute_pull_pull_of_fibre`) and on
the commutation of elements on disjoint strands.  Parts 2 and 3 are `exists_symmetric_twist`,
the induction on the degree of Le and Murakami's Theorem 8, which cites their Proposition 3;
that proposition is `ChordAlgebra.exists_symmetric_coboundary`.  Departure: Proposition 3 is
not proved through the isomorphism with Chinese characters (their Theorem 9) and the cohomology
of the cube (their Propositions 4 to 7), but by induction on the number of layers an element
needs, with the doubling operation `ChordAlgebra.adams` and the explicit homotopy
`ChordAlgebra.pairHomotopy`. -/
theorem twist_classification_proved (K : Type*) [Field K] [CharZero K] :
    (∀ (Φ : CompletedChordAlgebra K (Fin 3)) (F : (CompletedChordAlgebra K (Fin 2))ˣ),
      IsAssociator K Φ → permute K (Equiv.swap 0 1) F.val = F.val →
      (∃ c : K, delete K 0 F.val = algebraMap K (CompletedChordAlgebra K (Fin 1)) c) →
      (∃ c : K, delete K 1 F.val = algebraMap K (CompletedChordAlgebra K (Fin 1)) c) →
      IsAssociator K (twist K F Φ)) ∧
    (∀ Φ Φ' : CompletedChordAlgebra K (Fin 3), IsAssociator K Φ → IsAssociator K Φ' →
      ∃ F : (CompletedChordAlgebra K (Fin 2))ˣ, Φ' = twist K F Φ) ∧
    (∀ Φ Φ' : CompletedChordAlgebra K (Fin 3), IsAssociator K Φ → IsAssociator K Φ' →
      ∃ F : (CompletedChordAlgebra K (Fin 2))ˣ,
        permute K (Equiv.swap 0 1) F.val = F.val ∧ Φ' = twist K F Φ) := by
  refine ⟨fun Φ F hΦ hsym h0 h1 => isAssociator_twist K hΦ F hsym h0 h1, fun Φ Φ' hΦ hΦ' => ?_,
    fun Φ Φ' hΦ hΦ' => ?_⟩
  · obtain ⟨F, -, -, -, hF⟩ := exists_symmetric_twist K hΦ hΦ'
    exact ⟨F, hF⟩
  · obtain ⟨F, hsym, -, -, hF⟩ := exists_symmetric_twist K hΦ hΦ'
    exact ⟨F, hsym, hF⟩

/-- There is an associator with rational coefficients, and it satisfies the hexagon relation
with the inverses of the elements `R` as well.

Route: the sources give no proof; they refer to Drinfeld, and to Bar-Natan for the
construction by induction on the degree, which is the route taken here.  An associator with
complex coefficients exists: the Knizhnik–Zamolodchikov associator,
`isAssociator_kzAssociator_proved`.  The induction is `exists_isRational_isAssociator`, applied
through `exists_rational_associator_of_isAssociator`: a rational element that satisfies the
axioms below degree `n + 1` agrees below that degree with a twist of the
Knizhnik–Zamolodchikov associator (`exists_symmetric_twist_below`, the induction on the degree
of Le and Murakami's Theorem 8 stopped at a finite degree), which is an associator in all degrees
(`isAssociator_twist`); its term of degree `n + 1` solves the equations of that degree, which are
linear with rational coefficients.  Departure: instead of solving this linear system over the
rational numbers, the coefficients of the twisted associator are replaced by their images under a
`ℚ`-linear form on `ℂ` with the value `1` at `1` (`CompletedChordAlgebra.ratPart`); the result
satisfies the axioms below degree `n + 2` (`IsAssociator.isAssociatorBelow_ratPart`).  The limit
of these elements is a rational associator.  The hexagon relation with the inverses follows from
the axioms of an associator: `IsAssociator.hexagon_inv`. -/
theorem exists_rational_associator_proved :
    ∃ Φ : CompletedChordAlgebra ℂ (Fin 3), IsRational ℂ Φ ∧ IsAssociator ℂ Φ ∧
      permute ℂ (finRotate 3) Φ * double ℂ 1 (rMatrix ℂ (0 : Fin 2) 1)⁻¹.val * Φ =
        (rMatrix ℂ (0 : Fin 3) 2)⁻¹.val * permute ℂ (Equiv.swap 0 1) Φ *
          (rMatrix ℂ (0 : Fin 3) 1)⁻¹.val := by
  obtain ⟨Φ, hrat, hΦ⟩ :=
    exists_rational_associator_of_isAssociator isAssociator_kzAssociator_proved.1
  exact ⟨Φ, hrat, hΦ, hΦ.hexagon_inv ℂ⟩

end StrandChord
