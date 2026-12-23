/-
Projective flatness of Hitchin's connection in the Verlinde bundle: the proof.
-/
import Canon.Lemmas.FurtherNotions.ExplicitFormula.Proofs.Equivalence
import Canon.Lemmas.StatementNotions.Proofs.HitchinConnection
import Canon.QuantumRep.SUn.HitchinFlatness.Statements

/-!
# Hitchin's connection is projectively flat: the proof

* `QuantumRep.SUn.exists_hitchinConnection_projectivelyFlat_proved`.
-/

open FlatConnection
open scoped Manifold ContDiff MatrixGroups

namespace QuantumRep.SUn

/-- The proof of `QuantumRep.SUn.exists_hitchinConnection_projectivelyFlat`.

Route: the paper quotes the theorem from Hitchin and from Axelrod, Della Pietra and Witten. Their
heat operators exist (`FurtherNotions.HitchinFormula.exists_isHitchinFormula`) and give a connection in
the bundle (`FurtherNotions.HitchinOperator.hasHeatLaws`). For coprime `n` and `d` its curvature has
order at most one (`FurtherTheory.Faithful.isFirstOrder_coordCurvature`), and the moduli space has
no holomorphic vector field that it could contain
(`FurtherTheory.Faithful.hasNoInvariantField_of_coprime`), so it is a scalar
(`FurtherTheory.Faithful.exists_isProjectivelyFlat_of_coprime`). For the extension to `(2, 2, 0)`
by van Geemen and De Jong stands `FurtherTheory.Faithful.hasFlatVerlindeBundles_genusTwo`.
Departure: the order of the curvature comes from the Jacobi identity
(`FurtherTheory.Faithful.PolarisedBracket.lie_lie_lie_eq_zero`), not from the commuting quadratic
Hamiltonians on the cotangent bundle; in genus two the moduli space is a projective space, and its
homogeneous coordinates give flat frames. The formula is first treated with squares of vector
fields, which gives the same operators (`FurtherNotions.ExplicitFormula.hasExplicitFormula_iff`). -/
theorem exists_hitchinConnection_projectivelyFlat_proved {g n : ℕ} (hg : 2 ≤ g) (hn : 2 ≤ n)
    (d : ZMod n) (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0)) :
    CompactSpace (SpecialUnitaryModuli g n d) ∧ T2Space (SpecialUnitaryModuli g n d) ∧
    (Nat.Coprime d.val n → irreducibleModuli g n d = Set.univ) ∧
    (∃ Q : QuantumModuli g n d, Q.IsAmple) ∧
    ∀ (Q : QuantumModuli g n d) (k : ℕ+),
      (haveI := Fact.mk hg
        ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 * ((n ^ 2 - 1) * (g - 1)))))
            (SpecialUnitaryModuli g n d),
          IsManifold (𝓡 (2 * ((n ^ 2 - 1) * (g - 1)))) ∞ (SpecialUnitaryModuli g n d) ∧
          IsLocalDiffeomorph (𝓡 (2 * ((n ^ 2 - 1) * (g - 1)))) (𝓡 (2 * ((n ^ 2 - 1) * (g - 1)))) ∞
            (Subtype.val : irreducibleModuli g n d → SpecialUnitaryModuli g n d)) ∧
      (∃ N : ℕ, ∀ h hh, FiniteDimensional ℂ (Q.verlindeFibre k h hh) ∧
        Module.finrank ℂ (Q.verlindeFibre k h hh) = N) ∧
      (∀ h hh, ∀ s ∈ Q.verlindeFibre k h hh,
        ∃ S, Q.IsSmoothVerlindeSection k S ∧ S h = s) ∧
      (∃ u, Q.HasExplicitFormula k u) ∧
      ∀ u, Q.HasExplicitFormula k u →
        Q.PreservesVerlindeBundle k u ∧
        Q.HasScalarCurvature k u ∧
        ∃ hop : Q.IsHitchinOperator k u, ∀ h hh, ∀ s ∈ Q.verlindeFibre k h hh, s ≠ 0 →
          ∃ T, Q.IsCovariantConstant k u hop T ∧ T h = s := by
  have hsm : HasSmoothModuli g n d := hd.imp_left fun h => ⟨hn, h⟩
  simp only [FurtherNotions.ExplicitFormula.hasExplicitFormula_iff hsm]
  exact StatementNotions.exists_hitchinConnection_projectivelyFlat hg hn d hd

end QuantumRep.SUn
