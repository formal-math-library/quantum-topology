/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StandardForms.PeriodicCongruence.JonesFormula
import Canon.Lemmas.StandardForms.PeriodicCongruence.QuotientDiagram
import Canon.Lemmas.StandardForms.PeriodicCongruence.QuotientDiagramCover
import Canon.StandardForms.PeriodicCongruence.Proofs.SphereSymmetry
import Canon.StandardForms.PeriodicCongruence.Statements

/-!
# Proof of Murasugi's congruence with the quotient diagram

The period is any power of a prime; the lemmas are in
`Canon/Lemmas/StandardForms/PeriodicCongruence`.
-/

open scoped Manifold ContDiff LaurentPolynomial
open LaurentPolynomial Diagram

-- As in the statement, `ℝ³` and `ℝ` are manifolds over themselves by `chartedSpaceSelf`.
attribute [local instance 2000] chartedSpaceSelf

namespace StandardForms.PeriodicCongruence

/-- **The congruence of the unnormalised polynomials** `δ V` for a period `q = p ^ e`: modulo
`p` and `δ ^ k - 1` the one of the link is the `q`th power of that of the quotient, for `k = q - 1`
and, if the linking number with the axis is even, for `k = 2 (q - 1)`. -/
theorem unnormalised_sub_pow_mem {n m p e q : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hp : p.Prime) (hq : q = p ^ e)
    (hL : L.IsRotationQuotient q L') (hn : 0 < n) {k : ℕ}
    (hk : k = q - 1 ∨ (Even L.axisLinkingNumber ∧ k = 2 * (q - 1))) :
    (-T 1 - T (-1)) * L.jonesPolynomial - ((-T 1 - T (-1)) * L'.jonesPolynomial) ^ q ∈
      Ideal.span {(p : ℤ[T;T⁻¹]), (-T 1 - T (-1)) ^ k - 1} := by
  obtain ⟨P, P', o, o', K, hV, hV', ho, hfree, hm, hm'⟩ := exists_code_cover hL
  obtain ⟨b, hb⟩ : ∃ b, q = b + 1 := ⟨q - 1, (Nat.sub_add_cancel hL.1.1.le).symm⟩
  rw [hV, hV']
  set δ : ℤ[T;T⁻¹] := -T 1 - T (-1)
  rcases hk with rfl | ⟨heven, rfl⟩
  · have h := jones_sub_mul_pow_mem K hp hq hfree o o' ho (hm _ (Or.inl rfl))
    rw [show δ * LinkPoly.jones P o - (δ * LinkPoly.jones P' o') ^ q =
      δ * (LinkPoly.jones P o - δ ^ 0 * LinkPoly.jones P' o' ^ q) -
        δ * LinkPoly.jones P' o' ^ q * (δ ^ (q - 1) - 1) by
        rw [mul_pow, hb, Nat.add_sub_cancel, pow_succ δ b]; ring]
    exact sub_mem (Ideal.mul_mem_left _ _ h)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  · have h := jones_sub_mul_pow_mem K hp hq hfree o o' ho (hm' hn heven)
    rw [show δ * LinkPoly.jones P o - (δ * LinkPoly.jones P' o') ^ q =
      δ * (LinkPoly.jones P o - δ ^ (q - 1) * LinkPoly.jones P' o' ^ q) by
        rw [mul_pow, hb, Nat.add_sub_cancel, pow_succ δ b]; ring]
    exact Ideal.mul_mem_left _ _ h

/-- **Murasugi's congruence.**
Route: the state sums are compared as in the source, keeping modulo `p` only the states lifted from
the quotient diagram (`StandardForms.PeriodicCongruence.unitCircleBracket_sub_mul_pow_mem`,
`StandardForms.PeriodicCongruence.jones_sub_mul_pow_mem`), with the circle counts of a lifted state
from the windings about the axis (`StandardForms.PeriodicCongruence.exists_diagram_cover`).
Departures: a period that is a power of `p` is handled at once, by the sizes of the orbits of
states, and not by induction on the exponent; the congruences are proved for the bracket and for `V`
with a shift by `δ ^ r`, and multiplied by `δ` for the unnormalised polynomial
(`StandardForms.PeriodicCongruence.unnormalised_sub_pow_mem`); the equivariant regular position
(`Knot.Link.IsRotationInvariant.exists_regular`) and the quotient
(`StandardForms.PeriodicCongruence.exists_quotient`) are proved, not assumed; the normalisation of
`V` rests on the invariance of the state sum under Reidemeister moves
(`LinkPoly.jones_eq_of_isDiagramOf`) and on `LinkPoly.jones_skein`. -/
theorem bracket_and_jonesPolynomial_congruence_proved {p a n : ℕ} (hp : p.Prime)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hL : L.IsRotationInvariant (p ^ a)) :
    (∃ h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      L.toSphere.IsPeriodicSymmetry (p ^ a) h ∧ L.toSphere.IsPreservedBy h ∧
        (∀ x : EuclideanSpace ℝ (Fin 3), h (Knot.stereoInv x) = Knot.stereoInv
          !₂[Real.cos (2 * Real.pi / (p ^ a : ℕ)) * x 0 -
              Real.sin (2 * Real.pi / (p ^ a : ℕ)) * x 1,
            Real.sin (2 * Real.pi / (p ^ a : ℕ)) * x 0 +
              Real.cos (2 * Real.pi / (p ^ a : ℕ)) * x 1, x 2]) ∧
        (∀ x : EuclideanSpace ℝ (Fin 3),
          h (Knot.stereoInv x) = Knot.stereoInv x ↔ x 0 = 0 ∧ x 1 = 0) ∧
        ∀ x, x ∉ Set.range Knot.stereoInv → h x = x) ∧
    (∀ (l : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l) (P : PD) (o : P.Orientation),
        P.IsDiagramOf o K →
          eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (isUnit_T 2).unit K.jonesPolynomial =
            invert ((Int.negOnePow (-P.writhe o) : ℤ) • T (-3 * P.writhe o) *
              LinkPoly.unitCircleBracket P)) ∧
    Knot.unknot.jonesPolynomial = 1 ∧
    (∀ (c d : ℕ) (Kp Km : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c)
        (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) d),
      IsEuclideanLinkSkeinTriple Kp Km K₀ →
        T (-2) * Kp.jonesPolynomial - T 2 * Km.jonesPolynomial =
          (T 1 - T (-1)) * K₀.jonesPolynomial) ∧
    (∃ L₁, L.RotationIsotopic (p ^ a) L₁ ∧ ∃ D : PlaneDiagram n, D.IsProjectionOf L₁) ∧
    (∃ (m : ℕ) (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      L.IsRotationQuotient (p ^ a) L') ∧
    ∀ (m : ℕ) (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      L.IsRotationQuotient (p ^ a) L' →
      (∀ k : ℕ, (k = p ^ a - 1 ∨ (Odd L.axisLinkingNumber ∧ k = 2 * (p ^ a - 1))) →
        eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (isUnit_T 2).unit
            (L.jonesPolynomial - L'.jonesPolynomial ^ (p ^ a)) ∈
          Ideal.span {(p : ℤ[T;T⁻¹]), (-T 2 - T (-2)) ^ k - 1}) ∧
      (0 < n → ∀ k : ℕ,
        (k = p ^ a - 1 ∨ (Even L.axisLinkingNumber ∧ k = 2 * (p ^ a - 1))) →
        (-T 1 - T (-1)) * L.jonesPolynomial -
            ((-T 1 - T (-1)) * L'.jonesPolynomial) ^ (p ^ a) ∈
          Ideal.span {(p : ℤ[T;T⁻¹]), (-T 1 - T (-1)) ^ k - 1}) ∧
      ∀ D : PlaneDiagram n, D.IsProjectionOf L → (∀ i t, D i t ≠ 0) ∧
        ∃ D' : PlaneDiagram m, D'.IsProjectionOf L' ∧
          (⋃ j, Set.range (D' j)) = (fun x => Complex.orthonormalBasisOneI.repr
              (Complex.orthonormalBasisOneI.repr.symm x ^ (p ^ a))) '' ⋃ i, Set.range (D i) ∧
          (∃ (P : PD) (o : P.Orientation), P.Presents o D) ∧
          (∃ (P' : PD) (o' : P'.Orientation), P'.Presents o' D') ∧
          ∀ (P : PD) (o : P.Orientation) (P' : PD) (o' : P'.Orientation),
            P.Presents o D → P'.Presents o' D' →
              P.writhe o = (p ^ a : ℕ) * P'.writhe o' ∧
              ∀ k : ℕ, (k = p ^ a - 1 ∨ (Odd L.axisLinkingNumber ∧ k = 2 * (p ^ a - 1))) →
                LinkPoly.unitCircleBracket P - LinkPoly.unitCircleBracket P' ^ (p ^ a) ∈
                  Ideal.span {(p : ℤ[T;T⁻¹]), (-T 2 - T (-2)) ^ k - 1} := by
  refine ⟨?_, fun l K P o h => eval₂_jonesPolynomial_eq h, jonesPolynomial_unknot_eq_one,
    fun c d Kp Km K₀ h => jonesPolynomial_skein_relation h, ?_, exists_quotient hL,
    fun m L' hq => ⟨fun k hk => jonesPolynomial_sub_pow_mem hp rfl hq hk,
      fun hn k hk => unnormalised_sub_pow_mem hp rfl hq hn hk,
      fun D hD => ⟨projection_ne_zero hL hD, ?_⟩⟩⟩
  · obtain ⟨h, hinf, hfix, hsym, hpres⟩ := exists_sphereSymmetry hL
    refine ⟨h, hsym, hpres, hinf, fun x => ?_, fun x hx => ?_⟩
    · rw [hinf, Knot.stereoInv_injective.eq_iff]
      exact axisTurnBy_eq_self_iff hL.1 x
    · rcases eq_spherePole_or_exists x with rfl | ⟨y, rfl⟩
      · exact hfix.ge (Set.mem_insert _ _)
      · exact absurd ⟨y, rfl⟩ hx
  · obtain ⟨w, L₁, D₁, hiso, hD₁, -, -⟩ := hL.exists_regular
    exact ⟨L₁, hiso, D₁, hD₁⟩
  · obtain ⟨D', hD', hcov⟩ := exists_diagram_cover hq hD
    refine ⟨D', hD', iUnion_range_quotientDiagram hq hD hD', PD.exists_presents D,
      PD.exists_presents D', fun P o P' o' hP hP' => ?_⟩
    obtain ⟨K, ho, hfree, hm, -⟩ := hcov P o P' o' hP hP'
    exact ⟨writhe_eq K (pow_pos hp.pos a) hfree o o' ho,
      fun k hk => by simpa using unitCircleBracket_sub_mul_pow_mem K hp rfl hfree (hm k hk)⟩

end StandardForms.PeriodicCongruence
