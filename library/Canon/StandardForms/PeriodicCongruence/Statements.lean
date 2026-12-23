/-
Murasugi's congruence for periodic links, with the quotient diagram.
-/
import Canon.Diagram.EuclideanLinkSkein
import Canon.Diagram.TuraevGenus.Bracket
import Canon.Knot.JonesPolynomial
import Canon.Knot.Periodic
import Canon.Knot.RotationSymmetry
import Canon.Knot.Standard
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Murasugi's congruence for periodic links

A link of prime power period `q = p ^ a`, put in symmetric position, and its quotient under
`(z, h) ↦ (z ^ q, h)` have congruent brackets and Jones polynomials.  In the bracket the variable
is `A`; in a Jones polynomial `T` stands for `t ^ (1 / 2)`, and after `T ↦ T ^ 2` for `t ^ (1 / 4)`.
-/

open scoped Manifold ContDiff LaurentPolynomial
open LaurentPolynomial Diagram

namespace StandardForms.PeriodicCongruence

/-- **Murasugi's congruence.**  Let `p` be prime, `a` a natural number and `q = p ^ a`.  Let `L`
be an oriented link in `ℝ³ = ℂ × ℝ`, disjoint from the vertical axis and invariant with its
orientation under the rotation `ρ` of order `q > 1`.  On the 3-sphere `ρ` is a symmetry of period
`q` whose fixed circle is the axis with the point at infinity.  The oriented quotient `L'` exists
and an equivariant isotopy makes the projection regular.  If the projection of `L` is a diagram
`D`, it avoids the origin, the image of `D` under `z ↦ z ^ q` is the projection `D'` of `L'`, one
has `w(D) = q w(D')`, and `⟨D⟩ ≡ ⟨D'⟩ ^ q` modulo `p` and `δ ^ k - 1`.  Also `V_L ≡ V_{L'} ^ q`
modulo `p` and `(-t^{1/2} - t^{-1/2}) ^ k - 1`.  Here `k = q - 1`, or also `k = 2 (q - 1)` if the
linking number of `L` with the axis is odd; `V` is `(-A ^ 3) ^ (-w) ⟨D⟩` at `A = t ^ (-1/4)`, is
`1` on the unknot and satisfies the skein relation.  For the unnormalised polynomial `δ V`, whose
value on the unknot is `δ = -t^{1/2} - t^{-1/2}`, one has `δ V_L ≡ (δ V_{L'}) ^ q` modulo `p` and
`δ ^ k - 1` in `ℤ[t^{±1/2}]` for `k = q - 1`, and also for `k = 2 (q - 1)` if the linking number
is even: the circles of a state fixed by `ρ` that wind around the axis agree in parity with the
linking number, and `δ` adds one circle.  Prime powers need nothing more, since every state that
`ρ` moves has an orbit whose size is a multiple of `p`.

Catalogue: qt-thm-w-std-murasugi-type-congruence-linking-the-jones-polyn

Convention: tame links are smooth `Knot.Link`s; sources differ, so both forms are asked: the text's, for `V`, doubling at odd linking number, and the source's, for `q = p ^ a` and its unnormalised polynomial `δ V` (on links with a component, as `V(∅) = 1`), doubling at even; `δ` flips the parity. -/
theorem bracket_and_jonesPolynomial_congruence {p a n : ℕ} (hp : p.Prime)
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
                  Ideal.span {(p : ℤ[T;T⁻¹]), (-T 2 - T (-2)) ^ k - 1} :=
  sorry

end StandardForms.PeriodicCongruence
