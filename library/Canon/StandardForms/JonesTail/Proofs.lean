/-
Stability of the coloured Jones polynomials of alternating links, with effectiveness: proof.
-/
import Canon.Lemmas.StandardForms.JonesTail.Evaluation.Tail
import Canon.StandardForms.JonesTail.Proofs.Assembly
import Canon.StandardForms.JonesTail.Statements

/-!
# Stability of the coloured Jones polynomials, effectively: proof

The stability theorem for alternating links with its places of stabilisation and its limits
computed from a reduced alternating diagram.

## Main results

* `StandardForms.JonesTail.stable_and_computable_of_isAlternating_proved`
-/

open scoped Manifold LaurentSeries

namespace StandardForms.JonesTail

-- With this instance first, the space of links is elaborated as in the statements file.
attribute [local instance high] chartedSpaceSelf

/-- Proof of `StandardForms.JonesTail.stable_and_computable_of_isAlternating`.

Route: existence, stability, the limit formula and the factor `(1 - q) / (1 - x)` are
`ColoredJones.stable_of_isAlternating_proved` and `ColoredJones.Tail.isStable_limits`; a reduced
alternating diagram is adequate by `Diagram.PD.IsReduced.isAdequate_of_isAlternating`, and the
lower bound on the weights of centred states is `Diagram.PD.weight_dvd_and_load_le`.  The page
asserts effectiveness, and here it is proved: the places come from the explicit threshold
`StandardForms.JonesTail.stableFrom_centredSum`, with the linear form bounded by
`StandardForms.JonesTail.neg_le_centredLinear`; the terms of the limits come from the recursion
`StandardForms.JonesTail.limitCoeff_eq` over the coefficients of the state sum of the vertices,
which `StandardForms.JonesTail.primrec_tailCoeff` computes from the code with a turning found by
bounded search.  Departure: the state sum is that of the vertices of the diagram, in place of the
R-matrix sum of a downward diagram, and the partition of the bounded states is replaced by
truncated expansions, as in the proof of the earlier form. -/
theorem stable_and_computable_of_isAlternating_proved :
    (∀ f : (D : Diagram.PD) → D.Orientation → ℕ → RatFunc ℚ,
      (f = (fun D o n => LinkPoly.toRatFunc (LinkPoly.coloredJones D o (n + 1))) ∨
        f = fun D o n => LinkPoly.coloredJonesRatio D o (n + 1)) →
      ∃ (N : Diagram.PD → ℕ × ℤ → ℕ) (C : Diagram.PD → ℕ × ℤ → List (ℤ × ℤ))
        (F : Diagram.PD → ℕ × ℤ → List (ℕ × ℤ × ℤ)),
        IsComputableOnDiagrams N ∧ IsComputableOnDiagrams C ∧ IsComputableOnDiagrams F ∧
        ∀ (l : ℕ) [NeZero l]
          (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l),
          L.IsAlternating → ∃ (J : ℕ → Polynomial ℤ) (Φ : ℕ → ℤ⸨X⸩),
            (∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L → ∀ n : ℕ,
              LinkPoly.IsLowestNormalisation (f D o n) (J n)) ∧
            QSeries.IsStableWith (fun n => ((J n : PowerSeries ℤ) : ℤ⸨X⸩)) Φ ∧
            (∀ i : ℕ, QSeries.QTendsto (fun n => HahnSeries.single (-((i * (n + 1) : ℕ) : ℤ)) 1 *
              (((J n : PowerSeries ℤ) : ℤ⸨X⸩) -
                ∑ j ∈ Finset.range i, Φ j * HahnSeries.single ((j * (n + 1) : ℕ) : ℤ) 1)) (Φ i)) ∧
            ∀ (D : Diagram.PD) (o : D.Orientation),
              D.IsDiagramOf o L → D.IsAlternating → D.IsReduced →
              (∀ (i : ℕ) (d : ℤ) (n : ℕ), N D (i, d) ≤ n → ∀ e < d,
                (HahnSeries.single (-((i * (n + 1) : ℕ) : ℤ)) 1 *
                  (((J n : PowerSeries ℤ) : ℤ⸨X⸩) - ∑ j ∈ Finset.range i,
                    Φ j * HahnSeries.single ((j * (n + 1) : ℕ) : ℤ) 1)).coeff e = (Φ i).coeff e) ∧
              (∀ (i : ℕ) (d e x : ℤ),
                (e, x) ∈ C D (i, d) ↔ e < d ∧ x ≠ 0 ∧ (Φ i).coeff e = x) ∧
              ∀ (m : ℕ) (d : ℤ) (i : ℕ) (e x : ℤ), (i, e, x) ∈ F D (m, d) ↔
                i < m ∧ e < d ∧ x ≠ 0 ∧ (PowerSeries.coeff i (PowerSeries.mk Φ)).coeff e = x) ∧
    ∀ (l : ℕ) [NeZero l]
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l),
      L.IsAlternating → ∀ (J₀ J : ℕ → Polynomial ℤ) (Φ₀ Φ : ℕ → ℤ⸨X⸩),
        (∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L → ∀ n : ℕ,
          LinkPoly.IsLowestNormalisation
              (LinkPoly.toRatFunc (LinkPoly.coloredJones D o (n + 1))) (J₀ n) ∧
            LinkPoly.IsLowestNormalisation (LinkPoly.coloredJonesRatio D o (n + 1)) (J n)) →
        QSeries.IsStableWith (fun n => ((J₀ n : PowerSeries ℤ) : ℤ⸨X⸩)) Φ₀ →
        QSeries.IsStableWith (fun n => ((J n : PowerSeries ℤ) : ℤ⸨X⸩)) Φ →
          (1 - PowerSeries.X) * PowerSeries.mk Φ =
            PowerSeries.C (1 - HahnSeries.single 1 1) * PowerSeries.mk Φ₀ :=
  stable_and_computable_of_bracketCoeff primrec_tailCoeff fun D ha hr _ n i =>
    tailCoeff_eq_coeff_topNormalised D ha (hr.isAdequate_of_isAlternating ha).1 n i

end StandardForms.JonesTail
