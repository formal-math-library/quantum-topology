/-
Stability of the coloured Jones polynomials of alternating links, with effectiveness.
-/
import Canon.ColoredJones.Tail.Normalisation
import Canon.ColoredJones.Tail.Stable
import Canon.Diagram.Reduced
import Canon.Knot.Alternating
import Canon.LinkPoly.ColoredJones
import Canon.LinkPoly.ColoredJonesRatio
import Canon.StandardForms.JonesTail

/-!
# Stability of the coloured Jones polynomials, effectively

The theorem of Garoufalidis and Lê on the coloured Jones polynomials of an alternating link: the
sequence is stable, and its limits are computed from any reduced alternating diagram.  Links lie
in `ℝ³`, which stands for the 3-sphere, and `q = A ^ (-4)`.
-/

open scoped Manifold LaurentSeries

namespace StandardForms.JonesTail

/-- **Stability of the coloured Jones polynomials, effectively.**  Let `f` be either of the two
coloured Jones polynomials of colour `n + 1`, with the value `[n + 1]` or `1` on the unknot.
There are computable functions `N`, `C` and `F` of a diagram, a natural number and an integer such
that for every alternating link `L` with at least one component the following holds.  Dividing
`f n` by its monomial of lowest degree, whose coefficient is `±1`, gives, for all diagrams of `L`
alike, a polynomial `J n` with constant term `1`, and the sequence `J` is stable, with limits `Φ`.
For a reduced alternating diagram `D` of `L`, every `n ≥ N D (i, d)` gives the coefficients of
`Φ i` below `q ^ d`; the list `C D (i, d)` consists of the terms of `Φ i` below `q ^ d`, and
`F D (m, d)` of those terms of `∑ Φ i x ^ i` with `i < m` below `q ^ d`.  The series of the
normalisation `1` on the unknot is `(1 - q) / (1 - x)` times the other one.

Catalogue: qt-thm-w-std-garoufalidisle-stability-of-coloured-jones-polyn

Convention: a link in `ℝ³` stands for a link in the 3-sphere and has at least one component; `q = A ^ (-4)` for the bracket variable `A`, so the lowest degree in `q` is the end of the all-`A` state; colour `n + 1` is the dimension of the representation. -/
theorem stable_and_computable_of_isAlternating :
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
  sorry

end StandardForms.JonesTail
