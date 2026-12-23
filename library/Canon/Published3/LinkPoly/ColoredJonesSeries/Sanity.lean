import Canon.Published3.LinkPoly.ColoredJonesSeries
import Canon.LinkPoly.ColoredJones.Sanity
import Canon.RingTheory.PowerSeries.ExpExpansion.Sanity

/-!
# Tests for the coloured Jones series

* The unknot: `(e^{h/2} - e^{-h/2})` times the series is `e^{Nh/2} - e^{-Nh/2}`.
* The two trefoils with the colour `2`: the coefficients up to `h³`, of which the last one tells
  the trefoils apart.
* The colour `1`; diagrams of isotopic knots have the same series.
* On the trefoil as a closed braid the series is the expansion from which the Melvin–Morton series
  is read.
-/

namespace Published3.ColoredJonesSeriesTest

open Diagram LinkPoly LaurentPolynomial ColoredJonesSanity

/-- The colour `1` gives the series `1`. -/
theorem colour_one (D : PD) (o : D.Orientation) : coloredJonesSeries D o 1 = 1 := by
  rw [coloredJonesSeries, coloredJones_one, map_one]

/-- Diagrams of isotopic knots of the 3-sphere have the same series. -/
theorem eq_of_isotopic {K K' : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB K') {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    (hP : P.IsDiagramOfSphere o K) (hP' : P'.IsDiagramOfSphere o' K') (N : ℕ) :
    coloredJonesSeries P o N = coloredJonesSeries P' o' N := by
  rw [coloredJonesSeries, coloredJones_eq_of_isDiagramOfSphere hK hP hP' N, coloredJonesSeries]

/-- The unknot: `(e^{h/2} - e^{-h/2}) · J^N = e^{Nh/2} - e^{-Nh/2}`. -/
theorem unknot (o : Example.unknot.Orientation) (N : ℕ) :
    ((PowerSeries.expUnitB (1 / 2) : PowerSeries ℚ) - (PowerSeries.expUnitB (-1 / 2) :
        PowerSeries ℚ)) * coloredJonesSeries Example.unknot o N =
      (PowerSeries.expUnitB (N / 2) : PowerSeries ℚ) - (PowerSeries.expUnitB (-N / 2) :
        PowerSeries ℚ) := by
  have h1 (a b : ℚ) : (PowerSeries.expUnitB a : PowerSeries ℚ) * PowerSeries.expUnitB b =
      PowerSeries.expUnitB (a + b) := by
    rw [expUnit_add, Units.val_mul]
  rw [coloredJonesSeries, coloredJones_unknot, map_sum, Finset.mul_sum]
  simp only [expExpansion_T, sub_mul, h1]
  have h2 (k : ℕ) : (PowerSeries.expUnitB
        (1 / 2 + ((2 * ((N : ℤ) - 1) - 4 * (k : ℤ) : ℤ) : ℚ) * (1 / 4)) : PowerSeries ℚ) -
      PowerSeries.expUnitB (-1 / 2 + ((2 * ((N : ℤ) - 1) - 4 * (k : ℤ) : ℤ) : ℚ) * (1 / 4)) =
      PowerSeries.expUnitB (N / 2 - (k : ℕ)) - PowerSeries.expUnitB (N / 2 - ((k + 1 : ℕ) : ℚ)) := by
    congr 3
    · push_cast
      ring
    · push_cast
      ring
  simp only [h2]
  rw [Finset.sum_range_sub' fun k : ℕ => (PowerSeries.expUnitB (N / 2 - (k : ℚ)) : PowerSeries ℚ)]
  congr 3
  · simp
  · ring

/-- The coefficients of `1`, `h`, `h²` and `h³` for the right-handed trefoil and the colour `2`,
whose polynomial is `q^{-1/2} + q^{-3/2} + q^{-5/2} - q^{-9/2}`. -/
theorem trefoil_two :
    (fun n : Fin 4 => PowerSeries.coeff (n : ℕ)
        (coloredJonesSeries Example.trefoilRight Example.trefoilRightOrientation 2)) =
      ![2, 0, -23 / 4, 12] := by
  ext n
  rw [coloredJonesSeries, coloredJones_trefoilRight_two]
  have h : (T 2 + T (-2)) * (T (-4) + T (-12) - T (-16)) =
      (T (-2) + T (-6) + T (-10) - T (-18) : ℤ[T;T⁻¹]) := by
    simp only [mul_add, add_mul, mul_sub, ← T_add]
    norm_num
    abel
  rw [h]
  simp only [map_add, map_sub, coeff_expExpansion_T]
  fin_cases n <;> norm_num [Nat.factorial]

/-- The coefficients of `1`, `h`, `h²` and `h³` for the left-handed trefoil and the colour `2`. -/
theorem trefoilLeft_two :
    (fun n : Fin 4 => PowerSeries.coeff (n : ℕ)
        (coloredJonesSeries Example.trefoilLeft Example.trefoilLeftOrientation 2)) =
      ![2, 0, -23 / 4, -12] := by
  ext n
  rw [coloredJonesSeries, coloredJones_trefoilLeft_two]
  have h : (T 2 + T (-2)) * (T 4 + T 12 - T 16) = (T 2 + T 6 + T 10 - T 18 : ℤ[T;T⁻¹]) := by
    simp only [mul_add, add_mul, mul_sub, ← T_add]
    norm_num
    abel
  rw [h]
  simp only [map_add, map_sub, coeff_expExpansion_T]
  fin_cases n <;> norm_num [Nat.factorial]

/-- The right-handed trefoil as a closed braid: the series is the expansion by which the
Melvin–Morton series is defined, that of the polynomial of the braid word in `T = q^{-1/4}`. -/
theorem closed_trefoil_word :
    coloredJonesSeries (Braid.closureDiagram Braid.ClosureDiagramSanity.trefoilWord)
        (Braid.closureOrientation Braid.ClosureDiagramSanity.trefoilWord) 2 =
      expExpansion (-1 / 4)
        (ColoredJones.unnormalized 2 2 Braid.ClosureDiagramSanity.trefoilWord) := by
  rw [coloredJonesSeries, coloredJones_closureDiagram_trefoilWord]
  ext n
  rw [coeff_expExpansion_invert, expExpansion_eq_rescale, expExpansion_eq_rescale (-1 / 4),
    PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, ← mul_assoc, ← mul_pow]
  norm_num

end Published3.ColoredJonesSeriesTest
