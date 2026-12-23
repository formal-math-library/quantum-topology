/-
The Birman–Lin theorem: proof.
-/
import Canon.Vassiliev.BirmanLin.Statements
import Canon.Lemmas.Vassiliev.BirmanLin
import Canon.Lemmas.LinkPoly.HomflyExistence
import Canon.Lemmas.LinkPoly.KauffmanExistence

/-!
# The Birman–Lin theorem: proof
-/

open scoped Manifold

namespace Vassiliev

open Knot Diagram LinkPoly LaurentPolynomial

/- The statement is elaborated with the charts of a normed space on itself; the lemma files
imported here bring in another instance for the same charts, which would otherwise be chosen. -/
attribute [local instance 2000] chartedSpaceSelf

/-- **The Birman–Lin theorem.** After the changes of variables of the statement, each coefficient
of the expansion in powers of `h` of the Jones polynomial, of the HOMFLY polynomial and of the
Kauffman polynomial of a knot in `ℝ³` is a Vassiliev invariant; the coefficient of `h ^ n` has
order at most `n`.

Route: the source's proof writes the relation of the HOMFLY polynomial, after the substitution,
as `P(L₊) - P(L₋) = h · (…)` and concludes as for the Conway polynomial: the value on a singular
knot with `k` double points, the alternating sum over its `2 ^ k` resolutions, is divisible by
`h ^ k`, so that the coefficient of `h ^ n` vanishes when `k > n`; the Jones polynomial is a
specialisation and the Kauffman polynomial is treated in the same way.  Here the divisibility is
`LinkPoly.HomflySkein.sum_crossingChanges_mem_pow` for the Jones and HOMFLY polynomials and
`LinkPoly.IsDubrovnikF.sum_crossingChanges_mem_pow` for the Dubrovnik form, over the `2 ^ k`
diagrams obtained from one diagram by crossing changes; these present the knots of a resolution
of the singular knot by `Vassiliev.exists_isDiagramOf_resolution`, any resolution may be used by
`Vassiliev.sum_resolution_eq_zero_of_sum_resolution_eq_zero`, and the conclusion is
`Vassiliev.isVassilievOfOrderLE_coeff_of_cube`.  The three cases are put together in
`Vassiliev.exists_isVassilievOfOrderLE_coeff_of_exists`.
Departure: the source takes the polynomials and their invariance for granted.  Here a function
with the relations of a polynomial is an invariant of knots by Reidemeister's theorem
`Diagram.PD.IsDiagramOf.planarChain` (`Vassiliev.exists_eq_of_isDiagramOf`), and such functions
exist over every commutative ring by `LinkPoly.exists_isHomflyPT` and
`LinkPoly.exists_isDubrovnik`, which are proved on the diagrams by induction on the number of
crossings.  The Jones polynomial, a state sum here, is not specialised from the HOMFLY polynomial:
its expansion satisfies a relation of the same type (`Vassiliev.homflySkein_expExpansion_jones`,
from `LinkPoly.jones_skein`).  The Kauffman polynomial at `a = i e ^ ((N - 1) h)`,
`z = -i (e ^ h - e ^ (-h))` is obtained from the Dubrovnik form at `a = e ^ ((N - 1) h)`,
`z = e ^ h - e ^ (-h)`, with which it agrees on knots
(`Vassiliev.eq_map_of_isKauffmanF_of_isDubrovnikF`, from
`LinkPoly.IsDubrovnikF.exists_isKauffmanF_twist` and the uniqueness
`LinkPoly.IsKauffmanF.eq_of_isPlanar`); this gives the rational coefficients.  The lemmas
speak of the expansions `LaurentPolynomial.expExpansion c` at `T = e ^ (c h)`, which are the
statement's substitution `LaurentPolynomial.expSubstB` followed by the rescaling of `h` by `c`
(`LaurentPolynomial.rescale_expExpansion_one`). -/
theorem exists_isVassilievOfOrderLE_coeff_jones_homfly_kauffman_proved (F : Type*) [Field F]
    [CharZero F] :
    (∃ S : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries ℚ,
      (∀ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : PD) (o : D.Orientation),
        D.IsDiagramOf o K → PowerSeries.rescale (1 / 2 : ℚ) (expSubstB (jones D o)) = S K) ∧
      ∀ n : ℕ, ∃ m : ℕ, Link.IsVassilievOfOrderLE m
        fun K => algebraMap ℚ F (PowerSeries.coeff n (S K))) ∧
    (∀ N : ℤ, 1 ≤ N →
      (∃ P : (Σ D : PD, D.Orientation) → PowerSeries ℚ,
        IsHomflyPT (Units.map (expSubstB : ℤ[T;T⁻¹] →* PowerSeries ℚ) (isUnit_T N).unit)
          (expSubstB (T 1 - T (-1))) P) ∧
      ∀ P : (Σ D : PD, D.Orientation) → PowerSeries ℚ,
        IsHomflyPT (Units.map (expSubstB : ℤ[T;T⁻¹] →* PowerSeries ℚ) (isUnit_T N).unit)
          (expSubstB (T 1 - T (-1))) P →
        ∃ S : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries ℚ,
          (∀ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : PD) (o : D.Orientation),
            D.IsDiagramOf o K → P ⟨D, o⟩ = S K) ∧
          ∀ n : ℕ, ∃ m : ℕ, Link.IsVassilievOfOrderLE m
            fun K => algebraMap ℚ F (PowerSeries.coeff n (S K))) ∧
    ∀ N : ℤ,
      (∃ Fk : (Σ D : PD, D.Orientation) → PowerSeries ℂ,
        IsKauffmanF
          (Units.map (PowerSeries.C (R := ℂ) : ℂ →* PowerSeries ℂ)
              (Units.mk0 Complex.I Complex.I_ne_zero) *
            Units.map ((PowerSeries.map (algebraMap ℚ ℂ)).comp expSubstB :
              ℤ[T;T⁻¹] →* PowerSeries ℂ) (isUnit_T (N - 1)).unit)
          (-(PowerSeries.C Complex.I *
            PowerSeries.map (algebraMap ℚ ℂ) (expSubstB (T 1 - T (-1))))) Fk) ∧
      (∃ Dk : (Σ D : PD, D.Orientation) → PowerSeries ℚ,
        IsDubrovnikF
          (Units.map (expSubstB : ℤ[T;T⁻¹] →* PowerSeries ℚ) (isUnit_T (N - 1)).unit)
          (expSubstB (T 1 - T (-1))) Dk) ∧
      ∀ (Fk : (Σ D : PD, D.Orientation) → PowerSeries ℂ)
        (Dk : (Σ D : PD, D.Orientation) → PowerSeries ℚ),
        IsKauffmanF
          (Units.map (PowerSeries.C (R := ℂ) : ℂ →* PowerSeries ℂ)
              (Units.mk0 Complex.I Complex.I_ne_zero) *
            Units.map ((PowerSeries.map (algebraMap ℚ ℂ)).comp expSubstB :
              ℤ[T;T⁻¹] →* PowerSeries ℂ) (isUnit_T (N - 1)).unit)
          (-(PowerSeries.C Complex.I *
            PowerSeries.map (algebraMap ℚ ℂ) (expSubstB (T 1 - T (-1))))) Fk →
        IsDubrovnikF
          (Units.map (expSubstB : ℤ[T;T⁻¹] →* PowerSeries ℚ) (isUnit_T (N - 1)).unit)
          (expSubstB (T 1 - T (-1))) Dk →
        ∃ S : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries ℚ,
          (∀ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : PD) (o : D.Orientation),
            D.IsDiagramOf o K →
              Fk ⟨D, o⟩ = PowerSeries.map (algebraMap ℚ ℂ) (S K) ∧ Dk ⟨D, o⟩ = S K) ∧
          ∀ n : ℕ, ∃ m : ℕ, Link.IsVassilievOfOrderLE m
            fun K => algebraMap ℚ F (PowerSeries.coeff n (S K)) := by
  simp only [expSubstB, rescale_expExpansion_one]
  exact exists_isVassilievOfOrderLE_coeff_of_exists F
    (fun a z δ h => exists_isHomflyPT a z δ h) (fun a z δ h => exists_isDubrovnik a z δ h)

end Vassiliev
