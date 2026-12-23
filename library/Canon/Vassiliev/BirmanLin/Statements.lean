/-
The Birman–Lin theorem: the coefficients of the Jones, HOMFLY and Kauffman polynomials of a knot,
expanded in powers of `h` after an exponential change of variables, are Vassiliev invariants.
-/
import Canon.Knot.FiniteType
import Canon.Diagram.Presents
import Canon.LinkPoly.Jones
import Canon.LinkPoly.Homfly
import Canon.LinkPoly.Kauffman
import Canon.RingTheory.PowerSeries.ExpExpansion
import Mathlib.Analysis.Complex.Basic

/-!
# The Birman–Lin theorem

Statement of the theorem of Birman and Lin: after a suitable change of variables, each coefficient
of the expansion in powers of `h` of the Jones polynomial, of the HOMFLY polynomial and of the
Kauffman polynomial of a knot in `ℝ³` is an invariant of finite type.

A knot is presented by its oriented diagrams `(D, o)`.  The Jones polynomial of a diagram is the
Laurent polynomial `LinkPoly.jones D o` in `t ^ (1 / 2)`, and `t = e ^ h` is the substitution
`LaurentPolynomial.expSubstB` of `e ^ h` for the variable, followed by the rescaling
`PowerSeries.rescale (1 / 2)` of `h`.  The HOMFLY polynomial and the two forms of the Kauffman
polynomial are taken after the change of variables, as the functions on diagrams with values in
power series in `h` that satisfy the defining relations of these polynomials with the substituted
parameters; the statement says that such functions exist, and concerns all of them.
-/

open scoped Manifold

namespace Vassiliev

open Knot Diagram LinkPoly LaurentPolynomial

/-- **The Birman–Lin theorem.** Let `F` be a field of characteristic zero.  Each of the three
power series in `h` described below is attached to a knot `K` in `ℝ³`: it is the same for all
oriented diagrams `(D, o)` of `K` and has rational coefficients.  For every `n`, the function that
sends `K` to the coefficient of `h ^ n`, read in `F`, is a Vassiliev invariant of knots: of order
at most `m` for some `m`.

1. Jones: the expansion of the Jones polynomial of `(D, o)` at `t = e ^ h`.
2. HOMFLY, for an integer `N ≥ 1`: the HOMFLY polynomial at `l = e ^ (-N h)` and
   `m = e ^ h - e ^ (-h)`.  It is the value on `(D, o)` of a function `P` on oriented diagrams,
   with values in the rational power series in `h`, that satisfies the relations of the HOMFLY
   polynomial, `P = 1` on the round circle and `a P(L₊) - a⁻¹ P(L₋) = z P(L₀)`, with the
   parameters `a = l⁻¹ = e ^ (N h)` and `z = m = e ^ h - e ^ (-h)`.  Such a function exists, and
   the assertion is made for every such function.
3. Kauffman, for an integer `N`: the Kauffman polynomial at `a = i e ^ ((N - 1) h)` and
   `z = -i (e ^ h - e ^ (-h))`.  It is the value on `(D, o)` of a function `Fk` on oriented
   diagrams, with values in the complex power series in `h`, that is a Kauffman polynomial with
   these parameters.  Such a function exists, and so does a function `Dk`, with values in the
   rational power series, that is a Dubrovnik form of the Kauffman polynomial with the parameters
   `a = e ^ ((N - 1) h)` and `z = e ^ h - e ^ (-h)`.  For all such `Fk` and `Dk`, the values on
   `(D, o)` are the same series, so that the series of the Kauffman polynomial has rational
   coefficients.

Catalogue: qt-thm-jones-homfly-kauffman-coefficients-are-vassiliev-invariants
Convention: the Jones polynomial is in `t ^ (1 / 2)`, set to `e ^ (h / 2)`; the HOMFLY and Kauffman polynomials at the substituted parameters are the functions on oriented diagrams satisfying their relations in power series in `h`, with `a = l⁻¹`, `z = m` for HOMFLY; knots are parametrized, so oriented.
First proved or stated (we believe): Birman, Lin (1993), Knot polynomials and Vassiliev's invariants; Gusarov (1991), A new form of the Conway–Jones polynomial of oriented links. -/
theorem exists_isVassilievOfOrderLE_coeff_jones_homfly_kauffman (F : Type*) [Field F]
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
            fun K => algebraMap ℚ F (PowerSeries.coeff n (S K)) := sorry

end Vassiliev
