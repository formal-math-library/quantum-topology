import Canon.Soergel.EulerCharacteristic
import Canon.Soergel.Rouquier
import Canon.Braid.Closure
import Canon.Braid.ClosureDiagram
import Canon.Braid.ExponentSum
import Canon.LinkPoly.HomflyPolynomial

/-!
# The Euler characteristic of triply graded homology is the HOMFLY-PT polynomial

Statement of Khovanov's theorem that the graded Euler characteristic of the triply graded
homology of a braid word, normalised by the number of strands and the exponent sum of the word,
is the HOMFLY-PT polynomial of the closure of the braid, and so depends on the closure alone.
-/

namespace Soergel

open LaurentPolynomial

open scoped Manifold

/-- **The Euler characteristic of triply graded homology is the HOMFLY-PT polynomial.**  Let
`w` be a braid word on `n ≥ 1` strands, with exponent sum `e`, and let `H^{i,p,k}` be the part
of Hochschild degree `i`, polynomial degree `p` and cohomological degree `k` of the triply
graded homology of the Rouquier complex of `w` over `ℚ`.  Every `H^{i,p,k}` is a
finite-dimensional vector space; for each `p` only finitely many of the `H^{i,p,k}` are not
zero; and the `p` for which some `H^{i,p,k}` is not zero are bounded below.  So the Euler
characteristic `χ`, the sum of the
`(-1) ^ (i + k) * dim H^{i,p,k} * a ^ (2 * i - n - e) * q ^ (p + n)`,
is a Laurent series in `q` whose coefficients are Laurent polynomials in `a`: its coefficient
of `q ^ m` is the sum over `i` and `k` of
`(-1) ^ (i + k) * dim H^{i,m-n,k} * a ^ (2 * i - n - e)`, in which only finitely many terms are
not zero.  It satisfies
`(q - q⁻¹) * χ = (a - a⁻¹) * P(a, q - q⁻¹)`,
where `P(a, z)` is the HOMFLY-PT polynomial of the closure of `w`, normalised by
`a * P(L₊) - a⁻¹ * P(L₋) = z * P(L₀)` and by the value `1` on the unknot.  That is, `χ` is the
HOMFLY-PT polynomial normalised by the skein relation with `z = q - q⁻¹` and by the value
`(a - a⁻¹) / (q - q⁻¹)` on the unknot.  In particular `χ` depends only on the closure: if `w'`
is a braid word on `n'` strands and closures of the braids of `w` and `w'` are equivalent
oriented links in `ℝ³`, then the Euler characteristics of `w` and `w'` are equal.

The series `q - q⁻¹` is a unit `u` of the ring of Laurent series, which is part of the
statement; the unit is what is substituted for the variable `z` of the polynomial.

Catalogue: qt-thm-newst-078
Convention: the polynomial of the closure is computed from the standard diagram of the closed braid, in which a generator gives a positive crossing; the equality of `χ` with a rational function is stated with the denominator `q - q⁻¹` cleared.
First proved or stated (we believe): Khovanov, Rozansky (2005), Matrix factorizations and link homology II; Khovanov (2005), Triply-graded link homology and Hochschild homology of Soergel bimodules. -/
theorem eulerCharacteristic_rouquierEH_eq_homflyPT {n : ℕ} (hn : 1 ≤ n)
    (w : List (Fin (n - 1) × Bool)) :
    (∀ i p k : ℤ, Module.Finite ℚ (tripleHomology (rouquierEH ℚ n w) i p k)) ∧
    (∀ p : ℤ, {x : ℤ × ℤ | Nontrivial (tripleHomology (rouquierEH ℚ n w) x.1 p x.2)}.Finite) ∧
    BddBelow {p : ℤ | ∃ i k : ℤ, Nontrivial (tripleHomology (rouquierEH ℚ n w) i p k)} ∧
    (∀ m : ℤ, (braidEulerCharacteristic n w).coeff m =
      ∑ᶠ x : ℤ × ℤ,
        (((x.1 + x.2).negOnePow : ℤ) *
            (Module.finrank ℚ (tripleHomology (rouquierEH ℚ n w) x.1 (m - n) x.2) : ℤ)) •
          (T (2 * x.1 - n - Multiplicative.toAdd
            (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) :
            LaurentPolynomial ℤ)) ∧
    (∃ u : (LaurentSeries (LaurentPolynomial ℤ))ˣ,
      (u : LaurentSeries (LaurentPolynomial ℤ)) =
        HahnSeries.single 1 1 - HahnSeries.single (-1) 1 ∧
      (u : LaurentSeries (LaurentPolynomial ℤ)) * braidEulerCharacteristic n w =
        HahnSeries.C (T 1 - T (-1)) *
          LaurentPolynomial.eval₂ HahnSeries.C u
            (LinkPoly.homflyPT (Braid.closureDiagram w) (Braid.closureOrientation w))) ∧
    ∀ {n' m : ℕ} (w' : List (Fin (n' - 1) × Bool))
      (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L →
      Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) L' → L.Equivalent L' →
      braidEulerCharacteristic n w = braidEulerCharacteristic n' w' := sorry

end Soergel
