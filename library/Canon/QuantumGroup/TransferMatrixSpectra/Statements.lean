/-
Spectra of twisted transfer matrices.
-/
import Canon.FurtherNotions.DualCategoryO
import Canon.QuantumGroup.QuantumAffineQCharacter
import Canon.QuantumGroup.QuantumAffineTransferMatrix
import Canon.QuantumInvariant.WeightForm
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Spectra of transfer matrices

The eigenvalues of the Baxter Q-operators are polynomials up to a universal factor, and the
eigenvalues of the transfer matrices of finite-dimensional modules are given by the q-character.
-/

namespace QuantumGroup

open scoped ModuleCat

namespace QuantumAffine

open FurtherNotions in
/-- **Baxter polynomiality (Frenkel–Hernandez).** Let `C` be the Cartan datum of a simple Lie
algebra and `q = e^h` not a root of unity.  There is exactly one quasi-R-matrix `Θ` and exactly one
universal R-matrix `R = Θ q^{-t}`.  The positive prefundamental representations `L^+_{i,a}` of the
dual category `O*`, the `R^+_{i,a}` of the source, exist, `L^+_{i,a}` is `L^+_{i,1}` twisted by the
grading automorphism, and its weights lie in `Q^+`, so that its transfer matrix is a series in the
`y_j = u^{α_j}`.  For each `i` and each tensor product
`W` of simple type 1 modules there is one series `f` with `f(0) = 1` such that, in every basis of
`W`, the `z`-coefficients of `t_{L^+_{i,a}}(z, u)` commute as matrices over `𝔸 = ℂ⟦y⟧`,
`t_{L^+_{i,a}}(z, u)` is `t_{L^+_{i,1}}(za, u)`, and every joint eigenvalue of `t_{L^+_{i,a}}(z, u)`
over an algebraic closure of the fraction field of `𝔸` is `f(za) Q(za)` for a polynomial `Q`, for
every `a`.

Catalogue: qt-thm-w-polynomiality-of-the-eigenvalues-of-generalised
First proved or stated (we believe): Frenkel–Hernandez (2013), Baxter's Relations and Spectra of Quantum Integrable Models. -/
theorem baxterPolynomiality {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)
    (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q) (h : ℂ) (hh : Complex.exp h = q) :
    (∃! Θ, IsQuasiRMatrix C q Θ) ∧ (∃! R, IsRMatrixFamily C q h R) ∧
    ∀ i : I, (∀ a, ∃ L, IsDualPrefundamental C q i a 1 L) ∧
    (∀ a L₁ L, IsDualPrefundamental C q i 1 1 L₁ → IsDualPrefundamental C q i a 1 L →
      Borel.IsGradingTwist C q a L₁ L) ∧
    ∃ hV : (∀ a L, IsDualPrefundamental C q i a 1 L → ∀ ω, Borel.weightSpace C q L ω ≠ ⊥ →
      ∃ n : I →₀ ℕ,
        ω = Borel.weightCharacter C q fun j => ((1 : ℤˣ) : ℤ) * ∑ i, C.cartan j i * (n i : ℤ)),
    ∀ W : TypeOneModule C q, IsTensorOfSimples C q W →
    ∃ f : PowerSeries ℂ, PowerSeries.constantCoeff f = 1 ∧
    ∀ (L : ℂˣ → ModuleCat.{0} (borel C q)) (hL : ∀ a, IsDualPrefundamental C q i a 1 (L a))
      (D : ℕ) (b : Module.Basis (Fin D) ℂ W),
      (∀ a m m', Commute (transferSeriesMatrix C q hh 1 (L a) (hV a (L a) (hL a)) W b m)
        (transferSeriesMatrix C q hh 1 (L a) (hV a (L a) (hL a)) W b m')) ∧
      (∀ (a : ℂˣ) m, transferSeriesMatrix C q hh 1 (L a) (hV a (L a) (hL a)) W b m =
        (MvPowerSeries.C ((a : ℂ) ^ m) : MvPowerSeries I ℂ) •
          transferSeriesMatrix C q hh 1 (L 1) (hV 1 (L 1) (hL 1)) W b m) ∧
      ∀ (a : ℂˣ) (w : Fin D → AlgebraicClosure (FractionRing (MvPowerSeries I ℂ)))
        (μ : ℕ → AlgebraicClosure (FractionRing (MvPowerSeries I ℂ))), w ≠ 0 →
        (∀ m, ((transferSeriesMatrix C q hh 1 (L a) (hV a (L a) (hL a)) W b m).map
          (algebraMap (MvPowerSeries I ℂ)
            (AlgebraicClosure (FractionRing (MvPowerSeries I ℂ))))).mulVec w = μ m • w) →
        ∃ Q : Polynomial (AlgebraicClosure (FractionRing (MvPowerSeries I ℂ))),
          PowerSeries.mk μ =
            PowerSeries.rescale
              (algebraMap ℂ (AlgebraicClosure (FractionRing (MvPowerSeries I ℂ))) a)
              (f.map (algebraMap ℂ (AlgebraicClosure (FractionRing (MvPowerSeries I ℂ)))) *
                (Q : PowerSeries (AlgebraicClosure (FractionRing (MvPowerSeries I ℂ))))) :=
  sorry

/-- **The conjecture of Frenkel and Reshetikhin (theorem of Frenkel–Hernandez).** Let `C` be the
Cartan datum of a simple Lie algebra, `q = e^h` not a root of unity, and `W` a tensor product of
simple type 1 modules.  There is exactly one quasi-R-matrix `Θ` and exactly one universal R-matrix
`R = Θ q^{-t}`.  `W` has a highest weight `ω` and one ℓ-weight of weight `ω`, the monomial `top`.
At every point `u` of the torus the transfer matrices of finite-dimensional modules commute and
preserve the weight spaces.  Off the zero set of some nonzero polynomial in `u`, every joint
generalised eigenvector of weight `ω - ∑ ht_i α_i` has polynomials `Q_i`, of constant term `1` and
degree `ht_i`, such that the eigenvalue of every `t_V(z, u)` is the q-character of `V` with
`Y_{i,a}` replaced by `q_i^{ht_i} a_i u_i g_i(z a q_i⁻¹) / g_i(z a q_i)`, `g_i = Q_i f_i`.

Convention: `a_i = ∏_j q_j^{-(C⁻¹)_{ji} ω(α_j^∨)} = q^{-(ω_i, ω)}`, the value forced at `z = 0`; the printed formula, as we read it, has `α_i^∨` where our formal version has `α_j^∨`.

Catalogue: qt-thm-w-frenkelreshetikhin-conjecture-on-transfer-matrix
First proved or stated (we believe): Frenkel–Hernandez (2013), Baxter's Relations and Spectra of Quantum Integrable Models. -/
theorem transferMatrixSpectra {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)
    (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q) (h : ℂ) (hh : Complex.exp h = q) :
    (∃! Θ, IsQuasiRMatrix C q Θ) ∧ (∃! R, IsRMatrixFamily C q h R) ∧
    ∀ W : TypeOneModule C q, IsTensorOfSimples C q W →
      (∀ (u : I → ℂˣ) (V V' : TypeOneModule C q) (m m' : ℕ),
        Commute ((transferMatrix C q hh (Borel.restrict C q V) u m).1 W)
          ((transferMatrix C q hh (Borel.restrict C q V') u m').1 W) ∧
        ∀ (y : I → ℤ), ∀ w ∈ weightSpace C q W y,
          (transferMatrix C q hh (Borel.restrict C q V) u m).1 W w ∈ weightSpace C q W y) ∧
      (∃! top : (I → ℤ) × (I × ℂˣ →₀ ℤ), IsHighestMonomial C q W top.1 top.2) ∧
      ∀ (ω : I → ℤ) (top : I × ℂˣ →₀ ℤ), IsHighestMonomial C q W ω top →
        ∃ P : MvPolynomial I ℂ, P ≠ 0 ∧ ∀ u : I → ℂˣ,
          MvPolynomial.eval (fun i => (u i : ℂ)) P ≠ 0 →
          ∀ (y : I → ℤ) (ht : I → ℕ), (∀ j, ω j - y j = ∑ i, C.cartan j i * (ht i : ℤ)) →
          ∀ (μ : TypeOneModule C q → ℕ → ℂ) (w : W), w ≠ 0 → w ∈ weightSpace C q W y →
            (∀ V m, w ∈ Module.End.maxGenEigenspace
              ((transferMatrix C q hh (Borel.restrict C q V) u m).1 W) (μ V m)) →
            ∃ Q : I → Polynomial ℂ, (∀ i, (Q i).coeff 0 = 1 ∧ (Q i).natDegree = ht i) ∧
              ∀ V : TypeOneModule C q,
                HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk (μ V)) =
                  (qCharacter C q V).coeff.sum fun mon c => (c : LaurentSeries ℂ) *
                    mon.prod fun x e =>
                      (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C
                          (((q : ℂ) ^ C.d x.1) ^ ht x.1 *
                            Complex.exp (-h * (weightPairing C (Pi.single x.1 1) ω : ℂ)) *
                            (u x.1 : ℂ))) *
                        HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale
                          ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹)
                          ((Q x.1 : PowerSeries ℂ) * baxterSeries C q top x.1)) /
                        HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale
                          ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1)
                          ((Q x.1 : PowerSeries ℂ) * baxterSeries C q top x.1))) ^ e :=
  sorry

end QuantumAffine

end QuantumGroup
