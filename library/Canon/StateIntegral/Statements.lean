import Canon.StateIntegral.Basic
import Canon.Algebra.BigOperators.QPochhammerSymbol
import Canon.Hyperbolic.FigureEightVolume
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# State integrals at rational points: statements

Evaluations of Faddeev's quantum dilogarithm and of one-dimensional state integrals at
`b ^ 2 = M / N` for coprime positive integers `M` and `N`.
-/

open Complex MeasureTheory StateIntegral

namespace StateIntegral

/-- At `b = √(M/N)` Faddeev's quantum dilogarithm is expressed through the dilogarithm, logarithms
and cyclic dilogarithms, on the part `Re x > 0`, `|Im x| < π (M + N)` of the defining strip in the
coordinate `x = 2π√(MN) z`. The point lies in the strip and the three arguments of the right hand
side lie in the open unit disc.

Catalogue: qt-thm-w-faddeev-s-quantum-dilogarithm-at-rational-values
First proved or stated (we believe): Fock, Goncharov (2009), The quantum dilogarithm and representations of quantum cluster varieties [b=1, rational points by product formula]; Garoufalidis, Kashaev (2014), Evaluation of state integrals at rational points [form with cyclic dilogarithms]. -/
theorem faddeevPhi_rational (M N : ℕ) (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) (x : ℂ)
    (hx : 0 < x.re) (hx' : |x.im| < Real.pi * (M + N)) :
    let b : ℝ := √((M : ℝ) / N)
    let z : ℂ := x / (2 * Real.pi * √((M : ℝ) * N))
    let v : ℂ := (-1) ^ (M + N) * exp (-x)
    let yM : ℂ := -exp (Real.pi * I * N / M) * exp (-x / M)
    let yN : ℂ := -exp (Real.pi * I * M / N) * exp (-x / N)
    |z.im| < (b + b⁻¹) / 2 ∧ ‖v‖ < 1 ∧ ‖yM‖ < 1 ∧ ‖yN‖ < 1 ∧
      faddeevPhi b z =
        exp (Real.pi * I * ((M : ℂ) ^ 2 + (N : ℂ) ^ 2) / (12 * M * N) +
            I * x ^ 2 / (4 * Real.pi * M * N) +
            I / (2 * Real.pi * M * N) * (x * log (1 - v) - dilog v)) *
          (1 - v) ^ (((M : ℂ) + N) / (2 * M * N) - 1) *
          cyclicDilog M yM (rootOfUnity N M) * cyclicDilog N yN (rootOfUnity M N) := sorry

/-- At `b = √(M/N)` the state integral `I_{A,B}(b)`, which converges absolutely and does not
depend on the height of the line, is a finite sum of algebraic multiples of exponentials of
rational combinations of Rogers dilogarithms of algebraic numbers off the rays, the coefficients
being combinations of values of the two cyclic dilogarithms, of q-Pochhammer symbols at roots of
unity of orders `N` and `M`, of roots of unity and of square roots of integers.

Convention: "finite combination" is read as membership in the generated subfield, values being taken at x with x ^ N = z or x ^ M = z for g(z) = 1, elementary factors being roots of unity, square roots of integers and 4MN-th roots of z and 1 - z.

Catalogue: qt-thm-w-one-dimensional-faddeev-state-integrals-at-ratio
First proved or stated (we believe): Garoufalidis, Kashaev (2014), Evaluation of state integrals at rational points. -/
theorem value_rational (A B : ℕ) (hA : 0 < A) (hAB : A < B) (M N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) :
    let b : ℝ := √((M : ℝ) / N)
    ∃ (m n : ℕ) (c : Fin m → ℂ) (z : Fin m → Fin n → ℂ) (r : Fin m → Fin n → ℚ),
      (∀ j, IsAlgebraic ℚ (c j) ∧
        c j ∈ Subfield.closure
          ({y | ∃ x : ℂ, gluingFunction A B (x ^ N) = 1 ∧
              (y = cyclicDilog N x (rootOfUnity 1 N) ∨
                ∃ k : ℕ, y = Ring.qPochhammer x (rootOfUnity 1 N) k)} ∪
            {y | ∃ x : ℂ, gluingFunction A B (x ^ M) = 1 ∧
              (y = cyclicDilog M x (rootOfUnity 1 M) ∨
                ∃ k : ℕ, y = Ring.qPochhammer x (rootOfUnity 1 M) k)} ∪
            {y | ∃ w : ℂ, gluingFunction A B w = 1 ∧
              (y ^ (4 * M * N) = w ∨ y ^ (4 * M * N) = 1 - w)} ∪
            {y | (∃ k : ℕ, 0 < k ∧ y ^ k = 1) ∨ ∃ k : ℤ, y ^ 2 = (k : ℂ)})) ∧
      (∀ j l, IsAlgebraic ℚ (z j l) ∧ z j l ∈ slitPlane ∧ 1 - z j l ∈ slitPlane) ∧
      ∀ ε : ℝ, 0 < ε → ε < (b + b⁻¹) / 2 →
        Integrable (integrand A B b ε) ∧
          value A B b ε = ∑ j, c j *
            exp (I / (2 * Real.pi * M * N) * ∑ l, (r j l : ℂ) *
              (rogersDilogAt (z j l) (log (z j l)) + (Real.pi : ℂ) ^ 2 / 6)) := sorry

/-- The state integral of the figure-eight knot at `b = √(M/N)`: it converges absolutely, does not
depend on the height of the line, differs from `I_{1,2}(b)` by an explicit factor, and is given by
the volume of the complement and sums over roots of `exp (±πi/3)` in which no factor vanishes.

Catalogue: qt-thm-w-andersenkashaev-state-integral-of-the-figure-eig
First proved or stated (we believe): Garoufalidis, Kashaev (2014), Evaluation of state integrals at rational points (b=1 value and underlying general evaluation); Garoufalidis, Zagier (2023), Knots and their related q-series (sums over roots, up to prefactor). -/
theorem dilogRatioIntegral_rational (M N : ℕ) (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) :
    let b : ℝ := √((M : ℝ) / N)
    let V : ℝ := 2 * (dilog (exp (Real.pi * I / 3))).im
    let ζN : ℂ := exp (-2 * Real.pi * I * M / N)
    let ζM : ℂ := exp (-2 * Real.pi * I * N / M)
    let ωp : ℂ := exp (Real.pi * I / 3)
    let ωm : ℂ := exp (-Real.pi * I / 3)
    V = Hyperbolic.figureEightVolume 0 ∧ 2.02988 < V ∧ V < 2.02989 ∧
    (∀ ω ∈ ({ωp, ωm} : Set ℂ), ∀ x : ℂ,
      (x ^ N = ω → ∀ j : ℕ, 0 < j → j < N → 1 - ζN ^ j * x ≠ 0) ∧
        (x ^ M = ω → ∀ j : ℕ, 0 < j → j < M → 1 - ζM ^ j * x ≠ 0)) ∧
    (∀ x : ℂ, |x.im| < (b + b⁻¹) / 2 ∨ faddeevPhi b x * faddeevPhi b (-x) ≠ 0 →
      faddeevPhi b x * faddeevPhi b (-x) =
        exp (Real.pi * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12) *
          exp (Real.pi * I * x ^ 2)) ∧
    (∀ ε : ℝ, 0 < ε → ε < (b + b⁻¹) / 2 →
      Integrable (dilogRatioIntegrand b ε) ∧
      dilogRatioIntegral b ε =
        exp (-(Real.pi * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12)) * value 1 2 b ε ∧
      dilogRatioIntegral b ε = ((((3 : ℝ) * M * N).sqrt)⁻¹ *
        (Real.exp (V / (2 * Real.pi * M * N)) * sumNormSqCyclicDilog N ωm ζN *
            sumNormSqCyclicDilog M ωm ζM -
          Real.exp (-(V / (2 * Real.pi * M * N))) * sumNormSqCyclicDilog N ωp ζN *
            sumNormSqCyclicDilog M ωp ζM) : ℝ)) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → dilogRatioIntegral 1 ε =
      (((Real.exp (V / (2 * Real.pi)) - Real.exp (-(V / (2 * Real.pi)))) / √3 : ℝ) : ℂ) := sorry

/-- The state integral `I_{1,2}` at `b = √(M/N)` through state sums at the two roots of unity
`exp (2πiM/N)` and `exp (2πiN/M)`, as a sum over the saddles of the band at any generic height
`-(M + N)/2 < h < 0`, with the symmetry of the quantum dilogarithm, its value at the origin, the
independence of the state sum of `P` and `Q`, its reduction for `M = 1`, and the value at `b = 1`.

Convention: the fixed branches of the source are principal powers times the power of `g (z) = 1` in the value of the integrand on p.10, taken on the lift `2πsw` of `log z`: `exp ((2πsw - πi - 2 log (1 - z)) (1 + 2 (M + N) - 2isw) / (4MN))`. For `-1/6 < h < 0`, the band with `i/6`, `5i/6` at `M = N = 1`, this power is 1; for other heights the formula is false without it. Generic h: no lift of a root on an edge of a translate of the band. P, Q independence is stated where the sum is defined, x ^ N ≠ 1; symmetry in the strip and where the product is ≠ 0, i.e. off the poles (default 0 there).

Catalogue: qt-thm-w-figure-eight-state-integral-at-rational-points-v
First proved or stated (we believe): Garoufalidis, Kashaev (2014), Evaluation of state integrals at rational points. -/
theorem value_one_two_rational (M N : ℕ) (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) :
    let b : ℝ := √((M : ℝ) / N)
    let s : ℝ := √((M : ℝ) * N)
    let V : ℝ := 2 * (dilog (exp (Real.pi * I / 3))).im
    V = Hyperbolic.figureEightVolume 0 ∧
    (∀ β : ℝ, 0 < β →
      faddeevPhi β 0 = exp (Real.pi * I * ((β : ℂ) ^ 2 + ((β : ℂ) ^ 2)⁻¹) / 24) ∧
      (∀ x : ℂ, |x.im| < (β + β⁻¹) / 2 ∨ faddeevPhi β x * faddeevPhi β (-x) ≠ 0 →
        faddeevPhi β x * faddeevPhi β (-x) =
          faddeevPhi β 0 ^ 2 * exp (Real.pi * I * x ^ 2)) ∧
      ∀ ε ε' : ℝ, 0 < ε → ε < (β + β⁻¹) / 2 → 0 < ε' → ε' < (β + β⁻¹) / 2 →
        Integrable (integrand 1 2 β ε) ∧ value 1 2 β ε = value 1 2 β ε') ∧
    (∀ P Q P' Q' : ℤ, (M : ℤ) * P + N * Q = 1 → (M : ℤ) * P' + N * Q' = 1 →
      ∀ x y : ℂ, x ^ N = y ^ M → x ^ N ≠ 1 →
        stateSum 1 2 M N P Q x y = stateSum 1 2 M N P' Q' x y ∧
        (M = 1 → stateSum 1 2 M N P Q x y =
          ∑ k ∈ Finset.range N, summand 1 2 x (rootOfUnity 1 N) k)) ∧
    (∀ h : ℝ, -(((M : ℝ) + N) / 2) < h → h < 0 →
      (∀ w : ℂ, gluingFunction 1 2 (exp (2 * Real.pi * s * w)) = 1 →
        ∀ k : ℤ, s * w.im - h ≠ k) →
      (saddles 1 2 s h).Finite ∧
      (∀ w ∈ saddles 1 2 s h,
        exp (2 * Real.pi * s * w) ∈
            ({exp (Real.pi * I / 3), exp (-Real.pi * I / 3)} : Set ℂ) ∧
          exp (2 * Real.pi * b * w) ^ N = exp (2 * Real.pi * s * w) ∧
          exp (2 * Real.pi * w / b) ^ M = exp (2 * Real.pi * s * w)) ∧
      ∀ P Q : ℤ, (M : ℤ) * P + N * Q = 1 → ∀ ε : ℝ, 0 < ε → ε < (b + b⁻¹) / 2 →
        Integrable (integrand 1 2 b ε) ∧
        value 1 2 b ε =
          exp (Real.pi * I * (2 + 3 * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) / (12 * M * N)) *
            (s : ℂ)⁻¹ *
            ∑ᶠ w ∈ saddles 1 2 s h,
              let z : ℂ := exp (2 * Real.pi * s * w)
              let θp : ℂ := exp (2 * Real.pi * b * w)
              let θm : ℂ := exp (2 * Real.pi * w / b)
              exp (I * rogersDilogAt z (2 * Real.pi * s * w) / (Real.pi * M * N)) *
                  (1 - z) ^ ((2 * (N : ℂ) + 1) * (2 * M + 1) / (2 * M * N)) *
                  exp ((2 * Real.pi * s * w - Real.pi * I - 2 * log (1 - z)) *
                    (1 + 2 * ((M : ℂ) + N) - 2 * I * s * w) / (4 * M * N)) /
                ((1 + 2 * z / (1 - z)) * cyclicDilogFull N θp (rootOfUnity M N) ^ 2 *
                  cyclicDilogFull M θm (rootOfUnity N M) ^ 2) *
                stateSum 1 2 M N P Q θp θm) ∧
    ∀ h : ℝ, -(1 / 6 : ℝ) < h → h < 0 →
      (∀ w : ℂ, gluingFunction 1 2 (exp (2 * Real.pi * s * w)) = 1 →
        ∀ k : ℤ, s * w.im - h ≠ k) ∧
      (∀ w ∈ saddles 1 2 s h,
        2 * log (1 - exp (2 * Real.pi * s * w)) = 2 * Real.pi * s * w - Real.pi * I) ∧
      saddles 1 2 1 h = {I / 6, 5 * I / 6} ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → value 1 2 1 ε =
        exp (Real.pi * I / 6) *
          (((Real.exp (V / (2 * Real.pi)) - Real.exp (-(V / (2 * Real.pi)))) / √3 : ℝ) : ℂ) :=
  sorry

/-- **The state integral of the knot `5₂` at rational points** (Garoufalidis–Kashaev, Theorem 1.1
for `A = 2` and `B = 3`). The integral `I_{2,3}` converges absolutely and does not depend on the
height of the line. At `b = √(M/N)` it is a sum over the solutions of `z ^ 2 = (1 - z) ^ 3` in a
band of any generic height, of terms in the Rogers dilogarithm, a power of `1 - z`, the cyclic
dilogarithms and the state sum, the latter being the sum over `0 ≤ k < MN` of the products of the
summand at `q₊`, with the residue of `kP` modulo `N` as its index, and the summand at `q₋`, with the
residue of `kQ` modulo `M`.

This is the claim as we read and formalise it, with principal branches, and the negation of this formal reading is proved in
`Canon/StateIntegral/Proofs/FiveTwoRefutation.lean`: for `M = N = 1` the sum depends on the height
of the band. Read with principal branches, each term lacks a factor, and the theorem with this factor is
`StateIntegral.value_two_three_eq_finsum_saddles`.

Convention: stated as printed; the printed sum, read with principal branches, fails as we read it: it varies with λ, the integral does not (M = N = 1). The last factor of `f` on p.10, which the principal-branch reading lacks, mends it: `exp (2πi m (1+2(M+N)-2isw)/(4MN))`, a power of `g = 1`, with `2πi m = 2(2πsw-πi) - 3 log(1-z)`.

Catalogue: qt-thm-w-andersenkashaev-invariant-of-the-knot-5-2-at-rat
First proved or stated (we believe): Garoufalidis, Kashaev (2014), Evaluation of state integrals at rational points. -/
theorem value_two_three_rational (M N : ℕ) (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) :
    let b : ℝ := √((M : ℝ) / N)
    let s : ℝ := √((M : ℝ) * N)
    (∀ β : ℝ, 0 < β → ∀ ε ε' : ℝ, 0 < ε → ε < (β + β⁻¹) / 2 → 0 < ε' → ε' < (β + β⁻¹) / 2 →
      Integrable (integrand 2 3 β ε) ∧ value 2 3 β ε = value 2 3 β ε') ∧
    ∀ P Q : ℤ, (M : ℤ) * P + N * Q = 1 →
      ∀ h : ℝ, -(((M : ℝ) + N) / 2) < h → h < 0 →
        (∀ w : ℂ, gluingFunction 2 3 (exp (2 * Real.pi * s * w)) = 1 →
          ∀ k : ℤ, s * w.im - h ≠ k) →
        (saddles 2 3 s h).Finite ∧
        (∀ w ∈ saddles 2 3 s h,
          let θp : ℂ := exp (2 * Real.pi * b * w)
          let θm : ℂ := exp (2 * Real.pi * w / b)
          let qp : ℂ := rootOfUnity M N
          let qm : ℂ := rootOfUnity N M
          stateSum 2 3 M N P Q θp θm =
            ∑ k ∈ Finset.range (M * N),
              let i : ℕ := ((k * P) % (N : ℤ)).toNat
              let j : ℕ := ((k * Q) % (M : ℤ)).toNat
              qp ^ (i * (i + 1)) * θp ^ (2 * i) / (∏ l ∈ Finset.Icc 1 i, (1 - qp ^ l * θp) ^ 3) *
                (qm ^ (j * (j + 1)) * θm ^ (2 * j) /
                  ∏ l ∈ Finset.Icc 1 j, (1 - qm ^ l * θm) ^ 3)) ∧
        ∀ ε : ℝ, 0 < ε → ε < (b + b⁻¹) / 2 →
          value 2 3 b ε =
            exp (Real.pi * I * (3 + 6 * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) / (12 * M * N)) *
              (s : ℂ)⁻¹ *
              ∑ᶠ w ∈ saddles 2 3 s h,
                let z : ℂ := exp (2 * Real.pi * s * w)
                let θp : ℂ := exp (2 * Real.pi * b * w)
                let θm : ℂ := exp (2 * Real.pi * w / b)
                exp (3 * I * rogersDilogAt z (2 * Real.pi * s * w) / (2 * Real.pi * M * N)) *
                    exp (3 * (2 * (M : ℂ) + 1) * (2 * N + 1) / (4 * M * N) * log (1 - z)) *
                    stateSum 2 3 M N P Q θp θm /
                  ((2 + 3 * z / (1 - z)) * cyclicDilogFull N θp (rootOfUnity M N) ^ 3 *
                    cyclicDilogFull M θm (rootOfUnity N M) ^ 3) := sorry

end StateIntegral
