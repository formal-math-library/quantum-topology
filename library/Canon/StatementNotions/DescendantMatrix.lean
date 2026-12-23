/-
The state integral of a Neumann–Zagier datum and the factorisation of its descendants.
-/
import Canon.KnotResurgence.NeumannZagier
import Canon.StateIntegral.ComplexDilogarithm
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Descendants of the state integral of a Neumann–Zagier datum

Dimofte and Garoufalidis attach a state integral to a Neumann–Zagier datum with `det B ≠ 0`: an
integral over the logarithmic shapes of a quantum dilogarithm for each tetrahedron and a Gaussian
factor.  Monomials in the shapes and in the dual shapes under the integral give its descendants.
Where `b ^ 2` is not real they are bilinear in series in `e^(2πib²)` and series in `e^(2πib⁻²)`, one
of which lies inside and one outside the unit circle.

## Main definitions

* `NeumannZagierDatum.stateIntegrand`: the integrand, with the monomials.
* `NeumannZagierDatum.stateIntegral`: the state integral and its descendants.
* `NeumannZagierDatum.HasFactorization`: the matrices of series in which these are bilinear.
-/

noncomputable section

open Complex MeasureTheory

open scoped Real

namespace NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- The **integrand of the state integral** of a Neumann–Zagier datum with `det B ≠ 0` and of its
descendants, at the logarithmic shapes `Z = 2πb z` and at `ħ = 2πi b²`: the product over the
tetrahedra of the quantum dilogarithms `ψ_ħ(Zᵢ)`, times
`exp ((k² f·B⁻¹ν / 2 - k Z·B⁻¹ν + Z·B⁻¹A Z / 2) / ħ)` for `k = πi + ħ/2`, times the monomials
`exp (u·Z)` in the shapes and `exp (u'·Z')` in the dual shapes, `Z' = 2πi Z / ħ`.  In terms of
Faddeev's function `ψ_ħ(Z)` is `Φ_b(c - z)` with `c = i (b + b⁻¹) / 2`.

See more: dimofte-garoufalidis-quantum-content-gluing p.25 ; dimofte-garoufalidis-quantum-content-gluing p.26 ; ggm-resurgent-structure-quantum p.9
Convention: DG's integrand is the case `u = u' = 0`; monomials as in GGM's descendants, for any datum; outside the domain, which is `b ≠ 0` and `det B ≠ 0`, the inverses `b⁻¹` and `B⁻¹` are read as `0`. -/
def stateIntegrand (b : ℂ) (u u' : ι → ℤ) (z : ι → ℂ) : ℂ :=
  let c : ℂ := I * (b + b⁻¹) / 2
  let w : ι → ℂ := (D.B.map (Int.cast : ℤ → ℂ))⁻¹.mulVec fun i => (D.ν i : ℂ)
  (∏ i, faddeevPhiC b (c - z i)) *
    exp (-π * I * (c ^ 2 * ∑ i, D.f i * w i - 2 * c * z ⬝ᵥ w + z ⬝ᵥ D.quadraticMatrix.mulVec z)) *
      exp (2 * π * ∑ i, (b * u i + b⁻¹ * u' i) * z i)

/-- The **state integral** of a Neumann–Zagier datum, for `u = u' = 0`, and its descendants: the
integral of the integrand along the plane `Im z = η`.

See more: dimofte-garoufalidis-quantum-content-gluing p.25 ; ggm-resurgent-structure-quantum p.9
Convention: DG leave the contour and an 8th root of unity open: here a plane parallel to the real one, and the root for which `(8π³/ħ³ det B)^(1/2) dZ/(2πħ)^(N/2)` is `b⁻³ |det B|^(-1/2) dz`; the value is `0` where the integral diverges and for `b = 0` or `det B = 0`. -/
def stateIntegral (b : ℂ) (u u' : ι → ℤ) (η : ι → ℝ) : ℂ :=
  (b ^ 3 * √|(D.B.det : ℝ)|)⁻¹ * ∫ t : ι → ℝ, D.stateIntegrand b u u' fun i => t i + η i * I

/-- The descendants of the state integral along the integer vector `v` **factorise** through the
matrix `W`, whose entry `W j q m` stands in column `j` and row `m`; `det B ≠ 0`.  The entries are
Laurent series in `q` with rational coefficients for `|q| < 1` and such series in `q⁻¹` for
`|q| > 1`.  For all integers `m` and `n` the descendant with the monomials `exp (m v·Z)` and
`exp (n v·Z')` is bilinear in the row `m` at `q = e^(2πib²)` and the row `n` at `p = e^(2πib⁻²)`: up
to an elementary factor it is the sum of the `c j l b^(κ j) Wⱼ(q; m) Wₗ(p; n)`, with an invertible
matrix of rational numbers `c j l` and with integers `κ j`.

See more: ggm-resurgent-structure-quantum p.9 ; ggm-resurgent-structure-quantum p.11
Convention: GGM's key property (b), for the descendants of any datum; one formula for both half-planes of `τ = b²`, `p` being `q̃⁻¹`; the contour is a plane `Im z = η > 0`, and the formula is asked wherever one of these converges absolutely; the state integral itself does on some. -/
def HasFactorization (v : ι → ℤ) {s : ℕ} (W : Fin s → ℂ → ℤ → ℂ) : Prop :=
  D.B.det ≠ 0 ∧
    (∀ j m, ∃ (d : ℤ) (f g : ℕ → ℚ), ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 →
      HasSum (fun n : ℕ => (f n : ℂ) * q ^ (n + d)) (W j q m) ∧
        HasSum (fun n : ℕ => (g n : ℂ) * q ^ (n + d)) (W j q⁻¹ m)) ∧
    ∃ (κ : Fin s → ℤ) (c : Matrix (Fin s) (Fin s) ℚ) (C : ℂ) (e : ℚ), c.det ≠ 0 ∧ C ≠ 0 ∧
      ∀ b : ℂ, 0 < b.re → b.im ≠ 0 →
        let f (m n : ℤ) (η t : ι → ℝ) : ℂ :=
          D.stateIntegrand b (m • v) (n • v) fun i => t i + η i * I
        (∃ η, (∀ i, 0 < η i) ∧ Integrable (f 0 0 η)) ∧
          ∀ (m n : ℤ) (η : ι → ℝ), (∀ i, 0 < η i) → Integrable (f m n η) →
            D.stateIntegral b (m • v) (n • v) η =
              C * exp (π * I * e * (b ^ 2 + b⁻¹ ^ 2)) * ∑ j, ∑ l, c j l * b ^ κ j *
                W j (exp (2 * π * I * b ^ 2)) m * W l (exp (2 * π * I * b⁻¹ ^ 2)) n

end NeumannZagierDatum

end
