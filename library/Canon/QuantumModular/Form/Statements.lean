/-
Radial limits of false theta series and Eichler integrals at roots of unity.
-/
import Canon.QuantumModular.Form
import Canon.QuantumModular.PeriodicSign
import Canon.WRT.HomologySphereValue
import Canon.Knot.Standard
import Canon.Kirby.Surgery
import Canon.Kashaev.OfLink
import Canon.Knot.SphereMirror
import Canon.Knot.Torus
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Quantum invariants as radial limits

The statements of Lawrence and Zagier on the Poincaré homology sphere, of Hikami and Kirillov on
the torus knots, and of Zagier on the Kontsevich series: a finite sum at a root of unity is the
radial limit of a series in the unit disc, and the function on the rational numbers so given is a
quantum modular form.
-/

open Filter Topology Complex ComplexConjugate MatrixGroups
open scoped Manifold ContDiff

namespace QuantumModular

/-- **Lawrence and Zagier.**  `χ` is the sign of period `60`, `A` the series on the unit disc and
`W` the finite sum at a root of unity `ζ`.  The exponents of `A` are integers and `A` is
holomorphic; the terms of `W` with `orderOf ζ ≤ n + 1` vanish and `W 1 = 0`.  For every result
`(M, o)` of surgery on the left-handed trefoil with framing `-1`, the Poincaré homology sphere
`Σ(2,3,5)` in the orientation of the sources, the only value of `τ_ζ`, `ζ ≠ 1`, is the one with
`W ζ = ζ (ζ - 1) τ`.  The radial limit of `A` at `ζ` is `2 (1 - W ζ)`.  With `θ = q^(1/120) A` on
the upper half-plane, the limit `f x` of `θ` at each rational `x` exists, and `f` is a quantum
modular form of weight `1/2`.

With the principal `|cx + d|^(-1/2) e^(-πi/2)` at `cx + d < 0` no multiplier would serve both
sides of the pole; the last clause repeats the principal form.

Convention: the power is principal for `0 < cx + d` when `c > 0`, without which the text fails as we read it, as no multiplier serves both sides of the pole (at `(1 0; 120 1)`: `1`, `-1`); at `cx + d < 0` the boundary value from the lower half-plane, `|cx + d|^(-1/2) e^(πi/2)`, is used.

Catalogue: qt-thm-w-lawrencezagier-wrt-invariants-of-the-poincare-sp
First proved or stated (we believe): Lawrence–Zagier (1999), Modular forms and quantum invariants of 3-manifolds. -/
theorem lawrence_zagier_poincareSphere :
    let χ : ℕ → ℂ := fun n =>
      if n % 60 = 1 ∨ n % 60 = 11 ∨ n % 60 = 19 ∨ n % 60 = 29 then 1
      else if n % 60 = 31 ∨ n % 60 = 41 ∨ n % 60 = 49 ∨ n % 60 = 59 then -1 else 0
    let A : ℂ → ℂ := fun q => ∑' n : ℕ, χ n * q ^ ((n ^ 2 - 1) / 120)
    let W : ℂ → ℂ := fun ζ =>
      -ζ * ∑ n ∈ Finset.range (orderOf ζ),
        ζ ^ n * ∏ j ∈ Finset.Icc (n + 1) (2 * n + 1), (1 - ζ ^ j)
    let θ : ℂ → ℂ := fun τ => ∑' n : ℕ, χ n * exp (Real.pi * I * n ^ 2 * τ / 60)
    let f : ℚ → ℂ := fun x =>
      2 * exp (Real.pi * I * x / 60) * (1 - W (exp (2 * Real.pi * I * x)))
    (∀ n : ℕ, χ n ≠ 0 → n ^ 2 % 120 = 1) ∧
      (∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => χ n * q ^ ((n ^ 2 - 1) / 120)) ∧
      DifferentiableOn ℂ A (Metric.ball 0 1) ∧
      (∀ ζ : ℂ, IsOfFinOrder ζ → ∀ n : ℕ, orderOf ζ ≤ n + 1 →
        ∏ j ∈ Finset.Icc (n + 1) (2 * n + 1), (1 - ζ ^ j) = 0) ∧
      W 1 = 0 ∧
      (∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
          [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M),
        Kirby.IsSurgery
            (⟨Knot.leftTrefoil.toSphere, fun _ => -1⟩ :
              Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o →
          ∀ ζ : ℂ, IsOfFinOrder ζ → ζ ≠ 1 →
            ∀ τ : ℂ, WRT.IsHomologySphereValue ζ M o τ ↔ W ζ = ζ * (ζ - 1) * τ) ∧
      (∀ ζ : ℂ, IsOfFinOrder ζ →
        Tendsto (fun t : ℝ => A (ζ * exp (-(t : ℂ)))) (𝓝[>] 0) (𝓝 (2 * (1 - W ζ)))) ∧
      (∀ τ : ℂ, 0 < τ.im → θ τ = exp (Real.pi * I * τ / 60) * A (exp (2 * Real.pi * I * τ))) ∧
      (∀ x : ℚ, Tendsto (fun t : ℝ => θ ((x : ℂ) + t * I)) (𝓝[>] 0) (𝓝 (f x))) ∧
      ∃ (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle), IsQuantumModularForm (1 / 2) Γ v f ∧
        ∀ γ : Γ, 0 < γ.1.1 1 0 → ∃ h : ℝ → ℂ,
          AnalyticOnNhd ℝ h {x : ℝ | 0 < (γ.1.1 1 0 : ℝ) * x + γ.1.1 1 1} ∧
            ∀ x : ℚ, 0 < (γ.1.1 1 0 : ℚ) * x + γ.1.1 1 1 →
              h x = f x - (v γ : ℂ) * ((γ.1.1 1 0 : ℂ) * x + γ.1.1 1 1) ^ (-(1 / 2) : ℂ) *
                f (((γ.1.1 0 0 : ℚ) * x + γ.1.1 0 1) / ((γ.1.1 1 0 : ℚ) * x + γ.1.1 1 1)) := by
  sorry

/-- **Hikami and Kirillov.**  For coprime `s, t ≥ 2` let `χ` be the even sign of period `2st` of the
label `(s - 1, 1)` of the minimal model,
`Φ` the Eichler integral and `m = st - s - t`.  The radial limit `f` of `Φ` exists at every
rational number, its values at `1/N` give the invariants of Kashaev of the torus knot `T(s,t)`,
equivalently as radial limits of a series with integral exponents, and `f` is a quantum modular
form of weight `3/2` with roots of unity as multiplier.  The chirality is that for which the
trefoil `T(2,3)` gives `∑ (ζ;ζ)_k`, times `ζ` by the convention below; the mirror image gives the
complex conjugates.

The Kashaev–Hikami number is `∑ (ζ;ζ)_k` for the trefoil, `ζ = e^(2πi/N)`, and the root of unity
is written out.

Convention: Kashaev's invariant has framing 0 and is 1 on the unknot, `T(s,t)` right-handed; Kashaev–Hikami's, as we read it, is it times `ζ^(-(s-1)(t-1)/2)`, else the claim as we formalise it fails (trefoil, `N = 2`: `-3`, `3`); `(cx + d)^(-3/2)` is the boundary value from the lower half-plane on both sides of the pole.

Catalogue: qt-thm-w-kashaev-invariants-of-torus-knots-as-radial-limi
First proved or stated (we believe): Hikami, Kirillov (2003), Torus Knot and Minimal Model. -/
theorem kashaev_torusKnot_radialLimit (s t : ℕ) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (h : Int.gcd (s : ℤ) (t : ℤ) = 1) :
    let χ : ℤ → ℂ := fun n => minimalModelSign s t (s - 1) 1 n
    let m : ℕ := s * t - s - t
    let Φ : ℂ → ℂ := fun τ =>
      ∑' n : ℕ, (n : ℂ) * χ n * exp (2 * Real.pi * I * τ * n ^ 2 / (4 * s * t))
    (∀ (h₀ : Int.gcd ((2 : ℕ) : ℤ) ((3 : ℕ) : ℤ) = 1) (N : ℕ), 1 ≤ N →
        let ζ : ℂ := exp (2 * Real.pi * I / N)
        Kashaev.ofLink (Knot.torusKnot (2 : ℕ) (3 : ℕ) h₀) N =
          ζ * ∑ k ∈ Finset.range N, ∏ j ∈ Finset.range k, (1 - ζ ^ (j + 1))) ∧
      (∀ N : ℕ, Kashaev.ofLink (Knot.torusKnot s t h).sphereMirror N =
        conj (Kashaev.ofLink (Knot.torusKnot s t h) N)) ∧
      (∀ (e : ℤˣ × ℤˣ) (n : ℤ), n ≡ s * t - e.1 * s - e.2 * t [ZMOD 2 * s * t] →
        χ n = ((e.1 * e.2 : ℤˣ) : ℂ)) ∧
      (∀ n : ℤ, χ (n + 2 * s * t) = χ n ∧ χ (-n) = χ n) ∧
      (∀ n : ℕ, χ n ≠ 0 → m ^ 2 ≤ n ^ 2 ∧ 4 * s * t ∣ n ^ 2 - m ^ 2) ∧
      ∃ f : ℚ → ℂ,
        (∀ x : ℚ, Tendsto (fun y : ℝ => Φ ((x : ℂ) + y * I)) (𝓝[>] 0) (𝓝 (f x))) ∧
          (∀ N : ℕ, 1 ≤ N →
            let ζ : ℂ := exp (2 * Real.pi * I / N)
            Kashaev.ofLink (Knot.torusKnot s t h) N =
                ζ ^ ((s - 1) * (t - 1) / 2) *
                  (-(1 / 2) * exp (-(2 * Real.pi * I * m ^ 2) / (4 * s * t * N)) * f (1 / N)) ∧
              Tendsto
                (fun u : ℝ => ζ ^ ((s - 1) * (t - 1) / 2) *
                  (-(1 / 2) * ∑' n : ℕ, (n : ℂ) * χ n *
                    (ζ * exp (-(u : ℂ))) ^ ((n ^ 2 - m ^ 2) / (4 * s * t))))
                (𝓝[>] 0) (𝓝 (Kashaev.ofLink (Knot.torusKnot s t h) N))) ∧
          ∃ (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle),
            IsQuantumModularForm (3 / 2) Γ v f ∧ ∀ γ, IsOfFinOrder (v γ) := by
  sorry

/-- **Zagier's strange identity.**  `F ξ = ∑ (ξ;ξ)_n` is a finite sum at a root of unity, and it is
the radial limit of `Φ q = -(1/2) ∑ n χ(n) q^((n²-1)/24)`, `χ` the character modulo `12`.  The
function `φ x = e^(πix/12) F(e^(2πix))` on the rational numbers is a quantum modular form of
weight `3/2`, as the two equations state.

Catalogue: qt-thm-w-zagier-s-strange-identity-for-the-kontsevich-ser
First proved or stated (we believe): Zagier (2001), Vassiliev invariants and a strange identity related to the Dedekind eta-function. -/
theorem zagier_strangeIdentity :
    let χ : ℕ → ℂ := fun n =>
      if n % 12 = 1 ∨ n % 12 = 11 then 1 else if n % 12 = 5 ∨ n % 12 = 7 then -1 else 0
    let Φ : ℂ → ℂ := fun q => -(1 / 2) * ∑' n : ℕ, (n : ℂ) * χ n * q ^ ((n ^ 2 - 1) / 24)
    let F : ℂ → ℂ := fun ξ =>
      ∑ n ∈ Finset.range (orderOf ξ), ∏ j ∈ Finset.range n, (1 - ξ ^ (j + 1))
    let φ : ℚ → ℂ := fun x => exp (Real.pi * I * x / 12) * F (exp (2 * Real.pi * I * x))
    (∀ n : ℕ, χ n ≠ 0 → n ^ 2 % 24 = 1) ∧
      (∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (n : ℂ) * χ n * q ^ ((n ^ 2 - 1) / 24)) ∧
      (∀ ξ : ℂ, IsOfFinOrder ξ →
        (∀ n : ℕ, orderOf ξ ≤ n → ∏ j ∈ Finset.range n, (1 - ξ ^ (j + 1)) = 0) ∧
          Tendsto (fun t : ℝ => Φ (ξ * exp (-(t : ℂ)))) (𝓝[>] 0) (𝓝 (F ξ))) ∧
      (∀ x : ℚ, φ (x + 1) = exp (Real.pi * I / 12) * φ x) ∧
      ∃ g : ℝ → ℂ, AnalyticOnNhd ℝ g {x : ℝ | x ≠ 0} ∧
        ∀ x : ℚ, x ≠ 0 → φ x + (I * x) ^ (-(3 / 2) : ℂ) * φ (-1 / x) = g x := by
  sorry

end QuantumModular
