import Canon.QuantumTeichmuller.Admissible
import Canon.QuantumTeichmuller.PartitionFunction
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# Tetrahedral weights and the partition function

The weight of a shaped tetrahedron made from Faddeev's quantum dilogarithm, its growth, the
convergence of the partition function of an admissible shaped triangulation, and its absolute
convergence in closed triangulations where the weights decay.

## Main statements

* `QuantumTeichmuller.tetrahedralWeight_partition_converges`: the bounds on the weight, its
  temperedness, and the convergence of the partition function.
-/

open Complex Filter MeasureTheory Topology
open scoped ContDiff SchwartzMap

namespace QuantumTeichmuller

/-- **Andersen–Kashaev tetrahedral weights and the partition function.**  Let `0 < ℏ`,
`Q = ℏ ^ (-1/2)`, `b + b⁻¹ = Q` and `c_b = iQ/2`.  Replacing `b` by `b⁻¹` does not change `Φ_b`.
(i) For `0 < a`, `0 < c`, `a + c < 1/2` the function `g_{a,c}`, an exponential divided by one
quantum dilogarithm, is real analytic and decays exponentially at both ends, with the stated
bounds.  (ii) The weight of a shaped tetrahedron of either sign, the function `w` against the delta
factor of `y₁ = y₀ + y₂`, is a tempered distribution.  (iii) The partition function of every
admissible shaped triangulation, with or without boundary, converges and is a tempered distribution
in the variables of the boundary faces, so a number if there are none.  It is the product of the
weights, glued by their delta factors and integrated over the face variables: for the delta function
one takes `c ρ(c s)` with `c` large, and the integral is a limit of integrals cut off far out.  (iv)
For a closed shaped triangulation with `ℓ` surjective and `Λ` positive on the non-zero vectors of
`ker ℓ`, the product `f` of the weights without their delta factors is continuous and decays
exponentially on `ker ℓ`.  It is integrable against the constraint measure, the normalised Haar
measure of `ker ℓ`, and its integral is the partition function.

First proved or stated (we believe): Andersen, Kashaev (2011), A TQFT from quantum Teichmüller theory.
See more: andersen-kashaev-tqft-quantum-teichmuller p.23
Catalogue: qt-thm-w-andersenkashaev-tetrahedral-weight-and-partition
Convention: `b` is any root of `b + b⁻¹ = Q`, which includes the choices of the text and their inverses; the pairs of opposite edges are indexed `0`, `1`, `2` for `α₁`, `α₂`, `α₃`. -/
theorem tetrahedralWeight_partition_converges (ħ : ℝ) (hħ : 0 < ħ) (b : ℂ)
    (hb : b + b⁻¹ = (((Real.sqrt ħ)⁻¹ : ℝ) : ℂ)) :
    let Q : ℝ := (Real.sqrt ħ)⁻¹
    let cb : ℂ := I * Q / 2
    let g : ℝ → ℝ → ℝ → ℂ := fun a c x =>
      let φ : ℝ := 4 * a * c + 2 * (a - c) / 3 - (2 * ħ + 1) / 6
      exp (2 * Real.pi * Q * c * x) * exp (I * Real.pi * φ / (4 * ħ)) /
        faddeevPhiC b (x - cb + 2 * cb * a)
    let w : ℤˣ → (Fin 3 → ℝ) → (Fin 4 → ℝ) → ℂ := fun ε α y =>
      let k : ℂ := exp (2 * Real.pi * I * y 0 * (y 3 - y 2)) *
        g (α 0 / (2 * Real.pi)) (α 2 / (2 * Real.pi)) (y 3 - y 2)
      if ε = 1 then k else starRingEnd ℂ k
    (∀ z : ℂ, faddeevPhiC b⁻¹ z = faddeevPhiC b z) ∧
    (∀ a c : ℝ, 0 < a → 0 < c → a + c < 1 / 2 →
      AnalyticOnNhd ℝ (g a c) Set.univ ∧
      ∃ C : ℝ, (∀ x ≤ 0, ‖g a c x‖ ≤ C * Real.exp (2 * Real.pi * Q * c * x)) ∧
        ∀ x ≥ 0, ‖g a c x‖ ≤ C * Real.exp (-(Real.pi * Q * (1 - 2 * a - 2 * c) * x))) ∧
    (∀ (ε : ℤˣ) (α : Fin 3 → ℝ), (∀ j, 0 < α j) → ∑ j, α j = Real.pi →
      ∃ Z : 𝓢'(Fin 4 → ℝ, ℂ), ∀ φ : 𝓢(Fin 4 → ℝ, ℂ),
        Integrable (fun y => w ε α y * φ y) deltaFactor ∧
        Z φ = ∫ y, w ε α y * φ y ∂deltaFactor ∧
        Z φ = tetrahedralWeight b ε (α 0 / Real.pi) (α 2 / Real.pi) φ) ∧
    (∀ (X : OrderedTriangulation) (α : X.Shape), X.IsAdmissible →
      ∃ Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ, α.IsConvergent b ∧
        (∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ), Z φ = α.partitionFunction b φ) ∧
        ∀ (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) (ρ : ℝ → ℝ) (χ : (X.Face → ℝ) → ℂ),
          Continuous ρ → HasCompactSupport ρ → (∀ s, 0 ≤ ρ s) → ∫ s, ρ s = 1 →
          ContDiff ℝ ∞ χ → HasCompactSupport χ → χ 0 = 1 →
          ∃ J : ℕ → ℂ, (∀ N : ℕ, Tendsto (fun c : ℝ => ∫ x : X.Face → ℝ,
            (∏ t, (c * ρ (c * (x (X.face t 0) - x (X.face t 1) + x (X.face t 2))) : ℝ) *
              w (X.sign t) (α.angle t) fun i => x (X.face t i)) *
            (φ (X.boundaryValues x) * χ ((1 / ((N : ℝ) + 1)) • x))) atTop (𝓝 (J N))) ∧
            Tendsto J atTop (𝓝 (Z φ))) ∧
    ∀ (X : OrderedTriangulation) (α : X.Shape), X.IsClosed →
      let ℓ : (X.Face → ℝ) →ₗ[ℝ] (X.Tet → ℝ) := LinearMap.pi fun t =>
        (LinearMap.proj (X.face t 0) : (X.Face → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj (X.face t 1) +
          LinearMap.proj (X.face t 2)
      let f : (X.Face → ℝ) → ℂ := fun x =>
        ∏ t, w (X.sign t) (α.angle t) fun i => x (X.face t i)
      let Λ : (X.Face → ℝ) → ℝ := fun x => ∑ t,
        let a := α.angle t 0 / (2 * Real.pi)
        let c := α.angle t 2 / (2 * Real.pi)
        let u := x (X.face t 3) - x (X.face t 2)
        if u ≤ 0 then -(2 * Real.pi * Q * c * u) else Real.pi * Q * (1 - 2 * a - 2 * c) * u
      Function.Surjective ℓ → (∀ x ∈ LinearMap.ker ℓ, x ≠ 0 → 0 < Λ x) →
        ContinuousOn f (LinearMap.ker ℓ : Set (X.Face → ℝ)) ∧
        (∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧
          ∀ x ∈ LinearMap.ker ℓ, ‖f x‖ ≤ K * Real.exp (-(κ * ‖x‖))) ∧
        Integrable f X.constraintMeasure ∧
        α.partitionFunction b (fun _ => 1) = ∫ x, f x ∂X.constraintMeasure := by
  sorry

end QuantumTeichmuller
