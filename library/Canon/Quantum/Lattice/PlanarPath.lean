/-
Gapped paths of interactions of the quantum spin systems on the square lattice.
-/
import Canon.Quantum.Lattice.KuboHall
import Canon.Quantum.Lattice.OnSite
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Gapped paths of interactions on the square lattice

Two interactions on `ℤ²` with unique gapped ground states are in one phase when a smooth path of
such interactions joins them, along which the ground state varies smoothly on almost local
elements.  Those in the phase of a product state are the short-range entangled ones.

## Main definitions

* `Quantum.Lattice.planarCone θ`: the double cone around the first axis.
* `Quantum.Lattice.IsQuasiLocalAlgebra.IsAutOn`: automorphisms of the algebra of a region,
  extended by the identity.
* `Quantum.Lattice.IsQuasiLocalAlgebra.IsTraceExpectation`: the conditional expectation onto a
  finite volume for the trace state.
* `Quantum.Lattice.IsQuasiLocalAlgebra.tailNorm`: the norms `‖·‖_f` of almost local elements.
* `Quantum.Lattice.IsQuasiLocalAlgebra.IsGappedPath`: paths of interactions with unique gapped
  ground states.
* `Quantum.Lattice.IsQuasiLocalAlgebra.IsShortRangeEntangled`: interactions joined by such a path
  to a trivial one.
-/

open Filter Topology Set
open scoped ENNReal

namespace Quantum.Lattice

/-- The double cone `C_θ` around the first axis of the square lattice: the sites `(x, y)` with
`|y| cos θ ≤ sin θ |x|`.

See more: ogata-h-3-g p.6
Convention: meant for `0 < θ ≤ π/2`; below `π/2` the condition is the source's `|y| ≤ tan θ |x|`, written without division, and at `π/2`, where the tangent has no value, it holds everywhere, so `C_{π/2}` is the whole lattice, as in the source's `C_{(θ, π/2]}`; the origin belongs to every cone. -/
def planarCone (θ : ℝ) : Set (Fin 2 → ℤ) :=
  {p | |(p 1 : ℝ)| * Real.cos θ ≤ Real.sin θ * |(p 0 : ℝ)|}

namespace IsQuasiLocalAlgebra

variable {A : Type*} [CStarAlgebra A]

section Region

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- The automorphism `η` of the whole algebra is an automorphism of the algebra of `Γ` tensored
with the identity on the other sites: it maps the algebra of `Γ` onto itself and fixes that of
the complement.

See more: ogata-h-3-g p.3
Convention: an automorphism of the algebra of a region is identified with its extension by the identity, as in the source. -/
def IsAutOn (hι : IsQuasiLocalAlgebra d ι) (Γ : Set V) (η : A ≃⋆ₐ[ℂ] A) : Prop :=
  η '' (hι.regionAlgebra Γ : Set A) = hι.regionAlgebra Γ ∧ ∀ a ∈ hι.regionAlgebra Γᶜ, η a = a

/-- The element `b` is the image of `a` under the conditional expectation onto the finite volume
`X` with respect to the trace state: an element of `X` with the same values as `a` against every
element of `X` in every tracial state.

See more: ogata-h-3-g p.4
Convention: the quasi-local algebra has exactly one tracial state, whose restriction to a finite volume is faithful, so there is exactly one such element. -/
def IsTraceExpectation (_hι : IsQuasiLocalAlgebra d ι) (X : Finset V) (a b : A) : Prop :=
  b ∈ Set.range (ι X) ∧ ∀ τ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState τ →
    (∀ x y, τ (x * y) = τ (y * x)) → ∀ c, τ (b * ι X c) = τ (a * ι X c)

end Region

variable {n : ℕ} {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- The norm `‖a‖_f = ‖a‖ + sup_N ‖a - Π_N a‖ / f N`, with `Π_N` the trace expectation onto the
square `[-N, N]²` and `N ≥ 1`; the elements where it is finite make up the domain `D_f`.

See more: ogata-h-3-g p.4
Convention: meant for `f` positive at the natural numbers from `1` on; the value is an extended non-negative real, infinite outside `D_f`. -/
noncomputable def tailNorm (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (f : ℝ → ℝ) (a : A) : ℝ≥0∞ :=
  ENNReal.ofReal ‖a‖ + ⨆ (N : ℕ) (b : A) (_ : 1 ≤ N)
    (_ : hι.IsTraceExpectation (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) N) a b),
      ENNReal.ofReal (‖a - b‖ / f N)

/-- `Φ` is a path of interactions with unique gapped ground states, as in the definition of
the phases: self-adjoint terms of one finite range, continuously differentiable in the parameter,
bounded with `|X|` times their derivatives, with uniformly convergent difference quotients, one
gap for all parameters, and ground states differentiable on the elements of `D_ζ`,
`ζ t = exp (-t ^ η)`, with derivative bounded by a multiple of the norm `‖·‖_ζ`.

See more: ogata-h-3-g p.5
Convention: the parameter runs over `[0, 1]`, derivatives are within it, the diameter is Euclidean; the gap is `IsGappedGroundState`, for a unique ground state the gap of the GNS Hamiltonian above a simple lowest eigenvalue `0`. -/
structure IsGappedPath (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (Φ : ℝ → ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X) : Prop where
  /-- The terms are self-adjoint. -/
  isSelfAdjoint : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X)
  /-- They have one finite range. -/
  range : ∃ R : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ X : Finset (Fin 2 → ℤ),
    (∃ x ∈ X, ∃ y ∈ X, R ≤ Real.sqrt (((x 0 - y 0 : ℤ) : ℝ) ^ 2 + ((x 1 - y 1 : ℤ) : ℝ) ^ 2)) →
      Φ s X = 0
  /-- Every term is continuously differentiable. -/
  contDiffOn : ∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1)
  /-- The terms, and their derivatives times the size of their support, are bounded. -/
  bounded : ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ X,
    ‖Φ s X‖ + X.card * ‖derivWithin (fun r => Φ r X) (Icc 0 1) s‖ ≤ C
  /-- The difference quotients converge uniformly. -/
  uniform : ∀ δ > 0, ∃ ε > 0, ∀ X, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    s ≠ t → |s - t| < ε →
      ‖(s - t)⁻¹ • (Φ s X - Φ t X) - derivWithin (fun r => Φ r X) (Icc 0 1) t‖ ≤ δ
  /-- The ground states are unique, have one gap and vary smoothly. -/
  groundState : ∃ (ω : ℝ → A →ₗ[ℂ] ℂ) (γ : ℝ),
    (∀ s ∈ Icc (0 : ℝ) 1, IsGappedGroundState ι (Φ s) (ω s) γ ∧
      ∀ φ, IsGroundState ι (Φ s) φ → φ = ω s) ∧
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ a, hι.tailNorm (fun t => Real.exp (-t ^ η)) a < ⊤ →
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ D : ℂ, HasDerivWithinAt (fun r => ω r a) D (Icc 0 1) s ∧
        ‖D‖ ≤ C * (hι.tailNorm (fun t => Real.exp (-t ^ η)) a).toReal

/-- The interaction `Φ` is short-range entangled: a gapped path joins to it a trivial interaction,
the on-site one of a Hermitian matrix whose lowest eigenvalue is simple.

See more: ogata-h-3-g p.5
Convention: the path need not keep any symmetry; the source fixes one trivial interaction and notes that the choice does not matter, here any with one matrix at all sites is allowed. -/
def IsShortRangeEntangled (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X) : Prop :=
  ∃ (h : Matrix (Fin n) (Fin n) ℂ) (e : ℝ)
    (Ψ : ℝ → ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X),
    h.IsHermitian ∧ IsLeast {μ : ℝ | Module.End.HasEigenvalue (Matrix.toLin' h) (μ : ℂ)} e ∧
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' h) (e : ℂ)) = 1 ∧
    hι.IsGappedPath Ψ ∧ (∀ X, Ψ 1 X = Φ X) ∧
    (∀ x, Ψ 0 {x} = productOp fun _ => h) ∧ ∀ X : Finset (Fin 2 → ℤ), X.card ≠ 1 → Ψ 0 X = 0

end IsQuasiLocalAlgebra

end Quantum.Lattice
