/-
Lagrangian submanifolds of matchings in the fibres of the slice.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Transport
import Canon.SymplecticKhovanov.Slice
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Lagrangian submanifolds of matchings

Disjoint arcs in the plane that join the eigenvalues in pairs have a Lagrangian in the fibre of the
slice, an iterated vanishing cycle.  The ends of the first arc come together along
it, the Lagrangian of the later arcs is carried into the singular locus of the fibre over the
collision, and its relative vanishing cycle is transported back.

## Main definitions

* `SymplecticKhovanov.IsMatchingLagrangian n δ L`.
* `SymplecticKhovanov.IsNestedMatchingLagrangian n μ L`: the case of concentric arcs.
-/

open EmbeddedKahler Set Filter
open scoped ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ}

/-- The endpoints of the arcs: the arc `k`, for times in `[0, 1]`, runs from the endpoint `2 k` to
the endpoint `2 k + 1`. -/
def endpoints (δ : Fin n → ℝ → ℂ) (j : Fin (2 * n)) : ℂ :=
  δ ⟨j.val / 2, by omega⟩ (j.val % 2 : ℕ)

/-- The arcs `δ 0, …, δ (n - 1)` in the plane, parametrised by `[0, 1]`, are a crossingless matching
of their endpoints, in this order: they are smoothly embedded and disjoint.  Near its midpoint each
is a straight line, run with constant speed. -/
def IsCrossinglessMatching (δ : Fin n → ℝ → ℂ) : Prop :=
  (∀ k, ContDiff ℝ ∞ (δ k) ∧ InjOn (δ k) (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, deriv (δ k) s ≠ 0) ∧
    ∃ v : ℂ, ∀ᶠ s : ℝ in 𝓝 (1 / 2), δ k s = δ k (1 / 2) + (s - 1 / 2) * v) ∧
  Pairwise fun k l => Disjoint (δ k '' Icc 0 1) (δ l '' Icc 0 1)

/-- The endpoints at the time `s` of the collision: those of the first arc have moved along it,
each by `s / 2`, to meet at its midpoint at the time `1`. -/
def collision (δ : Fin (n + 1) → ℝ → ℂ) (s : ℝ) : Fin (2 * (n + 1)) → ℂ :=
  endpoints (Function.update δ 0 fun r => δ 0 (s / 2 + r * (1 - s)))

/-- The loci in the slice through which the Lagrangian of the later arcs is carried.  The other
eigenvalues are the endpoints of these arcs, and the double one moves from their mean, along a
straight line, to the midpoint of the first arc; the mean of all is subtracted at each time. -/
def lociPath (δ : Fin (n + 1) → ℝ → ℂ) (s : ℝ) : Set (Slice (n + 1)) :=
  let μ := endpoints fun k => δ k.succ
  let c := (∑ j, μ j) / (2 * n)
  let d := (1 - s) * c + s * δ 0 (1 / 2)
  let m := (d + n * c) / (n + 1)
  doubleLocus n (d - m) fun j => μ j - m

/-- The subset `L` of the fibre over the endpoints of the ordered arcs `δ` is a Lagrangian of this
matching, by induction on the number of arcs.  For no arc it is the point.  Else a Lagrangian of
the later arcs is embedded as matrices with double eigenvalue `0` and carried by rescaled
transport, while its configuration is translated, to the singular locus of the fibre over the
collision of the ends of the first arc; its relative vanishing cycle, at a time of this collision,
is carried back by rescaled transport.

See more: seidel-smith-link-invariant-symplectic p.38 ; seidel-smith-link-invariant-symplectic p.39
Convention: the Kähler form is the flat one of the matrices, with a quarter of the squared norm as potential; configurations are translated along straight lines; existence and uniqueness up to isotopy are not built in. -/
def IsMatchingLagrangian : (n : ℕ) → (Fin n → ℝ → ℂ) → Set (Slice n) → Prop
  | 0, _, L => L = univ
  | n + 1, δ, L => IsCrossinglessMatching δ ∧
      ∃ (L' : Set (Slice n)) (c σ : ℝ) (U : Slice (n + 1) → ℝ → Slice (n + 1))
        (s₀ : ℝ) (V : Set (Slice (n + 1))) (c' σ' : ℝ)
        (U' : Slice (n + 1) → ℝ → Slice (n + 1)),
        IsMatchingLagrangian n (fun k => δ k.succ) L' ∧
        IsRescaledTransport (lociPath δ) c σ U ∧ (∀ y ∈ L', ‖y‖ ^ 2 / 4 ≤ c) ∧
        0 ≤ s₀ ∧
        IsRelativeVanishingCycle (fun s => fibre (n + 1) (collision δ s))
          ((fun y => U (extendByZero n y) (1 + σ)) '' L') s₀ V ∧
        IsRescaledTransport (fun r => fibre (n + 1) (collision δ (s₀ * (1 - r)))) c' σ' U' ∧
        (∀ y ∈ V, ‖y‖ ^ 2 / 4 ≤ c') ∧
        L = (fun y => U' y (1 + σ')) '' V

/-- The height of an arch over `[0, 1]`: concave, zero at both ends and one near the middle. -/
def arch (s : ℝ) : ℝ :=
  1 - Real.exp 2 * (expNegInvGlue (1 / 2 - 2 * s) + expNegInvGlue (2 * s - 3 / 2))

/-- The concentric arcs in the upper half plane that join `2 n` increasing real points, the middle
two first, then the two around these, and so on. -/
def nestedArcs (μ : Fin (2 * n) → ℝ) (k : Fin n) (s : ℝ) : ℂ :=
  μ ⟨n - 1 - k.val, by omega⟩ + (μ ⟨n + k.val, by omega⟩ - μ ⟨n - 1 - k.val, by omega⟩) *
    (s + arch s * Complex.I)

/-- The subset `L` of the fibre over the real eigenvalues `μ₁ < … < μ_{2n}` is a Lagrangian of the
nested matching, whose arcs in the upper half plane join `μ_i` to `μ_{2n+1-i}`.

See more: seidel-smith-link-invariant-symplectic p.41 ; seidel-smith-link-invariant-symplectic p.39 ; seidel-smith-link-invariant-symplectic p.38
Convention: the inner arcs collide first; concentric arcs of one shape are taken; all others are isotopic to them, and so are their Lagrangians; `μ` is meant with sum zero. -/
def IsNestedMatchingLagrangian (n : ℕ) (μ : Fin (2 * n) → ℝ) (L : Set (Slice n)) : Prop :=
  StrictMono μ ∧ IsMatchingLagrangian n (nestedArcs μ) L

end SymplecticKhovanov
