/-
Transversal sections of a vector field, and sections that every trajectory meets once at most.
-/
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Transversal sections of a vector field

A transversal section of a vector field is a hypersurface that the field crosses.  In a small region
a trajectory meets it once at most; in a larger region this is an additional condition.  The
surfaces that separate the critical points of a gradient-like field satisfy it away from the stable
and the unstable sets which they do not meet.

## Main definitions

* `Published3.Dynamics.IsTransversalSection v S`: the set `S` is a transversal section of `v`.
* `Published3.Dynamics.IsCrossSection v U S`: moreover `S` lies in the region `U`, and a trajectory
  in `U` meets it once at most.
-/

open Filter Set
open scoped Manifold Topology ContDiff

namespace Published3.Dynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M]

/-- The set `S` is a **transversal section** of the vector field `v` on the manifold `M`: a smooth
hypersurface to which the field is nowhere tangent.  Near each of its points `x` it is the zero set
of a smooth function `g` whose derivative along the field does not vanish at `x`.

See more: standard notion (Palis and de Melo, Geometric Theory of Dynamical Systems) -/
def IsTransversalSection (v : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (S : Set M) : Prop :=
  ∀ x ∈ S, ∃ g : M → ℝ, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g x ∧
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x (v x) ≠ (0 : ℝ) ∧ ∀ᶠ y in 𝓝 x, y ∈ S ↔ g y = 0

/-- The set `S` is a **local cross-section** of the vector field `v` in the region `U`: a
transversal section in `U` that a trajectory meets once at most, as long as it stays in `U`.

See more: standard notion (Palis and de Melo, Geometric Theory of Dynamical Systems)
Original citation: Bhatia, Szegő, Stability Theory of Dynamical Systems.
See more: standard notion (the sections of tubes; Artigue, Discrete and continuous topological dynamics,
arXiv:1502.02691, Section 2, before Definition 2.16)
Convention: the transversal sections of the book are used in a flow box, where a trajectory meets them once at most; here the region is any set, and this is asked; as there, a trajectory in the region need not meet the section, which in a tube it does. -/
structure IsCrossSection (v : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (U S : Set M) : Prop where
  /-- It is a transversal section. -/
  isTransversalSection : IsTransversalSection v S
  /-- It lies in the region. -/
  subset : S ⊆ U
  /-- A trajectory that stays in the region between two times cannot meet it at both. -/
  eq_of_mem : ∀ (γ : ℝ → M) (a b : ℝ), a ≤ b → IsMIntegralCurveOn γ v (Icc a b) →
    (∀ t ∈ Icc a b, γ t ∈ U) → γ a ∈ S → γ b ∈ S → a = b

end Published3.Dynamics
