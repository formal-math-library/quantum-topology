import Canon.Topology.Homotopy.Cofibration.Based
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.Homotopy.Equiv

open Bundle Set
open scoped ContinuousMap unitInterval

universe u v

namespace Bundle

variable (𝕜 : Type*) {B : Type*} (F : Type*) (E : B → Type*) [Semiring 𝕜] [TopologicalSpace 𝕜]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)] [TopologicalSpace B]
  [TopologicalSpace (TotalSpace F E)]

/-- A family `E : B → Type*` of `𝕜`-modules, with a topology on its total space
`E(ξ) = Bundle.TotalSpace F E` and projection `π`, is a *vector bundle* (of locally constant
rank): every `b ∈ B` lies in the open base set `U` of a trivialization
`e : π⁻¹(U) ≅ U × 𝕜ⁿ` (a homeomorphism over `U`, Mathlib's `Bundle.Trivialization`) for some
`n ≥ 0`, such that on each fibre over `x ∈ U` the map `v ↦ (e ⟨x, v⟩).2 : E x → 𝕜ⁿ` is
linear; it is then a linear bijection, so each fibre is an `n`-dimensional vector space with the
structure transported from any chart. The rank `n` may change from chart to chart; it is constant
exactly when `ξ` is an `n`-plane bundle, which is Mathlib's `VectorBundle 𝕜 (Fin n → 𝕜) E`. The
rank `0` is allowed, and over the empty base every family is a vector bundle. `F` only indexes
the total space and plays no role.
Original citation: Hatcher, Vector Bundles and K-Theory, p. 1.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.1; §3.1 (locally
constant rank).
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (opening definition).
See more: Bauer, Characteristic classes in topology, geometry, and algebra, §2.1, Definition (local
triviality of vector bundles); Robbin and Salamon, Introduction to Differential Topology.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Exercise 59.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Definition 54.2; Landsman, Lecture
Notes on C-star-Algebras, arXiv:math-ph/9807030, Definition 3.1.2; Freed, Bordism: old and new,
Definition 25.19.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, §2.1, Definition (local
triviality of vector bundles); Robbin and Salamon, Introduction to Differential Topology.
Catalogue: ht-def-vector-bundle. -/
def IsLocallyTrivialVectorBundle : Prop :=
  ∀ b : B, ∃ (n : ℕ) (e : Trivialization (Fin n → 𝕜) (π F E)), b ∈ e.baseSet ∧
    ∀ x ∈ e.baseSet, IsLinearMap 𝕜 fun v : E x => (e ⟨x, v⟩).2

end Bundle

/-- A map `p : E → B` is a *`k`-spherical fibration* if it is a fibration in the sense of
Hurewicz (continuous, with the homotopy lifting property; the library's
`ContinuousMap.IsHFibration`) each of whose fibres `p⁻¹(b)`, with the subspace topology, has the
homotopy type of the `k`-sphere `Sᵏ = {x ∈ ℝᵏ⁺¹ | ‖x‖ = 1}`. The homotopy lifting property: for
every space `X` (in `Type (max u v)`), every map `f₀ : X → E` and every homotopy
`H : X × I → B` with `H(x, 0) = p(f₀ x)`, there is a homotopy `H̃ : X × I → E` with
`H̃(x, 0) = f₀ x` and `p ∘ H̃ = H`; the lift need not be unique. Here
`k ≥ 0`, and `Sᵏ` being nonempty, `p` is onto. Over the empty base the map from the empty space
is a `k`-spherical fibration for every `k`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Lück, A Basic Introduction to Surgery Theory, §3.2.2; Ranicki, Algebraic and Geometric
Surgery.
Catalogue: ht-def-spherical-fibration-2. -/
structure IsSphericalFibration (k : ℕ) {E : Type u} {B : Type v} [TopologicalSpace E]
    [TopologicalSpace B] (p : E → B) : Prop where
  /-- The projection is continuous. -/
  continuous : Continuous p
  /-- Homotopy lifting: `p` is a Hurewicz fibration, so a homotopy into `B` whose start lifts to
  `E` lifts, extending the given lift of its start. -/
  isHFibration : ContinuousMap.IsHFibration ⟨p, continuous⟩
  /-- Each fibre `p⁻¹(b)` is homotopy equivalent to `Sᵏ ⊆ ℝᵏ⁺¹`. -/
  fiber_homotopyEquiv : ∀ b : B,
    Nonempty (p ⁻¹' {b} ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
