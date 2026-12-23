/-
Infinitesimal deformations of the representations of a group in a Lie group.
-/
import Canon.Goldman.RepresentationSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RepresentationTheory.Invariants

/-!
# Infinitesimal deformations of representations

A representation `φ` of a group `π` in a Lie group `G` makes the Lie algebra of `G` a `π`-module,
through the adjoint representation.  The derivatives of the families of representations through
`φ` are 1-cocycles of `π` with values in this module.  When `π` is the fundamental group of a closed
surface, the classes of these cocycles form the tangent space of `Hom(π, G)/G` at a good class, and
its dimension is known.

## Main definitions

* `Published2.RepresentationSpace.adjointModule I φ`: the `π`-module.
* `Published2.RepresentationSpace.variation I J ψ x v`: the derivative of a family `ψ` of
  representations at `x` along the tangent vector `v`.
* `Published2.RepresentationSpace.surfaceQuotientDim I G p`: the dimension of `Hom(π, G)/G` for a
  closed surface of genus `p`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.RepresentationSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] {π : Type*} [Group π]

/-- The Lie algebra of the Lie group `G` as a module of the group `π`, by means of a homomorphism
`φ : π → G`: an element `γ` of `π` acts as `Ad (φ γ)`.  It is the module of coefficients for the
cohomology of `π` that governs the deformations of `φ`.

See more: goldman-symplectic-nature p.4 -/
def adjointModule [LieGroup I ∞ G] (φ : π →* G) : Representation 𝕜 π (GroupLieAlgebra I G) :=
  (LieGroup.adRepresentation I G).comp φ

/-- The **infinitesimal deformation** given by a family `ψ` of homomorphisms from `π` to the Lie
group `G`, with parameters in a manifold `P`, at the parameter `x` in the direction of the tangent
vector `v` of `P`: it sends `γ` to the derivative at `x` along `v` of the function
`y ↦ ψ y γ * (ψ x γ)⁻¹`, an element of the Lie algebra of `G`.  When the values of `ψ` are
differentiable, it is a 1-cocycle of `π` in the module `adjointModule I (ψ x)`.

See more: goldman-symplectic-nature p.4
Convention: the source has a path of homomorphisms; here the parameters form any manifold, and one of them is varied along a tangent vector. Velocities are moved to the identity from the right. Where a value is not differentiable at `x`, the derivative is `0`. -/
def variation {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {N : Type*} [TopologicalSpace N]
    (J : ModelWithCorners 𝕜 F N) {P : Type*} [TopologicalSpace P] [ChartedSpace N P]
    (ψ : P → (π →* G)) (x : P) (v : TangentSpace J x) (γ : π) : GroupLieAlgebra I G :=
  show E from mfderiv J I (fun y => ψ y γ * (ψ x γ)⁻¹) x v

variable (G) in
/-- The dimension `(2p - 2) dim G + 2 dim Z(G)` of the space `Hom(π, G)/G` of conjugacy classes of
homomorphisms from the fundamental group `π` of a closed oriented surface of genus `p` to the Lie
group `G`, near the classes where this space is a manifold.

See more: goldman-symplectic-nature p.6
Convention: an integer, given by the formula for every `p`, where the source has `p > 1`. As for `Goldman.minimalInfinitesimalCentralizer`, the Lie algebra of the centre `Z(G)` is the part of the Lie algebra fixed by all of `Ad G`. -/
def surfaceQuotientDim [LieGroup I ∞ G] (p : ℕ) : ℤ :=
  (2 * p - 2) * Module.finrank 𝕜 (GroupLieAlgebra I G) +
    2 * Module.finrank 𝕜 (LieGroup.adRepresentation I G).invariants

end Published2.RepresentationSpace
