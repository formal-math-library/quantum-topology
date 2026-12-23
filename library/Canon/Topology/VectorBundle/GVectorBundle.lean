import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# `G`-vector bundles

For a topological group `G` acting continuously on a space `X`, a `G`-vector bundle on `X` is a
complex vector bundle on `X` whose total space carries a continuous action of `G` that covers the
action on `X` and is linear from each fibre to its image fibre.
-/

open Bundle

namespace Topology

universe u v w

/-- A `G`-vector bundle on a `G`-space `X`, for a topological group `G` acting continuously
on `X`.

It is a family `Fiber x` of complex vector spaces, the fibres `E_x`, whose total space
`E = Bundle.TotalSpace ℂ Fiber` (the pairs `⟨x, v⟩` with `v` in `E_x`, with the projection
`p ⟨x, v⟩ = x`) carries a topology and a continuous action of `G`, such that
* each `g` in `G` maps `E_x` to `E_{g • x}` by a complex linear map, so that `p` is a `G`-map;
* `p` is locally trivial: every point of `X` lies in the base set `U` of a trivialization of `p`
  with fibre `ℂⁿ`, a homeomorphism from `p⁻¹(U)` to `U × ℂⁿ` over `U`, that is linear on each
  fibre.

The rank `n` may change from point to point.  The fibres are then finite-dimensional and `p` is
continuous.

See more: segal-equivariant-k-theory p.2 -/
structure GVectorBundle (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : Type v) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] where
  /-- The fibre `E_x` over the point `x`. -/
  Fiber : X → Type w
  /-- Addition in the fibres. -/
  [addCommGroup : ∀ x, AddCommGroup (Fiber x)]
  /-- Multiplication by complex scalars in the fibres. -/
  [module : ∀ x, Module ℂ (Fiber x)]
  /-- The topology of the total space `E`. -/
  [topologicalSpace : TopologicalSpace (TotalSpace ℂ Fiber)]
  /-- The action of `G` on the total space `E`. -/
  [mulAction : MulAction G (TotalSpace ℂ Fiber)]
  /-- The action of `G` on `E` is continuous, as a map `G × E → E`. -/
  [continuousSMul : ContinuousSMul G (TotalSpace ℂ Fiber)]
  /-- Each `g` maps the fibre over `x` to the fibre over `g • x` by a complex linear map. -/
  exists_linearMap_smul_mk (g : G) (x : X) : ∃ L : Fiber x →ₗ[ℂ] Fiber (g • x),
    ∀ v : Fiber x, g • (⟨x, v⟩ : TotalSpace ℂ Fiber) = ⟨g • x, L v⟩
  /-- Local triviality: every point lies in the base set of a trivialization with fibre `ℂⁿ`
  that is linear on each fibre over its base set. -/
  exists_trivialization (x : X) : ∃ (n : ℕ) (e : Trivialization (Fin n → ℂ) (π ℂ Fiber)),
    x ∈ e.baseSet ∧ ∀ y ∈ e.baseSet, IsLinearMap ℂ fun v : Fiber y => (e ⟨y, v⟩).2

namespace GVectorBundle

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (E : GVectorBundle.{u, v, w} G X)

instance instAddCommGroupFiber (x : X) : AddCommGroup (E.Fiber x) :=
  E.addCommGroup x

instance instModuleFiber (x : X) : Module ℂ (E.Fiber x) :=
  E.module x

instance instTopologicalSpaceTotalSpace : TopologicalSpace (TotalSpace ℂ E.Fiber) :=
  E.topologicalSpace

instance instMulActionTotalSpace : MulAction G (TotalSpace ℂ E.Fiber) :=
  E.mulAction

instance instContinuousSMulTotalSpace : ContinuousSMul G (TotalSpace ℂ E.Fiber) :=
  E.continuousSMul

end GVectorBundle

end Topology
