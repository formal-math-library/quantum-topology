/-
The loop of a symmetric product that a tuple of loops gives.
-/
import Canon.Geometry.Manifold.SymmetricProduct.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Homotopy.Product

/-!
# Loops of symmetric products

When `d` points of a space `S` run through loops at the same time, the unordered tuple of the points
runs through a loop of the symmetric product `Sym^d(S)`.

## Main definition

* `Published2.SymmetricProduct.loopsHom x`: the homomorphism from the product of the groups `π₁(S, x
  i)` to `π₁(Sym^d(S))`.
-/

namespace Published2.SymmetricProduct

/-- The homomorphism `π₁(S, x₁) × ⋯ × π₁(S, x_d) → π₁(Sym^d(S), {x₁, …, x_d})` that sends the
classes of the loops `γ₁, …, γ_d` to the class of the loop `t ↦ {γ₁(t), …, γ_d(t)}` of unordered
tuples.

See more: standard textbooks -/
noncomputable def loopsHom {S : Type*} [TopologicalSpace S] {d : ℕ} (x : Fin d → S) :
    ((i : Fin d) → FundamentalGroup S (x i)) →*
      FundamentalGroup (SymmetricProductSpace S d) (SymmetricProductSpace.mk x) :=
  (FundamentalGroup.map SymmetricProductSpace.mk x).comp
    { toFun := Path.Homotopic.pi
      map_one' := Path.Homotopic.pi_lift fun i => Path.refl (x i)
      map_mul' := fun g h => (Path.Homotopic.comp_pi_eq_pi_comp h g).symm }

end Published2.SymmetricProduct
