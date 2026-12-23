/-
The module over the reduced stated skein algebra of a glued surface carried by the tensor
product of a module of each of the two surfaces.
-/
import Canon.Manifold.Orientation.Sum
import Canon.Skein.ReducedStated
import Canon.Skein.Splitting
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The glued module structure on a tensor product of stated skein modules

Let `S₁` and `S₂` be two oriented surfaces, `a₁` a boundary edge of `S₁` and `a₂` a boundary
edge of `S₂`, and let `S` be the surface obtained by gluing `a₁` to `a₂`: the disjoint union
`S₁ ⊕ S₂` has the two edges as two different boundary edges, and `pr : S₁ ⊕ S₂ → S` glues them.
Cutting `S` back along the glued arc sends the reduced stated skein algebra of `S` to the tensor
product of the reduced stated skein algebras of `S₁` and `S₂`; this is the splitting morphism of
reduced stated skein algebras.  A module `V₁` of the first algebra and a module `V₂` of the
second one give a module `V₁ ⊗ V₂` of the tensor product of the two algebras, and so, along the
splitting morphism, a module of the reduced stated skein algebra of `S`.

A module over an algebra is given here by its action, a homomorphism of algebras from the
algebra to the algebra of linear endomorphisms of the module.

## Main definitions

* `Skein.IsGluedModule.IsPart j T T'`: the stated tangle `T'` is the part of the stated tangle
  `T` over the source of `j`.
* `Skein.IsGluedModule.IsReducedSplitting a₁ a₂ pr Θ`: the homomorphism `Θ` from the reduced
  stated skein algebra of `S` to the tensor product of those of `S₁` and `S₂` is the splitting
  morphism of reduced stated skein algebras for the gluing of `a₁` to `a₂`.
* `Skein.IsGluedModule a₁ a₂ pr ρ₁ ρ₂ ρ`: the action `ρ` of the reduced stated skein algebra of
  `S` on `V₁ ⊗ V₂` is the glued module structure of the modules `V₁`, with the action `ρ₁`, and
  `V₂`, with the action `ρ₂`.
-/

open scoped Manifold ContDiff TensorProduct

universe u

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ S₂ S : Type u} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁] [Nonempty S₁]
  [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂] [Nonempty S₂]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o₁ : Manifold.Orientation I S₁} {o₂ : Manifold.Orientation I S₂}
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {r : Rˣ}
  {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]

omit [FiniteDimensional ℝ E] [Nonempty S₁] [Nonempty S₂] [IsManifold I ∞ S₂] in
/-- The stated tangle `T'` of the surface `S₁` is the *part* of the stated tangle `T` of the
surface `S` *over* `S₁`, for a map `j : S₁ → S`: the bands of `T'` are the preimage of the bands
of `T` under `(z, h) ↦ (j z, h)`, and for each of the two states the ends of `T'` with this
state are the preimage of the ends of `T` with this state.  When `j` is the inclusion of one of
two surfaces into their disjoint union, `T'` consists of the components of `T` that lie over
this surface, each end with its state, and `T` is the union of its two parts. -/
def IsGluedModule.IsPart (j : S₁ → S) (T : StatedSurfaceTangle I S)
    (T' : StatedSurfaceTangle I S₁) : Prop :=
  T'.1.1 = Prod.map j id ⁻¹' T.1.1 ∧ ∀ l, T'.1.2 l = Prod.map j id ⁻¹' T.1.2 l

/-- The homomorphism of algebras `Θ`, from the reduced stated skein algebra of the surface `S`
to the tensor product of the reduced stated skein algebras of the surfaces `S₁` and `S₂`, is the
*splitting morphism of reduced stated skein algebras* for the gluing of the boundary edge `a₁`
of `S₁` to the boundary edge `a₂` of `S₂` by the projection `pr : S₁ ⊕ S₂ → S`.  It is the map
induced on the quotients by the splitting homomorphism of the stated skein algebras:

* there is a splitting homomorphism `θ` from the stated skein algebra of `S` to that of the
  disjoint union `S₁ ⊕ S₂`, oriented by the orientations of the two surfaces, for the gluing of
  its two boundary edges `a₁` and `a₂` by `pr` (`Skein.IsSplittingHom`); in particular `S` is
  the disjoint union with these two edges glued to each other;
* the stated skein algebra of the disjoint union is identified with the tensor product of the
  stated skein algebras of `S₁` and `S₂` by the linear map `F` that sends the class of every
  stated tangle `T` of the disjoint union to the tensor product of the classes of its part over
  `S₁` and of its part over `S₂` (`Skein.IsGluedModule.IsPart`);
* for every element `x` of the stated skein algebra of `S`, the homomorphism `Θ` sends the class
  of `x` in the reduced algebra to the class of `F (θ x)` in the tensor product of the reduced
  algebras, the image of `F (θ x)` under the tensor product of the two quotient maps.

The splitting homomorphism `θ` sends the class of a stated tangle that crosses the glued arc
vertically transversely to the sum of the classes of its lifts, one for each choice of states at
the crossing points; so `Θ` sends the class of such a tangle to the sum, over these choices, of
the tensor product of the classes of the two parts of the cut tangle. -/
def IsGluedModule.IsReducedSplitting (a₁ : Set S₁) (a₂ : Set S₂) (pr : S₁ ⊕ S₂ → S)
    (Θ : ReducedStatedSkein o R r →ₐ[R]
      ReducedStatedSkein o₁ R r ⊗[R] ReducedStatedSkein o₂ R r) : Prop :=
  ∃ (θ : StatedSkein o R r →ₐ[R] StatedSkein (o₁.sum o₂) R r)
    (F : StatedSkein (o₁.sum o₂) R r →ₗ[R] StatedSkein o₁ R r ⊗[R] StatedSkein o₂ R r),
    IsSplittingHom (Sum.inl '' a₁) (Sum.inr '' a₂) pr θ ∧
    (∀ (T : StatedSurfaceTangle I (S₁ ⊕ S₂)) (T₁ : StatedSurfaceTangle I S₁)
        (T₂ : StatedSurfaceTangle I S₂),
      IsGluedModule.IsPart Sum.inl T T₁ → IsGluedModule.IsPart Sum.inr T T₂ →
        F (StatedSkein.mk (o₁.sum o₂) R r T) =
          StatedSkein.mk o₁ R r T₁ ⊗ₜ[R] StatedSkein.mk o₂ R r T₂) ∧
    ∀ x, Θ (ReducedStatedSkein.ofStatedSkein o R r x) =
      TensorProduct.map (ReducedStatedSkein.ofStatedSkein o₁ R r).toLinearMap
        (ReducedStatedSkein.ofStatedSkein o₂ R r).toLinearMap (F (θ x))

/-- The action `ρ` of the reduced stated skein algebra of the surface `S` on the tensor product
`V₁ ⊗ V₂` is the *glued module structure* of the module `V₁` over the reduced stated skein
algebra of `S₁`, with the action `ρ₁`, and of the module `V₂` over the reduced stated skein
algebra of `S₂`, with the action `ρ₂`.

Here `S₁` and `S₂` are oriented surfaces, `a₁` is a boundary edge of `S₁` and `a₂` a boundary
edge of `S₂`, and `S` is the surface obtained by gluing `S₁` and `S₂` along `a₁` and `a₂`: the
disjoint union `S₁ ⊕ S₂` has `a₁` and `a₂` as two different boundary edges, and the projection
`pr : S₁ ⊕ S₂ → S` glues them to each other.  The conditions are:

* there is a splitting morphism of reduced stated skein algebras `Θ` for this pair of edges
  (`Skein.IsGluedModule.IsReducedSplitting`): a homomorphism of algebras from the reduced stated
  skein algebra of `S` to the tensor product of the reduced stated skein algebras of `S₁` and
  `S₂`, induced on the quotients by the splitting homomorphism of the stated skein algebras and
  by the identification of the stated skein algebra of the disjoint union with the tensor
  product of those of `S₁` and `S₂`;
* `ρ` is the natural action of the tensor product of the two algebras on `V₁ ⊗ V₂`, in which
  `s₁ ⊗ s₂` acts by `v₁ ⊗ v₂ ↦ (ρ₁ s₁ v₁) ⊗ (ρ₂ s₂ v₂)`, pulled back along `Θ`: an element `x` of
  the reduced stated skein algebra of `S` acts on `V₁ ⊗ V₂` as `Θ x` does.

A module over an algebra is given by its action, a homomorphism of algebras from the algebra to
the algebra of linear endomorphisms of the module over the ground ring.

See more: karuo-korinman-semi-weight p.35
See more: karuo-korinman-semi-weight p.4
See more: karuo-korinman-semi-weight p.35
See more: karuo-korinman-semi-weight p.4
Convention: a module is given by its action, an algebra map into the linear endomorphisms; marked surfaces are oriented punctured bordered surfaces, boundary arcs their boundary edges; the glued surface and the projection are given, not built; `r` is `A^(1/2)`; any commutative ring of coefficients. -/
def IsGluedModule (a₁ : Set S₁) (a₂ : Set S₂) (pr : S₁ ⊕ S₂ → S)
    (ρ₁ : ReducedStatedSkein o₁ R r →ₐ[R] Module.End R V₁)
    (ρ₂ : ReducedStatedSkein o₂ R r →ₐ[R] Module.End R V₂)
    (ρ : ReducedStatedSkein o R r →ₐ[R] Module.End R (V₁ ⊗[R] V₂)) : Prop :=
  ∃ Θ : ReducedStatedSkein o R r →ₐ[R]
      ReducedStatedSkein o₁ R r ⊗[R] ReducedStatedSkein o₂ R r,
    IsGluedModule.IsReducedSplitting a₁ a₂ pr Θ ∧
      ρ = (Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map ρ₁ ρ₂)).comp Θ

end Skein
