/-
Topological quantum field theories on linked bordisms.
-/
import Canon.Published2.LinkedBordism
import Canon.Bordism.SumDiffeomorph
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Field theories on linked bordisms

The extended surfaces and the classes of linked bordisms form a symmetric monoidal category: the
composition is gluing, the tensor product is the disjoint union.  The theories of Reshetikhin and
Turaev are symmetric monoidal functors from this category to finitely generated modules.

## Main definitions

* `Published2.LinkedFieldTheory k V`: the structure of such a functor on the family of `k`-modules
  `V S`, for the extended surfaces `S`.
-/

open scoped Manifold ContDiff TensorProduct
open BordismB

noncomputable section

namespace Published2

open LinkedBordism

/-- A **(2+1)-dimensional topological quantum field theory on linked bordisms** over the commutative
ring `k`, with the state modules `V S`: a symmetric monoidal functor, with the modules `V S` on
objects, from the category of extended surfaces and classes of linked bordisms, with the disjoint
union, to the category of finitely generated `k`-modules, with the tensor product.

It has a linear map `map W : V S → V S'` for every linked bordism `W` from `S` to `S'`, and
isomorphisms `tensor S S' : V S ⊗ V S' ≃ V (S ⊔ S')` and `unit : V ∅ ≃ k`, which are compatible with
the associativity, unit and symmetry isomorphisms of the two categories; those of the extended
surfaces are mapping cylinders.

See more: standard notion (Blanchet, Habegger, Masbaum and Vogel, Topological quantum field theories derived from the Kauffman bracket)
See more: carqueville-runkel-introductory-lectures-tqft p.8
See more: gmw-integral-bases-tqft p.7
See more: detcherry-kalfagianni-yang-tv-volume p.7
Convention: the functor of Carqueville and Runkel on the category of the next source, with the framed links of the last one and no marked points on surfaces, and over a ring, as there; it is given on representatives: equivalent linked bordisms have one map. -/
structure LinkedFieldTheory (k : Type*) [CommRing k] (V : ExtendedSurface → Type*)
    [∀ S, AddCommGroup (V S)] [∀ S, Module k (V S)] where
  /-- The state modules are finitely generated. -/
  finite : ∀ S : ExtendedSurface, Module.Finite k (V S)
  /-- The linear map of a linked bordism. -/
  map : ∀ {S S' : ExtendedSurface}, LinkedBordism S S' → (V S →ₗ[k] V S')
  /-- The isomorphism for a disjoint union of two extended surfaces. -/
  tensor : ∀ S S' : ExtendedSurface, V S ⊗[k] V S' ≃ₗ[k] V (S.sum S')
  /-- The isomorphism for the empty extended surface. -/
  unit : V ExtendedSurface.empty ≃ₗ[k] k
  /-- Equivalent linked bordisms have the same map. -/
  map_congr : ∀ {S S' : ExtendedSurface} {W W' : LinkedBordism S S'}, W.IsEquivalent W' →
    map W = map W'
  /-- Gluing goes to composition. -/
  map_comp : ∀ {S S' S'' : ExtendedSurface} (W₁ : LinkedBordism S S') (W₂ : LinkedBordism S' S''),
    map (W₁.comp W₂) = map W₂ ∘ₗ map W₁
  /-- The cylinder over an extended surface goes to the identity. -/
  map_cylinder : ∀ S : ExtendedSurface,
    map (mappingCylinder (M := S) (N := S) (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      (Manifold.Orientation.Preserves.id S.surface.orientation)) = LinearMap.id
  /-- The isomorphisms for disjoint unions are natural. -/
  map_sum : ∀ {S S' T T' : ExtendedSurface} (W : LinkedBordism S T) (W' : LinkedBordism S' T')
    (x : V S) (y : V S'),
    map (W.sum W') (tensor S S' (x ⊗ₜ[k] y)) = tensor T T' (map W x ⊗ₜ[k] map W' y)
  /-- Compatibility with the associativity isomorphisms. -/
  map_associator : ∀ (S S' S'' : ExtendedSurface) (x : V S) (y : V S') (z : V S''),
    map (mappingCylinder (M := (S.sum S').sum S'') (N := S.sum (S'.sum S''))
        (ClosedOrientedManifold.sumAssoc S.surface S'.surface S''.surface)
        (ClosedOrientedManifold.preserves_sumAssoc S.surface S'.surface S''.surface))
      (tensor (S.sum S') S'' (tensor S S' (x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
    tensor S (S'.sum S'') (x ⊗ₜ[k] tensor S' S'' (y ⊗ₜ[k] z))
  /-- Compatibility with the left unit isomorphisms. -/
  map_leftUnitor : ∀ (S : ExtendedSurface) (v : V ExtendedSurface.empty) (x : V S),
    map (mappingCylinder (M := ExtendedSurface.empty.sum S) (N := S)
        (ClosedOrientedManifold.emptySum S.surface)
        (ClosedOrientedManifold.preserves_emptySum S.surface))
      (tensor ExtendedSurface.empty S (v ⊗ₜ[k] x)) = unit v • x
  /-- Compatibility with the right unit isomorphisms. -/
  map_rightUnitor : ∀ (S : ExtendedSurface) (x : V S) (v : V ExtendedSurface.empty),
    map (mappingCylinder (M := S.sum ExtendedSurface.empty) (N := S)
        (ClosedOrientedManifold.sumEmpty S.surface)
        (ClosedOrientedManifold.preserves_sumEmpty S.surface))
      (tensor S ExtendedSurface.empty (x ⊗ₜ[k] v)) = unit v • x
  /-- Compatibility with the symmetries. -/
  map_braiding : ∀ (S S' : ExtendedSurface) (x : V S) (y : V S'),
    map (mappingCylinder (M := S.sum S') (N := S'.sum S)
        (ClosedOrientedManifold.sumComm S.surface S'.surface)
        (ClosedOrientedManifold.preserves_sumComm S.surface S'.surface))
      (tensor S S' (x ⊗ₜ[k] y)) = tensor S' S (y ⊗ₜ[k] x)

end Published2
