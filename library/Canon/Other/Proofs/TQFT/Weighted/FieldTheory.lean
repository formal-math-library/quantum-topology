import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation
import Canon.Other.Proofs.TQFT.Weighted.LinkedBordism
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Field theories on linked bordisms

A field theory on the bordisms of surfaces with Lagrangians that contain framed links is a
symmetric monoidal functor to finitely generated modules: disjoint unions go to tensor products. It
is given here on representatives, equivalent bordisms having equal maps.

## Main definitions

* `Canon.LinkedFieldTheory k V`: such a theory with the modules `V S`.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Canon

universe u v

/-- A field theory on linked bordisms with the modules `V S`: a symmetric monoidal functor from
the category of surfaces with Lagrangians and classes of linked bordisms, with disjoint union, to
finitely generated modules over `k`, with tensor product.

-/
structure LinkedFieldTheory (k : Type u) [CommRing k] (V : ExtendedSurface → Type v)
    [∀ S, AddCommGroup (V S)] [∀ S, Module k (V S)] where
  /-- The modules are finitely generated. -/
  finite (S : ExtendedSurface) : Module.Finite k (V S)
  /-- The map of a linked bordism. -/
  map {S T : ExtendedSurface} (M : LinkedBordism S T) : V S →ₗ[k] V T
  /-- Equivalent bordisms have the same map. -/
  map_congr {S T : ExtendedSurface} {M M' : LinkedBordism S T} (h : M.IsEquivalent M') :
    map M = map M'
  /-- Gluing is composition. -/
  map_comp {S T U : ExtendedSurface} (M : LinkedBordism S T) (N : LinkedBordism T U) :
    map (M.comp N) = (map N).comp (map M)
  /-- The cylinder gives the identity. -/
  map_id (S : ExtendedSurface) :
    map (LinkedBordism.cylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      (isOrientationPreserving_id S.surface.orientation)) = LinearMap.id
  /-- Disjoint union goes to tensor product. -/
  tensor (S S' : ExtendedSurface) : V S ⊗[k] V S' ≃ₗ[k] V (S.disjointUnion S')
  /-- The empty surface goes to `k`. -/
  unit : V ExtendedSurface.empty ≃ₗ[k] k
  /-- The disjoint union of two bordisms acts by the tensor product of their maps. -/
  map_sum {S T S' T' : ExtendedSurface} (M : LinkedBordism S T) (M' : LinkedBordism S' T') :
    (map (M.sum M')).comp (tensor S S').toLinearMap =
      (tensor T T').toLinearMap.comp (TensorProduct.map (map M) (map M'))
  /-- Exchanging two surfaces exchanges the factors. -/
  map_sumComm (S S' : ExtendedSurface) (v : V S) (w : V S') :
    map (LinkedBordism.cylinder (S := S.disjointUnion S') (T := S'.disjointUnion S)
      (Diffeomorph.sumComm (𝓡 2) S.surface.carrier ∞ S'.surface.carrier)
      (isOrientationPreserving_sumComm _ _ (n := ∞))) (tensor S S' (v ⊗ₜ w)) =
      tensor S' S (w ⊗ₜ v)
  /-- Reassociating three surfaces reassociates the factors. -/
  map_sumAssoc (S S' S'' : ExtendedSurface) (u : V S) (v : V S') (w : V S'') :
    map (LinkedBordism.cylinder (S := (S.disjointUnion S').disjointUnion S'')
      (T := S.disjointUnion (S'.disjointUnion S''))
      (Diffeomorph.sumAssoc (𝓡 2) S.surface.carrier ∞ S'.surface.carrier S''.surface.carrier)
      (isOrientationPreserving_sumAssoc _ _ _ (n := ∞) (by simp)))
      (tensor (S.disjointUnion S') S'' (tensor S S' (u ⊗ₜ v) ⊗ₜ w)) =
      tensor S (S'.disjointUnion S'') (u ⊗ₜ tensor S' S'' (v ⊗ₜ w))
  /-- The empty surface is a unit. -/
  map_sumEmpty (S : ExtendedSurface) (v : V S) (w : V ExtendedSurface.empty) :
    map (LinkedBordism.cylinder (S := S.disjointUnion ExtendedSurface.empty) (T := S)
      (Diffeomorph.sumEmpty (𝓡 2) S.surface.carrier
        (M' := ExtendedSurface.empty.surface.carrier) ∞)
      (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp)))
      (tensor S ExtendedSurface.empty (v ⊗ₜ w)) = unit w • v

end Canon

end
