import Canon.Other.Proofs.Algebra.TensorMultidegree
import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation
import Canon.Other.Proofs.TQFT.NonSemisimple.CobordismCategory
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Monoidal functors from decorated cobordisms to multigraded vector spaces

A functor on decorated cobordisms gives every surface a finite-dimensional space graded by one
integer for each component and relates every cobordism to one linear map that keeps the total
degree. It is monoidal when natural isomorphisms of multigraded spaces for disjoint unions and the
empty surface commute with the associativity and unit diffeomorphisms, acting through their
mapping cylinders.

## Main definitions

* `Canon.leftUnitor`, `Canon.rightUnitor`: a surface as its union with the empty one;
* `Canon.IsMonoidalFunctor part IsMap μ ε`: monoidal functors with coherence maps `μ` and `ε`.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Canon

universe u

variable {r : ℕ} [r.AtLeastTwo]

open DecoratedCobordism

instance : IsEmpty (DecoratedSurface.empty r).surface.carrier :=
  inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)

/-- A surface as its union with the empty surface on the right. -/
def rightUnitor (S : DecoratedSurface r) :
    (S.disjointUnion (DecoratedSurface.empty r)).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      S.surface.carrier :=
  Diffeomorph.sumEmpty (𝓡 2) S.surface.carrier
    (M' := (ClosedOrientedManifold.empty 2).carrier) ∞

lemma isOrientationPreserving_rightUnitor (S : DecoratedSurface r) :
    IsOrientationPreserving (S.disjointUnion (DecoratedSurface.empty r)).surface.orientation
      S.surface.orientation (rightUnitor S) :=
  isOrientationPreserving_sumEmpty _ _ (by simp)

/-- A surface as its union with the empty surface on the left. -/
def leftUnitor (S : DecoratedSurface r) :
    ((DecoratedSurface.empty r).disjointUnion S).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      S.surface.carrier :=
  (Diffeomorph.sumComm (𝓡 2) (ClosedOrientedManifold.empty 2).carrier ∞ S.surface.carrier).trans
    (Diffeomorph.sumEmpty (𝓡 2) S.surface.carrier
      (M' := (ClosedOrientedManifold.empty 2).carrier) ∞)

lemma isOrientationPreserving_leftUnitor (S : DecoratedSurface r) :
    IsOrientationPreserving ((DecoratedSurface.empty r).disjointUnion S).surface.orientation
      S.surface.orientation (leftUnitor S) :=
  (isOrientationPreserving_sumEmpty (M' := (DecoratedSurface.empty r).surface.carrier)
      S.surface.orientation (DecoratedSurface.empty r).surface.orientation
      (by simp : (∞ : ℕ∞ω) ≠ 0)).comp
    (isOrientationPreserving_sumComm _ _)
    ((Diffeomorph.sumEmpty (𝓡 2) S.surface.carrier
      (M' := (DecoratedSurface.empty r).surface.carrier) ∞).mdifferentiable (by simp))
    ((Diffeomorph.sumComm (𝓡 2) _ ∞ _).mdifferentiable (by simp))

/-- The finite-dimensional spaces `V S` with the parts `part S k` and the maps given by `IsMap` are
a monoidal functor from decorated cobordisms to finite-dimensional multigraded spaces, with
coherence maps `μ` and `ε`. Each cobordism has one map, the same for diffeomorphic ones, which keeps the total degree,
and identities and composites are respected; `μ` is a natural isomorphism that carries the parts
of multidegrees `k` and `k'` onto that of `(k, k')`; `ε` is an isomorphism; and they commute with
the associators and unit isomorphisms, those of surfaces acting through mapping cylinders.

-/
structure IsMonoidalFunctor {V : DecoratedSurface r → Type u} [∀ S, AddCommGroup (V S)]
    [∀ S, Module ℂ (V S)] [∀ S, Module.Finite ℂ (V S)]
    (part : ∀ S, (Fin S.numComponents → ℤ) → Submodule ℂ (V S))
    (IsMap : ∀ S T, DecoratedCobordism S T → (V S →ₗ[ℂ] V T) → Prop)
    (μ : ∀ S T, V S ⊗[ℂ] V T →ₗ[ℂ] V (S.disjointUnion T))
    (ε : ℂ →ₗ[ℂ] V (DecoratedSurface.empty r)) : Prop where
  isInternal : ∀ S, DirectSum.IsInternal (part S)
  exists_map : ∀ (S T) (M : DecoratedCobordism S T), ∃ F, IsMap S T M F
  map_unique : ∀ (S T) (M M' : DecoratedCobordism S T) (F F'),
    M.IsDiffeomorphic M' → IsMap S T M F → IsMap S T M' F' → F = F'
  map_degree : ∀ (S T) (M : DecoratedCobordism S T) (F) (k : Fin S.numComponents → ℤ),
    IsMap S T M F → (part S k).map F ≤
      ⨆ (l : Fin T.numComponents → ℤ) (_ : ∑ i, l i = ∑ i, k i), part T l
  map_id : ∀ (S) (I : DecoratedCobordism S S) (F),
    I.IsIdentity → IsMap S S I F → F = LinearMap.id
  map_comp : ∀ (S T U) (M : DecoratedCobordism S T) (N : DecoratedCobordism T U)
    (K : DecoratedCobordism S U) (F G H), IsComposite M N K → IsMap S T M F → IsMap T U N G →
      IsMap S U K H → H = G ∘ₗ F
  bijective_product : ∀ S T, Function.Bijective (μ S T)
  map_product_part : ∀ (S T : DecoratedSurface r) (j : Fin (S.numComponents + T.numComponents) → ℤ),
    (tensorMultidegreePart (part S) (part T) j).map
        (μ S T) = part (S.disjointUnion T) j
  natural : ∀ (S T S' T') (M : DecoratedCobordism S S') (N : DecoratedCobordism T T')
    (K : DecoratedCobordism (S.disjointUnion T) (S'.disjointUnion T')) (F G H),
    DecoratedCobordism.IsDisjointUnion M N K → IsMap S S' M F → IsMap T T' N G →
      IsMap (S.disjointUnion T) (S'.disjointUnion T') K H →
        H ∘ₗ μ S T = μ S' T' ∘ₗ TensorProduct.map F G
  bijective_unit : Function.Bijective ε
  associativity : ∀ (S T U) (M : DecoratedCobordism ((S.disjointUnion T).disjointUnion U)
      (S.disjointUnion (T.disjointUnion U))) (a),
    M.IsMappingCylinder (Diffeomorph.sumAssoc (𝓡 2) _ ∞ _ _)
        (isOrientationPreserving_sumAssoc _ _ _ (by simp)) →
      IsMap _ _ M a →
        a ∘ₗ μ (S.disjointUnion T) U ∘ₗ (μ S T).rTensor _ =
          μ S (T.disjointUnion U) ∘ₗ (μ T U).lTensor _ ∘ₗ
            (TensorProduct.assoc ℂ _ _ _).toLinearMap
  left_unitality : ∀ (S) (M : DecoratedCobordism ((DecoratedSurface.empty r).disjointUnion S) S)
    (a), M.IsMappingCylinder (leftUnitor S) (isOrientationPreserving_leftUnitor S) →
      IsMap _ _ M a →
        a ∘ₗ μ (DecoratedSurface.empty r) S ∘ₗ ε.rTensor _ =
          (TensorProduct.lid ℂ (V S)).toLinearMap
  right_unitality : ∀ (S) (M : DecoratedCobordism (S.disjointUnion (DecoratedSurface.empty r)) S)
    (b), M.IsMappingCylinder (rightUnitor S) (isOrientationPreserving_rightUnitor S) →
      IsMap _ _ M b →
        b ∘ₗ μ S (DecoratedSurface.empty r) ∘ₗ ε.lTensor _ =
          (TensorProduct.rid ℂ (V S)).toLinearMap

end Canon

end
