import Canon.Other.Proofs.Lemmas.Manifold.SumFour
import Canon.Other.Proofs.TQFT.NonSemisimple.GradedStateSpace
import Canon.Other.Proofs.TQFT.NonSemisimple.MonoidalFunctor
import Canon.Other.Proofs.TQFT.NonSemisimple.Pants

/-!
# The coherence maps of the graded theory

The product of two states is their disjoint union, followed by the cylinder that reorders the
components and by pants glued onto the two spheres. The unit is the class of the ball with one
arc.

## Main definitions

* `Canon.IsPantsProduct P S T F`: `F` is the map `Pᵗ`.
* `Canon.IsUnitMap P u`: `u` is the map `u₀`.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Canon

variable {r : ℕ} [r.AtLeastTwo] (P : StatePairing r)

open DecoratedCobordism

/-- The empty surface splits as the union of two empty surfaces. -/
def emptySplit : (DecoratedSurface.empty r).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    ((DecoratedSurface.empty r).disjointUnion (DecoratedSurface.empty r)).surface.carrier :=
  (Diffeomorph.sumEmpty (𝓡 2) (ClosedOrientedManifold.empty 2).carrier
    (M' := (ClosedOrientedManifold.empty 2).carrier) ∞).symm

lemma isOrientationPreserving_emptySplit :
    IsOrientationPreserving (DecoratedSurface.empty r).surface.orientation
      ((DecoratedSurface.empty r).disjointUnion (DecoratedSurface.empty r)).surface.orientation
      (emptySplit (r := r)) :=
  (isOrientationPreserving_sumEmpty _ _ (by simp)).symm_diffeomorph

/-- `X` is the product of the states `W` of `S ⊔ Ŝ₋ₘ` and `W'` of `T ⊔ Ŝ₋ₙ`: their disjoint union,
seen from one empty surface, then the cylinder that brings the spheres to the end, then the union
of an identity cylinder of `S ⊔ T` with pants on the two spheres. -/
def IsProductState {S T : DecoratedSurface r} {m n : ℤ}
    (W : DecoratedCobordism (DecoratedSurface.empty r)
      (S.disjointUnion (DecoratedSurface.gradingSphere r (-m))))
    (W' : DecoratedCobordism (DecoratedSurface.empty r)
      (T.disjointUnion (DecoratedSurface.gradingSphere r (-n))))
    (X : DecoratedCobordism (DecoratedSurface.empty r)
      ((S.disjointUnion T).disjointUnion (DecoratedSurface.gradingSphere r (-(m + n))))) : Prop :=
  ∃ (D : DecoratedCobordism (DecoratedSurface.empty r)
      ((DecoratedSurface.empty r).disjointUnion (DecoratedSurface.empty r)))
    (U : DecoratedCobordism ((DecoratedSurface.empty r).disjointUnion (DecoratedSurface.empty r))
      ((S.disjointUnion (DecoratedSurface.gradingSphere r (-m))).disjointUnion
        (T.disjointUnion (DecoratedSurface.gradingSphere r (-n)))))
    (R : DecoratedCobordism
      ((S.disjointUnion (DecoratedSurface.gradingSphere r (-m))).disjointUnion
        (T.disjointUnion (DecoratedSurface.gradingSphere r (-n))))
      ((S.disjointUnion T).disjointUnion ((DecoratedSurface.gradingSphere r (-m)).disjointUnion
        (DecoratedSurface.gradingSphere r (-n)))))
    (I : DecoratedCobordism (S.disjointUnion T) (S.disjointUnion T))
    (Q : DecoratedCobordism ((DecoratedSurface.gradingSphere r (-m)).disjointUnion
      (DecoratedSurface.gradingSphere r (-n))) (DecoratedSurface.gradingSphere r (-(m + n))))
    (K : DecoratedCobordism
      ((S.disjointUnion T).disjointUnion ((DecoratedSurface.gradingSphere r (-m)).disjointUnion
        (DecoratedSurface.gradingSphere r (-n))))
      ((S.disjointUnion T).disjointUnion (DecoratedSurface.gradingSphere r (-(m + n)))))
    (Y : DecoratedCobordism (DecoratedSurface.empty r)
      ((S.disjointUnion (DecoratedSurface.gradingSphere r (-m))).disjointUnion
        (T.disjointUnion (DecoratedSurface.gradingSphere r (-n)))))
    (Z : DecoratedCobordism (DecoratedSurface.empty r)
      ((S.disjointUnion T).disjointUnion ((DecoratedSurface.gradingSphere r (-m)).disjointUnion
        (DecoratedSurface.gradingSphere r (-n))))),
    D.IsMappingCylinder emptySplit isOrientationPreserving_emptySplit ∧
      DecoratedCobordism.IsDisjointUnion W W' U ∧
      R.IsMappingCylinder (diffeomorphSumFour (𝓡 2) _ _ _ _ ∞)
        (isOrientationPreserving_diffeomorphSumFour (𝓡 2) _ _ _ _) ∧
      I.IsIdentity ∧
      Q.IsPants (-m) (-n) ∧ DecoratedCobordism.IsDisjointUnion I Q K ∧
      IsComposite D U Y ∧ IsComposite Y R Z ∧ IsComposite Z K X

/-- `F` takes the classes of two states of degrees `m` and `n` to the class of each of their
products, in degree `m + n`. -/
def SendsToProducts (S T : DecoratedSurface r)
    (F : gradedStateSpace P S ⊗[ℂ] gradedStateSpace P T →ₗ[ℂ]
      gradedStateSpace P (S.disjointUnion T)) : Prop :=
  ∀ (m n : ℤ) (W : DecoratedCobordism (DecoratedSurface.empty r)
      (S.disjointUnion (DecoratedSurface.gradingSphere r (-m))))
    (W' : DecoratedCobordism (DecoratedSurface.empty r)
      (T.disjointUnion (DecoratedSurface.gradingSphere r (-n)))),
    ∀ X, IsProductState W W' X →
      F (DirectSum.lof ℂ ℤ _ m (universalSpace.vector (P _) W) ⊗ₜ[ℂ]
          DirectSum.lof ℂ ℤ _ n (universalSpace.vector (P _) W')) =
        DirectSum.lof ℂ ℤ _ (m + n) (universalSpace.vector (P _) X)

/-- `F` is the map `Pᵗ`, the direct sum of the maps of degrees `m`, `n`: it is the linear map, and
the only one, that takes the classes of two states to the class of their product in degree
`m + n`.

-/
def IsPantsProduct (S T : DecoratedSurface r)
    (F : gradedStateSpace P S ⊗[ℂ] gradedStateSpace P T →ₗ[ℂ]
      gradedStateSpace P (S.disjointUnion T)) : Prop :=
  SendsToProducts P S T F ∧ ∀ G, SendsToProducts P S T G → G = F

/-- `X` is a state of the unit: the ball with one arc followed by the cylinder to the union of its
sphere with the empty surface. -/
def IsUnitState (X : DecoratedCobordism (DecoratedSurface.empty r)
      ((DecoratedSurface.empty r).disjointUnion (DecoratedSurface.gradingSphere r (-0)))) : Prop :=
  ∃ (B : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.gradingSphere r (-0)))
    (C : DecoratedCobordism (DecoratedSurface.gradingSphere r (-0))
      ((DecoratedSurface.empty r).disjointUnion (DecoratedSurface.gradingSphere r (-0)))),
    B.IsUnitBall ∧
      C.IsMappingCylinder (leftUnitor _).symm
        (isOrientationPreserving_leftUnitor _).symm_diffeomorph ∧
      IsComposite B C X

/-- `u` is the map `u₀`: it takes `1` to the class of the unknotted arc in the ball, in the part
of degree zero of the empty surface, the sphere being its union with the empty surface. There is
such a state and all of them have this class.

-/
def IsUnitMap (u : ℂ →ₗ[ℂ] gradedStateSpace P (DecoratedSurface.empty r)) : Prop :=
  (∃ X, IsUnitState (r := r) X) ∧ ∀ X, IsUnitState X →
    u 1 = DirectSum.lof ℂ ℤ _ 0 (universalSpace.vector (P _) X)

end Canon

end
