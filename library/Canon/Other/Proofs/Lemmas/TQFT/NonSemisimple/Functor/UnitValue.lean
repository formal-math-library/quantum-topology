import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Unique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DoubledBall.Gluing
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DoubledBall.Value
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.MappingCylinderUnique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnitBallUnique

/-!
# The class of the unit is not zero

The states of the unit are diffeomorphic to the ball with the arc, which together with the same
ball read backwards gives the sphere with the round circle. Its value is not zero, so neither is
the class of the unit, and the unit map is injective.

## Main results

* `Canon.IsStatePairing.vector_ne_zero_of_isUnitState`;
* `Canon.IsStatePairing.injective_of_isUnitMap`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo]

open DecoratedCobordism DecoratedSurface

/-- A state of the unit is the ball with the arc up to diffeomorphism. -/
theorem IsUnitState.isDiffeomorphic_state
    {X : DecoratedCobordism (empty r) ((empty r).disjointUnion (gradingSphere r (-0)))}
    (hX : IsUnitState X) : X.IsDiffeomorphic (DoubledBall.state r) := by
  obtain ⟨B, C, hB, hC, hcomp⟩ := hX
  have : IsEmpty (empty r).surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  let L := Relabelling.emptySum (gradingSphere r (-0)) (empty r) (leftUnitor _).symm
    (isOrientationPreserving_leftUnitor _).symm_diffeomorph fun _ ↦ rfl
  have hBd : B.IsDiffeomorphic (DoubledBall.ball r) :=
    (IsUnitBall.isDiffeomorphic_ballArc (r := r) hB).symm.trans
      (DoubledBall.isDiffeomorphic_ball r)
  have hCd : C.IsDiffeomorphic ((gradingSphere r (-0)).identityCylinder.relabel L) :=
    hC.isDiffeomorphic ((DecoratedSurface.isIdentity_identityCylinder _).relabel L)
  exact (hcomp.of_isDiffeomorphic hBd hCd (isDiffeomorphic_refl X)).isDiffeomorphic
    (isComposite_relabel_identityCylinder _ L)

namespace IsStatePairing

variable {P : StatePairing r}

/-- The class of a state of the unit is not zero. -/
theorem vector_ne_zero_of_isUnitState (hP : IsStatePairing P)
    (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z) (hr : ¬ 4 ∣ r)
    {X : DecoratedCobordism (empty r) ((empty r).disjointUnion (gradingSphere r (-0)))}
    (hX : IsUnitState X) : universalSpace.vector (P _) X ≠ 0 := fun h ↦ by
  obtain ⟨z, hz, hzv⟩ := DoubledBall.exists_isZValue_closed r hr
  have hc : IsComposite X (DoubledBall.test r) (DoubledBall.closed r) :=
    (DoubledBall.isComposite_state_test r).of_isDiffeomorphic hX.isDiffeomorphic_state.symm
      (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)
  refine hz ((hZ _).unique hzv ?_)
  have hv := (hP _ _ _).2 _ hc
  rwa [← universalSpace.evaluate_vector (Z := P _) (DoubledBall.test r) X, h, map_zero] at hv

/-- The unit map is injective. -/
theorem injective_of_isUnitMap (hP : IsStatePairing P)
    (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z) (hr : ¬ 4 ∣ r)
    {u : ℂ →ₗ[ℂ] gradedStateSpace P (empty r)} (hu : IsUnitMap P u) : Function.Injective u := by
  obtain ⟨X, hX⟩ := hu.1
  rw [injective_iff_map_eq_zero]
  intro c hc
  rw [← mul_one c, ← smul_eq_mul, map_smul, hu.2 X hX] at hc
  refine (smul_eq_zero.1 hc).resolve_right fun h ↦ hP.vector_ne_zero_of_isUnitState hZ hr hX ?_
  exact DirectSum.of_injective (β := fun i ↦ decoratedStateSpace P
    ((empty r).disjointUnion (gradingSphere r (-i)))) 0 (h.trans (map_zero _).symm)

end IsStatePairing

end Canon

end
