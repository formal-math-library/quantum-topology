import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Unique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DoubledBall.Gluing
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DoubledBall.Value
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelComm
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnitBallUnique

/-!
# The cap of the unit sphere

The ball with one arc read backwards, from the sphere with two marked points to the empty
surface, closes every ball of the unit to the sphere with the round circle, whose value is not
zero.

## Main definitions

* `Canon.DoubledBall.cap`.

## Main results

* `Canon.DoubledBall.exists_isComposite_cap`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.DoubledBall

open DecoratedCobordism DecoratedSurface

variable (r : ℕ) [r.AtLeastTwo]

/-- The sphere with two marked points as the union of the empty surface and itself. -/
private def sphereLabel :
    Relabelling (gradingSphere r (-0)) ((empty r).disjointUnion (gradingSphere r (-0))) :=
  have : IsEmpty (empty r).surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  Relabelling.emptySum (gradingSphere r (-0)) (empty r) (leftUnitor _).symm
    (isOrientationPreserving_leftUnitor _).symm_diffeomorph fun _ ↦ rfl

/-- The ball with one arc read backwards, as a cobordism out of its sphere. -/
def cap : DecoratedCobordism (gradingSphere r 0) (empty r) :=
  let C : DecoratedCobordism (gradingSphere r (-0)) (empty r) :=
    (test r).relabelIn (sphereLabel r)
  C

/-- A ball of the unit followed by the cap has a value other than zero. -/
theorem exists_isComposite_cap (hr : ¬ 4 ∣ r)
    {Bu : DecoratedCobordism (empty r) (gradingSphere r 0)} (hBu : Bu.IsUnitBall) :
    ∃ (C : DecoratedCobordism (empty r) (empty r)) (z : ℂ),
      z ≠ 0 ∧ IsComposite Bu (cap r) C ∧ C.IsZValue z := by
  obtain ⟨z, hz, hzv⟩ := exists_isZValue_closed r hr
  refine ⟨closed r, z, hz, ?_, hzv⟩
  have hB : Bu.IsDiffeomorphic (ball r) :=
    (IsUnitBall.isDiffeomorphic_ballArc (r := r) hBu).symm.trans (isDiffeomorphic_ball r)
  have h : IsComposite ((ball r).relabel (sphereLabel r)) ((cap r).relabelIn (sphereLabel r).symm)
      (closed r) :=
    (isComposite_state_test r).of_isDiffeomorphic (isDiffeomorphic_refl _)
      (isDiffeomorphic_relabelIn_symm _ _) (isDiffeomorphic_refl _)
  exact (IsComposite.relabel_left (sphereLabel r).symm h).of_isDiffeomorphic
    ((isDiffeomorphic_relabel_symm _ (sphereLabel r)).symm.trans hB.symm) (isDiffeomorphic_refl _)
    (isDiffeomorphic_refl _)

end Canon.DoubledBall

end
