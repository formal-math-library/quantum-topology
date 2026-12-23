import Canon.Other.Proofs.Lemmas.Manifold.Surface.CoreClass
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.BundleBlowUp
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PointMeridians
import Canon.Other.Proofs.TQFT.NonSemisimple.IrrationalClass

/-!
# Degrees on a surface with an irrational class

An irrational class has irrational values on cores that do not separate, and the points have
degrees, given by its values on their meridians.

## Main results

* `Canon.DecoratedSurface.IsIrrational.omega_core`;
* `Canon.DecoratedSurface.exists_pointDegrees`.
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r}

/-- An irrational class has an irrational value on a core that does not separate. -/
theorem IsIrrational.omega_core (hω : S.IsIrrational)
    {e : ℝ × ℝ → S.surface.carrier} (he : IsAnnularBand (𝓡 2) e)
    (hP : Disjoint (range e) S.points) (hsep : IsPreconnected (Band.core e)ᶜ) (t : ℚ) :
    RelativeCohomologyOne.toHomologyHom S.omega (loopCycleClass (Band.coreLoop he hP)) ≠
      QuotientAddGroup.mk (t : ℂ) :=
  hω _ (he.loopCycleClass_coreLoop_ne_zero hP hsep) t

variable (S) in
/-- The degrees of the points read on the meridians have signed sum zero, and are irrational if
the class is and there are two points or more. -/
theorem exists_pointDegrees [ConnectedSpace S.surface.carrier] :
    ∃ d : Fin S.numPoints → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      (∀ i, UnrolledWeightModule.weightDegree (if S.sign i then d i else -d i) (S.colour i)) ∧
      ∑ i, d i = 0 ∧
      (S.IsIrrational → 2 ≤ S.numPoints → ∀ i (t : ℚ), d i ≠ QuotientAddGroup.mk (t : ℂ)) := by
  obtain ⟨μ, hμ, hsum, hne⟩ :=
    exists_pointMeridians (fun i => (S.point i).proj) S.injective_point
  refine ⟨fun i => -RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass (μ i)),
    fun i => ?_, ?_, fun hω hn i t e => ?_⟩
  · have h := S.omega_meridian i (μ i) (hμ i)
    cases hs : S.sign i <;> simpa [hs] using h
  · rw [Finset.sum_neg_distrib, neg_eq_zero]
    exact ((map_sum (RelativeCohomologyOne.toHomologyHom S.omega) _ _).symm.trans
      (congrArg _ hsum)).trans (map_zero _)
  · refine hω _ (hne hn i) (-t) ?_
    rw [eq_comm, ← neg_eq_iff_eq_neg] at e
    rw [← e]
    push_cast
    rfl

end Canon.DecoratedSurface

end
