/-
The Poincaré conjecture and elliptisation, proved.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Proofs.FromSurgeryInputs
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.BlowUpCanonical
import Canon.Riemannian.SphericalSpaceForm.Statements

/-!
# Poincaré conjecture and elliptisation: the proof

* `Riemannian.poincare_and_elliptisation_proved`.
-/

open scoped Manifold ContDiff

universe u

namespace Riemannian

/-- The proof of `Riemannian.poincare_and_elliptisation`.

Route: Perelman's. From a normalised metric (`HamiltonIvey.exists_isPinched_scaleMetric`) Ricci
flows with surgery run up to every horizon (`Surgery.canFlowTo_of_blowUp`). It rests on short time
existence (`ricciFlow_shortTime_proved`), Hamilton–Ivey pinching
(`HamiltonIvey.IsPinched.of_isRicciFlowOn`), Hamilton's Harnack inequality
(`KappaSolutions.rate_add_div_nonneg`) and compactness theorem
(`exists_limitFlow_of_noncollapsed`), non-collapsing through surgeries
(`Surgery.History.exists_isNoncollapsed_entropyGe`, with the gain of entropy along horns
`Surgery.exists_hornData`), canonical neighbourhoods propagated by contradiction
(`Surgery.exists_hasCanonicalNeighbourhoods_of_sequences`): curvature is bounded at bounded
distance (`Surgery.History.exists_scal_le_at_bounded_distance_of_no_new_points`), so a blow-up
limit away from caps is a kappa solution (`Surgery.exists_isKappaSolution_limit`), whose structure
is known (`KappaSolutions.hasPrecompactness`, `KappaSolutions.hasCylinderRigidity`,
`KappaSolutions.exists_eventually_isCanonicalAt`), while caps persist
(`Surgery.BlowUpSequence.capsPersistAlong`) and near one the standard solution decides
(`Surgery.exists_frequently_isCanonicalAt_of_newPoints`,
`IsStandardSolution.exists_isCanonicalAt_end`). Canonical neighbourhoods also hold just after a
surgery (`Surgery.exists_canonicalNeighbourhoods_start`), and the surgery
(`Surgery.exists_surgeryStep_parameters`) is done at necks of the scale `h`
(`Surgery.exists_necks_at_horns`). The flow becomes extinct as the width of a sweep-out class of
nonzero degree (`Elliptisation.exists_carriesClass`) decreases (`Width.slope_classWidth_le`,
`Extinct.isSphericalSpaceForm_of_canFlowTo`), and space forms pass back over the surgeries
(`Surgery.isSphericalSpaceForm_of_isCapped`, `Surgery.exists_isSphericalSpaceForm_of_discarded`).
Departures from Perelman: non-collapsing through surgeries comes from the monotone entropy, its
loss at a surgery bounded by the gain along the horns, and not from reduced volume; the parameters
are constant up to a horizon fixed in advance by the width, so no sequence of intervals of time is
needed; extinction uses the width of sweep-outs by spheres (Colding–Minicozzi) and not curve
shortening of loops; no prime decomposition is used. -/
theorem poincare_and_elliptisation_proved (M : Type u) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (hM : Manifold.IsOrientableB (𝓡 3) M) (x : M)
    (hx : Finite (FundamentalGroup M x)) :
    IsSphericalSpaceForm 3 M ∧
      (SimplyConnectedSpace M →
        Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  Extinct.poincare_and_elliptisation_of_inputs Surgery.exists_eventually_isCanonicalAt M hM x hx

end Riemannian
