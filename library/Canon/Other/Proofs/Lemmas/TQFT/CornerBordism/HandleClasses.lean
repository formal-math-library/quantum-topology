import Canon.Other.Proofs.Lemmas.Manifold.SurfaceDegree
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.InteriorLagrangian
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleSeparation
import Canon.Other.Proofs.Lemmas.TQFT.Surface.DiscCaps
import Canon.Other.Proofs.Lemmas.TQFT.Surface.PantsEuler

/-!
# The interior classes of a surface with handles

Capping the boundary circles turns the interior classes into the first cohomology of a closed
surface, so their dimension is twice the genus of the capped surface. On the torus with two
holes there are two independent classes and the form is not zero.

## Main results

* `Canon.Bordism.finrank_interiorCohomology_of_capped`;
* `Canon.TQFT.finrank_interiorCohomology_twoHoledTorus`,
  `Canon.TQFT.exists_interiorCupForm_twoHoledTorus_eq_one`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- The first real cohomology of a closed connected oriented surface of Euler characteristic
`2 - 2g` has dimension `2g`. -/
theorem ClosedOrientedManifold.finrank_realFirstCohomology_of_hasEulerChar
    (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier] {g : ℕ}
    (h : HasEulerChar S.carrier (2 - 2 * (g : ℤ))) :
    Module.finrank ℝ (RealFirstCohomology S.carrier) = 2 * g := by
  obtain ⟨m, e, -⟩ := StandardSurface.exists_diffeomorph_standardSurface S
  obtain rfl : m = g := by
    have := h.unique ((StandardSurface.hasEulerChar_surface m).of_homeomorph e.toHomeomorph.symm)
    omega
  simpa using ((StandardSurface.isSurfaceOfType m).of_homeomorph
    e.toHomeomorph.symm).finrank_realFirstCohomology.2

open FiniteGauge in
/-- If capping a surface by discs gives a connected surface of genus `g`, the classes vanishing
on the boundary have dimension `2g`. -/
theorem Bordism.finrank_interiorCohomology_of_capped {X Y E F : ClosedOrientedManifold 1}
    [IsEmpty E.carrier] [IsEmpty F.carrier] (D : Bordism E X) (W : Bordism X Y)
    (D' : Bordism Y F) [Subsingleton (RealFirstCohomology D.carrier)]
    [Subsingleton (RealFirstCohomology D'.carrier)]
    (hD : Function.Injective (reducedMap (outInclusion D) 0))
    (hD' : Function.Injective (reducedMap (inInclusion D') 0))
    [ConnectedSpace ((D.comp W).comp D').carrier] {g : ℕ}
    (h : HasEulerChar ((D.comp W).comp D').carrier (2 - 2 * (g : ℤ))) :
    Module.finrank ℝ W.interiorCohomology = 2 * g := by
  obtain ⟨C, κ, -⟩ := ((D.comp W).comp D').exists_closedOrientedManifold_diffeomorph
  have : ConnectedSpace C.carrier :=
    κ.symm.toHomeomorph.surjective.connectedSpace κ.symm.continuous
  rw [← (LinearEquiv.ofBijective _
    (Bordism.cappedRestriction_bijective D W D' κ hD hD')).finrank_eq]
  exact C.finrank_realFirstCohomology_of_hasEulerChar (h.of_homeomorph κ.toHomeomorph.symm)

namespace TQFT

open FiniteGauge

/-- The torus with two holes is connected. -/
theorem connectedSpace_twoHoledTorus : ConnectedSpace (pantsComul.comp pantsMul).carrier := by
  have : ConnectedSpace pantsMul.carrier := Manifold.PantsDomain.connectedSpace_surface
  have : ConnectedSpace pantsComul.carrier := Manifold.PantsDomain.connectedSpace_surface
  exact connectedSpace_comp pantsComul pantsMul (.inl (1 : Circle))

/-- The classes of the torus with two holes that vanish on both boundary circles form a plane. -/
theorem finrank_interiorCohomology_twoHoledTorus :
    Module.finrank ℝ (pantsComul.comp pantsMul).interiorCohomology = 2 := by
  have := connectedSpace_twoHoledTorus
  have : ConnectedSpace discFrom.carrier := UnknotTube.connectedSpace_collaredDisc
  have : ConnectedSpace discTo.carrier := UnknotTube.connectedSpace_collaredDisc
  have : ConnectedSpace (discFrom.comp (pantsComul.comp pantsMul)).carrier :=
    connectedSpace_comp _ _ (1 : Circle)
  have : ConnectedSpace ((discFrom.comp (pantsComul.comp pantsMul)).comp discTo).carrier :=
    connectedSpace_comp _ _ (1 : Circle)
  have : Subsingleton (RealFirstCohomology discFrom.carrier) :=
    subsingleton_realFirstCohomology_disc
  have : Subsingleton (RealFirstCohomology discTo.carrier) :=
    subsingleton_realFirstCohomology_disc
  have : PathConnectedSpace circle.carrier :=
    Circle.exp_surjective.pathConnectedSpace (by fun_prop)
  refine Bordism.finrank_interiorCohomology_of_capped discFrom (pantsComul.comp pantsMul) discTo
    (ReflectsPointBoundaries.of_pathConnected _).reducedMap_injective
    (ReflectsPointBoundaries.of_pathConnected _).reducedMap_injective (g := 1) ?_
  rw [show (2 : ℤ) - 2 * ((1 : ℕ) : ℤ) = 1 + (-1 + -1) + 1 by norm_num]
  exact hasEulerChar_comp _ _ (hasEulerChar_comp _ _ hasEulerChar_disc
    (hasEulerChar_comp _ _ hasEulerChar_pantsComul hasEulerChar_pantsMul)) hasEulerChar_disc

/-- Two classes of the torus with two holes that vanish on the boundary pair to one. -/
theorem exists_interiorCupForm_twoHoledTorus_eq_one :
    ∃ u v : (pantsComul.comp pantsMul).interiorCohomology,
      (pantsComul.comp pantsMul).interiorCupForm u v = 1 := by
  set W := pantsComul.comp pantsMul
  have : Nontrivial W.interiorCohomology :=
    Module.nontrivial_of_finrank_eq_succ (n := 1) finrank_interiorCohomology_twoHoledTorus
  obtain ⟨u, hu⟩ := exists_ne (0 : W.interiorCohomology)
  obtain ⟨v, hv⟩ := not_forall.1 fun h ↦ hu (W.interiorCupForm_nondegenerate.1 u h)
  exact ⟨u, (W.interiorCupForm u v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩

end TQFT

end Canon

end
