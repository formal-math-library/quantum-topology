import Canon.Other.Proofs.Lemmas.Algebra.LagrangianExistence
import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.HandleClasses
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.CutStep
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.ConnectedSpanning

/-!
# Compressing a connected surface

A connected surface with a point of no integral degree that is not simply connected is spanned by
connected surfaces with such a point and less first cohomology, once one step is known: cutting
along a band spans, over finitely many colours of the core.

## Main results

* `Canon.DecoratedSurface.IsNonIntegralConnected.exists_compression`
-/

noncomputable section

open Set Function Module Topology
open scoped Manifold ContDiff

namespace Canon.DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r}

theorem connectedSpace_of_numComponents_eq_one (h : S.numComponents = 1) :
    ConnectedSpace S.surface.carrier := by
  have hc := (natCard_connectedComponents S).trans h
  obtain ⟨hsub, ⟨c⟩⟩ := Nat.card_eq_one_iff_unique.1 hc
  obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe c
  exact connectedSpace_iff_connectedComponent.2
    ⟨x, eq_univ_of_forall fun y => ConnectedComponents.coe_eq_coe'.1 (Subsingleton.elim _ _)⟩

namespace IsNonIntegralConnected

variable (hS : S.IsNonIntegralConnected)

include hS

theorem hasNonintegralPoints : S.HasNonintegralPoints := fun x => by
  have := connectedSpace_of_numComponents_eq_one hS.numComponents_eq
  obtain ⟨j, hj⟩ := hS.exists_point
  exact ⟨j, by simp [PreconnectedSpace.connectedComponent_eq_univ], hj⟩

/-- Cutting a connected surface along a band lowers the dimension of its first cohomology. -/
theorem finrank_realFirstCohomology_cutSurface_lt {γ : SimpleClosedCurve (𝓡 2) S.surface.carrier}
    {c : γ.CutAndCap} {U : UnrolledWeightModule r} (h : S.IsBandCut c U)
    (L : Submodule ℝ (RealFirstCohomology c.surface.carrier))
    (hL : IsLagrangian c.surface.cupForm L) :
    finrank ℝ (RealFirstCohomology (h.cutSurface L hL).surface.carrier) <
      finrank ℝ (RealFirstCohomology S.surface.carrier) := by
  have := connectedSpace_of_numComponents_eq_one hS.numComponents_eq
  have : ConnectedSpace c.surface.carrier :=
    connectedSpace_of_numComponents_eq_one (S := h.cutSurface L hL) hS.numComponents_eq
  obtain ⟨g, e, -⟩ := StandardSurface.exists_diffeomorph_standardSurface S.surface
  obtain ⟨g', e', -⟩ := StandardSurface.exists_diffeomorph_standardSurface c.surface
  have hg := (StandardSurface.hasEulerChar_surface g).of_homeomorph e.toHomeomorph.symm
  have hg' := (StandardSurface.hasEulerChar_surface g').of_homeomorph e'.toHomeomorph.symm
  have hadd := hg'.unique (S.surface.hasEulerChar_add_two_of_cut γ IsBandCut.disc₁_ne_disc₂
    c.contMDiffOn_toFun.continuousOn c.contMDiffOn_invFun.continuousOn c.mapsTo_toFun
    c.mapsTo_invFun c.leftInvOn c.rightInvOn hg)
  rw [S.surface.finrank_realFirstCohomology_of_hasEulerChar hg,
    show finrank ℝ (RealFirstCohomology (h.cutSurface L hL).surface.carrier) = 2 * g' from
      c.surface.finrank_realFirstCohomology_of_hasEulerChar hg']
  omega

/-- If cutting along a band spans over finitely many colours of the core, a connected surface with
a point of no integral degree that is not simply connected is spanned by connected surfaces with
such a point and less first cohomology. -/
theorem exists_compression (P : StatePairing r)
    (hstep : ∀ (B : S.BandSurgery) (γ : SimpleClosedCurve (𝓡 2) S.surface.carrier)
      (c : γ.CutAndCap), c.band = B.band →
      (∀ n : ℤ, RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass B.coreLoop) ≠
        QuotientAddGroup.mk (n : ℂ)) →
      ∀ (hcut : ∀ U, UnrolledWeightModule.weightDegree
          (-RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass B.coreLoop)) U →
            S.IsBandCut c U)
        (L : Submodule ℝ (RealFirstCohomology c.surface.carrier))
        (hL : IsLagrangian c.surface.cupForm L),
        ∃ (ι : Type) (_ : Fintype ι) (U : ι → UnrolledWeightModule r)
          (hU : ∀ j, UnrolledWeightModule.weightDegree
            (-RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass B.coreLoop)) (U j))
          (G : ∀ j, DecoratedCobordism ((hcut (U j) (hU j)).cutSurface L hL) S),
          IsSpanningStateFamily P G)
    (hsc : ¬ SimplyConnectedSpace S.surface.carrier) :
    ∃ (ι : Type) (_ : Fintype ι) (R : ι → DecoratedSurface r)
      (G : ∀ j, DecoratedCobordism (R j) S), IsSpanningStateFamily P G ∧
        ∀ j, (R j).IsNonIntegralConnected ∧
          finrank ℝ (RealFirstCohomology (R j).surface.carrier) <
            finrank ℝ (RealFirstCohomology S.surface.carrier) := by
  have := connectedSpace_of_numComponents_eq_one hS.numComponents_eq
  obtain ⟨x⟩ : Nonempty S.surface.carrier := inferInstance
  have hx : ¬ SimplyConnectedSpace ↥(connectedComponent x) := fun h => hsc <|
    ((Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ x)).trans
      (Homeomorph.Set.univ _)).symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨B, γ, c, hc, hn, hcut⟩ := hS.hasNonintegralPoints.exists_isBandCut hx
  obtain ⟨L, hL⟩ := exists_isLagrangian c.surface.cupForm_isAlt
  obtain ⟨ι, hι, U, hU, G, hG⟩ := hstep B γ c hc hn hcut L hL
  refine ⟨ι, hι, _, G, hG, fun j => ⟨⟨hS.numComponents_eq, ?_⟩,
    hS.finrank_realFirstCohomology_cutSurface_lt _ L hL⟩⟩
  obtain ⟨k, -, hk⟩ :=
    (hcut (U j) (hU j)).hasNonintegralPoints_cutSurface hS.hasNonintegralPoints L hL
      (c.toFun x)
  exact ⟨k, hk⟩

end IsNonIntegralConnected

end Canon.DecoratedSurface

end
