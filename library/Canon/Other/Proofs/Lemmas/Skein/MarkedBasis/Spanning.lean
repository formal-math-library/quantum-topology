import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.LinkSpan
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.TrivialLoops
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Vertical
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.GeneralPosition

/-!
# Multicurves span the skein algebra of a marked surface

A positively ordered link with ends at distinct points is isotopic to one with immersed shadow and
transversal double points, then to one with regular shadow, whose crossings and trivial loops are
resolved: so the classes of multicurves span.

## Main results

* `Canon.MarkedSurface.MarkedSkeinAlgebra.span_multicurves_eq_top`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon.Skein

namespace Canon.MarkedSurface.MarkedSkeinAlgebra

variable (S : MarkedSurface) (R : Type*) [CommRing R] (A : Rˣ)

/-- The classes of multicurves span the skein algebra of a marked surface. -/
theorem span_multicurves_eq_top :
    Submodule.span R (range fun C : S.FlatMulticurve => mk R A C.link C.isLink) = ⊤ := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology { x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0 })
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  refine eq_top_of_mk_mem _ fun α h hp hinj => ?_
  have : LocallyCompactSpace S.punctured := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  obtain ⟨⟨T, σ⟩, hiso, hends, himm, hfin, htr⟩ :=
    α.exists_isIsotopic_general_position hinj
  obtain ⟨β, hβ, hreg, hβends⟩ := himm.exists_isRegular_isIsotopic S.puncturedOrientation
    hfin htr σ
  have hαβ : α.IsIsotopic β := hiso.trans _ _ _ hβ
  rw [mk_eq_of_isIsotopic h (h.of_isIsotopic hαβ) hαβ]
  refine Submodule.span_mono ?_ (mk_mem_span_flatClasses R A hreg (h.of_isIsotopic hαβ)
    (isPositivelyOrdered_of_statedEnds_eq hp (hβends.trans hends)))
  rintro _ ⟨C, -, rfl⟩
  exact ⟨C, rfl⟩

end Canon.MarkedSurface.MarkedSkeinAlgebra

end
