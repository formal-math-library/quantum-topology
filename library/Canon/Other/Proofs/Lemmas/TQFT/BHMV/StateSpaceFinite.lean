import Canon.Other.Proofs.Lemmas.Skein.BandModel.SkeinStep
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Spanning
import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.FiniteOverCenter
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CurveIntegrality
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RegionGroup
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RegionSurface

/-!
# The state spaces of handlebodies are finite modules

The state space of a handlebody is a quotient algebra of the skein algebra of a planar region.
There every simple closed curve is integral as soon as the core is in genus one, so the quotient is
a finite module once the skein algebra is spanned by the chord diagrams of a band graph that
carries all loops.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open ChordCalculus Skein.BandModel
open Skein.Torus (planeManifoldOrientation)

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- The quotient algebra of a planar region is a finite module if the skein algebra is spanned by
chord diagrams whose simple ones are curves, and the core is integral. -/
theorem finite_quotient_regionIdeal
    (hcore : IsIntegral R (Ideal.Quotient.mk (regionIdeal 1 R A)
      (SkeinAlgebra.mk _ R A coreCurve.flatLift))) (n : ℕ)
    {G : BandData (planarRegion n)}
    (hG : IsBandGraph (planeManifoldOrientation.restrict (planarRegion n)) G)
    (C : Rules (Fin G.numEdges) R
      (SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion n)) R A))
    (hdisc : C.disc = G.sideDisc) (hpos : C.pos = G.sidePos)
    (hval : C.val = diagramSkein (planeManifoldOrientation.restrict (planarRegion n)) R A G)
    (hspan : Submodule.span R (C.val '' {l | IsState C.disc l}) = ⊤) :
    Module.Finite R (SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion n)) R A ⧸
      regionIdeal n R A) := by
  refine Rules.moduleFinite_of_isIntegral (Ideal.Quotient.mkₐ R (regionIdeal n R A))
    Ideal.Quotient.mk_surjective hspan fun l hl hcl _ hcon => ?_
  rw [hdisc] at hl hcon
  rw [hpos] at hcl
  obtain ⟨γ, hγ⟩ := exists_diagramSkein_eq_flatLift hG hl R A hcon hcl
  rw [hval, hγ, Ideal.Quotient.mkₐ_eq_mk]
  exact isIntegral_flatLift hcore γ

/-- All state spaces are finite modules if the core is integral in genus one. -/
theorem finite_bhmvStateSpace_of_isIntegral
    (hcore : IsIntegral R (Ideal.Quotient.mk (regionIdeal 1 R A)
      (SkeinAlgebra.mk _ R A coreCurve.flatLift)))
    (genera : List ℕ) : Module.Finite R (bhmvStateSpace R A genera) := by
  refine finite_bhmvStateSpace_of_forall_singleton R A (fun n => ?_) genera
  obtain ⟨G, hG, htop⟩ := exists_bandGraph_adjoin_eq_top (isFiniteTypeSurface_planarRegion n)
    (planeManifoldOrientation.restrict (planarRegion n))
  obtain ⟨C, hpos, hdisc, hval⟩ := hG.exists_rules R A (by simp)
  exact finite_bhmvStateSpace_singleton_of_quotient n R A (finite_quotient_regionIdeal hcore n hG C
    hdisc hpos hval (C.span_eq_top_of_adjoin_eq_top (by rw [hval, hdisc]; exact htop R A)))

end Canon.BHMVPlanar
