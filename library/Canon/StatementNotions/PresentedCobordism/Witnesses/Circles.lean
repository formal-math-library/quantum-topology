/-
Circles with and without curls as round circles with a framing.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery.Sanity
import Canon.FiniteTypeFoundations.LMOFunctor.Invariant.Sanity
import Canon.Lemmas.StatementNotions.RelativeCobordism.RingClass

/-!
# Circles with curls

A circle with one curl is isotopic to a round circle whose framing makes one turn, and a circle
without curls to one whose framing does not turn.

## Main results

* `StatementNotions.isMember_curl`, `StatementNotions.isMember_curl_inv`, `StatementNotions.isMember_ring`
-/

noncomputable section

open CategoryTheory FiniteTypeFoundations MonoidalCategory TangleB

namespace StatementNotions

/-- The circle with one curl is isotopic to the round circle with framing `-1`. -/
theorem isMember_curl :
    FT.IsMember ((FramedHom.cup true : FT.of [] ⟶ FT.of [true] ⊗ FT.of [false]) ≫
        (β_ (FT.of [true]) (FT.of [false])).hom ≫
          (FramedHom.cap true : FT.of [false] ⊗ FT.of [true] ⟶ FT.of []))
      (FramedTangleB.twistedRing (-1)) := by
  have h := (InvariantSanity.presents_kinkLink true).isClassOf_slabWord
  rw [← FramedHom.stacking.real_ofWord _ (InvariantSanity.kinkLink true).isPath_slabWord] at h
  refine (congrArg (FT.IsMember · _) ?_).mp h
  change FT.classFunctor.map (RibbonCat.cup true ≫
    (β_ (RibbonCat.pt true) (RibbonCat.pt false)).hom ≫ RibbonCat.cap true) = _
  rw [Functor.map_comp, Functor.map_comp]
  exact congrArg₂ _ (FT.classFunctor_map_cup true) (congrArg₂ _
    (FT.classFunctor_map_braiding_hom [true] [false]) (FT.classFunctor_map_cap true))

/-- The circle with one curl of the other sign is isotopic to the round circle with framing `1`. -/
theorem isMember_curl_inv :
    FT.IsMember ((FramedHom.cup true : FT.of [] ⟶ FT.of [true] ⊗ FT.of [false]) ≫
        (β_ (FT.of [false]) (FT.of [true])).inv ≫
          (FramedHom.cap true : FT.of [false] ⊗ FT.of [true] ⟶ FT.of []))
      (FramedTangleB.twistedRing 1) := by
  have h := (InvariantSanity.presents_kinkLink false).isClassOf_slabWord
  rw [← FramedHom.stacking.real_ofWord _ (InvariantSanity.kinkLink false).isPath_slabWord] at h
  refine (congrArg (FT.IsMember · _) ?_).mp h
  change FT.classFunctor.map (RibbonCat.cup true ≫
    (RibbonCat.X false true).inv ≫ RibbonCat.cap true) = _
  rw [Functor.map_comp, Functor.map_comp]
  have e : FT.classFunctor.mapIso (RibbonCat.X false true) = β_ (FT.of [false]) (FT.of [true]) :=
    Iso.ext ((congrArg FT.classFunctor.map (RibbonCat.braid_pt_pt _ _)).symm.trans
      (FT.classFunctor_map_braiding_hom [false] [true]))
  exact congrArg₂ _ (FT.classFunctor_map_cup true)
    (congrArg₂ _ (congrArg Iso.inv e) (FT.classFunctor_map_cap true))

/-- The round circle with framing `0` is isotopic to a circle without curls. -/
theorem isMember_ring : FT.IsMember (encircledStrands []) (FramedTangleB.twistedRing 0) := by
  have h := PresentsSanity.presents_circle.isClassOf_slabWord
  rw [← FramedHom.stacking.real_ofWord _ QTangleExamples.circle.isPath_slabWord] at h
  refine (congrArg (FT.IsMember · _) ?_).mp h
  rw [← RingClass.classFunctor_map_ringWord, RingClass.ringWord_eq]
  rfl

end StatementNotions

end
