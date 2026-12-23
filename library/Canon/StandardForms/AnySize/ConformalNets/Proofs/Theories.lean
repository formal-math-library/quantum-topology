import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.HoCat
import Canon.Lemmas.StatementNotions.HomotopyBicategory.ClassDiagram
import Canon.StandardForms.AnySize.ConformalNets.Proofs.PointValues
import Canon.StandardForms.AnySize.Framed.Proofs
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Proofs.Biequivalence

/-!
# Framed field theories in a dicategory object

Let the tricategory of a dicategory object be given by a symmetric monoidal complete 3-fold Segal
space. A 0-cell that labels a fully dualizable object is, up to equivalence, the value at the point
of a framed field theory.

## Main results

* `StandardForms.AnySize.exists_framedTheory_of_isFullyDualizable`
-/

universe w u v

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLurie StatementNotions FieldTheoryResults
open FurtherTheory.FusionLoops.HigherCat.HoCatSanity (nonempty_hoCat_iso_of_isEquivalentObj)

namespace StandardForms.AnySize

/-- **A 0-cell that labels a fully dualizable object is a value at the point** of a framed field
theory, up to equivalence. -/
theorem exists_framedTheory_of_isFullyDualizable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K}
    {T : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (hT : IsSymmetricMonoidalComplete T)
    {hV : ∀ m, IsNFoldSegal (T.obj m)}
    {E : Trifunctor (homotopyTricategory (hV (1 : ℕ))) C.tricategory}
    {a : C.tricategory.Obj} {x : (T.obj (1 : ℕ)).Obj} (h : AreEquivalent (E.obj x) a)
    (hx : IsFullyDualizable T x) :
    ∃ Z : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 3 3)) T).Obj,
      AreEquivalent (E.obj ((liftedEvalPoint 3 T).app (op ⦋0⦌) Z)) a := by
  obtain ⟨-, φ, hφ, hw⟩ := (cobordism_hypothesis_framed_proved 3 T hT).1 (by decide)
  have hc := hT.2 (1 : ℕ)
  let F := HomotopyOneCategory.map E.homotopyPseudofunctor
  let G := toHoCat (hX := hT.1.1 (1 : ℕ)) hc
  obtain ⟨i⟩ := areEquivalent_iff.1 h
  obtain ⟨Z, hZ⟩ := exists_isEquivalentObj_value hT hφ hw hx
  obtain ⟨j⟩ := nonempty_hoCat_iso_of_isEquivalentObj hZ
  exact ⟨Z, areEquivalent_iff.2 ⟨F.mapIso (G.preimageIso (X := ⟨⟨_⟩⟩) (Y := ⟨⟨x⟩⟩) j) ≪≫ i⟩⟩

end StandardForms.AnySize
