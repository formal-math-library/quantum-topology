import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Duals
import Canon.Lemmas.CobordismLow.DimensionOne.FullyDualizable
import Canon.Lemmas.CobordismProgram.TruncationMonoidal

/-!
# Dualizable objects in the retracting pieces of a large target

An object of a symmetric monoidal Segal space is dualizable exactly when it has a right adjoint in
the bar construction.  So the inclusion of a piece of a target onto which countable diagrams
retract reflects dualizable objects.

## Main results

* `StandardForms.AnySize.isDualizable_iff_exists_isAdjointPair`
* `StandardForms.AnySize.isDualizable_of_incl`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.AdmitsAdjoints
open CobordismLow CobordismLow.DualLink CobordismLurie.AnyUniverse
open HigherCat.NUpleSimplicialSpace (truncation objMap)

noncomputable section

namespace StandardForms.AnySize

/-- An object of a symmetric monoidal Segal space is dualizable exactly when it has a right adjoint
in the bar construction. -/
theorem isDualizable_iff_exists_isAdjointPair {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1}
    (hC : IsSymmetricMonoidal C) (x : (C.obj (1 : ℕ)).Obj) :
    IsDualizable hC x ↔
      ∃ r, IsAdjointPair ((deloopingSpace C).cells 1) (deloopingArrow C x) r := by
  refine ⟨fun h => ?_, fun ⟨r, hr⟩ => ?_⟩
  · let m : MonoidalCategory (hoCat (C.obj (1 : ℕ))) :=
      (segalDiagram_hoDiagram hC).monoidalCategory
    obtain ⟨d⟩ := (isDualizable_iff_hasRightDual hC x).1 h
    obtain ⟨r, hr⟩ := hoCat.mk_bijective.2 d.rightDual
    exact ⟨_, (isAdjointPair_deloopingSpace_iff hC x r).2 (exists_adjunctionData_of_exactPairing
      (segalDiagram_hoDiagram hC) _ _ ⟨hr ▸ d.exact⟩)⟩
  · obtain ⟨y, rfl⟩ := deloopingArrow_surjective C r
    exact isDualizable_of_isAdjointPair hC hr

/-- The objects and 1-morphisms of the `Γ`-object underlying a diagram, as a construction. -/
abbrev lowPart : (SegalGamma × (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{w}) ⥤
    SegalGamma ⥤ NUpleSimplicialSpace.{w} 1 :=
  Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj (truncation 1 1)

/-- **Dualizable objects descend to retracting pieces.** -/
theorem isDualizable_of_incl {X : SegalGamma × (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{w}}
    {Y : SubDiagram X} (hY : RetractsCountable Y) (hX : IsSymmetricMonoidal (lowPart.obj X))
    (hY' : IsSymmetricMonoidal (lowPart.obj Y.diagram))
    {z : ((lowPart.obj Y.diagram).obj (1 : ℕ)).Obj}
    (h : IsDualizable hX (objMap ((lowPart.map Y.incl).app (1 : ℕ)) z)) : IsDualizable hY' z := by
  let Φ := lowPart.{w} ⋙ deloopingSpaceFunctor 1
  have hΦ : HasSupportedLevels Φ := fun K => isCountablySupportedSpace_evaluation
    (SegalGamma.ofSimplex.obj (op (K.unop 0)),
      (appendZeroFunctor 1 1).op.obj (op fun j : Fin 1 => K.unop j.succ))
  have hF := isCountablySupported_cellsPoints hΦ 1 1
  refine (isDualizable_iff_exists_isAdjointPair hY' z).2 (IsSupportedPred.of_incl
    (F := cellsPoints Φ 1 1) (P := fun Z g => ∃ r, IsAdjointPair ((Φ.obj Z).cells 1) g r)
    (.exists_ hF _ (isSupportedPred_isAdjointPair hΦ _ _ (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl))
    hF hY _ ?_)
  obtain ⟨r, hr⟩ := (isDualizable_iff_exists_isAdjointPair hX _).1 h
  have e : (cellsPoints Φ 1 1).map Y.incl (deloopingArrow (lowPart.obj Y.diagram) z) =
      deloopingArrow (lowPart.obj X) (objMap ((lowPart.map Y.incl).app (1 : ℕ)) z) :=
    congrArg (fun t => t.app (op ⦋0⦌) z) (((lowPart.map Y.incl).app (1 : ℕ)).naturality
      (toZero fun i : Fin 1 => (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌) i.succ).op)
  exact ⟨r, e ▸ hr⟩

end StandardForms.AnySize
