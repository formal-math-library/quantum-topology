import Canon.CobordismProgram.Noncompact.Proofs.Framed
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.CoreComponents
import Canon.Lemmas.StandardForms.AnySize.HalfDualizableMap
import Canon.StandardForms.AnySize.NoncompactFramed.Statements
import Canon.StandardForms.AnySize.Proofs.HalfDualizableFamily
import Canon.StandardForms.AnySize.Proofs.HalfDualizablePieces
import Canon.StandardForms.AnySize.Proofs.PairsReduction
import Canon.StandardForms.AnySize.Proofs.Parts

/-!
# The noncompact cobordism hypothesis for framed surfaces, any size: proof

Half dualizable objects of the target are half dualizable in the pieces above some small one onto
which countable diagrams retract.  These are lifts of small targets, where the theorem is proved.

## Main results

* `StandardForms.AnySize.noncompact_framed_proved`: the theorem.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLurie CobordismLurie.AnyUniverse
open CobordismProgram (PBordFrNcGamma)
open HigherCat.NUpleSimplicialSpace (objMap)

noncomputable section

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- Evaluation at the framed point of theories on the noncompact part, natural in the target. -/
def evalNcPointNat : functorsFrom.{w} PBordFrNcGamma ⟶ levelOf (1 : ℕ) (op (zeroIndex 2)) where
  app := liftedEvalNcPoint
  naturality _ _ g := (congrArg (_ ≫ ·) (symmMonoidalFun.evalObj_eq _ _)).trans
    ((coherentNat.postcomp_evalAt (Functor.uncurry.map g) _ _).trans
      (congrArg (· ≫ _) (symmMonoidalFun.evalObj_eq _ _).symm))

/-- **The noncompact cobordism hypothesis for framed surfaces, for targets of any size.**

Route: the framed form of Lurie's Theorem 4.2.11, for small targets
`CobordismProgram.noncompact_cobordism_hypothesis_framed_proved`.
Departure: the source says nothing of the size of the target; targets of any universe are reduced
to small pieces by `StandardForms.AnySize.HasSmallSupport.exists_equivalence_fullOn`, and half
dualizable objects to them by `StandardForms.AnySize.IsHalfDualizable.exists_piece`. -/
theorem noncompact_framed_proved
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2) (hC : IsSymmetricMonoidalComplete C) :
    ∃ φ : (symmMonoidalFun (liftGamma.{w} PBordFrNcGamma) C).core ⟶
        (halfDualizableCore hC : SSet.{w}),
      φ ≫ (halfDualizableCore hC).ι = liftedEvalNcPoint C ∧ IsWeakEquivalence φ := by
  have hlift : ∀ Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2, IsSymmetricMonoidalComplete Z →
      IsSymmetricMonoidalComplete (liftGamma.{w} Z) := fun Z =>
    isSymmetricMonoidalComplete_liftGamma_iff.2
  refine HasSmallSupport.exists_equivalence_fullOn (hasSmallSupport_functorsFrom PBordFrNcGamma)
    (.levelOf (1 : ℕ) (op (zeroIndex 2))) evalNcPointNat hC (IsHalfDualizable hC)
    (fun Z hZ z => IsHalfDualizable (hlift Z hZ) z) ?_ ?_ ?_ ?_
  · exact fun Z hZ x y h => (isHalfDualizable_liftGamma hZ _ x).trans
      ((CobordismProgram.Noncompact.isHalfDualizable_iff_of_π₀_eq hZ
        ((bijective_mapπ₀_uliftπ₀ (𝟙 _)).1 h)).trans (isHalfDualizable_liftGamma hZ _ y).symm)
  · intro Z hZ
    have hk : HasKanLevels Z := fun m k => (hZ.2 m).2.1 k.unop
    refine ⟨KeepsKan.coherentFrom _ _ (hasKanLevels_liftGamma hk),
      hasKanLevels_liftGamma hk (1 : ℕ) _, ?_⟩
    exact exists_equivalence_fullOn_lift (P₀ := CobordismProgram.IsHalfDualizable hZ)
      (CobordismProgram.noncompact_cobordism_hypothesis_framed_proved Z hZ)
      ((symmMonoidalFunLiftIso PBordFrNcGamma Z).app (op (zeroIndex 2))) (Iso.refl _)
      (symmMonoidalFunLiftIso_evalObj _) (isHalfDualizable_liftGamma hZ _)
  · exact fun Z hZ g z h => h.map hC g
  · intro x hx
    let X := Functor.uncurry.obj C
    have hX : IsSymmetricMonoidalComplete (Functor.curry.obj X) :=
      (Functor.curry_obj_uncurry_obj C).symm ▸ hC
    let u := Functor.currying.unitIso.hom.app C
    obtain ⟨T, hT, h⟩ := (hx.map hX u).exists_piece
    refine ⟨T, hT, fun Y hle hY Z hZ e z hz => ?_⟩
    have h' := (h Y hle hY (hY.isSymmetricMonoidalComplete_curried hC)
      (objMap (e.hom.app (1 : ℕ)) z) (by rw [← hz]; rfl)).map (hlift Z hZ) e.inv
    exact (congrArg (IsHalfDualizable (hlift Z hZ))
      (congrArg (fun t => objMap (t.app (1 : ℕ)) z) e.hom_inv_id)).mp h'

end StandardForms.AnySize
