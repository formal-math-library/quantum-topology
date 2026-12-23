/-
Vertical composites of centred bimodules along a change of the target algebra.
-/
import Canon.BraidedDualizability.CentralAdjunction.Proofs.BimoduleTransport

/-!
# A change of the target keeps vertical composites

Centred bimodules moved along an isomorphism of the central structures of their target keep their
vertical composites, and moving forth and back changes nothing.

* `BraidedDualizability.AdjointOne.target_symm_target`: forth and back.
* `BraidedDualizability.AdjointOne.isComposite_target`: a change of the target keeps composites.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.AdjointOne

variable {k : Type u} [Field k]

section Structures

variable {V : Type*} [Category V] [MonoidalCategory V]
  {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type*} [Category D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {F : V ⥤ Canon.DrinfeldCenter C} [F.Monoidal] {G G' : V ⥤ Canon.DrinfeldCenter D} [G.Monoidal]
  [G'.Monoidal] {M : Type*} [Category M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [Canon.BimoduleCategory k C D M]

/-- Moving a centred structure forth and back along the target changes nothing. -/
theorem mapTarget_symm_mapTarget (φ : G ≅ G') [NatTrans.IsMonoidal φ.hom]
    [NatTrans.IsMonoidal φ.symm.hom] (η : Canon.CenteredStructure k F G M) :
    CenteredTransport.mapTarget φ.symm (CenteredTransport.mapTarget φ η) = η := by
  refine CenteredTransport.ext fun a m => ?_
  have h : (φ.hom.app a).f ≫ (φ.inv.app a).f = 𝟙 _ :=
    congrArg Center.Hom.f (φ.hom_inv_id_app a)
  rw [CenteredTransport.mapTarget_iso_hom, CenteredTransport.mapTarget_iso_hom, Category.assoc,
    ← MonoidalRightAction.actionHomRight_comp]
  exact (congrArg (fun t => (η.iso a m).hom ≫ m ⊴ᵣ t) h).trans (by simp)

end Structures

variable {A B : Canon.BraidedTensorCat.{u, u, u + 1} k} {T : Canon.TensorCat.{u, u, u + 1} k}
  {s t : Canon.CentralStructure k A.carrier B.carrier T.carrier} (e : CentralStructureIso s t)
  {C D : Canon.CentralAlgebra A B}

/-- Moving the target forth and back changes nothing. -/
theorem target_symm_target (M : Canon.CenteredBimodule C (⟨T, s⟩ : Canon.CentralAlgebra A B)) :
    e.symm.target (e.target M) = M := by
  have := e.leftIso_isMonoidal
  have := e.rightIso_isMonoidal
  have : NatTrans.IsMonoidal e.leftIso.symm.hom := e.symm.leftIso_isMonoidal
  have : NatTrans.IsMonoidal e.rightIso.symm.hom := e.symm.rightIso_isMonoidal
  exact congrArg₂ (Canon.CenteredBimodule.mk _) (mapTarget_symm_mapTarget _ _)
    (mapTarget_symm_mapTarget _ _)

/-- A change of the target keeps composites. -/
theorem isComposite_target {M : Canon.CenteredBimodule C D}
    {N : Canon.CenteredBimodule D (⟨T, s⟩ : Canon.CentralAlgebra A B)}
    {P : Canon.CenteredBimodule C (⟨T, s⟩ : Canon.CentralAlgebra A B)}
    (h : M.IsComposite N P) : M.IsComposite (e.target N) (e.target P) := by
  obtain ⟨F, hF, hl, hr⟩ := h
  have := e.leftIso_isMonoidal
  have := e.rightIso_isMonoidal
  refine ⟨F, hF, fun a m n => ?_, fun a m n => ?_⟩
  all_goals
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (F.rightIso_naturality_right m n _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (by first | exact hl a m n | exact hr a m n)).trans ?_)))
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((F.toFunctor.obj m).map_comp _ _).symm)))))

end BraidedDualizability.AdjointOne

end
