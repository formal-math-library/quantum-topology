/-
Horizontal composites of cells read at two presentations of their composites.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsOne

/-!
# Horizontal composites at other presentations

In a presented space the class of a horizontal composite of two centred bimodule categories does
not depend on the presentations of the composites of their sources and targets, up to the
identifications of those composites.

* `BraidedDualizability.Reading.twoClass_hcomposite_transport`: the commuting square.
-/

noncomputable section

universe v u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.Reading

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)
  {X Y Z : S.Obj} {C C' : S.One X Y} {D D' : S.One Y Z} {E E₀ E' E₀' : S.One X Z}

/-- The identification of two presentations of one composite. -/
def compositeChange (c : CentralAlg.Composite C.1 D.1 E.1)
    (c₀ : CentralAlg.Composite C.1 D.1 E₀.1) :
    hoCat.mk (P.one E) ≅ hoCat.mk (P.one E₀) :=
  (oneComposeIso P ⟨(C, D, E), c⟩).symm ≪≫ oneComposeIso P ⟨(C, D, E₀), c₀⟩

/-- Horizontal composites of the same two cells at two pairs of presentations of composites are
carried to each other by the identifications of the composites. -/
theorem twoClass_hcomposite_transport {c : CentralAlg.Composite C.1 D.1 E.1}
    {c₀ : CentralAlg.Composite C.1 D.1 E₀.1} {c' : CentralAlg.Composite C'.1 D'.1 E'.1}
    {c₀' : CentralAlg.Composite C'.1 D'.1 E₀'.1} (M : S.Two C C') (N : S.Two D D')
    (Q : S.Two E E') (Q₀ : S.Two E₀ E₀') (h : CenteredBimod.HComposite M.1 N.1 c c' Q.1)
    (h₀ : CenteredBimod.HComposite M.1 N.1 c₀ c₀' Q₀.1) :
    twoClass P Q ≫ (compositeChange P c' c₀').hom =
      (compositeChange P c c₀).hom ≫ twoClass P Q₀ := by
  have e := (oneReading P X Y Z).composeIso_natural (compFunctorIso P.complete _ _ _)
    (τ := ⟨(C, D, E), c⟩) (τ' := ⟨(C', D', E'), c'⟩) ⟨(M, N, Q), h⟩
  have e₀ := (oneReading P X Y Z).composeIso_natural (compFunctorIso P.complete _ _ _)
    (τ := ⟨(C, D, E₀), c₀⟩) (τ' := ⟨(C', D', E₀'), c₀'⟩) ⟨(M, N, Q₀), h₀⟩
  change twoClass P Q ≫ (oneComposeIso P ⟨(C', D', E'), c'⟩).inv ≫ _ =
    ((oneComposeIso P ⟨(C, D, E), c⟩).inv ≫ (oneComposeIso P ⟨(C, D, E₀), c₀⟩).hom) ≫ _
  rw [← cancel_epi (oneComposeIso P ⟨(C, D, E), c⟩).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  refine Eq.trans ?_ e₀
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _))))

/-- A split epimorphism stays one at other presentations of composites. -/
theorem isSplitEpi_twoClass_hcomposite {c : CentralAlg.Composite C.1 D.1 E.1}
    {c₀ : CentralAlg.Composite C.1 D.1 E₀.1} {c' : CentralAlg.Composite C'.1 D'.1 E'.1}
    {c₀' : CentralAlg.Composite C'.1 D'.1 E₀'.1} (M : S.Two C C') (N : S.Two D D')
    (Q : S.Two E E') (Q₀ : S.Two E₀ E₀') (h : CenteredBimod.HComposite M.1 N.1 c c' Q.1)
    (h₀ : CenteredBimod.HComposite M.1 N.1 c₀ c₀' Q₀.1) [IsSplitEpi (twoClass P Q)] :
    IsSplitEpi (twoClass P Q₀) := by
  have e := twoClass_hcomposite_transport P M N Q Q₀ h h₀
  refine IsSplitEpi.mk' ⟨(compositeChange P c' c₀').inv ≫ section_ (twoClass P Q) ≫
    (compositeChange P c c₀).hom, ?_⟩
  rw [Category.assoc, Category.assoc, ← e, IsSplitEpi.id_assoc, Iso.inv_hom_id]

end BraidedDualizability.Reading

end
