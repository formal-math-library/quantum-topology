import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SquareStrings
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PlaneIconRestrict

/-!
# Morphisms of strings of icons at the ends

A morphism of strings of length one of an icon of morphisms of planes is always an identity on
the two ends of the string, and on a face where the icon restricts to an identity.

## Main results

* `BraidedDualizability.BrTensModel.planeIconHom_congr`: icons of equal morphisms;
* `BraidedDualizability.BrTensModel.exists_restrP_planeIconHom_eq`,
  `BraidedDualizability.BrTensModel.exists_restrQ_planeIconHom_eq`,
  `BraidedDualizability.BrTensModel.fixesS_planeIconHom`: identities at the ends.
-/

noncomputable section

open CategoryTheory Simplicial

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel GridDiagram GridCondition

universe u

variable {k : Type u} [Field k] {p q p' q' : ℕ} {A B : Plane k (Fin (p + 1)) (Fin (q + 1))}
  {F G : PlaneHom A B} (hA : A.IsMorita) (hB : B.IsMorita)

/-- Equal icons between equal morphisms of planes have equal morphisms of strings. -/
theorem planeIconHom_congr {A' B' : Plane k (Fin (p + 1)) (Fin (q + 1))}
    {F' G' : PlaneHom A' B'} (hA' : A'.IsMorita) (hB' : B'.IsMorita) (hAA : A = A')
    (hBB : B = B') (hF : HEq F F') (hG : HEq G G') {η : F ⟶ G} {η' : F' ⟶ G'}
    (hη : PlaneHom.IsIsoDiag η) (hη' : PlaneHom.IsIsoDiag η') (h : HEq η η') :
    HEq (planeIconHom hA hB η hη) (planeIconHom hA' hB' η' hη') := by
  subst hAA hBB
  cases eq_of_heq hF
  cases eq_of_heq hG
  cases eq_of_heq h
  rfl

variable {hA hB}

/-- An icon restricting to an identity on a face gives a morphism of strings restricting to an
identity there. -/
theorem exists_restrP_planeIconHom_eq {η : F ⟶ G} (hη : PlaneHom.IsIsoDiag η)
    (f : (⦋p'⦌ : SimplexCategory) ⟶ ⦋p⦌) {U : Plane k (Fin (p' + 1)) (Fin (q + 1))}
    (hU : U.IsMorita) (hAU : A.restrict f.toOrderHom OrderHom.id = U)
    (hBU : B.restrict f.toOrderHom OrderHom.id = U)
    (hF : HEq (F.restrict f.toOrderHom OrderHom.id) (PlaneHom.id U))
    (hG : HEq (G.restrict f.toOrderHom OrderHom.id) (PlaneHom.id U))
    (h : HEq ((PlaneHom.restrictFunctor f.toOrderHom OrderHom.id).map η) (𝟙 (PlaneHom.id U))) :
    ∃ e : ((moritaGrids k).restrP 1 f q 1).obj (planeHomObj F hA hB) =
        ((moritaGrids k).restrP 1 f q 1).obj (planeHomObj G hA hB),
      ((moritaGrids k).restrP 1 f q 1).map (planeIconHom hA hB η hη) = eqToHom e := by
  have e₀ := restrP_planeHomObj_eq F hA hB f hU hAU hBU hF
  refine ⟨e₀.trans (restrP_planeHomObj_eq G hA hB f hU hAU hBU hG).symm,
    eq_eqToHom_of_heq_id _ ((restrP_planeIconHom hA hB η hη f).trans
      ((planeIconHom_congr _ _ hU hU hAU hBU hF hG _ (PlaneHom.isIsoDiag_id _) h).trans ?_))⟩
  refine (heq_of_eq (planeIconHom_id hU hU)).trans ?_
  rw [e₀, planeHomObj_id]

/-- An icon restricting to an identity on a face of the second direction gives a morphism of
strings restricting to an identity there. -/
theorem exists_restrQ_planeIconHom_eq {η : F ⟶ G} (hη : PlaneHom.IsIsoDiag η)
    (f : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q⦌) {U : Plane k (Fin (p + 1)) (Fin (q' + 1))}
    (hU : U.IsMorita) (hAU : A.restrict OrderHom.id f.toOrderHom = U)
    (hBU : B.restrict OrderHom.id f.toOrderHom = U)
    (hF : HEq (F.restrict OrderHom.id f.toOrderHom) (PlaneHom.id U))
    (hG : HEq (G.restrict OrderHom.id f.toOrderHom) (PlaneHom.id U))
    (h : HEq ((PlaneHom.restrictFunctor OrderHom.id f.toOrderHom).map η) (𝟙 (PlaneHom.id U))) :
    ∃ e : ((moritaGrids k).restrQ 1 p f 1).obj (planeHomObj F hA hB) =
        ((moritaGrids k).restrQ 1 p f 1).obj (planeHomObj G hA hB),
      ((moritaGrids k).restrQ 1 p f 1).map (planeIconHom hA hB η hη) = eqToHom e := by
  have e₀ := restrQ_planeHomObj_eq F hA hB f hU hAU hBU hF
  refine ⟨e₀.trans (restrQ_planeHomObj_eq G hA hB f hU hAU hBU hG).symm,
    eq_eqToHom_of_heq_id _ ((restrQ_planeIconHom hA hB η hη f).trans
      ((planeIconHom_congr _ _ hU hU hAU hBU hF hG _ (PlaneHom.isIsoDiag_id _) h).trans ?_))⟩
  refine (heq_of_eq (planeIconHom_id hU hU)).trans ?_
  rw [e₀, planeHomObj_id]

/-- A morphism of strings of an icon fixes the ends of the strings. -/
theorem fixesS_planeIconHom {η : F ⟶ G} (hη : PlaneHom.IsIsoDiag η) :
    FixesS (planeIconHom hA hB η hη) := by
  have hS : ∀ i : Fin 2, ((moritaGrids k).restrS 1 p q (SimplexCategory.δ i)).obj
      (planeHomObj F hA hB) = ((moritaGrids k).restrS 1 p q (SimplexCategory.δ i)).obj
      (planeHomObj G hA hB) :=
    Fin.forall_fin_two.2 ⟨(restrS_planeHomObj_target F hA hB).trans
      (restrS_planeHomObj_target G hA hB).symm, (restrS_planeHomObj_source F hA hB).trans
      (restrS_planeHomObj_source G hA hB).symm⟩
  exact fun i ↦ ⟨hS i, eq_eqToHom_of_heq_id _ (heq_id_of_subsingleton (R := Fin 1) _ (hS i))⟩

end BraidedDualizability.BrTensModel

end
