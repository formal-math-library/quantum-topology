/-
Good pairs along pair spans.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.GoodPairs

/-!
# Good pairs along pair spans

An adjunction reflected along the pairing of a pair span has the cells of its unit and counit
over those of the two sides. So if the two side images of arrows between witnesses are good
pairs, so are their images under a third leg, and composition along a lower cell of good pairs is
a good pair.

* `BraidedDualizability.FFT.IsGoodPair.compFunctor`: composition along a lower cell.
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Algebras
open scoped Bicategory CategoryTheory.Prod

namespace BraidedDualizability.FFT

open Reading FramedPart

variable {P A B C : NUpleSimplicialSpace.{v} 3} {α : P ⟶ A} {β : P ⟶ B}

/-- The property passes along the third leg of a pair span. -/
theorem hasAdjointCellLift_third (hP : IsCompleteNFoldSegal P) (h : IsPairSpan α β) (γ : P ⟶ C)
    (c : SSet.π₀ (((P.cells 1).obj (op ⦋1⦌)).obj (op ⦋1⦌)))
    (hα : HasAdjointCellLift (SSet.mapπ₀ (((Bridge.cellsMap 1 α).app (op ⦋1⦌)).app (op ⦋1⦌)) c))
    (hβ : HasAdjointCellLift (SSet.mapπ₀ (((Bridge.cellsMap 1 β).app (op ⦋1⦌)).app (op ⦋1⦌)) c)) :
    HasAdjointCellLift (SSet.mapπ₀ (((Bridge.cellsMap 1 γ).app (op ⦋1⦌)).app (op ⦋1⦌)) c) := by
  obtain ⟨t, ht⟩ := SSet.π₀.mk_surjective (SSet.mapπ₀ (arrowLevel P) c)
  have side : ∀ {E : NUpleSimplicialSpace.{v} 3} (δ : P ⟶ E),
      SSet.π₀.mk ((δ.app (op arrowShape)).app (op ⦋0⦌) t) = SSet.mapπ₀ (arrowLevel E)
        (SSet.mapπ₀ (((Bridge.cellsMap 1 δ).app (op ⦋1⦌)).app (op ⦋1⦌)) c) := fun δ => by
    refine (SSet.mapπ₀_mk _ t).symm.trans ((congrArg (SSet.mapπ₀ _) ht).trans ?_)
    refine ((SSet.mapπ₀_comp_apply _ _ c).symm.trans ?_).trans (SSet.mapπ₀_comp_apply _ _ c)
    exact congrArg (fun s => SSet.mapπ₀ s c) (δ.naturality arrowShapeIso.hom.op)
  obtain ⟨w, hw, haw⟩ := hα
  obtain ⟨w', hw', haw'⟩ := hβ
  exact ⟨_, side γ, hasAdjointArrowLift_third hP h γ t (haw.congr (hw.trans (side α).symm))
    (haw'.congr (hw'.trans (side β).symm))⟩

/-- The underlying cell of a 2-morphism whose image is a given one between isomorphisms. -/
theorem mapπ₀_underlyingCell_eq {P A : NUpleSimplicialSpace.{v} 3} (hP : IsNUpleSegal P)
    (hA : IsCompleteNFoldSegal A) (α : P ⟶ A) {a b : levelHomotopyBicat hP} {F G : a ⟶ b}
    (θ : F ⟶ G) {F' G' : (cellsPseudofunctor (n := 1) hP hA.1.1 α).obj a ⟶
      (cellsPseudofunctor (n := 1) hP hA.1.1 α).obj b}
    (i : (cellsPseudofunctor (n := 1) hP hA.1.1 α).map F ≅ F') (η : F' ⟶ G')
    (j : G' ≅ (cellsPseudofunctor (n := 1) hP hA.1.1 α).map G)
    (e : (cellsPseudofunctor (n := 1) hP hA.1.1 α).map₂ θ = i.hom ≫ η ≫ j.hom) :
    SSet.mapπ₀ (((Bridge.cellsMap 1 α).app (op ⦋1⦌)).app (op ⦋1⦌)) (underlyingCell θ) =
      underlyingCell η :=
  (underlyingCell_map₂ (hr := isSegalSpace_oneCells_row hP)
      (hc := isSegalSpace_oneCells_column hP) (hr' := isSegalSpace_oneCells_row hA.1.1)
      (hc' := isSegalSpace_oneCells_column hA.1.1) (Bridge.cellsMap 1 α) θ).symm.trans
    ((congrArg underlyingCell e).trans
      (underlyingCell_conj (hr := isSegalSpace_oneCells_row hA.1.1)
        (hc := isSegalSpace_oneCells_column hA.1.1) (isCompleteSegalSpace_oneCells_one hA) i η j))

/-- If the two side images of arrows between two witnesses in opposite directions are good
pairs, so are their images under a third leg. -/
theorem isGoodPair_third (h : IsPairSpan α β) (hP : IsCompleteNFoldSegal P)
    (hC : IsCompleteNFoldSegal C) (γ : P ⟶ C) {t t' : P.Obj} (u : (P.homSpace t t').Obj)
    (w : (P.homSpace t' t).Obj)
    (hα : IsGoodPair h.fst_complete (hoCat.homMk (objMap (homSpaceMap α t t') u))
      (hoCat.homMk (objMap (homSpaceMap α t' t) w)))
    (hβ : IsGoodPair h.snd_complete (hoCat.homMk (objMap (homSpaceMap β t t') u))
      (hoCat.homMk (objMap (homSpaceMap β t' t) w))) :
    IsGoodPair hC (hoCat.homMk (objMap (homSpaceMap γ t t') u))
      (hoCat.homMk (objMap (homSpaceMap γ t' t) w)) := by
  let U := (markedHom (n := 1) hP t t').obj (hoCat.mk u)
  let W := (markedHom (n := 1) hP t' t).obj (hoCat.mk w)
  obtain ⟨Aα, hηα, hεα⟩ := hα.exists_adjunction
  obtain ⟨Aβ, hηβ, hεβ⟩ := hβ.exists_adjunction
  obtain ⟨Rα, eηα, eεα⟩ := exists_adjunction_of_π₀_eq (isSegalSpace_oneCells_row h.fst_complete.1.1)
    (isSegalSpace_oneCells_column h.fst_complete.1.1)
    (isCompleteSegalSpace_oneCells_one h.fst_complete)
    (f' := (cellsPseudofunctor (n := 1) hP.1.1 h.fst_complete.1.1 α).map U)
    (g' := (cellsPseudofunctor (n := 1) hP.1.1 h.fst_complete.1.1 α).map W) Aα
    (congrArg SSet.π₀.mk (mapPoint_edge_markedHom (n := 1) hP h.fst_complete α u).symm)
    (congrArg SSet.π₀.mk (mapPoint_edge_markedHom (n := 1) hP h.fst_complete α w).symm)
  obtain ⟨Rβ, eηβ, eεβ⟩ := exists_adjunction_of_π₀_eq (isSegalSpace_oneCells_row h.snd_complete.1.1)
    (isSegalSpace_oneCells_column h.snd_complete.1.1)
    (isCompleteSegalSpace_oneCells_one h.snd_complete)
    (f' := (cellsPseudofunctor (n := 1) hP.1.1 h.snd_complete.1.1 β).map U)
    (g' := (cellsPseudofunctor (n := 1) hP.1.1 h.snd_complete.1.1 β).map W) Aβ
    (congrArg SSet.π₀.mk (mapPoint_edge_markedHom (n := 1) hP h.snd_complete β u).symm)
    (congrArg SSet.π₀.mk (mapPoint_edge_markedHom (n := 1) hP h.snd_complete β w).symm)
  have := h.isEquivalence_cells
  obtain ⟨R, hη, hε⟩ := CobordismGeneral.Values.exists_adjunction_of_map h.cellsPairing
    (f := U) (g := W) (prodAdjunction Rα Rβ)
  have hηP := hasAdjointCellLift_third hP h γ (underlyingCell R.unit)
    ((mapπ₀_underlyingCell_eq hP.1.1 h.fst_complete α R.unit _ Rα.unit (Iso.symm _)
      (congrArg Prod.fst hη)).trans eηα ▸ hηα)
    ((mapπ₀_underlyingCell_eq hP.1.1 h.snd_complete β R.unit _ Rβ.unit (Iso.symm _)
      (congrArg Prod.snd hη)).trans eηβ ▸ hηβ)
  have hεP := hasAdjointCellLift_third hP h γ (underlyingCell R.counit)
    ((mapπ₀_underlyingCell_eq hP.1.1 h.fst_complete α R.counit _ Rα.counit (Iso.symm _)
      (congrArg Prod.fst hε)).trans eεα ▸ hεα)
    ((mapπ₀_underlyingCell_eq hP.1.1 h.snd_complete β R.counit _ Rβ.counit (Iso.symm _)
      (congrArg Prod.snd hε)).trans eεβ ▸ hεβ)
  let Γ := cellsPseudofunctor (n := 1) hP.1.1 hC.1.1 γ
  obtain ⟨Rγ, eη, eε⟩ := exists_adjunction_of_π₀_eq (isSegalSpace_oneCells_row hC.1.1)
    (isSegalSpace_oneCells_column hC.1.1) (isCompleteSegalSpace_oneCells_one hC)
    (Γ.mapAdjunction R)
    (f' := (markedHom (n := 1) hC _ _).obj (hoCat.mk (objMap (homSpaceMap γ t t') u)))
    (g' := (markedHom (n := 1) hC _ _).obj (hoCat.mk (objMap (homSpaceMap γ t' t) w)))
    (congrArg SSet.π₀.mk (mapPoint_edge_markedHom (n := 1) hP hC γ u))
    (congrArg SSet.π₀.mk (mapPoint_edge_markedHom (n := 1) hP hC γ w))
  refine ⟨_, _, rfl, rfl, Rγ, eη.symm ▸ ?_, eε.symm ▸ ?_⟩
  · rwa [← mapπ₀_underlyingCell_eq hP.1.1 hC γ R.unit (Γ.mapId _) (Γ.mapAdjunction R).unit
      (Γ.mapComp _ _).symm (by simp [Γ, Pseudofunctor.mapAdjunction])]
  · rwa [← mapπ₀_underlyingCell_eq hP.1.1 hC γ R.counit (Γ.mapComp _ _) (Γ.mapAdjunction R).counit
      (Γ.mapId _).symm (by simp [Γ, Pseudofunctor.mapAdjunction])]

/-- A functor on pairs that agrees with a third leg of a pair span keeps good pairs. -/
theorem isGoodPair_map (h : IsPairSpan α β) (hP : IsCompleteNFoldSegal P)
    (hC : IsCompleteNFoldSegal C) {γ : P ⟶ C} {G : hoCat A × hoCat B ⥤ hoCat C}
    (κ : Functor.prod' (hoCat.map α) (hoCat.map β) ⋙ G ≅ hoCat.map γ) {p p' : A.Obj}
    {q q' : B.Obj} {r r' : C.Obj} (e : G.obj (hoCat.mk p, hoCat.mk q) ≅ hoCat.mk r)
    (e' : G.obj (hoCat.mk p', hoCat.mk q') ≅ hoCat.mk r') {φ : hoCat.mk p ⟶ hoCat.mk p'}
    {φ' : hoCat.mk p' ⟶ hoCat.mk p} {ψ : hoCat.mk q ⟶ hoCat.mk q'}
    {ψ' : hoCat.mk q' ⟶ hoCat.mk q} (hφ : IsGoodPair h.fst_complete φ φ')
    (hψ : IsGoodPair h.snd_complete ψ ψ') :
    IsGoodPair hC (e.inv ≫ G.map (Prod.mkHom φ ψ) ≫ e'.hom)
      (e'.inv ≫ G.map (Prod.mkHom φ' ψ') ≫ e.hom) := by
  obtain ⟨t, ⟨a⟩, ⟨b⟩⟩ := exists_obj_prod _ _ h.isEquivalence (hoCat.mk p) (hoCat.mk q)
  obtain ⟨t', ⟨a'⟩, ⟨b'⟩⟩ := exists_obj_prod _ _ h.isEquivalence (hoCat.mk p') (hoCat.mk q')
  obtain ⟨t, rfl⟩ := hoCat.mk_bijective.2 t
  obtain ⟨t', rfl⟩ := hoCat.mk_bijective.2 t'
  obtain ⟨U, hU₁, hU₂, hU⟩ := exists_lift_prod _ _ κ h.isEquivalence a b a' b' φ ψ
  obtain ⟨W, hW₁, hW₂, hW⟩ := exists_lift_prod _ _ κ h.isEquivalence a' b' a b φ' ψ'
  obtain ⟨u, rfl⟩ := hoCat.exists_homMk_eq hP.1.isSegalSpace_zeroSlice U
  obtain ⟨w, rfl⟩ := hoCat.exists_homMk_eq hP.1.isSegalSpace_zeroSlice W
  rw [hoCat.map_map_homMk] at hU₁ hU₂ hW₁ hW₂ hU hW
  have hα := isGoodPair_congr hU₁ hW₁
    (IsGoodPair.conj (x' := objMap α t) (y' := objMap α t') hφ a a')
  have hβ := isGoodPair_congr hU₂ hW₂
    (IsGoodPair.conj (x' := objMap β t) (y' := objMap β t') hψ b b')
  refine isGoodPair_congr ?_ ?_ (IsGoodPair.conj (x' := r) (y' := r')
    (isGoodPair_third h hP hC γ u w hα hβ)
    (e.symm ≪≫ (G.mapIso (a.prod b).symm ≪≫ κ.app (hoCat.mk t)))
    (e'.symm ≪≫ (G.mapIso (a'.prod b').symm ≪≫ κ.app (hoCat.mk t'))))
  · exact (congrArg (fun g => e.inv ≫ g ≫ e'.hom) hU).trans (conj_trans_eq e e' _ _ _)
  · exact (congrArg (fun g => e'.inv ≫ g ≫ e.hom) hW).trans (conj_trans_eq e' e _ _ _)

/-- Composition along a lower cell of two good pairs is a good pair. -/
theorem IsGoodPair.compFunctor {V : NUpleSimplicialSpace.{v} 4} (hV : IsCompleteNFoldSegal V)
    {x y z : V.Obj} {p p' : (V.homSpace x y).Obj} {q q' : (V.homSpace y z).Obj}
    {r r' : (V.homSpace x z).Obj}
    (e : (compFunctor hV x y z).obj (hoCat.mk p, hoCat.mk q) ≅ hoCat.mk r)
    (e' : (compFunctor hV x y z).obj (hoCat.mk p', hoCat.mk q') ≅ hoCat.mk r')
    {φ : hoCat.mk p ⟶ hoCat.mk p'} {φ' : hoCat.mk p' ⟶ hoCat.mk p}
    {ψ : hoCat.mk q ⟶ hoCat.mk q'} {ψ' : hoCat.mk q' ⟶ hoCat.mk q}
    (hφ : IsGoodPair (isCompleteNFoldSegal_homSpace hV x y) φ φ')
    (hψ : IsGoodPair (isCompleteNFoldSegal_homSpace hV y z) ψ ψ') :
    IsGoodPair (isCompleteNFoldSegal_homSpace hV x z)
      (e.inv ≫ (Reading.compFunctor hV x y z).map (Prod.mkHom φ ψ) ≫ e'.hom)
      (e'.inv ≫ (Reading.compFunctor hV x y z).map (Prod.mkHom φ' ψ') ≫ e.hom) :=
  isGoodPair_map (isPairSpan_comp hV x y z) (isCompleteNFoldSegal_compSpace hV x y z)
    (isCompleteNFoldSegal_homSpace hV x z) (compFunctorIso hV x y z) e e' hφ hψ

end BraidedDualizability.FFT

end
