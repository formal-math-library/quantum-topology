/-
Cells of levelwise homotopy fibre products.
-/
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.AdjointFull
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedCells
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedFibre
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PartChain
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedCells

/-!
# Cells of levelwise homotopy fibre products

The projection of a levelwise homotopy fibre product along a map cartesian over the vertices is
cartesian over the vertices, so it is bijective on cells. After restricting along a component
inclusion it stays injective on them, and full as soon as the part holds every cell between
cells it holds.

## Main results

* `BraidedDualizability.FramedPart.isHomotopyPullback_endsMap_hoPullbackFunctor_fst`
* `BraidedDualizability.FramedPart.bijectiveOnCells_cellsMap_hoPullbackFunctor_fst`
* `BraidedDualizability.FramedPart.injectiveOnCells_fullOnCells_cellsMap_hoPullbackFunctor_fst`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  MonoidalCategory CartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

namespace BraidedDualizability.FramedPart

/-- The projection of a homotopy fibre product along a map cartesian over the vertices is
cartesian over the vertices. -/
theorem isHomotopyPullback_endsMap_hoPullbackFunctor_fst {A B C : SimplicialObject SSet.{u}}
    (f : A ⟶ C) (g : B ⟶ C) (kA : ∀ a, SSet.KanComplex (A.obj a))
    (kB : ∀ a, SSet.KanComplex (B.obj a)) (kC : ∀ a, SSet.KanComplex (C.obj a))
    (hg : IsHomotopyPullback (g.app (op ⦋1⦌)) (endsMap B) (endsMap C)
      (g.app (op ⦋0⦌) ⊗ₘ g.app (op ⦋0⦌))) :
    IsHomotopyPullback ((hoPullbackFunctor.fst f g).app (op ⦋1⦌))
      (endsMap (hoPullbackFunctor f g)) (endsMap A)
      ((hoPullbackFunctor.fst f g).app (op ⦋0⦌) ⊗ₘ
        (hoPullbackFunctor.fst f g).app (op ⦋0⦌)) := by
  let u : hoPullbackFunctor f g ⟶ hoPullbackFunctor f (𝟙 C) :=
    hoPullbackFunctor.map (𝟙 A) g (𝟙 C) ((Category.comp_id f).trans (Category.id_comp f).symm) rfl
  have e : u ≫ hoPullbackFunctor.fst f (𝟙 C) = hoPullbackFunctor.fst f g :=
    (hoPullbackFunctor.map_fst _ _ _ _ _).trans (Category.comp_id _)
  have := kA (op ⦋0⦌); have := kA (op ⦋1⦌); have := kB (op ⦋0⦌); have := kB (op ⦋1⦌)
  have := kC (op ⦋0⦌); have := kC (op ⦋1⦌)
  have : SSet.KanComplex ((hoPullbackFunctor f (𝟙 C)) _⦋0⦌) := kanComplex_hoPullback _ _
  have : SSet.KanComplex ((hoPullbackFunctor f (𝟙 C)) _⦋1⦌) := kanComplex_hoPullback _ _
  have hu := isHomotopyPullback_endsMap_hoPullbackFunctor (f := f) (g := 𝟙 C) (f' := f) (g' := g)
    ((Category.comp_id f).trans (Category.id_comp f).symm) rfl kA kC kC kA kB kC
    (isHomotopyPullback_endsMap_of_isWeakEquivalence (𝟙 A) (isWeakEquivalence_id _)
      (isWeakEquivalence_id _)) hg
    (isHomotopyPullback_endsMap_of_isWeakEquivalence (𝟙 C) (isWeakEquivalence_id _)
      (isWeakEquivalence_id _))
  have hv := isHomotopyPullback_endsMap_of_isWeakEquivalence (hoPullbackFunctor.fst f (𝟙 C))
    (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence (f.app (op ⦋0⦌))
      (g := (𝟙 C : C ⟶ C).app (op ⦋0⦌)) (isWeakEquivalence_id _))
    (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence (f.app (op ⦋1⦌))
      (g := (𝟙 C : C ⟶ C).app (op ⦋1⦌)) (isWeakEquivalence_id _))
  have h := hu.paste hv
  rw [tensorHom_comp_tensorHom, ← NatTrans.comp_app, ← NatTrans.comp_app, e] at h
  exact h

variable {n : ℕ} {H B B' Z : NUpleSimplicialSpace.{u} (n + 1 + 1)} (f : H ⟶ Z) (g : B ⟶ Z)
  (hH : IsNFoldSegal H) (hB : IsNFoldSegal B) (hZ : IsNFoldSegal Z)
  (hg : ∀ k : Fin (n + 1) → SimplexCategory,
    IsHomotopyPullback (g.app ((firstSlice k).obj (op ⦋1⦌))) (endsMap (firstSlice k ⋙ B))
      (endsMap (firstSlice k ⋙ Z))
      (g.app ((firstSlice k).obj (op ⦋0⦌)) ⊗ₘ g.app ((firstSlice k).obj (op ⦋0⦌))))

include hH hB hZ hg in
/-- **The projection along a map cartesian over the vertices is bijective on cells.** -/
theorem bijectiveOnCells_cellsMap_hoPullbackFunctor_fst :
    BijectiveOnCells (Bridge.cellsMap 1 (hoPullbackFunctor.fst f g)) :=
  bijectiveOnCells_of_isHomotopyPullback (fun a => hH.1.isSegalSpace_cells_row (by omega) a)
    (fun a => (isNFoldSegal_hoPullbackFunctor f g hH hZ hB).1.isSegalSpace_cells_row
      (by omega) a)
    fun b => isHomotopyPullback_cellsMap_one _ b
      (isHomotopyPullback_endsMap_hoPullbackFunctor_fst
        (Functor.whiskerLeft (firstSlice ((onePlace n).obj b.unop)) f)
        (Functor.whiskerLeft (firstSlice ((onePlace n).obj b.unop)) g)
        (fun _ => hH.1.kanComplex_obj 0 _) (fun _ => hB.1.kanComplex_obj 0 _)
        (fun _ => hZ.1.kanComplex_obj 0 _) (hg _))

include hH hB hZ hg in
/-- **Cells of a fibre product over a part.** The projection is injective on cells, and full when
the part holds every cell between cells it holds. -/
theorem injectiveOnCells_fullOnCells_cellsMap_hoPullbackFunctor_fst (ι : B' ⟶ B)
    (hι : ∀ K, IsComponentInclusion (ι.app K))
    (hsat : ∀ z : (((B.cells 1).obj (op ⦋1⦌)).obj (op ⦋1⦌)) _⦋0⦌,
      (∀ j : Fin 2,
        (((B.cells 1).obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) z ∈
          Set.range ((((Bridge.cellsMap 1 ι).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))) →
      z ∈ Set.range ((((Bridge.cellsMap 1 ι).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌))) :
    InjectiveOnCells (Bridge.cellsMap 1 (hoPullbackFunctor.fst f (ι ≫ g))) ∧
      FullOnCells (Bridge.cellsMap 1 (hoPullbackFunctor.fst f (ι ≫ g))) := by
  let u : hoPullbackFunctor f (ι ≫ g) ⟶ hoPullbackFunctor f g :=
    hoPullbackFunctor.map (𝟙 H) ι (𝟙 Z) ((Category.comp_id f).trans (Category.id_comp f).symm)
      (Category.comp_id _)
  have e : u ≫ hoPullbackFunctor.fst f g = hoPullbackFunctor.fst f (ι ≫ g) :=
    (hoPullbackFunctor.map_fst _ _ _ _ _).trans (Category.comp_id _)
  have hu : ∀ K, IsComponentInclusion (u.app K) := fun K =>
    (IsComponentInclusion.of_isIso (𝟙 (H.obj K))).hoPullback_map (hι K)
      (.of_isIso (𝟙 (Z.obj K))) ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Category.comp_id _)
  have hfst := bijectiveOnCells_cellsMap_hoPullbackFunctor_fst f g hH hB hZ hg
  have hfull : FullOnCells (Bridge.cellsMap 1 u) := by
    refine fullOnCells_of_componentInclusion (fun _ _ => hu _) fun z hz => ?_
    let K := op ((cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋1⦌))
    have hsnd : ((hoPullback.snd (f.app K) (g.app K))).app (op ⦋0⦌) z ∈
        Set.range ((ι.app K).app (op ⦋0⦌)) := by
      refine hsat _ fun j => ?_
      obtain ⟨w, hw⟩ := hz j
      refine ⟨(hoPullback.snd _ _).app (op ⦋0⦌) w, ?_⟩
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
        (((Bridge.cellsMap 1 (hoPullbackFunctor.snd f g)).app (op ⦋1⦌)).naturality
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op) (op ⦋0⦌)) z)
      refine Eq.trans ?_ (congrArg ((((Bridge.cellsMap 1 (hoPullbackFunctor.snd f g)).app
        (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) hw)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hoPullback.map_snd _ _ _
        ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _))
          (op ⦋0⦌)) w).symm
    obtain ⟨k, hk⟩ := IsComponentInclusion.exists_lift_hoPullback
      (.of_isIso (𝟙 (H.obj K))) (hι K) (.of_isIso (𝟙 (Z.obj K)))
      ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)
      (SSet.yonedaEquiv.symm (show (hoPullback (f.app K) (g.app K)) _⦋0⦌ from z))
      (fun t => ⟨_, rfl⟩)
      (fun t => by
        erw [symm_comp_eq_const]
        exact (const_app_vertex _ t).symm ▸ hsnd)
    exact ⟨SSet.yonedaEquiv k, (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hk).trans (Equiv.apply_symm_apply _ _))⟩
  rw [← e, cellsMap_comp]
  exact ⟨(injectiveOnCells_of_componentInclusion (fun _ _ => hu _) fun a =>
    (isNFoldSegal_hoPullbackFunctor f g hH hZ hB).1.isSegalSpace_cells_row (by omega) a).comp
      hfst.injectiveOnCells, hfull.comp hfst.fullOnCells⟩

end BraidedDualizability.FramedPart

end
