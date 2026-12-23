/-
Values of field theories at closed cells when one direction of morphisms is kept: uniqueness,
existence and faithfulness for targets with complete values.
-/
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.HigherCat.HoCat.Sanity
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.ClosedCellsResolution
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.Lemmas.HigherCat.LoopingCompletion
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Values as loops in a complete target, one direction kept

Let `A` be a functor out of `Γ` to (1+k)-uple simplicial spaces with Kan levels, weakly
contractible levels of `A⟨0⟩` and `A⟨1⟩` complete. The map from the `k`-fold looping at a unit to
the closed cells of the resolution of `A`, in which values are compared, is a levelwise weak
homotopy equivalence between complete Segal spaces.

## Main results

* `HigherCat.closedCells.isEquivalentObj_iff_loopComparison`: two loops are equivalent exactly
  when their images are.
* `HigherCat.closedCells.exists_isEquivalentObj_loopComparison`: every object is the image of a
  loop up to equivalence.
* `HigherCat.closedCells.homMk_eq_of_map_loopComparison_eq`: arrows of loops with the same image
  in the homotopy category give the same morphism.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HigherCat.NUpleSimplicialSpace

namespace HigherCat.closedCells

variable (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k)) (e : (A.obj (0 : ℕ)).Obj)
  (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
  (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))

include kA cA in
/-- The map from the loops at a unit to the closed cells of the resolution is levelwise a weak
homotopy equivalence. -/
theorem isWeakEquivalence_loopComparison_app (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((closedCells.ofLoop k A e ≫
      closedCellsMap k (symmMonoidalFun.resolutionUnit A)).app K) :=
  (closedCells.isWeakEquivalence_ofLoop_app k A e kA cA K).comp
    (isWeakEquivalence_closedCellsMap_app k (symmMonoidalFun.resolutionUnit A) kA
      (fun m M => symmMonoidalFun.kanComplex_resolution_obj_obj A m M)
      (fun m M => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A m M) K)

variable (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ)))

include hA in
/-- The loops at a unit form a complete Segal space. -/
theorem isCompleteNFoldSegal_unitLooping :
    IsCompleteNFoldSegal (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))) :=
  hA.iteratedLooping k _

include e kA cA hA in
/-- The closed cells of the resolution form a complete Segal space. -/
theorem isCompleteNFoldSegal_closedCells_resolution :
    IsCompleteNFoldSegal (closedCells k (symmMonoidalFun.resolution A)) :=
  (isCompleteNFoldSegal_iff_of_levelwise _
    (fun K => (isCompleteNFoldSegal_unitLooping k A e hA).2.1 K.unop)
    (fun K => kanComplex_closedCells_obj k _
      (fun m M => symmMonoidalFun.kanComplex_resolution_obj_obj A m M) K)
    (isWeakEquivalence_loopComparison_app k A e kA cA)).1
    (isCompleteNFoldSegal_unitLooping k A e hA)

include kA cA hA in
/-- Two loops are equivalent exactly when their closed cells in the resolution are. -/
theorem isEquivalentObj_iff_loopComparison
    (ℓ ℓ' : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) :
    IsEquivalentObj _ ℓ ℓ' ↔
      IsEquivalentObj (closedCells k (symmMonoidalFun.resolution A))
        (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit A))
          (objMap (closedCells.ofLoop k A e) ℓ))
        (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit A))
          (objMap (closedCells.ofLoop k A e) ℓ')) := by
  rw [isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_unitLooping k A e hA),
    isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_closedCells_resolution k A e kA cA hA)]
  have hb := (isWeakEquivalence_loopComparison_app k A e kA cA (op (zeroIndex 1))).bijective_mapπ₀
  let ψ := (closedCells.ofLoop k A e ≫
    closedCellsMap k (symmMonoidalFun.resolutionUnit A)).app (op (zeroIndex 1))
  refine ⟨fun h => ?_, fun h => hb.1 ?_⟩
  · exact (SSet.mapπ₀_mk ψ ℓ).symm.trans
      ((congrArg (SSet.mapπ₀ ψ) h).trans (SSet.mapπ₀_mk ψ ℓ'))
  · exact (SSet.mapπ₀_mk ψ ℓ).trans (h.trans (SSet.mapπ₀_mk ψ ℓ').symm)

include kA cA hA in
/-- Every closed cell of the resolution is the image of a loop, up to equivalence. -/
theorem exists_isEquivalentObj_loopComparison
    (x : (closedCells k (symmMonoidalFun.resolution A)).Obj) :
    ∃ ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj,
      IsEquivalentObj _ x (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit A))
        (objMap (closedCells.ofLoop k A e) ℓ)) := by
  obtain ⟨a, ha⟩ := (isWeakEquivalence_loopComparison_app k A e kA cA
    (op (zeroIndex 1))).bijective_mapπ₀.2 (SSet.π₀.mk x)
  obtain ⟨ℓ, rfl⟩ := SSet.π₀.mk_surjective a
  exact ⟨ℓ, (isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_closedCells_resolution k A e kA cA hA) _ _).2
      (ha.symm.trans (SSet.mapπ₀_mk _ ℓ))⟩

include kA cA hA in
/-- Two arrows between loops whose images in the homotopy category of the closed cells of the
resolution agree give the same morphism between the loops. -/
theorem homMk_eq_of_map_loopComparison_eq
    {ℓ ℓ' : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    {a b : ((iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace ℓ ℓ').Obj}
    (h : (hoCat.map (closedCellsMap k (symmMonoidalFun.resolutionUnit A))).map
        (hoCat.homMk (objMap (homSpaceMap (closedCells.ofLoop k A e) ℓ ℓ') a)) =
      (hoCat.map (closedCellsMap k (symmMonoidalFun.resolutionUnit A))).map
        (hoCat.homMk (objMap (homSpaceMap (closedCells.ofLoop k A e) ℓ ℓ') b))) :
    hoCat.homMk a = hoCat.homMk b := by
  have hL := isCompleteNFoldSegal_unitLooping k A e hA
  have hR := isCompleteNFoldSegal_closedCells_resolution k A e kA cA hA
  have e₁ : ∀ c, hoCat.homMk (objMap (homSpaceMap (closedCells.ofLoop k A e ≫
      closedCellsMap k (symmMonoidalFun.resolutionUnit A)) ℓ ℓ') c) =
      (hoCat.map (closedCellsMap k (symmMonoidalFun.resolutionUnit A))).map
        (hoCat.homMk (objMap (homSpaceMap (closedCells.ofLoop k A e) ℓ ℓ') c)) := fun c => by
    rw [hoCat.map_map_homMk]
    exact congrArg (fun φ : _ ⟶ (closedCells k (symmMonoidalFun.resolution A)).homSpace _ _ =>
      hoCat.homMk (objMap φ c)) (homSpaceMap_comp _ _ ℓ ℓ')
  rw [← e₁, ← e₁] at h
  have h' := (HoCatSanity.hoCat.homMk_eq_iff_of_isSegalSpace _ (IsNFoldSegal.isSegalSpace_zeroSlice hR.1)
    _ _).1 h
  refine (HoCatSanity.hoCat.homMk_eq_iff_of_isSegalSpace _ (IsNFoldSegal.isSegalSpace_zeroSlice hL.1)
    _ _).2 ?_
  exact (isWeakEquivalence_homSpaceMapOfEq_app _ rfl rfl (fun K => hL.2.1 K.unop)
    (fun K => hR.2.1 K.unop) (isWeakEquivalence_loopComparison_app k A e kA cA)
    (op (zeroIndex 0))).bijective_mapπ₀.1 h'

include kA cA hA in
/-- A cell with unit faces that lies in the path component of no cell coming from the unit part
gives a loop that is not equivalent to the iterated identity. -/
theorem exists_loop_not_isEquivalentObj_base
    {p : ((A.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces k A (zeroIndex 1) p)
    (hne : ∀ z : ((A.obj (0 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌,
      SSet.π₀.mk (((A.map (SegalGamma.unitHom (1 : ℕ))).app _).app (op ⦋0⦌) z) ≠ SSet.π₀.mk p) :
    ∃ ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj,
      ¬ IsEquivalentObj _ (iteratedLooping.base k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))) ℓ := by
  obtain ⟨a, ha⟩ := (closedCells.bijective_mapπ₀_ofLoop k A e kA cA (op (zeroIndex 1))).2
    (SSet.π₀.mk (closedCells.ofCell k A (zeroIndex 1) p hp))
  obtain ⟨ℓ, rfl⟩ := SSet.π₀.mk_surjective a
  let χ := (closedCells.ofLoop k A e).app (op (zeroIndex 1))
  let τ := closedCells.toCell k A (zeroIndex 1)
  refine ⟨ℓ, fun h => ?_⟩
  have h' := (isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_unitLooping k A e hA) _ _).1 h
  have h'' : SSet.π₀.mk (objMap (closedCells.ofLoop k A e)
      (iteratedLooping.base k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))) =
        SSet.π₀.mk (closedCells.ofCell k A (zeroIndex 1) p hp) :=
    (SSet.mapπ₀_mk χ _).symm.trans ((congrArg (SSet.mapπ₀ χ) h').trans ha)
  rw [closedCells.objMap_ofLoop_base] at h''
  have h₃ := ((SSet.mapπ₀_mk τ _).symm.trans ((congrArg (SSet.mapπ₀ τ) h'').trans
    (SSet.mapπ₀_mk τ _))).trans (congrArg SSet.π₀.mk (closedCells.toCell_ofCell k A _ p hp))
  refine hne (((onesCells.toCell k (A.obj (0 : ℕ)) (zeroIndex 1))).app (op ⦋0⦌)
    (degenerateCell k (A.obj (0 : ℕ)) e)) (Eq.trans ?_ h₃)
  exact (congrArg (fun t => SSet.π₀.mk (t.app (op ⦋0⦌) (degenerateCell k (A.obj (0 : ℕ)) e)))
    (closedCells.ofZero_app_toCell k A (zeroIndex 1))).symm

end HigherCat.closedCells

namespace HigherCat.symmMonoidalFun

variable (k : ℕ) {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k)} {e : (A.obj (0 : ℕ)).Obj}
  (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
  (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
  (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ)))
  {p : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌}

include kA cA hA in
/-- The value at a closed cell is unique up to equivalence of loops. -/
theorem isEquivalentObj_of_isLoopValue {Z : (symmMonoidalFun F A).Obj}
    {ℓ ℓ' : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (h : IsLoopValue k Z p e ℓ) (h' : IsLoopValue k Z p e ℓ') : IsEquivalentObj _ ℓ ℓ' :=
  (closedCells.isEquivalentObj_iff_loopComparison k A e kA cA hA ℓ ℓ').2
    (isEquivalentObj_trans_of_isCompleteNFoldSegal
      (closedCells.isCompleteNFoldSegal_closedCells_resolution k A e kA cA hA)
      (isEquivalentObj_symm h.2) h'.2)

include kA cA hA in
/-- The value at a closed cell exists as a loop. -/
theorem exists_loop_isLoopValue (Z : (symmMonoidalFun F A).Obj) (e : (A.obj (0 : ℕ)).Obj)
    (hp : closedCells.HasUnitFaces k F (zeroIndex 1) p) :
    ∃ ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj,
      IsLoopValue k Z p e ℓ :=
  (closedCells.exists_isEquivalentObj_loopComparison k A e kA cA hA _).imp fun _ h => ⟨hp, h⟩

include kA cA hA in
/-- The value of the functor constant at the unit is equivalent to the iterated identity. -/
theorem isEquivalentObj_base_of_isLoopValue_unitObj
    {ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (h : IsLoopValue k (unitObj F A e) p e ℓ) :
    IsEquivalentObj _ (iteratedLooping.base k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))) ℓ :=
  isEquivalentObj_of_isLoopValue k kA cA hA
    ⟨h.1, isEquivalentObj_closedCellsMap_strictify_unitObj k e _ (isEquivalentObj_self _ _)⟩ h

include kA cA hA in
/-- The functor constant at the unit carries no action but the trivial one. -/
theorem homMk_eq_id_of_sendsLoopsTo_unitObj
    {ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj} {G : Type*}
    {loop : G → (Δ[1] ⟶ (F.obj (1 : ℕ)).obj
      (op (loopIndex k ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))) → Prop}
    {act : G → ((iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace ℓ ℓ).Obj}
    (hp : closedCells.HasUnitFaces k F (zeroIndex 1) p)
    (h : SendsLoopsTo k (unitObj F A e) p e ℓ loop act) (g : G)
    (hloop : ∃ q : Δ[1] ⟶ (closedCells k F).zeroSlice _⦋0⦌,
      intervalVertex 0 ≫ q = SSet.const
        ((closedCells k F).objZero (closedCells.ofCell k F (zeroIndex 1) p hp)) ∧
      intervalVertex 1 ≫ q = SSet.const
        ((closedCells k F).objZero (closedCells.ofCell k F (zeroIndex 1) p hp)) ∧
      loop g (q ≫ closedCells.toCell k F _)) :
    hoCat.homMk (act g) = 𝟙 _ := by
  obtain ⟨_, θ, hθ⟩ := h
  obtain ⟨q, h₀, h₁, hg⟩ := hloop
  have e₁ := (congrArg (· ≫ θ.hom) (map_homOfPath_unitObj k e q h₀ h₁)).symm.trans
    (hθ g q h₀ h₁ hg)
  have e₂ : (hoCat.map (loopComparison k A e)).map (hoCat.homMk (act g)) = 𝟙 _ :=
    (cancel_epi θ.hom).1
      ((e₁.symm.trans (Category.id_comp θ.hom)).trans (Category.comp_id θ.hom).symm)
  have e₃ : (hoCat.map (closedCellsMap k (resolutionUnit A))).map
      (hoCat.homMk (objMap (homSpaceMap (closedCells.ofLoop k A e) ℓ ℓ) (act g))) = 𝟙 _ := by
    rw [← hoCat.map_map_homMk (closedCells.ofLoop k A e)]
    exact ((Functor.congr_hom (hoCat.map_comp (closedCells.ofLoop k A e)
      (closedCellsMap k (resolutionUnit A))) (hoCat.homMk (act g))).trans
        ((Category.id_comp _).trans (Category.comp_id _))).symm.trans e₂
  rw [← hoCat.homMk_idHom]
  refine closedCells.homMk_eq_of_map_loopComparison_eq k A e kA cA hA (e₃.trans (Eq.symm ?_))
  rw [← hoCat.map_map_homMk (closedCells.ofLoop k A e), hoCat.homMk_idHom]
  exact (congrArg (hoCat.map _).map ((hoCat.map _).map_id _)).trans ((hoCat.map _).map_id _)

end HigherCat.symmMonoidalFun
