/-
Values of valid and good pinned cells.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Decomposition
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PinnedIdentity
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Predicates
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Products
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.PointedValues

/-!
# Values of pinned cells

Every 1-morphism of the homotopy bicategory of a complete space is that of an arrow and every
2-morphism that of an arrow between arrows, over cells in the same components. So a pinned cell
with a valid pointing, or good, lies in the component of the cell of a label of `R`, and so do
the valid and good cells of a repointed space.

* `BraidedDualizability.RigidField.exists_arrow_of_markedArr`, `exists_twoArrow_of_markedCell`:
  arrows under pinned cells.
* `BraidedDualizability.RigidField.exists_value_of_isValidCell`, `exists_value_of_isGoodCell`:
  values of cells.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u

open CategoryTheory Simplicial Opposite Bicategory HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Algebras

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

section Marked

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)} (hX : IsCompleteNFoldSegal X) {x y : X.Obj}

/-- The object of a mark has the mark. -/
theorem levelObject_markObj (j : levelPoint (X.cells 1) 0) : levelObject (markObj X j) = j := by
  refine (map_app_map_app X _ _ j).trans ?_
  have e : ∀ f : (cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌) ⟶
      (cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌), f = 𝟙 _ := fun f => funext fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
    · refine Fin.cases ?_ (fun i => ?_) i <;> exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  exact (congrArg (fun t : (cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌) ⟶ _ =>
    (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) j) (e _)).trans
      (congrArg (fun t => t.app (op ⦋0⦌) j) (X.map_id _))

/-- Every object of the homotopy bicategory is the mark of an object. -/
theorem exists_markedObj_eq (a : levelHomotopyBicat hX.1.1) :
    ∃ x : X.Obj, markedObj hX x = a :=
  ⟨markObj X a.mark, congrArg MarkedBicat.mk (levelObject_markObj a.mark)⟩

/-- Every 1-morphism between the marks of two objects is that of an arrow over a cell in its
component. -/
theorem exists_arrow_of_markedArr (f : markedObj hX x ⟶ markedObj hX y) :
    ∃ (g : (X.homSpace x y).Obj) (_ : (markedHom hX x y).obj (hoCat.mk g) ≅ f),
      SSet.π₀.mk (cellOfArrow g) = SSet.π₀.mk (mapPoint (pinnedι _) f.edge) := by
  have := essSurj_markedHom hX x y
  obtain ⟨g, hg⟩ := hoCat.mk_bijective.2 ((markedHom hX x y).objPreimage f)
  let i : (markedHom hX x y).obj (hoCat.mk g) ≅ f :=
    (markedHom hX x y).mapIso (eqToIso hg) ≪≫ (markedHom hX x y).objObjPreimageIso _
  refine ⟨g, i, ?_⟩
  rw [← mapPoint_pinnedι_markedHom hX g]
  exact π₀_mapPoint_eq_of_iso (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega) (hX.2.2 _) _)
    ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩

/-- The cell of an arrow between arrows. -/
abbrev cellOfTwoArrow {g g' : (X.homSpace x y).Obj} (s : ((X.homSpace x y).homSpace g g').Obj) :
    (((X.cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
  (X.map (cellPlaceIso (n := n) ⦋1⦌ ⦋1⦌).inv.op).app (op ⦋0⦌) (FFT.cellVertex s)

/-- A 2-morphism between the images of two arrows is that of an arrow between them over a cell in
its component. -/
theorem exists_twoArrow_of_markedCell {f f' : markedObj hX x ⟶ markedObj hX y} (μ : f ⟶ f')
    {g g' : (X.homSpace x y).Obj} (i : (markedHom hX x y).obj (hoCat.mk g) ≅ f)
    (i' : (markedHom hX x y).obj (hoCat.mk g') ≅ f') :
    ∃ s : ((X.homSpace x y).homSpace g g').Obj,
      (markedHom hX x y).map (hoCat.homMk s) = i.hom ≫ μ ≫ i'.inv ∧
      SSet.π₀.mk (cellOfTwoArrow s) = SSet.mapπ₀ (((pinnedι (X.cells 1)).app (op ⦋1⦌)).app (op ⦋1⦌))
        (HoPoint.arrow μ).edgeClass := by
  have := full_markedHom hX x y
  obtain ⟨φ, hφ⟩ := (markedHom hX x y).map_surjective (i.hom ≫ μ ≫ i'.inv)
  obtain ⟨s, rfl⟩ := hoCat.exists_homMk_eq
    (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_homSpace hX x y)).1 φ
  refine ⟨s, hφ, ?_⟩
  have hrow : IsSegalSpace ((X.cells 1) _⦋1⦌) := hX.1.1.isSegalSpace_cells_row (by omega) _
  have hc : IsCompleteSegalSpace ((X.cells 1) _⦋1⦌) :=
    CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega) (hX.2.2 _) _
  let Φ : HoPoint ((isMarked_levelCells hX.1.1).isPinned.segal 1) ⥤ HoPoint hrow :=
    HoPoint.map ((pinnedι (X.cells 1)).app (op ⦋1⦌))
  let e : (⟨((markedHom hX x y).obj (hoCat.mk g)).edge⟩ :
      HoPoint ((isMarked_levelCells hX.1.1).isPinned.segal 1)) ≅ ⟨f.edge⟩ :=
    ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩
  let e' : (⟨((markedHom hX x y).obj (hoCat.mk g')).edge⟩ :
      HoPoint ((isMarked_levelCells hX.1.1).isPinned.segal 1)) ≅ ⟨f'.edge⟩ :=
    ⟨i'.hom, i'.inv, i'.hom_inv_id, i'.inv_hom_id⟩
  let ν : (⟨f.edge⟩ : HoPoint ((isMarked_levelCells hX.1.1).isPinned.segal 1)) ⟶ ⟨f'.edge⟩ := μ
  let σ : (⟨((markedHom hX x y).obj (hoCat.mk g)).edge⟩ :
      HoPoint ((isMarked_levelCells hX.1.1).isPinned.segal 1)) ⟶
        ⟨((markedHom hX x y).obj (hoCat.mk g')).edge⟩ := (markedHom hX x y).map (hoCat.homMk s)
  have hσ : σ = e.hom ≫ ν ≫ e'.inv := hφ
  have key : (HoPoint.arrow (Φ.map σ)).edgeClass = (HoPoint.arrow (Φ.map ν)).edgeClass := by
    rw [hσ, Φ.map_comp, Φ.map_comp]
    exact FFT.edgeClass_conj hc _ _ _
  rw [HoPoint.arrow_map, HoPoint.arrow_map, BraidedDualizability.edgeClass_map,
    BraidedDualizability.edgeClass_map] at key
  refine Eq.trans ?_ key
  have hs : (HoPoint.arrow σ).edgeClass =
      SSet.mapπ₀ ((pinHom X x y).app (op ⦋1⦌)) (SSet.π₀.mk (arrowVertex s)) := by
    show ((HoPoint.arrow ((toPoints (isCompleteNFoldSegal_homSpace hX x y)).map
      (hoCat.homMk s))).map (pinHom X x y)).edgeClass = _
    rw [edgeClass_map, toPoints_map_homMk]
    rfl
  refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ _) hs).trans
    ((congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ _)).trans (SSet.mapπ₀_mk _ _))).symm
  exact congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) (arrowVertex s))
    (hoPullback.map_fst ((cellsLevel X (op ⦋1⦌)).app (op ⦋1⦌))
      ((marksPoint X (a := 1) ![levelObject x, levelObject y]).app (op ⦋1⦌))
      ((endsBack X).app (op ⦋1⦌))
      (congrArg (fun t => t.app (op ⦋1⦌)) (ends_comp_endsBack X))
      (congrArg (fun t => t.app (op ⦋1⦌)) (objPoints_comp_endsBack X x y)))).symm

end Marked

/-- The cell of an arrow between arrows in four directions. -/
abbrev cellOfTwoArrowFour {X : NUpleSimplicialSpace.{v} 4} {x y : X.Obj}
    {g g' : (X.homSpace x y).Obj} (s : ((X.homSpace x y).homSpace g g').Obj) :
    (((X.cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
  (X.map (cellPlaceIso (n := 2) ⦋1⦌ ⦋1⦌).inv.op).app (op ⦋0⦌)
    (objMap (BrTensPresentation.arrowsOver
      (TensorCat.TCPresentation.homSpaceArrow X x y) g g') s)

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {R : SubBrTens k}

variable {a b : levelHomotopyBicat P.complete.1.1}
  {q : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶ a}
  {r : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶ b}
  (hC : Closed P (markedComparison P.complete) R)

/-- A point of an end is the point of an object equivalent to a label of `R`. -/
theorem exists_value_of_isPoint (hq : IsPoint P (markedComparison P.complete) R q) :
    ∃ X : (⊤ : SubBrTens k).Obj, R.obj X.1 ∧
      IsEquivalentObj (A.obj (1 : ℕ)) (markObj _ a.mark) (P.obj X) := by
  obtain ⟨x, rfl⟩ := exists_markedObj_eq P.complete a
  rw [markObj_levelObject]
  have : ∀ x y, ((markedComparison P.complete).hom x y).EssSurj :=
    fun x y => essSurj_markedHom P.complete x y
  exact hq.exists_value

include hC

/-- A pinned edge with a valid pointing lies in the component of a label of `R`. -/
theorem exists_value_of_isValid {f : a ⟶ b} {π : r ⟶ q ≫ f}
    (hq : IsPoint P (markedComparison P.complete) R q)
    (hπ : IsValid P (markedComparison P.complete) R π) :
    ∃ (X Y : (⊤ : SubBrTens k).Obj) (C : (⊤ : SubBrTens k).One X Y), R.one C.1 ∧
      SSet.π₀.mk (mapPoint (pinnedι _) f.edge) = SSet.π₀.mk (cellOfArrow (P.one C)) := by
  obtain ⟨x, rfl⟩ := exists_markedObj_eq P.complete a
  obtain ⟨y, rfl⟩ := exists_markedObj_eq P.complete b
  have : ∀ x y, ((markedComparison P.complete).hom x y).EssSurj :=
    fun x y => essSurj_markedHom P.complete x y
  obtain ⟨g, i, hg⟩ := exists_arrow_of_markedArr P.complete f
  obtain ⟨X, Y, C, hR, he⟩ := hC.exists_value_one (g := g)
    (σ := π ≫ (whiskerLeftIso q i.symm).hom) hq (hπ.comp_iso _)
  refine ⟨X, Y, C, hR, hg.symm.trans ?_⟩
  exact congrArg (SSet.mapπ₀ ((A.obj (1 : ℕ)).map (simplexIndexIso 2 ⦋1⦌).hom.op))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (BrTensModel.isCompleteNFoldSegal_arrows P.complete ⦋1⦌) _ _).1 he)

/-- A good pinned 2-cell lies in the component of a label of `R`. -/
theorem exists_value_of_isGood {f f' : a ⟶ b} {π : r ⟶ q ≫ f} {π' : r ⟶ q ≫ f'} {μ : f ⟶ f'}
    (hq : IsPoint P (markedComparison P.complete) R q)
    (h : IsGood P (markedComparison P.complete) R π π' (q ◁ μ)) :
    ∃ (X Y : (⊤ : SubBrTens k).Obj) (C C' : (⊤ : SubBrTens k).One X Y)
      (M : (⊤ : SubBrTens k).Two C C'), R.two M.1 ∧
        SSet.mapπ₀ (((pinnedι _).app (op ⦋1⦌)).app (op ⦋1⦌)) (HoPoint.arrow μ).edgeClass =
          SSet.π₀.mk (cellOfTwoArrowFour (P.two M)) := by
  obtain ⟨x, rfl⟩ := exists_markedObj_eq P.complete a
  obtain ⟨y, rfl⟩ := exists_markedObj_eq P.complete b
  have : ∀ x y, ((markedComparison P.complete).hom x y).EssSurj :=
    fun x y => essSurj_markedHom P.complete x y
  obtain ⟨g, i, -⟩ := exists_arrow_of_markedArr P.complete f
  obtain ⟨g', i', -⟩ := exists_arrow_of_markedArr P.complete f'
  obtain ⟨s, hs, hcell⟩ := exists_twoArrow_of_markedCell P.complete μ i i'
  obtain ⟨X, Y, C, C', M, hR, he⟩ := hC.exists_value_two
    (σ := π ≫ (whiskerLeftIso q i.symm).hom) (σ' := π' ≫ (whiskerLeftIso q i'.symm).hom) hq s (by
      have := h.congrIso (Iso.refl _) (whiskerLeftIso q i.symm) (whiskerLeftIso q i'.symm)
      show IsGood P (markedComparison P.complete) R _ _
        (q ◁ (markedHom P.complete x y).map (hoCat.homMk s))
      rw [hs]
      simp only [whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_inv,
        Category.id_comp, whiskerLeft_comp] at this ⊢
      exact this)
  refine ⟨X, Y, C, C', M, hR, hcell.symm.trans ?_⟩
  exact congrArg (SSet.mapπ₀ ((A.obj (1 : ℕ)).map (cellPlaceIso (n := 2) ⦋1⦌ ⦋1⦌).inv.op))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (BrTensModel.isCompleteNFoldSegal_arrows
      (BrTensModel.isCompleteNFoldSegal_arrows P.complete ⦋1⦌) ⦋1⦌) _ _).1 he)

omit hC

section Pin

universe v₀ w₀

variable {J : Type w₀} [Category.{v₀} J] {n : ℕ} {B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {Q : J ⥤ SSet.{u}} {g : Q ⟶ B ⋙ objectSpace (n + 1)} {j : J}

/-- The pinned cell of a cell of a repointed space lies over the cell. -/
theorem pinnedι_app_repointedPin {a b : ℕ}
    (z : (((repointed B g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    (((pinnedι ((B.obj j).cells 1)).app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) (repointedPin z) =
      repointedCell z :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const _))

end Pin

variable {e : (A.obj (0 : ℕ)).Obj} {hP : BrTensPresentation.IsStrictAtUnitTwo P e}

/-- The point at a vertex of a cell is a point over `R`. -/
theorem isPoint_vertexPointAt {i j : ℕ}
    (z : (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋i⦌ ⦋j⦌))) _⦋0⦌) (v : Fin (i + 1)) :
    IsPoint P (markedComparison P.complete) R (unitArr P hP (vertexPointAt P hP R z v)) := by
  have h := (mem_range_pointSpaceι P hP R).1 ⟨repointedObject z v, rfl⟩ (𝟙 _)
  rwa [CategoryTheory.Functor.map_id] at h

/-- A valid cell lies over a cell in the component of a label of `R`. -/
theorem exists_value_of_isValidCell (hC : Closed P (markedComparison P.complete) R)
    {z : (((pointed P hP R).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌} (h : IsValidCell P hP R z) :
    ∃ (X Y : (⊤ : SubBrTens k).Obj) (C : (⊤ : SubBrTens k).One X Y), R.one C.1 ∧
      SSet.π₀.mk (repointedCell z) = SSet.π₀.mk (cellOfArrow (P.one C)) := by
  obtain ⟨f, hf, π, hπ⟩ := h
  obtain ⟨X, Y, C, hR, he⟩ := exists_value_of_isValid hC (isPoint_vertexPointAt z 0) hπ
  refine ⟨X, Y, C, hR, Eq.trans ?_ he⟩
  rw [hf]; exact congrArg SSet.π₀.mk (pinnedι_app_repointedPin z).symm

/-- A good cell lies over a cell in the component of a label of `R`. -/
theorem exists_value_of_isGoodCell (hC : Closed P (markedComparison P.complete) R)
    {z : (((pointed P hP R).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌} (h : IsGoodCell P hP R z) :
    ∃ (X Y : (⊤ : SubBrTens k).Obj) (C C' : (⊤ : SubBrTens k).One X Y)
      (M : (⊤ : SubBrTens k).Two C C'), R.two M.1 ∧
        SSet.π₀.mk (repointedCell z) = SSet.π₀.mk (cellOfTwoArrowFour (P.two M)) := by
  obtain ⟨f, f', μ, π, σ, hμ, hg⟩ := h
  obtain ⟨X, Y, C, C', M, hR, he⟩ := exists_value_of_isGood hC (isPoint_vertexPointAt z 0) hg
  refine ⟨X, Y, C, C', M, hR, Eq.trans ?_ he⟩
  rw [hμ, HoArrow.edgeClass_ofEdge, SSet.mapπ₀_mk]
  exact congrArg SSet.π₀.mk (pinnedι_app_repointedPin z).symm

end BraidedDualizability.RigidField

end
