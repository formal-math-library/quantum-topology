/-
Adjoints of the 1-cells of the part of a pointed space over BrFus.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Injective
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Duals.GoodCells
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.LabelledMorphisms
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Pointed.Carriers
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.AllAdjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.AdjointOne
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.FreeAdjoints

/-!
# Adjoints of the 1-cells of the part over `BrFus`

The part of the pointed space consists of valid 1-cells and good 2-cells between them. The image
of a valid 1-cell has adjoints in the presented space, these have valid pointings and good units
and counits, so they are images of cells of the part. As the map to the presented space is
injective on cells, every 1-cell of the part has both adjoints.

* `BraidedDualizability.RigidField.mem_range_of_isGoodCell`: good 2-cells of the part.
* `BraidedDualizability.RigidField.admitsAdjointCells_pointedPart`: adjoints of 1-cells.
* `BraidedDualizability.FFT.hasDuals_pointedPart`: duals of the part from those of objects and of
  higher cells.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.21.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

/-- The ends of the underlying cell of a class of arrows between pinned edges lie in the
components of the underlying edges. -/
theorem π₀_ends_underlyingCell {Y : SimplicialObject (SimplicialObject SSet.{u})}
    {x y : levelPoint (pinned Y) 1}
    (k : SSet.π₀ (mapSpace ((pinned Y).obj (op ⦋1⦌)) x y)) :
    SSet.mapπ₀ ((Y.obj (op ⦋1⦌)).map (SimplexCategory.δ (1 : Fin 2)).op) (underlyingCell k) =
        SSet.π₀.mk (mapPoint (pinnedι Y) x) ∧
      SSet.mapπ₀ ((Y.obj (op ⦋1⦌)).map (SimplexCategory.δ (0 : Fin 2)).op) (underlyingCell k) =
        SSet.π₀.mk (mapPoint (pinnedι Y) y) := by
  obtain ⟨t, rfl⟩ := k.mk_surjective
  let p := (hoPullback.fst _ _).app (op ⦋0⦌) t
  have hp : underlyingCell (SSet.π₀.mk t) =
      SSet.π₀.mk ((((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) p) :=
    (congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ t)).trans (SSet.mapπ₀_mk _ p)
  have h := π₀_fst_eq_π₀_snd t
  rw [hp, SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  have nat : ∀ θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌,
      ((Y.obj (op ⦋1⦌)).map θ.op).app (op ⦋0⦌)
          ((((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) p) =
        (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
          ((((pinned Y).obj (op ⦋1⦌)).map θ.op).app (op ⦋0⦌) p) := fun θ =>
    (congrArg (fun g => g.app (op ⦋0⦌) p) (((pinnedι Y).app (op ⦋1⦌)).naturality θ.op)).symm
  rw [nat, nat, SimplexCategory.eq_const_of_zero (SimplexCategory.δ (1 : Fin 2)),
    SimplexCategory.eq_const_of_zero (SimplexCategory.δ (0 : Fin 2))]
  constructor
  · refine π₀_mk_app_eq _ ((π₀_mk_app_eq (SemiCartesianMonoidalCategory.fst _ _) h).trans ?_)
    rw [← NatTrans.comp_app_apply, CartesianMonoidalCategory.lift_fst]
    exact congrArg SSet.π₀.mk (const_app_vertex _ _)
  · refine π₀_mk_app_eq _ ((π₀_mk_app_eq (SemiCartesianMonoidalCategory.snd _ _) h).trans ?_)
    rw [← NatTrans.comp_app_apply, CartesianMonoidalCategory.lift_snd]
    exact congrArg SSet.π₀.mk (const_app_vertex _ _)

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {ι : D ⟶ pointed P hP R}

/-- A map of the indices of 2-cells in their second direction, read on the space. -/
theorem cells_map_apply {X : NUpleSimplicialSpace.{u + 1} 4} (θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌)
    (w : (X.obj (op squareShape)) _⦋0⦌) :
    (((X.cells 1).obj (op ⦋1⦌)).map θ.op).app (op ⦋0⦌) w =
      (X.map (cellIndexMap 2 (𝟙 ⦋1⦌) θ).op).app (op ⦋0⦌) w :=
  rfl

/-- The pinned edge of a 1-cell of the pointed space. -/
theorem exists_pointedEdge (z : (((pointed P hP R).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌) :
    ∃ K : levelPoint (pinned (((pointed P hP R).obj (1 : ℕ)).cells 1)) 1,
      mapPoint (pinnedι _) K = z ∧
      marksOf K = (fun v =>
        FramedPart.objectVertex (pointSpaceTarget P hP R) (1 : ℕ) (repointedObject z v)) ∧
      mapPoint (pinnedMap (Bridge.cellsMap 1 ((pointedι P hP R).app (1 : ℕ)))) K =
        repointedPin z := by
  -- normalise the number of directions of the general statements to that of the pointed space
  have key := @exists_repointedEdge 2 _ _ A _ (pointSpaceTarget P hP R) (1 : ℕ) 1 0
  have marks := @const_comp_marksApp_iff
  revert z
  dsimp +instances only [pointed, pointedι, arrShape, Nat.reduceAdd] at key marks ⊢
  intro z
  obtain ⟨K, h₁, h₂, h₃⟩ := key z
  exact ⟨K, h₁, (marks K _).1 h₂, h₃⟩

/-- A 1-cell of the pointed space over a pinned edge between marks of new objects. -/
theorem exists_pointed_of_pin (g : levelPoint (pinned ((A.obj (1 : ℕ)).cells 1)) 1)
    (q : Fin 2 → ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌)
    (h : marksOf g = fun v => objectMark (pointSpaceTarget P hP R) (1 : ℕ) (q v)) :
    ∃ z : (((pointed P hP R).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌,
      repointedPin z = g ∧ ∀ v, repointedObject z v = q v := by
  have := kanComplex_pointSpace P hP R P.monoidal.1 (1 : ℕ)
  -- normalise the number of directions of the general statements to that of the pointed space
  have key := @exists_repointed_of_pin 2 _ _ A _ (pointSpaceTarget P hP R) (1 : ℕ) 1 0
  have marks := @const_comp_marksApp_iff
  revert g
  dsimp +instances only [pointed, arrShape, Nat.reduceAdd] at key marks ⊢
  intro g h
  exact key g q ((marks g _).2 h)

variable (P hP R) in
/-- The projection of the pointed space is full on cells. -/
theorem fullOnCells_pointedι :
    FullOnCells (Bridge.cellsMap 1 ((pointedι P hP R).app (1 : ℕ))) := by
  have := kanComplex_pointSpace P hP R P.monoidal.1 (1 : ℕ)
  -- normalise the number of directions of the general statement to that of the pointed space
  have key := @bijectiveOnCells_cellsMap_repointedι 2 _ _ A _ (pointSpaceTarget P hP R) (1 : ℕ) _
  dsimp +instances only [pointedι, Nat.reduceAdd] at key ⊢
  exact (key (P.monoidal.1.1 (1 : ℕ)).1).fullOnCells

variable (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
  ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
    z ∈ cellPart partShapes (partSet P hP R (topSet A)) m K)
  (hR : R.IsBrFus)
include hι

variable (ι) in
omit hι in
/-- The map of 1-cells of a part into the pointed space. -/
abbrev partCells : (D.obj (1 : ℕ)).cells 1 ⟶ ((pointed P hP R).obj (1 : ℕ)).cells 1 :=
  Bridge.cellsMap 1 (ι.app (1 : ℕ))

theorem isComponentInclusion_partCells (a b : SimplexCategoryᵒᵖ) :
    IsComponentInclusion (((partCells ι).app a).app b) :=
  (hι _ _).1

include hR in
/-- Every vertex of the 1-cells of the pointed space is one of the part. -/
theorem exists_mapPoint_partCells_eq
    (y : levelPoint (((pointed P hP R).obj (1 : ℕ)).cells 1) 0) :
    ∃ m : levelPoint ((D.obj (1 : ℕ)).cells 1) 0, mapPoint (partCells ι) m = y := by
  have key : ∀ {K : Fin 4 → SimplexCategory} (_ : K = zeroIndex 4)
      (y : (((pointed P hP R).obj (1 : ℕ)).obj (op K)) _⦋0⦌),
      y ∈ Set.range (((ι.app (1 : ℕ)).app (op K)).app (op ⦋0⦌)) := by
    rintro _ rfl y
    exact ((hι _ _).2 y).2
      (mem_cellPart_zeroIndex P.monoidal (FFT.isOneIn_pointLabel hR) y)
  exact key (funext fun i => by fin_cases i <;> rfl) y

include hR in
/-- A good 2-cell whose ends are in the part is in the part. -/
theorem mem_range_of_isGoodCell
    (w : (((pointed P hP R).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌) (hw : IsGoodCell P hP R w)
    (hends : ∀ j : Fin 2, (((((pointed P hP R).obj (1 : ℕ)).cells 1).obj (op ⦋1⦌)).map
        (SimplexCategory.δ j).op).app (op ⦋0⦌) w ∈
      Set.range (((partCells ι).app (op ⦋1⦌)).app (op ⦋0⦌) |>.app (op ⦋0⦌))) :
    w ∈ Set.range (((ι.app (1 : ℕ)).app (op squareShape)).app (op ⦋0⦌)) := by
  have hL := partLaws_topSet P.monoidal (hP := hP) hR
  have hC := hL.isSymmetricMonoidal_pointed P.monoidal.1
  have hw' : IsGoodCellAt P hP R w := fun φ => by
    rcases eq_id_or_eq_zeroHom_comp φ with rfl | rfl
    · rw [CategoryTheory.Functor.map_id]
      exact hw
    · rw [CategoryTheory.Functor.map_comp, NatTrans.comp_app, NatTrans.comp_app_apply]
      exact hL.good_segal 0 _ (fun β => β.elim0) SegalGamma.fromZero
  have key : ∀ {σ τ : Fin 4 → SimplexCategory} (h₂ : σ = globularShape 4 2)
      (h₁ : τ = globularShape 4 1) (x : (((pointed P hP R).obj (1 : ℕ)).obj (op σ)) _⦋0⦌),
      x ∈ partSet P hP R (topSet A) (1 : ℕ) σ →
      (∀ e : Fin 2, (((pointed P hP R).obj (1 : ℕ)).map
        (eqToHom h₁ ≫ globularFace (1 : Fin 4) e ≫ eqToHom h₂.symm).op).app (op ⦋0⦌) x ∈
          cellPart partShapes (partSet P hP R (topSet A)) (1 : ℕ) (op τ)) →
        x ∈ cellPart partShapes (partSet P hP R (topSet A)) (1 : ℕ) (op σ) := by
    rintro σ τ rfl rfl x hx hf
    refine (mem_cellPart_globularShape_succ_iff (fun m => hC.1 m)
      (fun σ hσ => exists_eq_globularShape_of_mem_partShapes hσ)
      (fun m σ _ => hL.partSet_congr m σ)
      (fun m p hp y hy => globularProj_mem_partSet P.monoidal (FFT.isOneIn_pointLabel hR)
        m p hp y hy) (1 : Fin 4)).2 ⟨fun _ => hx, fun e => ?_⟩
    have := hf e
    rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id] at this
    exact this
  refine ((hι _ _).2 w).2 (key squareShape_eq arrShape_eq w
    ((mem_partSet_squareShape P hP R (topSet A)).2 hw') fun e => ?_)
  have he : eqToHom arrShape_eq ≫ globularFace (1 : Fin 4) e ≫ eqToHom squareShape_eq.symm =
      cellIndexMap 2 (𝟙 ⦋1⦌) (SimplexCategory.δ e.rev) := by
    funext i
    rw [Pi.comp_apply, Pi.comp_apply, FramedPart.eqToHom_component, FramedPart.eqToHom_component]
    fin_cases i <;> fin_cases e <;> (ext x : 3; fin_cases x <;> rfl)
  rw [he, ← cells_map_apply]
  exact ((hι _ _).2 _).1 (hends e.rev)

variable (hD : IsSymmetricMonoidal D)

variable (ι) in
omit hι in
/-- The map of marks of the part to the presented space. -/
abbrev fusMarkMap : MarkMap
    (isMarked_pinned (isSegalSpace_cells_row_one hD (1 : ℕ))
      (isSegalSpace_cells_column_one hD (1 : ℕ)))
    (isMarked_levelCells P.complete.1.1) :=
  pinnedMarkMap (partCells ι ≫ Bridge.cellsMap 1 ((pointedι P hP R).app (1 : ℕ)))
    (isSegalSpace_cells_row_one hD (1 : ℕ)) (isSegalSpace_cells_column_one hD (1 : ℕ))
    (fun a => P.complete.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => P.complete.1.1.isSegalSpace_cells_column one_pos (by omega) b)

omit hι in
/-- The image of a mark over the vertex of a new object is the end of its point. -/
theorem obj_fusMarkMap
    {a : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row_one hD (1 : ℕ))
      (isSegalSpace_cells_column_one hD (1 : ℕ)))}
    {q : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌}
    (ha : mapPoint (partCells ι) a.mark =
      FramedPart.objectVertex (pointSpaceTarget P hP R) (1 : ℕ) q) :
    (fusMarkMap ι hD).pseudofunctor.obj a =
      (⟨pointEnd (objectPointAt q)⟩ : levelHomotopyBicat P.complete.1.1) := by
  refine congrArg MarkedBicat.mk (Eq.trans ?_ (objectMark_pointSpaceTarget q))
  exact (congrArg (mapPoint (Bridge.cellsMap 1 ((pointedι P hP R).app (1 : ℕ)))) ha).trans
    (mapPoint_objectVertex _ _ _)

variable {a b : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row_one hD (1 : ℕ))
    (isSegalSpace_cells_column_one hD (1 : ℕ)))}
  {q₀ q₁ : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌}
  (ha : mapPoint (partCells ι) a.mark =
    FramedPart.objectVertex (pointSpaceTarget P hP R) (1 : ℕ) q₀)
  (hb : mapPoint (partCells ι) b.mark =
    FramedPart.objectVertex (pointSpaceTarget P hP R) (1 : ℕ) q₁)

include hR ha hb in
/-- A valid 1-cell between two objects is a 1-morphism of the part between their marks. -/
theorem exists_partArr (z : (((pointed P hP R).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌)
    (h₀ : repointedObject z 0 = q₀) (h₁ : repointedObject z 1 = q₁) (hz : IsValidCell P hP R z) :
    ∃ f : a ⟶ b, ((fusMarkMap ι hD).pseudofunctor.map f).edge = repointedPin z ∧
      mapPoint (partCells ι) (mapPoint (pinnedι _) f.edge) = z := by
  obtain ⟨K, hK₁, hK₂, hK₃⟩ := exists_pointedEdge z
  have hm : ∀ v : Fin 2, mapPoint (partCells ι) (![a.mark, b.mark] v) =
      FramedPart.objectVertex (pointSpaceTarget P hP R) (1 : ℕ) (repointedObject z v) :=
    Fin.forall_fin_two.2 ⟨ha.trans (congrArg _ h₀.symm), hb.trans (congrArg _ h₁.symm)⟩
  have hmarks := hK₂.trans (funext fun v => (hm v).symm)
  obtain ⟨c, hc⟩ := mem_range_of_isValidCell hι (DualLabels.hasBopCells_of_isBrFus hR)
    (partLaws_topSet P.monoidal hR) z hz
  obtain ⟨K', hK'⟩ := exists_pinned_of_componentInclusion (isComponentInclusion_partCells hι) K
    ⟨c, hc.trans hK₁.symm⟩ _ hmarks
  have hK'm : ∀ v : Fin 2, marksOf K' v = ![a.mark, b.mark] v := fun v => by
    have e := marksApp_pinnedMap (partCells ι) K'
    rw [hK'] at e
    replace e := hmarks.symm.trans e
    exact (isComponentInclusion_partCells hι _ _).injective _ (congrFun e v).symm
  refine ⟨⟨K', (marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) K' 0).trans (hK'm 0),
      (marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) K' 0).trans (hK'm 1)⟩, ?_, ?_⟩
  · refine Eq.trans ?_ hK₃
    rw [← hK']
    exact (congrArg (fun t : Bridge.pinned _ ⟶ Bridge.pinned _ => mapPoint t K')
      (Bridge.pinnedMap_comp (partCells ι)
        (Bridge.cellsMap 1 ((pointedι P hP R).app (1 : ℕ))))).symm
  · refine Eq.trans ?_ hK₁
    rw [← hK']
    exact (mapPoint_pinnedι_pinnedMap (partCells ι) K').symm

include hR ha hb in
/-- **Fullness of the part.** A good 2-morphism between images is an image. -/
theorem exists_map₂_eq_of_isGood {f g : a ⟶ b}
    (θ : (fusMarkMap ι hD).pseudofunctor.map f ⟶ (fusMarkMap ι hD).pseudofunctor.map g)
    {π : pointedArr q₁ (obj_fusMarkMap hD hb) ⟶ pointedArr q₀ (obj_fusMarkMap hD ha) ≫
      (fusMarkMap ι hD).pseudofunctor.map f}
    {σ : pointedArr q₁ (obj_fusMarkMap hD hb) ⟶ pointedArr q₀ (obj_fusMarkMap hD ha) ≫
      (fusMarkMap ι hD).pseudofunctor.map g}
    (h : IsGood P (markedComparison P.complete) R π σ
      (pointedArr q₀ (obj_fusMarkMap hD ha) ◁ θ)) :
    ∃ η : f ⟶ g, (fusMarkMap ι hD).pseudofunctor.map₂ η = θ := by
  have hψ := fullOnCells_pointedι P hP R
  refine exists_map₂_eq_of_lifts_mem (isComponentInclusion_partCells hι) hψ θ fun m hm => ?_
  have hu : ∀ i, marksOf (mapPoint (Bridge.pinnedMap (partCells ι)) f.edge) i =
      FramedPart.objectVertex (pointSpaceTarget P hP R) (1 : ℕ) (![q₀, q₁] i) := fun i => by
    refine (marksOf_mapPoint _ i).trans ((congrArg (mapPoint (partCells ι))
      (congrFun (marksOf_edge (isSegalSpace_cells_row_one hD (1 : ℕ))
        (isSegalSpace_cells_column_one hD (1 : ℕ)) f) i)).trans ?_)
    fin_cases i
    · exact ha
    · exact hb
  obtain ⟨w, hw, hgood⟩ := exists_good_square P.monoidal.1 (q := ![q₀, q₁]) m hu
    (obj_fusMarkMap hD ha) (obj_fusMarkMap hD hb) θ hm h
  have hends := π₀_ends_underlyingCell m
  rw [← hw] at hends
  replace hends := And.intro ((SSet.mapπ₀_mk _ w).symm.trans hends.1)
    ((SSet.mapπ₀_mk _ w).symm.trans hends.2)
  have hι' := isComponentInclusion_partCells hι (op ⦋1⦌) (op ⦋0⦌)
  obtain ⟨c, hc⟩ := mem_range_of_isGoodCell hι hR w hgood (Fin.forall_fin_two.2
    ⟨(hι'.mem_range_of_π₀_eq hends.2).2
        ⟨mapPoint (pinnedι _) g.edge, (mapPoint_pinnedι_pinnedMap (partCells ι) g.edge).symm⟩,
      (hι'.mem_range_of_π₀_eq hends.1).2
        ⟨mapPoint (pinnedι _) f.edge, (mapPoint_pinnedι_pinnedMap (partCells ι) f.edge).symm⟩⟩)
  exact ⟨SSet.π₀.mk c, (SSet.mapπ₀_mk _ c).trans ((congrArg SSet.π₀.mk hc).trans hw)⟩

include hR ha hb in
/-- A 1-morphism between images with a valid pointing is the image of one. -/
theorem exists_map_eq_of_isValid
    (g : (fusMarkMap ι hD).pseudofunctor.obj a ⟶ (fusMarkMap ι hD).pseudofunctor.obj b)
    {π : pointedArr q₁ (obj_fusMarkMap hD hb) ⟶ pointedArr q₀ (obj_fusMarkMap hD ha) ≫ g}
    (hπ : IsValid P (markedComparison P.complete) R π) :
    ∃ f : a ⟶ b, (fusMarkMap ι hD).pseudofunctor.map f = g := by
  have hm : marksOf g.edge =
      fun v => objectMark (pointSpaceTarget P hP R) (1 : ℕ) (![q₀, q₁] v) := by
    refine (marksOf_edge (fun a => P.complete.1.1.isSegalSpace_cells_row (by omega) a)
      (fun b => P.complete.1.1.isSegalSpace_cells_column one_pos (by omega) b) g).trans
      (funext fun i => ?_)
    fin_cases i
    · exact (congrArg MarkedBicat.mark (obj_fusMarkMap hD ha)).trans
        (objectMark_pointSpaceTarget q₀).symm
    · exact (congrArg MarkedBicat.mark (obj_fusMarkMap hD hb)).trans
        (objectMark_pointSpaceTarget q₁).symm
  obtain ⟨z, hz, hobj⟩ := exists_pointed_of_pin g.edge ![q₀, q₁] hm
  obtain ⟨f, hf, -⟩ := exists_partArr hι hR hD ha hb z (hobj 0) (hobj 1)
    (isValidCell_of_pointing (obj_fusMarkMap hD ha) (obj_fusMarkMap hD hb) (hobj 0) (hobj 1) g
      hz.symm π hπ)
  exact ⟨f, FFT.markedArr_ext (hf.trans hz)⟩

variable {f : a ⟶ b}
  {π : pointedArr q₁ (obj_fusMarkMap hD hb) ⟶ pointedArr q₀ (obj_fusMarkMap hD ha) ≫
    (fusMarkMap ι hD).pseudofunctor.map f}
  (hπ : IsValid P (markedComparison P.complete) R π)

include hR ha hb hπ

/-- **Right adjoints of valid 1-cells lift.** -/
theorem exists_liftsAdjunction_right :
    ∃ g : b ⟶ a, LiftsAdjunction (fusMarkMap ι hD).pseudofunctor f g := by
  obtain ⟨g₀, ⟨adj⟩⟩ :=
    (exists_adjunctions_levelHomotopyBicat P ((fusMarkMap ι hD).pseudofunctor.map f)).1
  have hp := isPoint_pointedArr q₀ (obj_fusMarkMap hD ha)
  have hq := isPoint_pointedArr q₁ (obj_fusMarkMap hD hb)
  obtain ⟨c⟩ := (closed_markedComparison hR).labelled hπ hp.some hq.some
  obtain ⟨σ, ⟨c'⟩, hu, hv⟩ := exists_pointed_rightAdjoint (essSurj_markedHom P.complete)
    (freeAdjoints P _) (FFT.carrierClosed_of_isBrFus hR) c adj
  obtain ⟨g, rfl⟩ := exists_map_eq_of_isValid hι hR hD hb ha g₀
    (c'.isValid (FFT.isOneIn_pointLabel hR _ hq.some.mem))
  obtain ⟨_, _, hu'⟩ := exists_isGood_whiskerLeft_conj hu
    ((fusMarkMap ι hD).pseudofunctor.mapId a) ((fusMarkMap ι hD).pseudofunctor.mapComp f g).symm
  obtain ⟨η, hη⟩ := exists_map₂_eq_of_isGood hι hR hD ha ha _ hu'
  obtain ⟨_, _, hv'⟩ := exists_isGood_whiskerLeft_conj hv
    ((fusMarkMap ι hD).pseudofunctor.mapComp g f) ((fusMarkMap ι hD).pseudofunctor.mapId b).symm
  obtain ⟨e, he⟩ := exists_map₂_eq_of_isGood hι hR hD hb hb _ hv'
  exact ⟨g, adj, η, e, by rw [hη]; simp, by rw [he]; simp⟩

/-- **Left adjoints of valid 1-cells lift.** -/
theorem exists_liftsAdjunction_left :
    ∃ g : b ⟶ a, LiftsAdjunction (fusMarkMap ι hD).pseudofunctor g f := by
  obtain ⟨g₀, ⟨adj⟩⟩ :=
    (exists_adjunctions_levelHomotopyBicat P ((fusMarkMap ι hD).pseudofunctor.map f)).2
  have hp := isPoint_pointedArr q₀ (obj_fusMarkMap hD ha)
  have hq := isPoint_pointedArr q₁ (obj_fusMarkMap hD hb)
  obtain ⟨c⟩ := (closed_markedComparison hR).labelled hπ hp.some hq.some
  obtain ⟨σ, ⟨c'⟩, hu, hv⟩ := exists_pointed_leftAdjoint (essSurj_markedHom P.complete)
    (freeAdjoints P _) (FFT.carrierClosed_of_isBrFus hR) c adj
  obtain ⟨g, rfl⟩ := exists_map_eq_of_isValid hι hR hD hb ha g₀
    (c'.isValid (FFT.isOneIn_pointLabel hR _ hq.some.mem))
  obtain ⟨_, _, hu'⟩ := exists_isGood_whiskerLeft_conj hu
    ((fusMarkMap ι hD).pseudofunctor.mapId b) ((fusMarkMap ι hD).pseudofunctor.mapComp g f).symm
  obtain ⟨η, hη⟩ := exists_map₂_eq_of_isGood hι hR hD hb hb _ hu'
  obtain ⟨_, _, hv'⟩ := exists_isGood_whiskerLeft_conj hv
    ((fusMarkMap ι hD).pseudofunctor.mapComp f g) ((fusMarkMap ι hD).pseudofunctor.mapId a).symm
  obtain ⟨e, he⟩ := exists_map₂_eq_of_isGood hι hR hD ha ha _ hv'
  exact ⟨g, adj, η, e, by rw [hη]; simp, by rw [he]; simp⟩

omit ha hb hπ in
include hD in
/-- **Adjoints of the 1-cells of the part.** Every 1-cell of the part on valid 1-cells and good
2-cells over `BrFus` has a right and a left adjoint. -/
theorem admitsAdjointCells_pointedPart :
    AdmitsAdjointCells ((D.obj (1 : ℕ)).cells 1) := by
  intro c
  have hz₁ := mem_of_mem_cellPart (mem_partShapes.2 (Or.inl arrShape_eq))
    (((hι (1 : ℕ) (op arrShape)).2 (mapPoint (partCells ι) c)).1 ⟨c, rfl⟩)
  have hz : IsValidCell P hP R (mapPoint (partCells ι) c) := by
    have h := (mem_partSet_arrShape P hP R (topSet A)).1 hz₁ (𝟙 _)
    rwa [CategoryTheory.Functor.map_id] at h
  obtain ⟨m₀, h₀⟩ := exists_mapPoint_partCells_eq hι hR (FramedPart.objectVertex
    (pointSpaceTarget P hP R) (1 : ℕ) (repointedObject (mapPoint (partCells ι) c) 0))
  obtain ⟨m₁, h₁⟩ := exists_mapPoint_partCells_eq hι hR (FramedPart.objectVertex
    (pointSpaceTarget P hP R) (1 : ℕ) (repointedObject (mapPoint (partCells ι) c) 1))
  obtain ⟨f, hf, hfc⟩ := exists_partArr hι hR hD (a := ⟨m₀⟩) (b := ⟨m₁⟩) h₀ h₁ _ rfl rfl hz
  obtain ⟨π, hπ⟩ := exists_valid_pointing (obj_fusMarkMap hD h₀) (obj_fusMarkMap hD h₁) hz rfl
    rfl ((fusMarkMap ι hD).pseudofunctor.map f) hf
  have hinj : InjectiveOnCells
      (partCells ι ≫ Bridge.cellsMap 1 ((pointedι P hP R).app (1 : ℕ))) := by
    have h := FFT.injectiveOnCells_pointedPart P.monoidal.1 (ι := ι) fun K => (hι _ K).1
    rwa [NatTrans.comp_app, cellsMap_comp] at h
  have := hinj.faithful (hr' := isSegalSpace_cells_row_one hD (1 : ℕ))
    (hc' := isSegalSpace_cells_column_one hD (1 : ℕ))
    (hr := fun a => P.complete.1.1.isSegalSpace_cells_row (by omega) a)
    (hc := fun b => P.complete.1.1.isSegalSpace_cells_column one_pos (by omega) b)
  exact hasAdjointCells_of_liftsAdjunction _ _ _ _ _
    (congrArg SSet.π₀.mk ((isComponentInclusion_partCells hι _ _).injective _ hfc))
    (exists_liftsAdjunction_right hι hR hD h₀ h₁ hπ)
    (exists_liftsAdjunction_left hι hR hD h₀ h₁ hπ)

end BraidedDualizability.RigidField

namespace BraidedDualizability.FFT

open Reading LevelOne FramedPart RigidField

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {ι : D ⟶ pointed P hP R}

/-- **Duals of the part over `BrFus`.** The part on valid 1-cells and good 2-cells has all duals as
soon as its delooping has adjoints of 1-morphisms and the cells of its spaces of arrows and of
those between arrows have adjoints. -/
theorem hasDuals_pointedPart (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
      ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
        z ∈ cellPart partShapes (partSet P hP R (topSet A)) m K)
    (hR : R.IsBrFus) (hD : IsSymmetricMonoidal D) (h₀ : AdmitsAdjoints 1 (deloopingSpace D))
    (h₂ : ∀ x y, Bridge.AdmitsAdjointCells (((D.obj (1 : ℕ)).homSpace x y).cells 1))
    (h₃ : ∀ x y c d,
      Bridge.AdmitsAdjointCells ((((D.obj (1 : ℕ)).homSpace x y).homSpace c d).cells 1)) :
    HasDuals D := by
  refine hasDuals_of_cells hD h₀ fun j hj hjn => ?_
  obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · exact admitsAdjointCells_pointedPart hι hR hD
  · exact admitsAdjointCells_succ_of_forall_homSpace (hD.1 (1 : ℕ)) one_pos h₂
  · exact admitsAdjointCells_succ_of_forall_homSpace (hD.1 (1 : ℕ)) (by omega) fun x y =>
      admitsAdjointCells_succ_of_forall_homSpace ((hD.1 (1 : ℕ)).homSpace x y) one_pos (h₃ x y)

end BraidedDualizability.FFT

end
