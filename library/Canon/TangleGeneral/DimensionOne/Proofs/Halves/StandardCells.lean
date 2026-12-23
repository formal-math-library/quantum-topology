import Canon.TangleGeneral.DimensionOne.Proofs.Halves.FaceLocality
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Shifted
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.StandardValue
import Canon.TangleGeneral.DimensionOne.Proofs.Origin

/-!
# The cells of standard points are read as the cells of the extrema

A cell of the source of the halves which at the full selection is the standard point of an
extremum, with all the time, is drawn at the start of the edge as the cell of the extrema of
signed turns: the maxima for the colour of a maximum, the minima of the turns for that of a
minimum.  So this is what the readings of the halves restrict to along the attached cells.

## Main definitions

* `TangleGeneral.DimensionOne.IsStandardCell up κ`: a cell of standard points of an extremum.

## Main results

* `TangleGeneral.DimensionOne.isStandardCell_halfCell`: the centred extrema are such cells.
* `TangleGeneral.DimensionOne.shiftStart_halfReading_maximum`,
  `shiftStart_halfReading_minimum`: their readings at the start.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (forgetSign maximumFamily minimumFamily minimaCurves maximaCurves
  minimaCurves_le_maximaCurves)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ}

/-- The cell of the extrema. -/
abbrev topCell (k : ℕ) : Local.Diagram (k + 1) :=
  HigherCat.representable.{0} (HigherCat.cellIndex (k + 1) (k + 1))

/-- The value of a cell of the source at the full selection. -/
abbrev topValue (κ : topCell k ⟶ halfSource k) (L : SimplexCategoryᵒᵖ) :=
  (κ.app (op (HigherCat.cellIndex (k + 1) (k + 1)))).app L
    (ULift.up (𝟙 (HigherCat.cellIndex (k + 1) (k + 1))))

/-- **A cell of standard points of an extremum**: at the full selection it has all the time, and
the one point at the origin, in standard intervals, of radius one half and the colour of the
extremum on the side `up`. -/
structure IsStandardCell (up : Bool) (κ : topCell k ⟶ halfSource k) : Prop where
  /-- All the time is selected. -/
  time : ∀ L j, (((topValue κ L).2.down).toOrderHom j : ℕ) = j
  /-- The intervals are standard. -/
  intervals : ∀ L i, (topValue κ L).1.1.I i =
    standardIntervals (HigherCat.cellIndex (k + 1) (k + 1) i.castSucc).len L.unop.len
  /-- The one point is the origin. -/
  points : ∀ L x, x ∈ (topValue κ L).1.1.M ↔ x.2.1 = 0
  /-- Its colour and radius. -/
  label : ∀ L q, (topValue κ L).1.1.label q = (Sum.inr up, 1 / 2)

variable {κ : topCell k ⟶ halfSource k}

/-- A simplex of the cell is a selection of the full one. -/
theorem app_eq_map_topValue {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (g : ((topCell k).obj K).obj L) :
    (κ.app K).app L g = ((halfSource k).map g.down.op).app L (topValue κ L) := by
  have h : (κ.app K).app L (((topCell k).map g.down.op).app L
      (ULift.up (𝟙 (HigherCat.cellIndex (k + 1) (k + 1))))) =
      ((halfSource k).map g.down.op).app L (topValue κ L) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (κ.naturality g.down.op) L)
      (ULift.up (𝟙 (HigherCat.cellIndex (k + 1) (k + 1))) :
        ((topCell k).obj (op (HigherCat.cellIndex (k + 1) (k + 1)))).obj L)
  refine Eq.trans ?_ h
  refine congrArg ((κ.app K).app L) ?_
  exact ULift.ext _ _ (funext fun i ↦ (Category.comp_id (g.down i)).symm)

/-- Readings at the start commute with selections. -/
theorem halfReading_shiftStart_app {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (z : ((topCell k ⋙ tensorRight (signedTurns k)).obj K).obj L) :
    (((Functor.whiskerRight (κ ≫ shiftStart _) (tensorRight (signedTurns k)) ≫
        halfReading k).app K).app L z).1 =
      (shiftedMember (K := HigherCat.cellIndex (k + 1) (k + 1)) (topValue κ L).1.2
        (topValue κ L).2.down (SimplexCategory.const L.unop ⦋1⦌ 0) z.2).reindex
          fun i ↦ (z.1.down i).toOrderHom := by
  have h := congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((halfReading k).naturality z.1.down.op) L)
    ((((topValue κ L), (SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.const L.unop ⦋1⦌ 0) : (Δ[1] : SSet.{0}).obj L)), z.2) :
      (((halfSource k ⋙ tensorRight (Δ[1] : SSet.{0})) ⋙ tensorRight (signedTurns k)).obj
        (op (HigherCat.cellIndex (k + 1) (k + 1)))).obj L))
  refine Eq.trans ?_ h
  refine congrArg (fun w ↦ (((halfReading k).app K).app L w).1) ?_
  exact Prod.ext (Prod.ext (app_eq_map_topValue z.1) rfl) rfl

/-- **A cell of standard maxima is read at the start as the cell of the maxima.** -/
theorem shiftStart_halfReading_maximum (hκ : IsStandardCell false κ) :
    Functor.whiskerRight (κ ≫ shiftStart _) (tensorRight (signedTurns k)) ≫ halfReading k =
      maximumCell k := by
  refine diagram_hom_ext fun K L z ↦ Subtype.ext ?_
  refine (halfReading_shiftStart_app z).trans ?_
  exact congrArg (Generation.MarkedSimplex.reindex fun i ↦ (z.1.down i).toOrderHom)
    (shiftedMember_eq_maximum _ _ (hκ.time L) z.2 (hκ.intervals L) (hκ.points L) (hκ.label L))

/-- **A cell of standard minima is read at the start as the cell of the minima of the turns.** -/
theorem shiftStart_halfReading_minimum (hκ : IsStandardCell true κ) :
    Functor.whiskerRight (κ ≫ shiftStart _) (tensorRight (signedTurns k)) ≫ halfReading k =
      Functor.whiskerLeft (topCell k) ((tensoringRight SSet.{0}).map (forgetSign 0 k)) ≫
        minimumCell k ≫ Sub.homOfLE (minimaCurves_le_maximaCurves k) := by
  refine diagram_hom_ext fun K L z ↦ Subtype.ext ?_
  refine (halfReading_shiftStart_app z).trans ?_
  exact congrArg (Generation.MarkedSimplex.reindex fun i ↦ (z.1.down i).toOrderHom)
    (shiftedMember_eq_minimum _ _ (hκ.time L) z.2 (hκ.intervals L) (hκ.points L) (hκ.label L))

/-- Transports of simplices keep the values. -/
theorem val_eqToHom_apply {a b : SimplexCategory} (h : a = b) (j : Fin (a.len + 1)) :
    ((eqToHom h).toOrderHom j : ℕ) = j := by
  subst h
  rfl

/-- Standard intervals selected with the same values are standard. -/
theorem standardIntervals_reindex_of_val {a b : ℕ} (l : ℕ) (f : Fin (a + 1) →o Fin (b + 1))
    (h : ∀ j, (f j : ℕ) = j) :
    (standardIntervals b l).reindex f = standardIntervals a l :=
  IntSimplex.ext (funext fun j ↦ funext fun _ ↦ congrArg (fun n : ℕ ↦ 4 * (n : ℝ) - 3) (h j))
    (funext fun j ↦ funext fun _ ↦ congrArg (fun n : ℕ ↦ 4 * (n : ℝ) - 1) (h j))

/-- The full selection keeps the values in the beginning of the cell. -/
theorem val_cellSplit_id (L : SimplexCategoryᵒᵖ) (i : Fin (k + 0))
    (j : Fin ((HigherCat.cellIndex (k + 1) (k + 1) i.castSucc).len + 1)) :
    ((ULift.down (α := (HigherCat.initFunctor (k + 0)).obj (timedCellIndex k) ⟶
      HigherCat.cellIndex (k + 0) k) (((cellSplit k).app (op (timedCellIndex k))).app L
        (ULift.up (𝟙 (timedCellIndex k)))).1 i).toOrderHom j : ℕ) = j :=
  (congrArg (fun f ↦ (f.toOrderHom j : ℕ))
    (cellSplit_fst_apply (K := op (timedCellIndex k)) (L := L) (ULift.up (𝟙 _)) i)).trans
    (val_eqToHom_apply _ j)

/-- **The centred extrema are cells of standard points.** -/
theorem isStandardCell_halfCell (up : Bool) : IsStandardCell up (halfCell k up) where
  time L j := val_eqToHom_apply (timedCellIndex_last k) j
  intervals L i := by
    exact standardIntervals_reindex_of_val _ _ (val_cellSplit_id L i)
  points L x := by
    constructor
    · rintro ⟨⟨-, h, -⟩, -⟩
      exact funext h
    · intro h
      have hbox : ∀ (n : ℕ), n = 1 → (standardIntervals n L.unop.len).a 0 x.2.2 < 0 ∧
          0 < (standardIntervals n L.unop.len).b (Fin.last n) x.2.2 := by
        rintro _ rfl
        norm_num [standardIntervals]
      have hlen : ∀ i : Fin (k + 0), (HigherCat.cellIndex (k + 0) k i).len = 1 := fun i ↦ by
        simp [HigherCat.cellIndex]
      refine ⟨⟨Subsingleton.elim _ _, fun b ↦ congrFun h _, fun i ↦ ?_⟩, fun i ↦ ?_⟩
      · rw [h]
        exact hbox _ (hlen i)
      · rw [h]
        have e := standardIntervals_reindex_of_val L.unop.len _ (val_cellSplit_id L i)
        exact ⟨(congrArg (fun J : IntSimplex _ L.unop.len ↦ J.a 0 x.2.2) e).trans_lt
            (hbox _ (by simp [HigherCat.cellIndex])).1,
          (hbox _ (by simp [HigherCat.cellIndex])).2.trans_eq
            (congrArg (fun J : IntSimplex _ L.unop.len ↦ J.b (Fin.last _) x.2.2) e).symm⟩
  label L q := rfl

/-- **The centred maximum is read at the start as the cell of the maxima.** -/
theorem halfCell_halfReading_maximum :
    Functor.whiskerRight (halfCell k false ≫ shiftStart _) (tensorRight (signedTurns k)) ≫
      halfReading k = maximumCell k :=
  shiftStart_halfReading_maximum (isStandardCell_halfCell false)

end TangleGeneral.DimensionOne
