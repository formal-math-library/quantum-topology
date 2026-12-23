import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedBoundary
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.EndsAtTurn

/-!
# The square of the boundary data at an aligned turn

On the square of the corner the switched row is what a minimum leaves on the boundary of its cell,
up to the intervals of configurations without points, at which maps constant at an object do not
look.  So the sides of the square of the boundary data are the ends of the minimum at the turn.

## Main definitions

* `TangleGeneral.DimensionOne.squarePair j g`: a face of the cell as a face of the pair index.

## Main results

* `TangleGeneral.DimensionOne.constFibre_value`: the values at the empty configurations.
* `TangleGeneral.DimensionOne.alignedData_square`: **the sides of the square are the ends at the
  aligned directions.**
* `TangleGeneral.DimensionOne.alignedBoundary_square`: they are the ends at an aligned turn.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherBord HigherTangle
open CobordismLow (Local.pairIndex Local.cornerBoundary)
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open Canon (mapSpace)
open TangleGeneral.Generation (IsAligned axisStart)
open TangleGeneral.Values (IsConstant cube cubeSides cubeCorep planeIndex shape cornerBase
  cornerBase_le_boundary targetPlane targetPoint basedShapeTrace traceToBoundary squareFace_mem
  faceTrace faceTraceMap objValue cubeWithinIso baseTrace_le squareBoundary
  planeIndex_square basedRestrict withinRestrict)

noncomputable section

namespace TangleGeneral.DimensionOne

section Values

variable {N : ℕ} {C : HigherCat.NUpleSimplicialSpace.{0} N} (x : C.Obj) {A₀ B D : Local.Diagram N}
  (ε : A₀ ⟶ B)

/-- **The values at the base** of maps constant at an object on it. -/
theorem constFibre_value {l m : SimplexCategoryᵒᵖ} (φ : (constFibre ε x).obj l)
    {K : (Fin N → SimplexCategory)ᵒᵖ} (a : (A₀.obj K).obj m)
    (u : (SSet.stdSimplex.obj l.unop).obj m) :
    ((((constFibreι ε x).app l φ : _ ⟶ Canon.InjectiveReplacement.obj C)).app K).app m
        (((ε.app K).app m a, u) : (B.obj K).obj m × _) =
      objValue (Canon.InjectiveReplacement.obj C)
        (imageObj (Canon.InjectiveReplacement.unit C) x) K m := by
  have h := (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := mapSpace.precomp ε (Canon.InjectiveReplacement.obj C))
    (g := Pointed.constPoint A₀ C x)) l) φ).trans
      (congrArg (fun q : Δ[0] ⟶ _ ↦ q.app l ((pullback.snd
          (mapSpace.precomp ε (Canon.InjectiveReplacement.obj C))
          (Pointed.constPoint A₀ C x)).app l φ))
        (Slices.constPoint_eq_const A₀ C x))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h K) m)
    ((a, u) : (A₀.obj K).obj m × _)

/-- Maps constant at an object on the base do not distinguish maps into it where both are in the
base. -/
theorem constFibre_congr {l m : SimplexCategoryᵒᵖ} (φ : (constFibre ε x).obj l)
    {K : (Fin N → SimplexCategory)ᵒᵖ} {b b' : (B.obj K).obj m}
    (h : b = b' ∨ (∃ a, (ε.app K).app m a = b) ∧ ∃ a', (ε.app K).app m a' = b')
    (u : (SSet.stdSimplex.obj l.unop).obj m) :
    ((((constFibreι ε x).app l φ : _ ⟶ Canon.InjectiveReplacement.obj C)).app K).app m
        ((b, u) : (B.obj K).obj m × _) =
      ((((constFibreι ε x).app l φ : _ ⟶ Canon.InjectiveReplacement.obj C)).app K).app m
        ((b', u) : (B.obj K).obj m × _) := by
  rcases h with rfl | ⟨⟨a, rfl⟩, a', rfl⟩
  · rfl
  · rw [constFibre_value, constFibre_value]

end Values

variable (j : ℕ)

/-- A face of the cell, as a face of the pair index through the square of the corner. -/
def squarePair {K : Fin (j + 1 + (0 + 1)) → SimplexCategory}
    (g : K ⟶ HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1 + (0 + 1))) :
    op ((planeIndex j).obj Local.pairIndex) ⟶ op K :=
  (planeIndex j).op.map Values.squareFace ≫ (g ≫ eqToHom (planeIndex_square j).symm).op

/-- The values of a face of the cell in the pair index. -/
theorem val_squarePair {K : Fin (j + 1 + (0 + 1)) → SimplexCategory}
    (g : K ⟶ HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1 + (0 + 1)))
    (i : Fin (j + 1 + (0 + 1))) (q : Fin ((K i).len + 1)) :
    (((squarePair j g).unop i).toOrderHom q : ℕ) =
      if (i : ℕ) = j then 2 * (select g i q : ℕ) + 1 else select g i q := by
  let p := (g ≫ eqToHom (planeIndex_square j).symm) i
  have hp : ((p.toOrderHom q : Fin _) : ℕ) = (select g i q : ℕ) := by
    change (((eqToHom (planeIndex_square j).symm : _ ⟶ _) i).toOrderHom
      ((g i).toOrderHom q) : ℕ) = _
    rw [Functor.eqToHom_proj]
    exact Values.val_eqToHom _ _
  change (((planeIndex j).map Values.squareFace.unop i).toOrderHom (p.toOrderHom q) : ℕ) = _
  have hi := i.isLt
  rcases Nat.lt_trichotomy (i : ℕ) j with h | h | h
  · rw [if_neg h.ne]
    exact (Values.val_planeIndex_map_far j _ i h _).trans hp
  · rw [if_pos h]
    refine (Values.val_planeIndex_map j _ i 0 (h.trans (Nat.add_zero j).symm) _
      (⟨(select g i q : ℕ), (select g i q).isLt⟩ : Fin (1 + 1)) hp.symm).trans ?_
    exact (by decide : ∀ y : Fin 2,
      (((SimplexCategory.mkOfLe (n := 3) 1 3 (Fin.le_last 1)).toOrderHom y : Fin 4) : ℕ) =
        2 * (y : ℕ) + 1) (select g i q)
  · rw [if_neg h.ne']
    refine (Values.val_planeIndex_map j _ i 1 (show (i : ℕ) = j + 1 by omega) _
      (⟨(select g i q : ℕ), (select g i q).isLt⟩ : Fin (1 + 1)) hp.symm).trans ?_
    exact (by decide : ∀ y : Fin 2,
      (((SimplexCategory.δ (2 : Fin 3)).toOrderHom y : Fin 3) : ℕ) = y) (select g i q)

/-- The top edge of the cell. -/
def topFace : HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1) ⟶
    HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1 + (0 + 1)) := fun i ↦
  SimplexCategory.Hom.mk
    { toFun := fun x ↦ ⟨if (i : ℕ) ≤ j then x else 1, by
        have := len_cellTop i
        have := len_cellIndex j i
        have := x.isLt
        split_ifs at * <;> omega⟩
      monotone' := fun x y h ↦ by
        have := Fin.le_def.1 h
        rw [Fin.le_def]
        dsimp only
        split_ifs <;> omega }

/-- The values of the top edge. -/
theorem val_topFace (i : Fin (j + 1 + (0 + 1)))
    (x : Fin ((HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1) i).len + 1)) :
    (select (topFace j) i x : ℕ) = if (i : ℕ) ≤ j then (x : ℕ) else 1 :=
  rfl

/-- The top edge is in the boundary of the cell. -/
theorem topFace_mem : (ULift.up (topFace j) : ULift.{0} _) ∈
    (HigherCat.representableBoundaryPresheaf.{0}
      (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1 + (0 + 1)))).obj
        (op (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1))) := by
  refine (HigherCat.mem_representableBoundaryPresheaf_iff _).2 ⟨Fin.last (j + 1 + 0), fun h ↦ ?_⟩
  have h₁ := len_cellTop (Fin.last (j + 1 + 0))
  obtain ⟨x, hx⟩ := h ⟨0, by omega⟩
  have h₂ := val_topFace j (Fin.last (j + 1 + 0)) x
  rw [if_neg (by rw [Fin.val_last]; omega)] at h₂
  exact absurd ((congrArg Fin.val hx).symm.trans h₂) (by simp)

/-- **The ends at aligned directions on the top edge** are the outer face of the row. -/
theorem constantEnds_topFace (s : Bool) :
    ((constantEnds true (alignedDirections j s : Directions (j + 1) 0)).app
        (op (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1)))).app (op ⦋0⦌)
          ⟨⟨topFace j⟩, topFace_mem j⟩ =
      ((timedLabelled (basePlanes (j + 1) Bool)).map (outerFace j).op).app (op ⦋0⦌)
        (alignedRow j s) := by
  refine (congrArg (((forgetSimplex (j + 1) ⦋0⦌).app _).app (op ⦋0⦌))
    (endsBoundary_alignedDirections j s _ (fun i x ↦ ?_) fun x ↦ ?_)).trans ?_
  · exact (val_topFace j i.castSucc x).trans
      (if_pos (by have := i.isLt; rw [Fin.val_castSucc]; omega))
  · exact Fin.ext ((val_topFace j (Fin.last (j + 1 + 0)) x).trans
      (if_neg (by rw [Fin.val_last]; omega)))
  · refine Prod.ext (Labels.LabelledSimplex.ext_label ?_ fun q _ _ ↦ ?_) rfl <;> rfl

variable {j} {K : (Fin (j + 1 + (0 + 1)) → SimplexCategory)ᵒᵖ}

/-- A face stays in the space and at the upper index of time. -/
def IsTop (g : K.unop ⟶ HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1 + (0 + 1))) : Prop :=
  (∀ q, select g (Fin.last (j + 1 + 0)) q = 1) ∧
    ∀ i : Fin (j + 1 + 0), Function.Surjective (g i.castSucc).toOrderHom

/-- Off the top the ends leave nothing. -/
theorem constantEnds_M_eq_empty (u : Directions (j + 1) 0) {m : SimplexCategoryᵒᵖ}
    (z : ((cellBoundary (j + 1)).obj K).obj m) (h : ¬IsTop z.1.down) :
    (((constantEnds true u).app K).app m z).1.M = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun y hy ↦ h ?_
  obtain ⟨ht, hb, b, e⟩ := (mem_endsFace_M _ _ _ _ _).1 hy
  have hs : ∀ i : Fin (j + 1 + 0), Function.Surjective (z.1.down i.castSucc).toOrderHom :=
    fun i ↦ by
      by_contra hi
      exact not_mem_box_of_not_surjective z.1.down i hi _ b y.2.2
        (Eq.mp (congrArg (· ∈ boxFamily _) (Prod.ext e rfl)) hb)
  obtain ⟨i, hi⟩ := (HigherCat.mem_representableBoundaryPresheaf_iff _).1 z.2
  induction i using Fin.lastCases with
  | cast i => exact absurd (hs i) hi
  | last => exact ⟨fun q ↦ Reaches.select_eq (up := true) ht hi q, hs⟩

variable (s : Bool)

/-- Off the top a face of the square avoids the switch or is constant in space. -/
theorem isOff_or_isSpaceConstant_squarePair {m : SimplexCategoryᵒᵖ}
    (z : ((cellBoundary (j + 1)).obj K).obj m) (h : ¬IsTop z.1.down) :
    IsOff (k := j + 1) (squarePair j z.1.down) ∨
      IsSpaceConstant (k := j + 1) (squarePair j z.1.down) := by
  by_cases hs : ∀ i : Fin (j + 1 + 0), Function.Surjective (z.1.down i.castSucc).toOrderHom
  · refine Or.inl fun q hq ↦ h ⟨fun q' ↦ ?_, hs⟩
    obtain ⟨i, hi⟩ := (HigherCat.mem_representableBoundaryPresheaf_iff _).1 z.2
    induction i using Fin.lastCases with
    | cast i => exact absurd (hs i) hi
    | last =>
      refine Fin.ext (((HigherCat.val_eq_of_not_surjective (len_cellTop _) _ hi q').trans
        (HigherCat.val_eq_of_not_surjective (len_cellTop _) _ hi q).symm).trans ?_)
      have hv := val_squarePair j z.1.down (Fin.last (j + 1 + 0)) q
      rw [if_neg (by rw [Fin.val_last]; omega), hq] at hv
      exact hv.symm
  · obtain ⟨i, hi⟩ := not_forall.1 hs
    refine Or.inr ⟨i, fun p q ↦ Fin.ext ?_⟩
    refine (val_squarePair j z.1.down i.castSucc p).trans
      (Eq.trans ?_ (val_squarePair j z.1.down i.castSucc q).symm)
    rw [show select z.1.down i.castSucc p = select z.1.down i.castSucc q from
      Fin.ext ((HigherCat.val_eq_of_not_surjective (len_cellTop _) _ hi p).trans
        (HigherCat.val_eq_of_not_surjective (len_cellTop _) _ hi q).symm)]

/-- **On the top a face factors through the top edge**, and the square through the outer face of the
row. -/
theorem exists_topFace_factor
    {g : K.unop ⟶ HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1 + (0 + 1))}
    (h : ∀ q, select g (Fin.last (j + 1 + 0)) q = 1) :
    ∃ g' : K.unop ⟶ HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1),
      g' ≫ topFace j = g ∧ (squarePair j g).unop ≫ rowDegen j = g' ≫ outerFace j := by
  let g' : K.unop ⟶ HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1) := fun i ↦
    SimplexCategory.Hom.mk
      { toFun := fun q ↦ ⟨if (i : ℕ) ≤ j then (select g i q : ℕ) else 0, by
          have := len_cellIndex j i
          have := (select g i q).isLt
          split_ifs at * <;> omega⟩
        monotone' := fun p q hpq ↦ by
          have := Fin.le_def.1 ((select g i).monotone hpq)
          rw [Fin.le_def]
          dsimp only
          split_ifs <;> omega }
  have e₁ : g' ≫ topFace j = g := funext fun i ↦ SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun q ↦ Fin.ext (by
      change (if (i : ℕ) ≤ j then (if (i : ℕ) ≤ j then (select g i q : ℕ) else 0)
        else 1) = (select g i q : ℕ)
      by_cases hi : (i : ℕ) ≤ j
      · rw [if_pos hi, if_pos hi]
      · obtain rfl : i = Fin.last (j + 1 + 0) := Fin.ext (by
          have := i.isLt
          rw [Fin.val_last]
          omega)
        rw [if_neg hi, h q]
        rfl)))
  have e₂ : (squarePair j g).unop ≫ rowDegen j = g' ≫ outerFace j :=
    funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ Fin.ext (by
      change (if (i : ℕ) = j then (((squarePair j g).unop i).toOrderHom q : ℕ) - 1
          else if (i : ℕ) < j then (((squarePair j g).unop i).toOrderHom q : ℕ) else 0) =
        if (i : ℕ) = j then 2 * (if (i : ℕ) ≤ j then (select g i q : ℕ) else 0)
          else if (i : ℕ) ≤ j then (select g i q : ℕ) else 0
      rw [val_squarePair]
      split_ifs <;> omega)))
  exact ⟨g', e₁, e₂⟩

/-- **A face of the square is switched to what the minimum leaves there**, or both are empty. -/
theorem switchAt_eq_or_empty {m : SimplexCategoryᵒᵖ} (z : ((cellBoundary (j + 1)).obj K).obj m)
    (f : ((switchPart (k := j + 1) ((planeIndex j).obj Local.pairIndex)).toDiagram.obj K).obj m)
    (hf : f.1 = squarePair j z.1.down) :
    switchAt (pairRow j s) f =
        ((constantEnds true (alignedDirections j s : Directions (j + 1) 0)).app K).app m z ∨
      (∃ a, ((timedEmpty (basePlanes (j + 1) Bool)).app K).app m a =
          switchAt (pairRow j s) f) ∧
        ∃ a, ((timedEmpty (basePlanes (j + 1) Bool)).app K).app m a =
          ((constantEnds true (alignedDirections j s : Directions (j + 1) 0)).app K).app m z := by
  obtain ⟨f, hmem⟩ := f
  dsimp only at hf
  subst hf
  by_cases h : IsTop z.1.down
  swap
  · refine Or.inr ⟨?_, _, timedEmpty_timedIntervals _ (constantEnds_M_eq_empty _ z h)⟩
    refine ⟨_, ((switchAt_of_empty (pairRow j s) ⟨_, hmem⟩ ?_).trans rfl).symm⟩
    exact isOff_or_isSpaceConstant_squarePair z h
  · left
    have hon : IsOn (k := j + 1) (squarePair j z.1.down) := fun q ↦ by
      rw [val_squarePair, if_neg (by rw [Fin.val_last]; omega), h.1 q]
      rfl
    refine (switchAt_of_isOn (pairRow j s) ⟨squarePair j z.1.down, hmem⟩ hon).trans ?_
    obtain ⟨g', e₁, e₂⟩ := exists_topFace_factor h.1
    let c := (SimplexCategory.const m.unop ⦋0⦌ 0).op
    have ez : z = ((cellBoundary (j + 1)).map g'.op).app m
        (((cellBoundary (j + 1)).obj _).map c ⟨⟨topFace j⟩, topFace_mem j⟩) :=
      Subtype.ext (ULift.down_injective e₁.symm)
    refine (elementPointMap_apply _ _).trans (Eq.trans ?_
      (congrArg (((constantEnds true (alignedDirections j s : Directions (j + 1) 0)).app K).app m)
        ez).symm)
    rw [← NatTrans.comp_app_apply ((cellBoundary (j + 1)).map g'.op),
      (constantEnds true (alignedDirections j s : Directions (j + 1) 0)).naturality g'.op,
      NatTrans.comp_app_apply]
    refine Eq.trans ?_ (congrArg (((timedLabelled (basePlanes (j + 1) Bool)).map g'.op).app m)
      ((NatTrans.naturality_apply _ _ _).trans (congrArg
        (((timedLabelled (basePlanes (j + 1) Bool)).obj _).map c)
          (constantEnds_topFace j s))).symm)
    rw [pairRow, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply,
      ← NatTrans.comp_app_apply, ← Functor.map_comp, ← NatTrans.comp_app_apply,
      ← Functor.map_comp]
    refine congrArg (fun a ↦ ((timedLabelled (basePlanes (j + 1) Bool)).map a).app m
      (((timedLabelled (basePlanes (j + 1) Bool)).obj _).map c (alignedRow j s))) ?_
    exact Quiver.Hom.unop_inj e₂

/-- A side over the base is constant in space or avoids the upper index of time. -/
theorem cubeSides_base (j : ℕ) {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (g : ((mapSpace.corep (op ((planeIndex j).obj (DualPart.cellIndex 1 1)))).obj d).obj l)
    (h : (cubeSides j (faceTrace cornerBase Values.squareFace squareFace_mem)).Mem
      (((cubeCorep j _).inv.app d).app l g)) :
    (∃ i : Fin (j + 2), (i : ℕ) ≤ j ∧ IsConstant (g.unop i)) ∨
      ∀ q, ((g.unop (Fin.last (j + 1))).toOrderHom q : ℕ) ≠ 1 := by
  induction j with
  | zero =>
    rcases off_or_constant h with h | h
    · refine Or.inr fun q hq ↦ h ⟨q, ?_⟩
      exact (by decide : ∀ y : Fin 2, (y : ℕ) = 1 →
        (((SimplexCategory.δ (2 : Fin 3)).toOrderHom y : Fin 3) : ℕ) = 1) _ hq
    · refine Or.inl ⟨0, le_rfl, fun p q ↦ ?_⟩
      exact (by decide : ∀ y w : Fin 2,
        (((SimplexCategory.mkOfLe (n := 3) 1 3 (Fin.le_last 1)).toOrderHom y : Fin 4) : ℕ) =
          ((SimplexCategory.mkOfLe (n := 3) 1 3 (Fin.le_last 1)).toOrderHom w : Fin 4) → y = w) _ _
        (h _ _ ⟨p, rfl⟩ ⟨q, rfl⟩)
  | succ j ih =>
    rcases h with h | h
    · exact Or.inl ⟨0, Nat.zero_le _, h⟩
    · rcases ih (d := (Values.tailPart (j + 2)).obj d) (Quiver.Hom.op fun i ↦ g.unop i.succ) h with
        ⟨i, hi, h'⟩ | h'
      · exact Or.inl ⟨i.succ, Nat.succ_le_succ hi, h'⟩
      · exact Or.inr h'

/-- A side of the cell over the base is off the top. -/
theorem not_isTop_of_base {m : SimplexCategoryᵒᵖ} (z : ((cellBoundary (j + 1)).obj K).obj m)
    (h : (cubeSides j (faceTrace cornerBase Values.squareFace squareFace_mem)).Mem
      (((squareBoundary j).app K).app m z).1) : ¬IsTop z.1.down := by
  have e : ∀ (i : Fin (j + 1 + (0 + 1))) q,
      ((((z.1.down ≫ eqToHom (planeIndex_square j).symm) i).toOrderHom q : Fin _) : ℕ) =
        (select z.1.down i q : ℕ) := fun i q ↦ by
    change (((eqToHom (planeIndex_square j).symm : _ ⟶ _) i).toOrderHom
      ((z.1.down i).toOrderHom q) : ℕ) = _
    rw [Functor.eqToHom_proj]
    exact Values.val_eqToHom _ _
  intro ⟨ht, hs⟩
  rcases cubeSides_base j (Quiver.Hom.op (z.1.down ≫ eqToHom (planeIndex_square j).symm)) h with
    ⟨i, hi, hc⟩ | h'
  · refine absurd (hs ⟨i, by omega⟩)
      ((Values.not_surjective_iff_isConstant (len_cellTop _) _ rfl).2 fun p q ↦ Fin.ext ?_)
    exact (e i p).symm.trans ((congrArg Fin.val (hc p q)).trans (e i q))
  · exact h' 0 ((e (Fin.last (j + 1 + 0)) 0).trans (congrArg Fin.val (ht 0)))

variable {C : HigherCat.NUpleSimplicialSpace.{0} (j + 1 + (0 + 1))} (x : C.Obj)

/-- The part of the square in the boundary, as a part of the boundary. -/
abbrev squareTrace :
    (faceTrace Local.cornerBoundary Values.squareFace squareFace_mem).toDiagram ⟶
      (shape Local.cornerBoundary).toDiagram :=
  faceTraceMap Local.cornerBoundary Values.squareFace squareFace_mem

/-- Based maps out of the boundary restrict to the part of the square. -/
theorem cornerData_squareTrace :
    cornerData x ≫ basedShapeTrace (targetPlane (C : Local.Diagram (j + 2)) x)
        (targetPoint (C : Local.Diagram (j + 2)) x) cornerBase_le_boundary Values.squareFace
        squareFace_mem ≫ withinRestrict
          (faceTrace Local.cornerBoundary Values.squareFace squareFace_mem).ι baseTrace_le
          (fun z ↦ z.2) (S := Local.Sub.preimage
            (faceTrace Local.cornerBoundary Values.squareFace squareFace_mem).ι
            (faceTrace cornerBase Values.squareFace squareFace_mem))
          (fun _ ↦ Iff.rfl) (targetPlane C x) (targetPoint C x) =
      basedRestrict squareTrace (S := cornerPart) (fun _ hv ↦ hv) (targetPlane C x)
        (targetPoint C x) :=
  pullback.hom_ext (by
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    exact congrArg (pullback.fst _ _ ≫ ·) ((Category.id_comp _).trans
      (Canon.mapSpace.precomp_comp _ _ _).symm)) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The boundary data on the sides of the cube over the square. -/
abbrev squareData :
    constFibre (timedEmpty (basePlanes (j + 1) Bool)) x ⟶
      Values.basedWithin (Values.cubeSides_mono j (baseTrace_le :
        faceTrace cornerBase Values.squareFace squareFace_mem ≤ _))
        (Canon.InjectiveReplacement.obj (C : Local.Diagram (j + 2)))
        (imageObj (Canon.InjectiveReplacement.unit C) x) :=
  alignedData x s ≫ basedShapeTrace (targetPlane (C : Local.Diagram (j + 2)) x)
    (targetPoint (C : Local.Diagram (j + 2)) x) cornerBase_le_boundary Values.squareFace
    squareFace_mem ≫ (cubeWithinIso j baseTrace_le _ _).hom

/-- On the cube over the square the data are the switched row. -/
theorem squareData_cube :
    squareData s x ≫ withinRestrict
        ((cube j).map (faceTrace Local.cornerBoundary Values.squareFace squareFace_mem).ι)
        (Values.cubeSides_mono j baseTrace_le) (fun z ↦ Values.cubeSides_map_ι j z)
        (fun z ↦ Values.cubeSides_preimage_iff j
          (S := faceTrace cornerBase Values.squareFace squareFace_mem) z)
        (Canon.InjectiveReplacement.obj (C : Local.Diagram (j + 2)))
        (imageObj (Canon.InjectiveReplacement.unit C) x) ≫ pullback.fst _ _ =
      constFibreι (timedEmpty (basePlanes (j + 1) Bool)) x ≫ mapSpace.precomp
        ((cube j).map squareTrace ≫ cornerToSwitch j ≫ switchMap (pairRow j s)) _ := by
  simp only [squareData, alignedData, cubeWithinIso, Iso.trans_hom, Iso.symm_hom, asIso_hom,
    asIso_inv, Category.assoc, IsIso.inv_hom_id_assoc]
  rw [reassoc_of% cornerData_squareTrace x,
    reassoc_of% Values.cubeBasedIso_restrict j squareTrace (S := cornerPart) (fun _ hv ↦ hv),
    Iso.inv_hom_id_assoc, reassoc_of% basedOfConst_restrict]
  refine (congrArg (fun t ↦ _ ≫ _ ≫ _ ≫ t) (basedOfConst_fst x _)).trans ?_
  refine (congrArg (fun t ↦ _ ≫ _ ≫ t) (constFibreMap_ι _ _ _ x)).trans ?_
  refine (congrArg (fun t ↦ _ ≫ t) (constFibreMap_ι_assoc _ _ _ x _)).trans ?_
  refine (constFibreMap_ι_assoc _ _ _ x _).trans ?_
  rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, Category.assoc]

/-- **The sides of the square of the boundary data are the ends at the aligned directions.** -/
theorem alignedData_square :
    alignedData x s ≫ basedShapeTrace (targetPlane (C : Local.Diagram (j + 2)) x)
        (targetPoint (C : Local.Diagram (j + 2)) x) cornerBase_le_boundary Values.squareFace
        squareFace_mem ≫ traceToBoundary _ _ =
      constFibreι (timedEmpty (basePlanes (j + 1) Bool)) x ≫
        mapSpace.precomp (constantEnds true (alignedDirections j s)) _ := by
  let U := faceTrace cornerBase Values.squareFace squareFace_mem
  let T := faceTrace Local.cornerBoundary Values.squareFace squareFace_mem
  let X := Canon.InjectiveReplacement.obj (C : Local.Diagram (j + 2))
  let x' := imageObj (Canon.InjectiveReplacement.unit C) x
  refine Eq.trans (b := squareData s x ≫ pullback.fst _ _ ≫ mapSpace.precomp (squareBoundary j) X)
    (by simp only [squareData, traceToBoundary, Category.assoc]; rfl) ?_
  refine NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
    diagram_hom_ext (N := j + 1 + (0 + 1)) fun K m z ↦ ?_)
  obtain ⟨z, u⟩ := z
  let φ' := (squareData s x).app l φ
  let w := ((squareBoundary j).app K).app m z
  have hsq : (((cubeCorep j _).hom.app K).app m w.1 :) =
      (Quiver.Hom.op (z.1.down ≫ eqToHom (planeIndex_square j).symm)) :=
    (congr_hom_app_app (cubeCorep j (DualPart.cellIndex 1 1)).inv_hom_id _ _ _)
  rcases Values.cubeSides_cover j w.1 w.2 (S := U) (T := T) with hU | ⟨y₀, hy₀⟩
  · have hL := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := mapSpace.precomp (Local.Sub.homOfLE (Values.cubeSides_mono j
          (baseTrace_le : U ≤ T))) X)
        (g := SSet.const (Values.constVertex (cubeSides j U).toDiagram x'))) l) φ') K) m)
      ((⟨w.1, hU⟩, u) : ((cubeSides j U).toDiagram.obj K).obj m × _)
    refine (hL.trans (constFibre_value x (timedEmpty (basePlanes (j + 1) Bool)) φ
      ((timedIntervals.app K).app m (((constantEnds true
        (alignedDirections j s : Directions (j + 1) 0)).app K).app m z)) u).symm).trans
      (constFibre_congr x _ φ (b := ((timedEmpty _).app K).app m
      ((timedIntervals.app K).app m _)) (Or.inl (timedEmpty_timedIntervals _
        (constantEnds_M_eq_empty (alignedDirections j s) z (not_isTop_of_base z hU)))) u)
  · have hy : w = ⟨((((cube j).map T.ι).app K).app m y₀), Values.cubeSides_map_ι j y₀⟩ :=
      Subtype.ext hy₀.symm
    have hφ := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (ConcreteCategory.congr_hom (NatTrans.congr_app ((congrArg (squareData s x ≫ ·)
        (pullback.lift_fst _ _ _)).symm.trans (squareData_cube s x)) l) φ) K) m)
      ((y₀, u) : (((cube j).obj T.toDiagram).obj K).obj m × _)
    refine Eq.trans (congrArg (fun t ↦ ((((pullback.fst _ _ :
      Values.basedWithin (Values.cubeSides_mono j (baseTrace_le : U ≤ T)) X x' ⟶ _).app l φ' :
        _ ⟶ X)).app K).app m (t, u)) hy) (hφ.trans ?_)
    refine constFibre_congr x _ φ (switchAt_eq_or_empty s z
      (((cornerToSwitch j).app K).app m ((((cube j).map squareTrace).app K).app m y₀)) ?_) u
    have hc : (cube j).map squareTrace ≫ (cube j).map (shape Local.cornerBoundary).ι ≫
          (cubeCorep j Local.pairIndex).hom =
        (cube j).map T.ι ≫ (cubeCorep j _).hom ≫
          mapSpace.corepMap ((planeIndex j).op.map Values.squareFace) := by
      rw [← Values.cube_map_corepMap, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
      rfl
    refine (congr_hom_app_app hc K m y₀).trans ?_
    exact congrArg (fun t ↦ (planeIndex j).op.map Values.squareFace ≫ t)
      ((congrArg (((cubeCorep j _).hom.app K).app m) hy₀).trans hsq)

/-- **The sides of the square of the boundary data at an aligned turn are the ends of its
minimum.** -/
theorem alignedBoundary_square (a : (turns (j + 1)) _⦋0⦌)
    (ha : IsAligned (turnsOf a (ExtSimplex.vertex 0))) :
    alignedBoundary x (decide (0 < axisStart (turnsOf a (ExtSimplex.vertex 0)))) ≫
        basedShapeTrace (targetPlane (C : Local.Diagram (j + 2)) x)
          (targetPoint (C : Local.Diagram (j + 2)) x) cornerBase_le_boundary Values.squareFace
          squareFace_mem ≫ traceToBoundary _ _ =
      endsAtTurn x a := by
  rw [endsAtTurn, pointedConfigurations_ends, turnDirections_eq_alignedDirections j a ha,
    alignedBoundary, Category.assoc, alignedData_square]

end TangleGeneral.DimensionOne
