import Canon.HigherCat.Cell
import Canon.Lemmas.HigherCat.CellBoundary
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Ends
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.TimedSlices

/-!
# The boundary of the cell of an extremum as labelled configurations

On the boundary of its cell an extremum leaves nothing, except over the outer interval of the time
on its side (`up` for a minimum), where it leaves its two vertical ends: two points labelled by
the turn and the side, times the selected intervals of time.  So the boundary of the cell with a
simplex of parameters goes to labelled configurations with intervals of time, naturally in the
simplex, and the attaching map into the curves without horizontal points factors through these.

## Main definitions

* `TangleGeneral.DimensionOne.endsBoundary up u`: the map of the boundary with parameters to the
  configurations labelled by the sides and the parameters.
* `TangleGeneral.DimensionOne.attachEnds B up u`: followed by the labels of the turns, as curves
  without horizontal points.

## Main results

* `TangleGeneral.DimensionOne.endsBoundary_natural`: naturality in the simplex of parameters.
* `TangleGeneral.DimensionOne.eq_attachEnds`: a family of curves is the value of the attaching
  map when it has these intervals, points and planes.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Generation (Turn)
open TangleGeneral.Generation.Curve (normalPlane)
open TangleGeneral.Labels (LabelledSimplex)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l m : ℕ} {K K' : Fin (k + (0 + 1)) → SimplexCategory}

/-- The cell has one interval more than one in every direction. -/
theorem len_cellTop (i : Fin (k + (0 + 1))) :
    (HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1)) i).len = 1 := by
  unfold HigherCat.cellIndex
  rw [if_pos i.isLt]

/-- A selection in the cell, read with values in two indices. -/
def select (g : K ⟶ HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1))) (i : Fin (k + (0 + 1))) :
    Fin ((K i).len + 1) →o Fin 2 where
  toFun x := ⟨((g i).toOrderHom x : ℕ), by
    exact lt_of_lt_of_eq ((g i).toOrderHom x).isLt (congrArg (· + 1) (len_cellTop i))⟩
  monotone' _ _ h := (g i).toOrderHom.monotone h

/-- A selection reaches the outer interval of the time on a side, the upper one for `true`. -/
def Reaches (up : Bool) (g : K ⟶ HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1))) : Prop :=
  bif up then select g (Fin.last (k + 0)) (Fin.last _) = 1
  else select g (Fin.last (k + 0)) 0 = 0

/-- A selection reaching an outer interval and missing an index of the time stays in it. -/
theorem Reaches.select_eq {up : Bool} {g : K ⟶ HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1))}
    (h : Reaches up g) (hi : ¬ Function.Surjective (g (Fin.last (k + 0))).toOrderHom)
    (x : Fin ((K (Fin.last (k + 0))).len + 1)) :
    select g (Fin.last (k + 0)) x = bif up then 1 else 0 := by
  obtain ⟨x₀, h₀⟩ : ∃ x₀, select g (Fin.last (k + 0)) x₀ = bif up then 1 else 0 := by
    cases up
    exacts [⟨_, h⟩, ⟨_, h⟩]
  by_contra hx
  refine hi fun y ↦ ?_
  have hy : (y : ℕ) < 2 :=
    lt_of_lt_of_eq y.isLt (congrArg (· + 1) (len_cellTop (Fin.last (k + 0))))
  have hne : (select g (Fin.last (k + 0)) x : ℕ) ≠ select g (Fin.last (k + 0)) x₀ :=
    fun e ↦ hx ((Fin.ext e).trans h₀)
  have h1 := (select g (Fin.last (k + 0)) x).isLt
  have h2 := (select g (Fin.last (k + 0)) x₀).isLt
  by_cases hy0 : (y : ℕ) = select g (Fin.last (k + 0)) x
  · exact ⟨x, Fin.ext hy0.symm⟩
  · exact ⟨x₀, Fin.ext (by
      change (select g (Fin.last (k + 0)) x₀ : ℕ) = y
      omega)⟩

/-- The configurations labelled in a space over the base plane. -/
abbrev sidePlanes (k : ℕ) (P : Type) [TopologicalSpace P] :
    C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)))) :=
  ContinuousMap.const _ (basePoint 0 k 0)

variable {P : Type} [TopologicalSpace P] (up : Bool)

/-- The labelled configuration without points, with the given intervals. -/
def emptyEnds {K : Fin (k + 0) → ℕ} (I : ∀ i, IntSimplex (K i) l) :
    LabelledSimplex (sidePlanes k P) K l where
  toPBordSimplex := (TangSimplex.empty 0 I).toPBordSimplex
  isSubmanifold _ _ h := h.elim
  label := ⟨fun q ↦ q.2.elim, continuous_of_const fun q ↦ q.2.elim⟩
  toSubmodule_label q := q.2.elim

open scoped Classical in
/-- What a selection leaves of the two ends: nothing unless it reaches the interval. -/
def endsFace (g : K ⟶ HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1))) (u : Directions k l)
    (c : C(ExtSimplex l × Bool, P)) :
    LabelledSimplex (sidePlanes k P) (fun i : Fin (k + 0) ↦ (K i.castSucc).len) l :=
  if Reaches up g then (endPair u c).reindex fun i : Fin (k + 0) ↦ select g i.castSucc
  else emptyEnds fun i : Fin (k + 0) ↦ (standardIntervals 1 l).reindex (select g i.castSucc)

/-- The points of what a selection leaves. -/
theorem mem_endsFace_M (g : K ⟶ HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1)))
    (u : Directions k l) (c : C(ExtSimplex l × Bool, P)) (x : Total 0 (k + 0) l) :
    x ∈ (endsFace up g u c).M ↔ Reaches up g ∧
      x.2 ∈ boxFamily (fun i : Fin (k + 0) ↦
        (standardIntervals 1 l).reindex (select g i.castSucc)) ∧
        ∃ b, x.2.1 = (u.endCurve b).toFun x.2.2 := by
  unfold endsFace
  split_ifs with h
  · simp only [h, true_and]
    refine ⟨fun ⟨⟨p, hp, e⟩, hb⟩ ↦ ⟨hb, ?_⟩, fun ⟨hb, b, e⟩ ↦
      ⟨⟨_, Directions.mem_ends.2 ⟨b, rfl⟩, e⟩, hb⟩⟩
    obtain ⟨b, rfl⟩ := Directions.mem_ends.1 hp
    exact ⟨b, e⟩
  · exact iff_of_false (fun h' ↦ h') fun h' ↦ h h'.1

/-- The intervals of what a selection leaves. -/
theorem endsFace_I (g : K ⟶ HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1)))
    (u : Directions k l) (c : C(ExtSimplex l × Bool, P)) :
    (endsFace up g u c).I =
      fun i : Fin (k + 0) ↦ (standardIntervals 1 l).reindex (select g i.castSucc) := by
  unfold endsFace
  split_ifs <;> rfl

/-- The label of a point of what a selection leaves, read by its side. -/
theorem endsFace_label (g : K ⟶ HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1)))
    (u : Directions k l) (c : C(ExtSimplex l × Bool, P))
    (q : Labels.points (endsFace up g u c).M) {b : Bool}
    (hb : (fun i ↦ q.1.1 (Sum.inr i)) = (u.endCurve b).toFun q.1.2) :
    (endsFace up g u c).label q = c (q.1.2, b) := by
  have hg : Reaches up g := ((mem_endsFace_M up g u c _).1 q.2).1
  have e : endsFace up g u c =
      (endPair u c).reindex fun i : Fin (k + 0) ↦ select g i.castSucc := if_pos hg
  obtain ⟨q, hq⟩ := q
  have hq' : q.1 ∈ fibre ((endPair (a := sidePlanes k P) u c).reindex
      fun i : Fin (k + 0) ↦ select g i.castSucc).M q.2 := e ▸ hq
  have : (endsFace up g u c).label ⟨q, hq⟩ =
      ((endPair (a := sidePlanes k P) u c).reindex
        fun i : Fin (k + 0) ↦ select g i.castSucc).label ⟨q, hq'⟩ := by
    have key : ∀ (σ : LabelledSimplex (sidePlanes k P) _ l) (_ : endsFace up g u c = σ)
        (h : q.1 ∈ fibre σ.M q.2),
        (endsFace up g u c).label ⟨q, hq⟩ = σ.label ⟨q, h⟩ := by
      rintro _ rfl _
      rfl
    exact key _ e hq'
  rw [this]
  exact congrArg c (Prod.ext rfl (endBool_eq u ⟨q, hq'.1⟩ hb))

/-- A selection that misses an index of a space direction leaves no end. -/
theorem not_mem_box_of_not_surjective
    (g : K ⟶ HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1))) (i : Fin (k + 0))
    (hi : ¬ Function.Surjective (g i.castSucc).toOrderHom) (u : Directions k l) (b : Bool)
    (s : ExtSimplex l) :
    ¬ (((u.endCurve b).toFun s, s) ∈ boxFamily fun j : Fin (k + 0) ↦
      (standardIntervals 1 l).reindex (select g j.castSucc)) := by
  intro hbox
  have hlen := len_cellTop i.castSucc
  have hconst : select g i.castSucc 0 = select g i.castSucc (Fin.last _) := by
    by_contra hne
    refine hi fun y ↦ ?_
    have hle : (select g i.castSucc 0 : ℕ) ≤ select g i.castSucc (Fin.last _) :=
      (select g i.castSucc).monotone (Fin.zero_le _)
    have h0 := (select g i.castSucc 0).isLt
    have h1 := (select g i.castSucc (Fin.last _)).isLt
    have hne' : (select g i.castSucc 0 : ℕ) ≠ select g i.castSucc (Fin.last _) :=
      fun e ↦ hne (Fin.ext e)
    have hy := y.isLt
    by_cases hy0 : (y : ℕ) = 0
    · exact ⟨0, Fin.ext (by change (select g i.castSucc 0 : ℕ) = y; omega)⟩
    · exact ⟨Fin.last _, Fin.ext (by
        change (select g i.castSucc (Fin.last _) : ℕ) = y; omega)⟩
  obtain ⟨h1, h2⟩ := hbox i
  dsimp only [IntSimplex.reindex] at h1 h2
  rw [← hconst] at h2
  exact not_mem_standardIntervals (select g i.castSucc 0) s (u.abs_endCurve b s i)
    ⟨h1.le, h2.le⟩

/-- What a selection leaves, over a map of vertices. -/
theorem endsFace_spatial (g : K ⟶ HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1)))
    (u : Directions k l) (c : C(ExtSimplex l × Bool, P)) (f : Fin (m + 1) → Fin (l + 1)) :
    (endsFace up g u c).spatial f = endsFace up g (u.spatial f)
      (c.comp ((ContinuousMap.mk (ExtSimplex.map f) (ExtSimplex.continuous_map f)).prodMap
        (ContinuousMap.id Bool))) := by
  unfold endsFace
  split_ifs with h
  · rw [LabelledSimplex.spatial_reindex, endPair_spatial]
  · exact LabelledSimplex.ext_label (PBordSimplex.ext rfl rfl) fun _ hq _ ↦ hq.elim

/-- What a selection in the boundary leaves, in a further selection. -/
theorem endsFace_reindex (g : K ⟶ HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1)))
    (hg : ∃ i, ¬ Function.Surjective (g i).toOrderHom) (a : K' ⟶ K) (u : Directions k l)
    (c : C(ExtSimplex l × Bool, P)) :
    (endsFace up g u c).reindex (fun i : Fin (k + 0) ↦ (a i.castSucc).toOrderHom) =
      endsFace up (a ≫ g) u c := by
  have hI : ((endsFace up g u c).reindex fun i : Fin (k + 0) ↦ (a i.castSucc).toOrderHom).I =
      (endsFace up (a ≫ g) u c).I := by
    rw [endsFace_I]
    change (fun i ↦ ((endsFace up g u c).I i).reindex (a i.castSucc).toOrderHom) = _
    rw [endsFace_I]
    rfl
  have hM : ((endsFace up g u c).reindex fun i : Fin (k + 0) ↦ (a i.castSucc).toOrderHom).M =
      (endsFace up (a ≫ g) u c).M := by
    ext x
    rw [mem_endsFace_M]
    change x ∈ (endsFace up g u c).M ∧ x.2 ∈ boxFamily _ ↔ _
    rw [mem_endsFace_M]
    rw [endsFace_I]
    constructor
    · rintro ⟨⟨ht, hb, b, e⟩, hb'⟩
      refine ⟨?_, hb', b, e⟩
      obtain ⟨i, hi⟩ := hg
      induction i using Fin.lastCases with
      | cast i => exact absurd (e ▸ hb) (not_mem_box_of_not_surjective g i hi u b x.2.2)
      | last =>
        cases up
        · exact Reaches.select_eq (up := false) ht hi _
        · exact Reaches.select_eq (up := true) ht hi _
    · rintro ⟨ht, hb, b, e⟩
      refine ⟨⟨?_, boxFamily_reindex_subset (fun i : Fin (k + 0) ↦
        (standardIntervals 1 l).reindex (select g i.castSucc))
        (fun i ↦ (a i.castSucc).toOrderHom) hb, b, e⟩, hb⟩
      cases up
      · exact le_antisymm (((select g _).monotone (Fin.zero_le _)).trans (Eq.le ht))
          (Fin.zero_le _)
      · exact le_antisymm (Fin.le_last _)
          ((Eq.ge ht).trans ((select g _).monotone (Fin.le_last _)))
  refine LabelledSimplex.ext_label (PBordSimplex.ext hI hM) fun q hq hq' ↦ ?_
  obtain ⟨-, -, b, e⟩ := (mem_endsFace_M _ _ _ _ _).1 hq'
  exact (endsFace_label up g u c ⟨q, hq.1⟩ e).trans
    (endsFace_label up (a ≫ g) u c ⟨q, hq'⟩ e).symm

/-- The parameters of a simplex of the standard simplex over a map of vertices. -/
theorem map_objEquiv_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (θ : (Δ[m] : SSet.{0}).obj L) (s : ExtSimplex L'.unop.len) :
    ExtSimplex.map (SSet.stdSimplex.objEquiv ((Δ[m] : SSet.{0}).map f θ)).toOrderHom s =
      ExtSimplex.map (SSet.stdSimplex.objEquiv θ).toOrderHom
        (ExtSimplex.map f.unop.toOrderHom s) :=
  ExtSimplex.map_comp f.unop.toOrderHom (SSet.stdSimplex.objEquiv θ).toOrderHom s

/-- The parameters of a simplex of the standard simplex in another one. -/
theorem map_objEquiv_app {m' : ℕ} {L : SimplexCategoryᵒᵖ} (f : ⦋m'⦌ ⟶ ⦋m⦌)
    (θ : (Δ[m'] : SSet.{0}).obj L) (s : ExtSimplex L.unop.len) :
    ExtSimplex.map (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map f).app L θ)).toOrderHom s =
      ExtSimplex.map f.toOrderHom (ExtSimplex.map (SSet.stdSimplex.objEquiv θ).toOrderHom s) :=
  ExtSimplex.map_comp (SSet.stdSimplex.objEquiv θ).toOrderHom f.toOrderHom s

/-- The colours of the ends over a simplex of the standard simplex: the parameter, and whether
the velocity at the end points up. -/
def paramSides {L : SimplexCategoryᵒᵖ} (θ : (Δ[m] : SSet.{0}).obj L) :
    C(ExtSimplex L.unop.len × Bool, ExtSimplex m × Bool) :=
  (ContinuousMap.mk (ExtSimplex.map (SSet.stdSimplex.objEquiv θ).toOrderHom)
    (ExtSimplex.continuous_map _)).prodMap ⟨(· == up), continuous_of_discreteTopology⟩

/-- **The boundary of the cell with a simplex of directions, as configurations coloured by the
parameters and the verticals at the ends, with intervals of time.** -/
def endsBoundary (u : Directions k m) :
    HigherCat.representableBoundary.{0} (HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1))) ⋙
        tensorRight Δ[m] ⟶ timedLabelled (sidePlanes k (ExtSimplex m × Bool)) where
  app K :=
    { app := fun L ↦ TypeCat.ofHom fun z ↦
        (endsFace up z.1.1.down (u.spatial (SSet.stdSimplex.objEquiv z.2).toOrderHom)
            (paramSides up z.2),
          (standardIntervals 1 L.unop.len).reindex (select z.1.1.down (Fin.last (k + 0))))
      naturality := fun L L' f ↦ by
        ext z : 3
        refine Prod.ext ?_ rfl
        refine Eq.trans ?_ (endsFace_spatial up z.1.1.down _ _ f.unop.toOrderHom).symm
        exact congrArg₂ (endsFace up _)
          (Directions.ext (DimensionZero.ExtCurve.ext (funext fun s ↦
            congrArg u.curve.toFun (map_objEquiv_map f z.2 s))))
          (ContinuousMap.ext fun p ↦ Prod.ext (map_objEquiv_map f z.2 p.1) rfl) }
  naturality K K' a := by
    ext L z : 4
    refine Prod.ext ?_ rfl
    exact (endsFace_reindex up z.1.1.down
      ((HigherCat.mem_representableBoundaryPresheaf_iff _).1 z.1.2) a.unop _ _).symm

/-- **Naturality in the simplex of parameters.** -/
theorem endsBoundary_natural {m' : ℕ} (f : ⦋m'⦌ ⟶ ⦋m⦌) (u : Directions k m) :
    endsBoundary up (u.spatial f.toOrderHom) ≫
        timedMap ((ContinuousMap.mk (ExtSimplex.map f.toOrderHom)
          (ExtSimplex.continuous_map _)).prodMap (ContinuousMap.id Bool)) (fun _ ↦ rfl) =
      Functor.whiskerLeft
          (HigherCat.representableBoundary.{0} (HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1))))
          (NatTrans.mk fun X ↦ X ◁ SSet.stdSimplex.map f) ≫ endsBoundary up u := by
  refine NatTrans.ext (funext fun K ↦ NatTrans.ext (funext fun L ↦
    ConcreteCategory.hom_ext _ _ fun z ↦ ?_))
  refine Prod.ext ?_ rfl
  refine LabelledSimplex.ext_label (PBordSimplex.ext ?_ ?_) fun q hq hq' ↦ ?_
  · exact (endsFace_I _ _ _ _).trans (endsFace_I _ _ _ _).symm
  · refine Set.ext fun x ↦
      (mem_endsFace_M _ _ _ _ _).trans (Iff.trans ?_ (mem_endsFace_M _ _ _ _ _).symm)
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun b ↦ ?_
    exact iff_of_eq (congrArg (x.2.1 = ·) (congrArg (u.endCurve b).toFun
      (map_objEquiv_app f z.2 x.2.2).symm))
  · obtain ⟨-, -, b, e⟩ := (mem_endsFace_M _ _ _ _ _).1 hq'
    refine (congrArg (ContinuousMap.prodMap _ _)
      (endsFace_label _ _ _ _ ⟨q, hq⟩ (b := b) ?_)).trans
        (Eq.trans ?_ (endsFace_label _ _ _ _ ⟨q, hq'⟩ e).symm)
    · exact e.trans (congrArg (u.endCurve b).toFun (map_objEquiv_app f z.2 q.2))
    · exact Prod.ext (map_objEquiv_app f z.2 q.2).symm rfl

/-- **The attaching map of the ends of extrema with given turns, as curves without horizontal
points.** -/
def attachEnds (B : C(ExtSimplex m, Turn 0 k)) (up : Bool) (u : Directions k m) :
    HigherCat.representableBoundary.{0} (HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1))) ⋙
        tensorRight Δ[m] ⟶ (Slices.regularSub 0 k 0).toDiagram :=
  endsBoundary up u ≫
    timedMap (endLabel.comp (B.prodMap (ContinuousMap.id Bool)))
      (fun _ ↦ rfl) ≫ suspTimed k 0

/-- The intervals of a value of the attaching map. -/
theorem attachEnds_I (B : C(ExtSimplex m, Turn 0 k)) (u : Directions k m)
    {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representableBoundary.{0}
      (HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1))) ⋙ tensorRight Δ[m]).obj K).obj L) :
    (((attachEnds B up u).app K).app L z).1.I =
      fun i ↦ (standardIntervals 1 L.unop.len).reindex (select z.1.1.down i) := by
  change IntSimplex.snocFamily (K := fun i ↦ (K.unop i).len) (endsFace up z.1.1.down _ _).I
    ((standardIntervals 1 L.unop.len).reindex (select z.1.1.down (Fin.last (k + 0)))) = _
  rw [endsFace_I]
  funext i
  induction i using Fin.lastCases <;> simp

/-- The planes of a product of a relabelled configuration are the paths of its new labels. -/
theorem framing_suspTimed {P : Type} [TopologicalSpace P]
    {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))}
    (c : C(P, Slices.SlicedLabel 0 k 0)) (hc : ∀ p, Slices.labelPlane 0 k 0 (c p) = a p)
    {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (y : ((timedLabelled a).obj K).obj L) (s : ExtSimplex L.unop.len)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0 + 1)))
    (hv : v ∈ fibre (((timedMap c hc ≫ suspTimed k 0).app K).app L y).1.M s)
    (hw : ContinuousLinearMap.adjoint (Slices.inclTime 0 (k + 0)).toContinuousLinearMap v ∈
      fibre y.1.M s) (t : unitInterval) :
    ((((timedMap c hc ≫ suspTimed k 0).app K).app L y).1.framing s).toFun ⟨v, hv⟩ t =
      (c (y.1.label ⟨(_, s), hw⟩)).1.2 t :=
  rfl

/-- **A family of curves is the value of the attaching map** when it has the selected standard
intervals, its points are those over the boxes on the two ends, if the selection reaches the
interval on the side, and its planes are those of the turning vectors at the ends. -/
theorem eq_attachEnds (B : C(ExtSimplex m, Turn 0 k)) (u : Directions k m)
    {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representableBoundary.{0}
      (HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1))) ⋙ tensorRight Δ[m]).obj K).obj L)
    (σ : TangSimplex 0 k (0 + 1) (fun i ↦ (K.unop i).len) L.unop.len)
    (hI : σ.I = fun i ↦ (standardIntervals 1 L.unop.len).reindex (select z.1.1.down i))
    (hM : ∀ x, x ∈ σ.M ↔ Reaches up z.1.1.down ∧ x.2 ∈ boxFamily σ.I ∧
      ∃ b, (fun i : Fin (k + 0) ↦ x.2.1 i.castSucc) = (u.endCurve b).toFun
        (ExtSimplex.map (SSet.stdSimplex.objEquiv z.2).toOrderHom x.2.2))
    (hF : ∀ s v (hv : v ∈ fibre σ.M s) b,
      (fun i : Fin (k + 0) ↦ v (Sum.inr i.castSucc)) = (u.endCurve b).toFun
          (ExtSimplex.map (SSet.stdSimplex.objEquiv z.2).toOrderHom s) → ∀ t,
        (σ.framing s).toFun ⟨v, hv⟩ t = normalPlane (endLine_ne_zero
          ((B (ExtSimplex.map (SSet.stdSimplex.objEquiv z.2).toOrderHom s), b == up), t))) :
    σ = (((attachEnds B up u).app K).app L z).1 := by
  have hIe : σ.I = (((attachEnds B up u).app K).app L z).1.I :=
    hI.trans (attachEnds_I up B u z).symm
  refine TangSimplex.ext_framing (PBordSimplex.ext hIe (Set.ext fun x ↦ ?_))
    fun s v hv hv' t ↦ ?_
  · rw [hM, hIe]
    change _ ↔ x.initBox ∈ (endsFace up z.1.1.down _ _).M ∧ x.2 ∈ boxFamily _
    rw [mem_endsFace_M]
    constructor
    · rintro ⟨ht, hb, b, e⟩
      refine ⟨⟨ht, ?_, b, e⟩, hb⟩
      have h := ((mem_boxFamily_snocFamily _ _ _).1 hb).1
      change _ ∈ boxFamily (endsFace up z.1.1.down _ _).I at h
      rw [endsFace_I] at h
      exact h
    · rintro ⟨⟨ht, -, b, e⟩, hb⟩
      exact ⟨ht, hb, b, e⟩
  · obtain ⟨-, -, b, e⟩ := (mem_endsFace_M _ _ _ _ _).1 hv'.1
    refine (hF s v hv b e t).trans ?_
    let F := endsFace up z.1.1.down (u.spatial (SSet.stdSimplex.objEquiv z.2).toOrderHom)
      (paramSides up z.2)
    have hw : Slices.dropTime v ∈ fibre F.M s := hv'.1
    have hw' : ContinuousLinearMap.adjoint (Slices.inclTime 0 (k + 0)).toContinuousLinearMap v ∈
        fibre F.M s := (Slices.adjoint_inclTime v).symm ▸ hw
    have key : F.label ⟨(_, s), hw'⟩ = paramSides up z.2 (s, b) :=
      endsFace_label up z.1.1.down (u.spatial (SSet.stdSimplex.objEquiv z.2).toOrderHom)
        (paramSides up z.2) ⟨(_, s), hw'⟩
        ((funext fun i ↦ congrArg (fun w ↦ w (Sum.inr i)) (Slices.adjoint_inclTime v)).trans e)
    refine (endLabel_path (B (ExtSimplex.map (SSet.stdSimplex.objEquiv z.2).toOrderHom s), b == up)
      t).symm.trans ?_
    refine (congrArg (fun c : ExtSimplex m × Bool ↦
      (endLabel ((B.prodMap (ContinuousMap.id Bool)) c)).1.2 t) key.symm).trans ?_
    let c : C(ExtSimplex m × Bool, Slices.SlicedLabel 0 k 0) :=
      endLabel.comp (B.prodMap (ContinuousMap.id Bool))
    have hc : ∀ p, Slices.labelPlane 0 k 0 (c p) = sidePlanes k (ExtSimplex m × Bool) p :=
      fun _ ↦ rfl
    have h := framing_suspTimed c hc (((endsBoundary up u).app K).app L z) s v hv' hw' t
    exact h.symm

end TangleGeneral.DimensionOne
