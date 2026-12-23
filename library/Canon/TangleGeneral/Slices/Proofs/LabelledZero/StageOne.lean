import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.TangleGeneral.DimensionZero.Proofs.StageOne
import Canon.TangleGeneral.DimensionZero.Proofs.Few
import Canon.TangleGeneral.Local.Proofs.Subdiagram
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.Coloured

/-!
# Coloured configurations with at most one point

The coloured configurations with at most one point are the empty ones with the top cell times
the space of coloured curves attached along its boundary.  The coloured curves have the homotopy
type of the colours, which sit at the origin.

## Main definitions

* `TangleGeneral.DimensionZero.colouredFewSub X d r`: at most `r` points.
* `TangleGeneral.DimensionZero.cellTimes X d`, `cellTimesMap X d`: the cell times the coloured
  curves, and the configurations of one point that it gives.
* `TangleGeneral.DimensionZero.cellColours X d`: the same at the origin.

## Main results

* `TangleGeneral.DimensionZero.isPushout_stageOne`: the attaching square.
* `TangleGeneral.DimensionZero.mem_preimage_cellTimesMap_iff`: its corner is the boundary.
* `TangleGeneral.DimensionZero.isWeakEquivalence_cellColours_app`: the origin suffices.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory InfinityCat
open HigherCat (cellIndex representable representableBoundaryPresheaf)
open Canon (TopologicalSimplex)
open Canon.TopologicalSimplex (affinePoint)

noncomputable section

namespace TangleGeneral.DimensionZero

variable (X : Type) [TopologicalSpace X] (d : ℕ)

/-- The coloured configurations with at most `r` points, small without their colours. -/
def colouredFewSub (r : ℕ) : Local.Sub (coloured X d) :=
  Local.Sub.preimage (colouredForget X d) (fewSub d r)

variable {X d}

/-- Membership among the configurations with at most one point. -/
theorem mem_colouredFewSub_one {K : (Fin d → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (σ : ((coloured X d).obj K).obj l) :
    (colouredFewSub X d 1).Mem σ ↔ (Coloured.points σ).card ≤ 1 :=
  (mem_fewSub_one _).trans (Iff.of_eq (congrArg (· ≤ 1) (Coloured.card_uncolour σ)))

/-- Membership among the configurations without points. -/
theorem mem_colouredFewSub_zero {K : (Fin d → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (σ : ((coloured X d).obj K).obj l) :
    (colouredFewSub X d 0).Mem σ ↔ Coloured.points σ = ∅ := by
  refine ⟨fun h => Finset.card_eq_zero.1 (Nat.le_zero.1 ?_), fun h => ?_⟩
  · exact (Coloured.card_uncolour σ).symm.trans_le h.2
  · have : (Coloured.uncolour σ).points.card = 0 :=
      (Coloured.card_uncolour σ).trans ((congrArg Finset.card h).trans Finset.card_empty)
    exact ⟨Labelled.isSmall_of_card_le_one (this.trans_le zero_le_one), this.le⟩

/-- No points are at most one point. -/
theorem colouredFewSub_zero_le : colouredFewSub X d 0 ≤ colouredFewSub X d 1 :=
  fun _ _ σ h => (mem_colouredFewSub_one σ).2
    (((congrArg Finset.card ((mem_colouredFewSub_zero σ).1 h)).trans Finset.card_empty).trans_le
      zero_le_one)

variable {q : ℕ} {K K' : Fin d → SimplexCategory}

/-- A single curve relabels to itself in the covering cell. -/
theorem Coloured.reindex_single (g : K' ⟶ K) (u : C(TopologicalSimplex q, X)) (c : Curve d q)
    (p : DeltaN.Cell K) (e : DeltaN.Cell K')
    (h : DeltaN.cutCell (X := DeltaN.of.{0} K') (Y := DeltaN.of K) g p = some e) :
    (Coloured.single u c p).reindex g = Coloured.single u c e := by
  refine Coloured.ext (Finset.ext fun b => ?_)
  rw [Coloured.mem_reindex]
  simp only [Coloured.single, Finset.mem_singleton]
  constructor
  · rintro ⟨p', hp', he⟩
    obtain ⟨hu, hc, hp⟩ : b.1 = u ∧ b.2.1 = c ∧ p' = p :=
      ⟨congrArg Prod.fst hp', congrArg (fun z => z.2.1) hp', congrArg (fun z => z.2.2) hp'⟩
    subst hp
    exact Prod.ext hu (Prod.ext hc (Option.some.inj (he.symm.trans h)))
  · rintro rfl
    exact ⟨p, rfl, h⟩

/-- A single curve is dropped by a relabelling that does not cover its cell. -/
theorem Coloured.reindex_single_of_none (g : K' ⟶ K) (u : C(TopologicalSimplex q, X))
    (c : Curve d q) (p : DeltaN.Cell K)
    (h : DeltaN.cutCell (X := DeltaN.of.{0} K') (Y := DeltaN.of K) g p = none) :
    ((Coloured.single u c p).reindex g).points = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun b hb => ?_
  obtain ⟨p', hp', he⟩ := Coloured.mem_reindex.1 hb
  simp only [Coloured.single, Finset.mem_singleton] at hp'
  obtain rfl : p' = p := congrArg (fun z => z.2.2) hp'
  exact absurd (h.symm.trans he) (by simp)

/-- The top cell has length one in every direction. -/
theorem cellIndex_len_self (d : ℕ) : ∀ i, (cellIndex d d i).len = 1 := fun i => by
  simp [cellIndex]

variable (X d)

/-- The space of colours. -/
abbrev colourSpace : SSet.{0} := TopCat.toSSet.obj (TopCat.of X)

/-- The colour on the standard simplex of a simplex of colours. -/
abbrev colourOf {L : SimplexCategoryᵒᵖ} (u : (colourSpace X).obj L) :
    C(TopologicalSimplex L.unop.len, X) :=
  (TopCat.of X).toSSetObjEquiv L u

variable {X}

/-- Colours pull back along the affine maps of the vertex maps. -/
theorem colourOf_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (u : (colourSpace X).obj L) :
    colourOf X ((colourSpace X).map f u) =
      colourPull (fun k => stdSimplex.vertex (f.unop.toOrderHom k)) (colourOf X u) := by
  refine ContinuousMap.ext fun z => ?_
  refine (HigherCat.toSSet_map_apply _ f u z).trans (congrArg (colourOf X u) (Subtype.ext ?_))
  funext j
  simp [stdSimplex.map, FunOnFinite.linearMap_apply_apply, affinePoint, Finset.sum_apply,
    Finset.sum_filter, Pi.single_apply, eq_comm]
  rfl

variable (X)

/-- The top cell times the coloured curves. -/
abbrev cellTimes : Local.Diagram d :=
  representable.{0} (cellIndex d d) ⋙ tensorRight (curveSpace d ⊗ colourSpace X)

/-- A multi-simplex of the top cell, a curve and a colour give the configuration of the curve
with its colour in the cell where the multi-simplex cuts. -/
def cellTimesMap : cellTimes X d ⟶ coloured X d where
  app K :=
    { app := fun L => TypeCat.ofHom fun z =>
        (Coloured.single (colourOf X z.2.2) z.2.1 (oneCell (cellIndex_len_self d))).reindex
          (ULift.down z.1)
      naturality := fun L L' f => by
        ext z : 3
        refine Eq.trans ?_ (Coloured.pull_reindex _ _ _).symm
        refine congrArg (Coloured.reindex _) (Coloured.ext ?_)
        simp only [Coloured.pull, Coloured.single, Finset.image_singleton]
        exact congrArg (fun u => ({(u, _)} : Finset _)) (colourOf_map f z.2.2) }
  naturality K K' g := by
    ext L z : 4
    exact Coloured.reindex_comp (ULift.down z.1) g.unop _

variable {X d}

/-- The configurations of the cell have at most one point. -/
theorem mem_cellTimesMap {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((cellTimes X d).obj K).obj L) :
    (colouredFewSub X d 1).Mem (((cellTimesMap X d).app K).app L z) := by
  refine (mem_colouredFewSub_one _).2 ?_
  cases hc : DeltaN.cutCell (X := DeltaN.of.{0} K.unop) (Y := DeltaN.of (cellIndex d d))
      (ULift.down z.1) (oneCell (cellIndex_len_self d)) with
  | none =>
    exact ((congrArg Finset.card (Coloured.reindex_single_of_none _ _ _ _ hc)).trans
      Finset.card_empty).trans_le zero_le_one
  | some e =>
    exact ((congrArg (fun σ => (Coloured.points σ).card)
      (Coloured.reindex_single _ _ _ _ e hc)).trans (Finset.card_singleton _)).le

/-- The part of the cell that gives no point is where the only cell is not covered. -/
theorem mem_preimage_cellTimesMap_iff {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((cellTimes X d).obj K).obj L) :
    (Local.Sub.preimage (cellTimesMap X d) (colouredFewSub X d 0)).Mem z ↔
      DeltaN.cutCell (X := DeltaN.of.{0} K.unop) (Y := DeltaN.of (cellIndex d d)) (ULift.down z.1)
        (oneCell (cellIndex_len_self d)) = none := by
  refine (mem_colouredFewSub_zero _).trans ⟨fun h => ?_, fun h =>
    Coloured.reindex_single_of_none _ _ _ _ h⟩
  by_contra hne
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hne
  have hs := Coloured.reindex_single (ULift.down z.1) (colourOf X z.2.2) z.2.1 _ e he
  exact Finset.singleton_ne_empty _ ((congrArg Coloured.points hs).symm.trans h)

/-- The part of the cell that gives no point is its boundary. -/
theorem mem_preimage_cellTimesMap_iff_boundary {K : (Fin d → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (f : ULift.{0} (K.unop ⟶ cellIndex d d))
    (w : (curveSpace d ⊗ colourSpace X).obj L) :
    (Local.Sub.preimage (cellTimesMap X d) (colouredFewSub X d 0)).Mem (K := K) (l := L)
        (f, w) ↔ f ∈ (representableBoundaryPresheaf.{0} (cellIndex d d)).obj K :=
  by
  refine (mem_preimage_cellTimesMap_iff _).trans ?_
  rw [HigherCat.mem_representableBoundaryPresheaf_iff, Option.eq_none_iff_forall_ne_some,
    ← not_forall, ← exists_cutCell_oneCell_iff (ha := cellIndex_len_self d), not_exists]

/-- **The configurations with at most one point are the empty ones with the cell times the
coloured curves attached along its boundary.** -/
theorem isPushout_stageOne :
    IsPushout
      (Local.Sub.lift ((Local.Sub.preimage (cellTimesMap X d) (colouredFewSub X d 0)).ι ≫
        cellTimesMap X d) (colouredFewSub X d 0) fun z => z.2)
      (Local.Sub.preimage (cellTimesMap X d) (colouredFewSub X d 0)).ι
      (Local.Sub.homOfLE colouredFewSub_zero_le)
      (Local.Sub.lift (cellTimesMap X d) (colouredFewSub X d 1) mem_cellTimesMap) := by
  refine Local.Sub.isPushout_attach _ colouredFewSub_zero_le mem_cellTimesMap ?_ ?_
  · intro K L σ hσ
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ((mem_colouredFewSub_one σ).1 hσ) with h | h
    · exact Or.inl ((mem_colouredFewSub_zero σ).2 (Finset.card_eq_zero.1 h))
    · obtain ⟨⟨u, c, e⟩, he⟩ := Finset.card_eq_one.1 h
      obtain ⟨f, hf, -⟩ := existsUnique_cutCell_oneCell (cellIndex_len_self d) e
      refine Or.inr ⟨(ULift.up f, (c, ((TopCat.of X).toSSetObjEquiv L).symm u)), ?_⟩
      refine (Coloured.reindex_single _ _ _ _ e hf).trans (Coloured.ext ?_)
      simp only [Coloured.single, colourOf, Equiv.apply_symm_apply, he]
  · intro K L z z' hz hz' heq
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1
      fun h => hz ((mem_preimage_cellTimesMap_iff z).2 h)
    obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.1
      fun h => hz' ((mem_preimage_cellTimesMap_iff z').2 h)
    have h := ((Coloured.reindex_single _ _ _ _ e he).symm.trans heq).trans
      (Coloured.reindex_single _ _ _ _ e' he')
    have h' := Finset.singleton_injective (congrArg Coloured.points h)
    refine Prod.ext (ULift.ext _ _ ?_) (Prod.ext (congrArg (fun b => b.2.1) h')
      (((TopCat.of X).toSSetObjEquiv L).injective (congrArg Prod.fst h')))
    obtain rfl : e = e' := congrArg (fun b => b.2.2) h'
    exact (existsUnique_cutCell_oneCell (cellIndex_len_self d) e).unique he he'

variable (X d)

/-- The top cell times the colours, at the origin of the curves. -/
def cellColours : representable.{0} (cellIndex d d) ⋙ tensorRight (colourSpace X) ⟶ cellTimes X d :=
  Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (originLift d (colourSpace X)))

/-- The origin suffices: the cell times the colours is levelwise the cell times the coloured
curves. -/
theorem isWeakEquivalence_cellColours_app (K : (Fin d → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((cellColours X d).app K) :=
  (isWeakEquivalence_originLift d (colourSpace X)).tensor_left _

end TangleGeneral.DimensionZero
