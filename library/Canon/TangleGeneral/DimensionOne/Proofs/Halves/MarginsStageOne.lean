import Canon.TangleGeneral.DimensionOne.Proofs.Halves.MarginsEquivalence
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.LabelFamily
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.StageOneLocal

/-!
# One point with radius one half suffices among configurations with margins

The point at the origin with standard intervals, any colour and radius one half has margins.  The
empty tangles with the families of these points attached along the boundary of the cell include
locally in the configurations with margins, as one coloured point does in coloured configurations.

## Main definitions

* `TangleGeneral.DimensionOne.marginEmpty a`: the empty tangles among them.
* `TangleGeneral.DimensionOne.marginCell a`: the families of standard points.

## Main results

* `TangleGeneral.DimensionOne.isLocal_marginStageOne`: they suffice.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat
  Limits HigherBord HigherTangle HigherCat
open TangleGeneral.DimensionZero
open TangleGeneral.Labels (LabelledSimplex emptyLabelled pointFamilyMap pointFamilyBase)
open TangleGeneral.Local (Sub IsLocal isLocal_of_levelwise)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {X : Type} [TopologicalSpace X] {k : ℕ}
  (a : C(X, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)))))

/-- A colour with the standard radius. -/
def standardColour (X : Type) [TopologicalSpace X] : C(X, X × ℝ) :=
  (ContinuousMap.id X).prodMk (ContinuousMap.const X (1 / 2))

/-- Every label of dimension zero lies over the base plane. -/
theorem withRadius_standardColour (z : X) :
    withRadius a (standardColour X z) = basePoint 0 k 0 :=
  (subsingleton_normalPlanes k).elim _ _

/-- The standard points have margins. -/
theorem hasMargins_pointFamily (K : Fin (k + 0) → SimplexCategory) {l : ℕ}
    (u : C(ExtSimplex l, X)) :
    HasMargins (fun i ↦ standardIntervals (K i).len l)
      (toColouredSpread (LabelledSimplex.pointFamily (withRadius a) ((standardColour X).comp u)
        (fun _ ↦ withRadius_standardColour a _) (fun i ↦ (K i).len))) := by
  set σ : LabelledSimplex (withRadius a) (fun i ↦ (K i).len) l :=
    LabelledSimplex.pointFamily (withRadius a) ((standardColour X).comp u)
      (fun _ ↦ withRadius_standardColour a _) (fun i ↦ (K i).len)
  have hcur : ∀ x ∈ (toColouredSpread σ).points, ∀ s,
      x.2.1.toFun s = 0 ∧ (x.1 s).2 = 1 / 2 := fun x hx s ↦ by
    have hc : x.2.1 ∈ sections (underTang σ) :=
      (mem_toSpread.1 (uncolour_toColouredSpread σ ▸
        ColouredSpread.mem_uncolour.2 ⟨x.1, hx⟩)).fst
    refine ⟨funext fun i ↦ (mem_sections.1 hc s).2.1 i, ?_⟩
    rw [colour_eq_label (b := x.2) hx s ⟨curvePoint x.2.1 s, mem_sections.1 hc s⟩ rfl]
    rfl
  have hsm : ∀ x ∈ (toColouredSpread σ).points, (fun s ↦ (x.1 s).2) = fun _ ↦ (1 / 2 : ℝ) :=
    fun x hx ↦ funext fun s ↦ (hcur x hx s).2
  refine ⟨fun x hx ↦ ?_, fun x hx s ↦ ?_, fun x hx s ↦ ?_, fun x hx s i j ↦ ?_,
    fun x hx y hy hne s ↦ absurd ((toColouredSpread σ).eq_of_toFun_eq x hx y hy s
      ((hcur x hx s).1.trans (hcur y hy s).1.symm)) hne⟩
  · rw [hsm x hx]
    exact ExtSimplex.isSmooth_const _
  · rw [(hcur x hx s).2]
    exact one_half_pos
  · rw [(hcur x hx s).2]
  · rw [(hcur x hx s).1, (hcur x hx s).2]
    simp only [standardIntervals, Pi.zero_apply, zero_sub, abs_neg]
    rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
    · rw [h]
      norm_num
    · have : (1 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
      exact ⟨lt_of_lt_of_le (by linarith) (le_abs_self _),
        lt_of_lt_of_le (by linarith) (le_abs_self _)⟩

/-- The empty tangles have margins. -/
theorem mem_marginSub_empty {K : (Fin (k + 0) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (I : ((IntN (k + 0)).obj K).obj L) :
    (marginSub a).Mem (((emptyLabelled (withRadius a)).app K).app L I) := by
  let σ : LabelledSimplex (withRadius a) (fun i ↦ (K.unop i).len) L.unop.len :=
    LabelledSimplex.empty (withRadius a) I
  have hno : ∀ x ∈ (toColouredSpread σ).points, False := fun x hx ↦ by
    have hc : x.2.1 ∈ sections (underTang σ) :=
      (mem_toSpread.1 (uncolour_toColouredSpread σ ▸
        ColouredSpread.mem_uncolour.2 ⟨x.1, hx⟩)).fst
    exact mem_sections.1 hc (ExtSimplex.vertex 0)
  exact ⟨fun x hx ↦ (hno x hx).elim, fun x hx ↦ (hno x hx).elim, fun x hx ↦ (hno x hx).elim,
    fun x hx ↦ (hno x hx).elim, fun x hx ↦ (hno x hx).elim⟩

/-- **The empty tangles among the configurations with margins.** -/
def marginEmpty : IntN (k + 0) ⟶ (marginSub a).toDiagram :=
  Sub.lift (emptyLabelled (withRadius a)) _ fun I ↦ mem_marginSub_empty a I

/-- **The families of standard points.** -/
def marginCell :
    representable.{0} (cellIndex (k + 0) k) ⋙
        tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop X) ⟶ (marginSub a).toDiagram :=
  Sub.lift (pointFamilyMap (withRadius a) (standardColour X) (withRadius_standardColour a)) _
    fun z ↦ (hasMargins_pointFamily a (cellIndex (k + 0) k) z.2).reindex (ULift.down z.1)

/-- The standard points are empty on the boundary of the cell. -/
theorem boundary_marginCell :
    pointFamilyBase _ ≫ marginEmpty a =
      Functor.whiskerRight (representableBoundaryι.{0} (cellIndex (k + 0) k))
        (tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop X)) ≫ marginCell a := by
  rw [← cancel_mono (marginSub a).ι]
  exact (Labels.cellBoundary_pointFamilyMap (withRadius a) (standardColour X)
    (withRadius_standardColour a)).symm

/-- Read in coloured configurations the standard points are the points with all colours. -/
theorem marginCell_toColoured :
    marginCell a ≫ marginForget a ≫ toColoured a =
      Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (extSing.toSing X)) ≫
        colouredPointMap X (k + 0) := by
  rw [← pointFamilyMap_toColoured a, ← Category.assoc]
  refine congrArg (· ≫ toColoured a) ?_
  ext K L : 3
  refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  exact LabelledSimplex.ext_label
    (σ := ((marginCell a ≫ marginForget a).app K).app L z)
    (τ := ((pointFamilyMap a (ContinuousMap.id X) (apply_eq_basePoint a)).app K).app L z) rfl
    fun _ _ _ ↦ rfl

/-- Read in coloured configurations the empty tangles are the empty configurations. -/
theorem marginEmpty_toColoured :
    marginEmpty a ≫ marginForget a ≫ toColoured a =
      toPointDiagram _ ≫ emptyColoured X (k + 0) := by
  have h : marginEmpty a ≫ marginForget a = emptyLabelled a :=
    Labels.emptyLabelled_map (a := withRadius a) (a' := a) ContinuousMap.fst fun _ ↦ rfl
  rw [← Category.assoc, h]
  exact NatTrans.ext (funext fun K ↦ NatTrans.ext (funext fun L ↦
    ConcreteCategory.hom_ext _ _ fun I ↦ toColoured_empty K L I))

/-- **The empty tangles with the standard points suffice among configurations with margins.** -/
theorem isLocal_marginStageOne :
    IsLocal (pushout.desc (marginEmpty a) (marginCell a) (boundary_marginCell a)) := by
  let Q := ContinuousMap.yonedaPresheaf extSimplexTop X
  have := Local.mono_whiskerRight (representableBoundaryι.{0} (cellIndex (k + 0) k)) Q
  have := Local.mono_whiskerRight (representableBoundaryι.{0} (cellIndex (k + 0) (k + 0)))
    (colourSpace X)
  let p := Functor.whiskerLeft (representableBoundary.{0} (cellIndex (k + 0) k))
    ((tensoringRight SSet.{0}).map (extSing.toSing X))
  let r := Functor.whiskerLeft (representable.{0} (cellIndex (k + 0) k))
    ((tensoringRight SSet.{0}).map (extSing.toSing X))
  have wb : Functor.whiskerRight (representableBoundaryι.{0} (cellIndex (k + 0) k))
      (tensorRight Q) ≫ r = p ≫ Functor.whiskerRight
        (representableBoundaryι.{0} (cellIndex (k + 0) (k + 0))) (tensorRight (colourSpace X)) := by
    ext m : 2
    exact (whisker_exchange ((representableBoundaryι.{0} (cellIndex (k + 0) (k + 0))).app m)
      (extSing.toSing X)).symm
  have wa : pointFamilyBase Q ≫ toPointDiagram _ = p ≫ toPointDiagram _ :=
    toPointDiagram_unique _ _ _
  let s := pushout.map (pointFamilyBase Q) (Functor.whiskerRight
    (representableBoundaryι.{0} (cellIndex (k + 0) k)) (tensorRight Q)) _ _
    (toPointDiagram _) r p wa wb
  have hs : IsLocal s :=
    IsLocal.pushout_map (IsPushout.of_hasPushout _ _) (IsPushout.of_hasPushout _ _)
      (p := p) (q := toPointDiagram _) (r := r) wa wb (pushout.inl_desc _ _ _)
      (pushout.inr_desc _ _ _)
      (isLocal_of_levelwise fun K ↦ (Bridge.isWeakEquivalence_iff _).2
        ((CobordismLow.isWeakEquivalence_toSing X).tensor_left _))
      (isLocal_of_levelwise fun K ↦ (Bridge.isWeakEquivalence_iff _).2
        (IntN.isWeakEquivalence_toUnit (k + 0) K))
      (isLocal_of_levelwise fun K ↦ (Bridge.isWeakEquivalence_iff _).2
        ((CobordismLow.isWeakEquivalence_toSing X).tensor_left _))
  refine IsLocal.of_comp_right (β := marginForget a ≫ toColoured a)
    (isLocal_of_levelwise fun K ↦ (Bridge.isWeakEquivalence_iff _).2
      ((isWeakEquivalence_marginForget_app K).comp (isWeakEquivalence_toColoured_app a K))) ?_
  convert hs.comp (isLocal_stageOne X (k + 0)) using 1
  apply pushout.hom_ext
  · rw [← Category.assoc, pushout.inl_desc, marginEmpty_toColoured, ← Category.assoc,
      pushout.inl_desc, Category.assoc, pushout.inl_desc]
  · rw [← Category.assoc, pushout.inr_desc, marginCell_toColoured, ← Category.assoc,
      pushout.inr_desc, Category.assoc, pushout.inr_desc]
    rfl

end TangleGeneral.DimensionOne
