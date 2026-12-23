import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.MarginsStageOne
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Source
import Canon.TangleGeneral.Local.Proofs.AttachRange
import Canon.TangleGeneral.Local.Proofs.LastEdge

/-!
# Strands alone and points at the origin among the configurations of the halves

For discrete colours the configurations with margins which are empty or one standard point form a
local subdiagram.  The strands alone are the configurations coloured by the two ends, so they
with the standard points of all colours form a local subdiagram of the configurations of the
halves.

## Main definitions

* `TangleGeneral.DimensionOne.marginMap a b f`: changing the colours.
* `TangleGeneral.DimensionOne.standardSub a`: empty or one standard point.
* `TangleGeneral.DimensionOne.strandsAlone k`: the strands alone.

## Main results

* `TangleGeneral.DimensionOne.isLocal_standardSub_ι`: standard points suffice.
* `TangleGeneral.DimensionOne.isLocal_standard_union_strands_ι`: and so do they with the strands.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat Limits HigherBord
  HigherTangle HigherCat
open TangleGeneral.DimensionZero
open TangleGeneral.Labels (LabelledSimplex emptyLabelled pointFamilyBase)
open TangleGeneral.Local (Sub IsLocal isLocal_of_isIso Diagram)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}
  (a : C(X, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)))))
  (b : C(Y, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)))))

variable (X k) in
/-- The cell with colours. -/
abbrev cellColoured : Diagram (k + 0) :=
  representable.{0} (cellIndex (k + 0) k) ⋙
    tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop X)

/-- Changed colours with the same radii keep the margins. -/
theorem HasMargins.recolour {d l : ℕ} {K : Fin d → SimplexCategory}
    {I : ∀ i, IntSimplex (K i).len l} {τ : ColouredSpread (X × ℝ) K l} (h : HasMargins I τ)
    {F : C(ExtSimplex l, X × ℝ) × (ExtCurve d l × DeltaN.Cell K) → C(ExtSimplex l, Y × ℝ)}
    (hF : ∀ x s, (F x s).2 = (x.1 s).2) : HasMargins I (DimensionOne.recolour τ F) := by
  refine ⟨fun z hz ↦ ?_, fun z hz s ↦ ?_, fun z hz s ↦ ?_, fun z hz s i j ↦ ?_,
    fun z hz w hw hne s ↦ ?_⟩ <;> obtain ⟨x, hx, rfl⟩ := mem_recolour.1 hz
  · simpa only [hF] using h.smooth x hx
  · simpa only [hF] using h.pos x hx s
  · simpa only [hF] using h.le_half x hx s
  · simpa only [hF] using h.lt_wall x hx s i j
  · obtain ⟨y, hy, rfl⟩ := mem_recolour.1 hw
    simpa only [hF] using h.add_lt x hx y hy (fun e ↦ hne (by rw [e])) s

/-- Changing the colours keeps the planes. -/
theorem withRadius_prodMap (f : C(X, Y)) (z : X × ℝ) :
    withRadius b (f.prodMap (ContinuousMap.id ℝ) z) = withRadius a z :=
  (subsingleton_normalPlanes k).elim _ _

/-- **Changing the colours of configurations with margins.** -/
def marginMap (f : C(X, Y)) : (marginSub a).toDiagram ⟶ (marginSub b).toDiagram :=
  Sub.lift ((marginSub a).ι ≫ Labels.Labelled.map (a := withRadius a) (a' := withRadius b)
      (f.prodMap (ContinuousMap.id ℝ)) (withRadius_prodMap a b f)) _ fun {_ _} z ↦ by
    change HasMargins _ (toColouredSpread _)
    exact toColouredSpread_map (f.prodMap (ContinuousMap.id ℝ)) (withRadius_prodMap a b f) z.1 ▸
      z.2.recolour fun _ _ ↦ rfl

variable {a b}

/-- Changing the colours by an injective map is injective. -/
theorem marginMap_injective {f : C(X, Y)} (hf : Function.Injective f)
    {K : (Fin (k + 0) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ} :
    Function.Injective (((marginMap a b f).app K).app L) := fun z z' e ↦ by
  have e₁ := congrArg Subtype.val e
  have e₂ : z.1.toPBordSimplex = z'.1.toPBordSimplex := congrArg (·.toPBordSimplex) e₁
  refine Subtype.ext (LabelledSimplex.ext_label e₂ fun q hq hq' ↦ ?_)
  have key : ∀ {σ τ : LabelledSimplex (withRadius b) (fun i ↦ (K.unop i).len) L.unop.len}
      (_ : σ = τ) (hq : q.1 ∈ fibre σ.M q.2) (hq' : q.1 ∈ fibre τ.M q.2),
      σ.label ⟨q, hq⟩ = τ.label ⟨q, hq'⟩ := by
    rintro _ _ rfl _ _
    rfl
  exact (hf.prodMap Function.injective_id) (key e₁ hq hq')

/-- A colour change by a left inverse undoes one. -/
theorem marginMap_marginMap {f : C(X, Y)} {g : C(Y, X)} (h : Function.LeftInverse g f)
    {K : (Fin (k + 0) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((marginSub a).toDiagram.obj K).obj L) :
    ((marginMap b a g).app K).app L (((marginMap a b f).app K).app L z) = z :=
  Subtype.ext (LabelledSimplex.ext_label rfl fun q hq _ ↦ Prod.ext (h (z.1.label ⟨q, hq⟩).1) rfl)

/-- Changing colours keeps the empty tangles. -/
theorem marginEmpty_marginMap (f : C(X, Y)) :
    marginEmpty a ≫ marginMap a b f = marginEmpty b := by
  rw [← cancel_mono (marginSub b).ι]
  exact Labels.emptyLabelled_map (f.prodMap (ContinuousMap.id ℝ)) (withRadius_prodMap a b f)

/-- Changing colours keeps the standard points. -/
theorem marginMap_marginCell (f : C(X, Y)) {K : (Fin (k + 0) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (g : ULift.{0} (K.unop ⟶ cellIndex (k + 0) k))
    (u : C(ExtSimplex L.unop.len, X)) :
    ((marginMap a b f).app K).app L (((marginCell a).app K).app L (g, u)) =
      ((marginCell b).app K).app L (g, f.comp u) :=
  Subtype.ext (LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl)

/-! ### Empty or one standard point -/

variable (a)

/-- The empty tangles. -/
def noPointSub : Sub (marginSub a).toDiagram :=
  Sub.range (marginEmpty a)

/-- **The configurations which are empty or one standard point.** -/
def standardSub : Sub (marginSub a).toDiagram :=
  Sub.union (noPointSub a) (Sub.range (marginCell a))

/-- The standard points are standard configurations. -/
theorem mem_standardSub_marginCell {K : (Fin (k + 0) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (z : ((cellColoured X k).obj K).obj L) :
    (standardSub a).Mem (((marginCell a).app K).app L z) :=
  Or.inr (Sub.mem_range _ z)

/-- The empty tangles are injective in their intervals. -/
theorem marginEmpty_injective {K : (Fin (k + 0) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ} :
    Function.Injective (((marginEmpty a).app K).app L) := fun _ _ e ↦
  congrArg (fun σ ↦ σ.1.toPBordSimplex.I) e

variable {a}

/-- The point with all colours is no point exactly on the boundary of the cell. -/
theorem points_colouredPointMap_eq_empty_iff {d : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (q : ((representable.{0} (cellIndex d d) ⋙ tensorRight (colourSpace X)).obj K).obj L) :
    Coloured.points (((colouredPointMap X d).app K).app L q) = ∅ ↔
      q.1 ∈ (representableBoundaryPresheaf.{0} (cellIndex d d)).obj K :=
  by
  refine (mem_colouredFewSub_zero _).symm.trans ?_
  obtain ⟨g, u⟩ := q
  exact mem_preimage_cellTimesMap_iff_boundary (X := X) g _

/-- Read in coloured configurations a standard point is the point with its colour. -/
theorem toColoured_marginCell {K : (Fin (k + 0) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((cellColoured X k).obj K).obj L) :
    (((marginForget a) ≫ toColoured a).app K).app L (((marginCell a).app K).app L z) =
      ((colouredPointMap X (k + 0)).app K).app L (z.1, (extSing.toSing X).app L z.2) :=
  by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (marginCell_toColoured a) K) L) z
  rw [NatTrans.comp_app, NatTrans.comp_app_apply] at h
  exact h

/-- Read in coloured configurations the empty tangles have no point. -/
theorem points_toColoured_marginEmpty {K : (Fin (k + 0) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (I : ((IntN (k + 0)).obj K).obj L) :
    Coloured.points ((((marginForget a) ≫ toColoured a).app K).app L
      (((marginEmpty a).app K).app L I)) = ∅ := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (marginEmpty_toColoured a) K) L) I
  rw [NatTrans.comp_app, NatTrans.comp_app_apply] at h
  rw [h]
  rfl

/-- On the boundary of the cell the standard points are empty. -/
theorem mem_noPointSub_boundary {K : (Fin (k + 0) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (x : ((representableBoundary.{0} (cellIndex (k + 0) k) ⋙
      tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop X)).obj K).obj L) :
    (noPointSub a).Mem (((Functor.whiskerRight
        (representableBoundaryι.{0} (cellIndex (k + 0) k))
        (tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop X)) ≫ marginCell a).app K).app
      L x) := by
  rw [← boundary_marginCell, NatTrans.comp_app, NatTrans.comp_app_apply]
  exact Sub.mem_range _ _

/-- A standard point is empty exactly on the boundary of the cell. -/
theorem mem_noPointSub_marginCell_iff {K : (Fin (k + 0) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (z : ((cellColoured X k).obj K).obj L) :
    (noPointSub a).Mem (((marginCell a).app K).app L z) ↔
      z.1 ∈ (representableBoundaryPresheaf.{0} (cellIndex (k + 0) k)).obj K := by
  constructor
  · rintro ⟨I, hI⟩
    have h := points_toColoured_marginEmpty (a := a) I
    rw [hI, toColoured_marginCell] at h
    exact (points_colouredPointMap_eq_empty_iff _).1 h
  · intro hg
    let w : ((representableBoundary.{0} (cellIndex (k + 0) k) ⋙
        tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop X)).obj K).obj L :=
      (⟨z.1, hg⟩, z.2)
    have h := mem_noPointSub_boundary (a := a) w
    rw [NatTrans.comp_app, NatTrans.comp_app_apply] at h
    exact h

/-- Off the boundary a standard point determines its selection and a locally constant colour. -/
theorem marginCell_injective [DiscreteTopology X] {K : (Fin (k + 0) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} {z z' : ((cellColoured X k).obj K).obj L}
    (hz : ¬ (noPointSub a).Mem (((marginCell a).app K).app L z))
    (hz' : ¬ (noPointSub a).Mem (((marginCell a).app K).app L z'))
    (h : ((marginCell a).app K).app L z = ((marginCell a).app K).app L z') : z = z' := by
  rw [mem_noPointSub_marginCell_iff] at hz hz'
  have h₁ := (toColoured_marginCell (a := a) z).symm.trans
    ((congrArg ((((marginForget a) ≫ toColoured a).app K).app L) h).trans
      (toColoured_marginCell (a := a) z'))
  let o := oneCell (cellIndex_len_self (k + 0))
  have cut : ∀ f : ULift.{0} (K.unop ⟶ cellIndex (k + 0) k),
      f ∉ (representableBoundaryPresheaf.{0} (cellIndex (k + 0) k)).obj K →
      ∃ e, DeltaN.cutCell (X := DeltaN.of.{0} K.unop)
        (Y := DeltaN.of (cellIndex (k + 0) (k + 0))) (ULift.down f) o = some e := fun f hf ↦ by
    refine (exists_cutCell_oneCell_iff _).2 fun i ↦ ?_
    by_contra hi
    exact hf ((mem_representableBoundaryPresheaf_iff f).2 ⟨i, hi⟩)
  obtain ⟨e, he⟩ := cut z.1 hz
  obtain ⟨e', he'⟩ := cut z'.1 hz'
  have h₂ := ((Coloured.reindex_single _ _ _ _ e he).symm.trans h₁).trans
    (Coloured.reindex_single _ _ _ _ e' he')
  have h₃ := Finset.singleton_injective (congrArg Coloured.points h₂)
  obtain rfl : e = e' := congrArg (fun c ↦ c.2.2) h₃
  refine Prod.ext (ULift.ext _ _ ((existsUnique_cutCell_oneCell _ e).unique he he')) ?_
  let u : C(ExtSimplex L.unop.len, X) := z.2
  let u' : C(ExtSimplex L.unop.len, X) := z'.2
  have hu : (extSing.toSing X).app L u = (extSing.toSing X).app L u' :=
    ((TopCat.of X).toSSetObjEquiv L).injective (congrArg Prod.fst h₃)
  let v : stdSimplex ℝ (Fin (L.unop.len + 1)) := stdSimplex.vertex 0
  have hv : u (ExtSimplex.ofStdSimplex v) = u' (ExtSimplex.ofStdSimplex v) :=
    (extSing.toSing_app_apply L u v).symm.trans
      ((congrArg (fun w ↦ (TopCat.of X).toSSetObjEquiv L w v) hu).trans
        (extSing.toSing_app_apply L u' v))
  have := ExtSimplex.preconnectedSpace L.unop.len
  exact (ContinuousMap.ext fun s ↦
    ((PreconnectedSpace.constant this u.continuous).trans hv).trans
      (PreconnectedSpace.constant this u'.continuous) : u = u')

variable (a)

/-- The lift of the empty tangles. -/
abbrev noPointLift : IntN (k + 0) ⟶ (noPointSub a).toDiagram :=
  Sub.lift (marginEmpty a) (noPointSub a) fun I ↦ Sub.mem_range _ I

instance : IsIso (noPointLift a) :=
  Sub.isIso_lift (marginEmpty a) (noPointSub a) (fun I ↦ Sub.mem_range _ I)
    (fun {_ _} _ _ h ↦ marginEmpty_injective a h) fun _ h ↦ h

/-- The standard configurations are the empty tangles with the cell attached. -/
theorem isPushout_standardSub [DiscreteTopology X] :
    IsPushout (pointFamilyBase (ContinuousMap.yonedaPresheaf extSimplexTop X))
      (Functor.whiskerRight (representableBoundaryι.{0} (cellIndex (k + 0) k))
        (tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop X)))
      (noPointLift a ≫
        Sub.homOfLE (Sub.le_union_left (noPointSub a) (Sub.range (marginCell a))))
      (Sub.lift (marginCell a) (standardSub a) (mem_standardSub_marginCell a)) := by
  have sq := Sub.isPushout_union_range (marginCell a)
    (Functor.whiskerRight (representableBoundaryι.{0} (cellIndex (k + 0) k))
      (tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop X))) (noPointSub a)
    mem_noPointSub_boundary
    (fun {_ _} x x' h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :))
    (fun y h ↦ ⟨(⟨y.1, (mem_noPointSub_marginCell_iff y).1 h⟩, y.2), rfl⟩)
    fun _ _ hy hy' h ↦ marginCell_injective hy hy' h
  refine sq.of_iso (Iso.refl _) (asIso (noPointLift a)).symm (Iso.refl _) (Iso.refl _)
    ?_ ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  · rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, asIso_inv, IsIso.comp_inv_eq,
      ← cancel_mono (noPointSub a).ι]
    exact (boundary_marginCell a).symm
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv, IsIso.inv_hom_id_assoc]

/-- **For discrete colours the standard points suffice.** -/
theorem isLocal_standardSub_ι [DiscreteTopology X] : IsLocal (standardSub a).ι := by
  refine IsLocal.of_comp_left (isLocal_of_isIso (isPushout_standardSub a).isoPushout.inv) ?_
  convert isLocal_marginStageOne a using 1
  refine pushout.hom_ext ?_ ?_
  · refine Eq.trans ((isPushout_standardSub a).inl_isoPushout_inv_assoc _) ?_
    rw [pushout.inl_desc]
    rfl
  · refine Eq.trans ((isPushout_standardSub a).inr_isoPushout_inv_assoc _) ?_
    rw [pushout.inr_desc]
    rfl

/-! ### The strands alone -/

variable (k)

/-- The plane of the configurations coloured by the ends. -/
abbrev strandPlanes : C(Bool, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)))) :=
  ContinuousMap.const _ (basePoint 0 k 0)

/-- **The configurations with strands alone.** -/
def strandsAlone : Sub (marginSub (halfPlanes k)).toDiagram :=
  Sub.ofMem (fun z ↦ HasStrandsAlone z.1) (fun _ _ h _ ↦ h _) fun _ _ _ h _ ↦ h _

/-- The strands as configurations coloured by the ends. -/
abbrev strandsMap :
    (marginSub (strandPlanes k)).toDiagram ⟶ (marginSub (halfPlanes k)).toDiagram :=
  marginMap (strandPlanes k) (halfPlanes k) ⟨Sum.inl, continuous_inl⟩

/-- The colours of the halves read as ends. -/
abbrev foldColours : C(HalfColour, Bool) :=
  ⟨Sum.elim id id, continuous_sumElim.2 ⟨continuous_id, continuous_id⟩⟩

variable {k}

/-- Strands alone are configurations coloured by the ends. -/
theorem strandsMap_marginMap {K : (Fin (k + 0) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    {z : ((marginSub (halfPlanes k)).toDiagram.obj K).obj L} (hz : (strandsAlone k).Mem z) :
    ((strandsMap k).app K).app L
      (((marginMap (halfPlanes k) (strandPlanes k) foldColours).app K).app L z) = z := by
  refine Subtype.ext (LabelledSimplex.ext_label rfl fun q hq _ ↦ Prod.ext ?_ rfl)
  obtain ⟨c, hc⟩ := Sum.isLeft_iff.1 (hz ⟨q, hq⟩)
  change Sum.inl (Sum.elim id id (z.1.label ⟨q, hq⟩).1) = (z.1.label ⟨q, hq⟩).1
  rw [hc]
  rfl

/-- The standard strands are the standard configurations among the strands. -/
theorem preimage_strandsMap_standardSub :
    Sub.preimage (strandsMap k) (standardSub (halfPlanes k)) = standardSub (strandPlanes k) := by
  refine Sub.ext fun {K L} z ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have e : ((marginMap (halfPlanes k) (strandPlanes k) foldColours).app K).app L
        (((strandsMap k).app K).app L z) = z := marginMap_marginMap (fun _ ↦ rfl) z
    rcases h with ⟨I, hI⟩ | ⟨w, hu⟩
    · refine Or.inl ⟨I, ?_⟩
      rw [← e, ← hI, ← marginEmpty_marginMap (a := halfPlanes k) (b := strandPlanes k) foldColours]
      rfl
    · obtain ⟨g, u⟩ := w
      let u' : C(ExtSimplex L.unop.len, Bool) :=
        foldColours.comp (show C(ExtSimplex L.unop.len, HalfColour) from u)
      refine Or.inr ⟨(g, u'), ?_⟩
      exact ((marginMap_marginCell foldColours g u).symm.trans
        (congrArg _ hu)).trans e
  · rcases h with ⟨I, rfl⟩ | ⟨⟨g, u⟩, rfl⟩
    · refine Or.inl ⟨I, ?_⟩
      rw [← marginEmpty_marginMap (a := strandPlanes k) (b := halfPlanes k)
        ⟨Sum.inl, continuous_inl⟩]
      rfl
    · exact Or.inr ⟨_, (marginMap_marginCell _ g u).symm⟩

variable (k)

/-- **The strands with the standard points suffice among the configurations of the halves.** -/
theorem isLocal_standard_union_strands_ι :
    IsLocal (Sub.union (standardSub (halfPlanes k)) (strandsAlone k)).ι := by
  refine IsLocal.ι_of_homOfLE (h := Sub.le_union_left _ _) ?_ (isLocal_standardSub_ι _)
  refine Sub.isLocal_of_attach (strandsMap k) _ (fun _ ↦ Or.inr fun _ ↦ rfl)
    (fun z h ↦ h.imp id fun h ↦ ⟨_, strandsMap_marginMap h⟩)
    (fun _ _ _ _ h ↦ marginMap_injective Sum.inl_injective h) ?_
  rw [preimage_strandsMap_standardSub]
  exact isLocal_standardSub_ι _

end TangleGeneral.DimensionOne
