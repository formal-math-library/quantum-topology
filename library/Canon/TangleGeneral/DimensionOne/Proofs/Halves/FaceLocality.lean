import Canon.TangleGeneral.DimensionOne.Proofs.Halves.OriginLocality
import Canon.TangleGeneral.Local.Proofs.LastEdge

/-!
# The faces of the halves with the two centred extrema suffice

In the cell of the last time the centred minimum and maximum of radius one half are attached to
the faces of the source of the halves along the boundary of the cell.  Strands with the standard
points suffice among configurations, and both ends of the time are faces, so the faces with the
two cells include locally in the source: theories on the source are those on the faces with the
minimum, with a filler for the maximum.

## Main definitions

* `TangleGeneral.DimensionOne.halfCell k up`: the centred extremum.
* `TangleGeneral.DimensionOne.halfBoundary k up`: its boundary, among the faces.
* `TangleGeneral.DimensionOne.halfLower k`: the faces with the minimum.

## Main results

* `TangleGeneral.DimensionOne.isPushout_halfLower_maximum`: the maximum attached to the faces
  with the minimum.
* `TangleGeneral.DimensionOne.isLocal_halfLower_desc`: with the maximum attached they suffice.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherBord HigherTangle HigherCat
open TangleGeneral.Local (Diagram Sub IsLocal isLocal_of_isIso timesLast)

noncomputable section

namespace TangleGeneral.DimensionOne

/-- Transporting the target keeps surjectivity. -/
theorem surjective_comp_eqToHom {x y z : SimplexCategory} (f : x ⟶ y) (h : y = z) :
    Function.Surjective (f ≫ eqToHom h).toOrderHom ↔ Function.Surjective f.toOrderHom := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

variable (k : ℕ)

/-- The cell with all directions and the last time. -/
abbrev timedCellIndex : Fin (k + (0 + 1)) → SimplexCategory :=
  cellIndex (k + (0 + 1)) (k + (0 + 1))

/-- The beginning of the cell. -/
theorem initFunctor_timedCellIndex :
    (initFunctor (k + 0)).obj (timedCellIndex k) = cellIndex (k + 0) k := by
  funext i
  change (if (i.castSucc : ℕ) < k + (0 + 1) then _ else _) = if (i : ℕ) < k then _ else _
  have : (i : ℕ) < k := i.isLt
  rw [if_pos this, if_pos (by simp)]

/-- The last place of the cell. -/
theorem timedCellIndex_last : timedCellIndex k (Fin.last (k + 0)) = ⦋1⦌ :=
  if_pos (by simp)

/-- The cell is its beginning times the cell of the last time. -/
def cellSplit : representable.{0} (timedCellIndex k) ⟶
    (timesLast ⦋1⦌).obj (representable.{0} (cellIndex (k + 0) k)) where
  app K :=
    { app := fun _ ↦ ↾fun f ↦
        (ULift.up ((initFunctor (k + 0)).map (ULift.down (α := K.unop ⟶ timedCellIndex k) f) ≫
          eqToHom (initFunctor_timedCellIndex k)),
        ULift.up ((ULift.down (α := K.unop ⟶ timedCellIndex k) f) (Fin.last (k + 0)) ≫
          eqToHom (timedCellIndex_last k)))
      naturality := fun _ _ _ ↦ rfl }
  naturality K K' g := by
    ext l f : 4
    refine Prod.ext (ULift.ext _ _ ?_) (ULift.ext _ _ (Category.assoc _ _ _))
    change (initFunctor (k + 0)).map (g.unop ≫ ULift.down (α := K.unop ⟶ timedCellIndex k) f) ≫ _ =
      _
    rw [Functor.map_comp, Category.assoc]
    rfl

variable {k}

/-- The beginning and the last place determine a selection of the cell. -/
theorem cellSplit_injective {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} : Function.Injective (((cellSplit k).app K).app L) := fun f f' e ↦ by
  have e₁ := (cancel_mono (eqToHom (initFunctor_timedCellIndex k))).1
    (congrArg (fun z ↦ z.1.down) e)
  have e₂ := (cancel_mono (eqToHom (timedCellIndex_last k))).1 (congrArg (fun z ↦ z.2.down) e)
  refine ULift.ext _ _ (funext fun j ↦ ?_)
  induction j using Fin.lastCases with
  | last => exact e₂
  | cast j => exact congrFun e₁ j

/-- Every beginning and last place come from a selection of the cell. -/
theorem cellSplit_surjective {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} : Function.Surjective (((cellSplit k).app K).app L) := by
  rintro ⟨⟨g₀⟩, ⟨s₀⟩⟩
  let g : (initFunctor (k + 0)).obj K.unop ⟶ cellIndex (k + 0) k := g₀
  let s : K.unop (Fin.last (k + 0)) ⟶ ⦋1⦌ := s₀
  let g' : (initFunctor (k + 0)).obj K.unop ⟶ (initFunctor (k + 0)).obj (timedCellIndex k) :=
    g ≫ eqToHom (initFunctor_timedCellIndex k).symm
  let s' : K.unop (Fin.last (k + 0)) ⟶ timedCellIndex k (Fin.last (k + 0)) :=
    s ≫ eqToHom (timedCellIndex_last k).symm
  let F : K.unop ⟶ timedCellIndex k :=
    Fin.lastCases (motive := fun j ↦ K.unop j ⟶ timedCellIndex k j) s' g'
  refine ⟨ULift.up F, Prod.ext (ULift.ext _ _ ?_) (ULift.ext _ _ ?_)⟩
  · have h : (initFunctor (k + 0)).map F = g' :=
      funext fun j ↦ Fin.lastCases_castSucc (motive := fun j ↦ K.unop j ⟶ timedCellIndex k j) j
    change (initFunctor (k + 0)).map F ≫ eqToHom (initFunctor_timedCellIndex k) = g
    rw [h]
    exact (Category.assoc _ _ _).trans (by rw [eqToHom_trans, eqToHom_refl, Category.comp_id])
  · have h : F (Fin.last (k + 0)) = s' :=
      Fin.lastCases_last (motive := fun j ↦ K.unop j ⟶ timedCellIndex k j)
    change F (Fin.last (k + 0)) ≫ eqToHom (timedCellIndex_last k) = s
    rw [h]
    exact (Category.assoc _ _ _).trans (by rw [eqToHom_trans, eqToHom_refl, Category.comp_id])

/-- The beginning of a selection of the cell, at a place. -/
theorem cellSplit_fst_apply {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (f : ((representable.{0} (timedCellIndex k)).obj K).obj L)
    (i : Fin (k + 0)) :
    (ULift.down (α := (initFunctor (k + 0)).obj K.unop ⟶ cellIndex (k + 0) k)
      (((cellSplit k).app K).app L f).1) i =
      (ULift.down (α := K.unop ⟶ timedCellIndex k) f) i.castSucc ≫
        eqToHom (congrFun (initFunctor_timedCellIndex k) i) :=
  congrArg ((ULift.down (α := K.unop ⟶ timedCellIndex k) f) i.castSucc ≫ ·)
    (Functor.eqToHom_proj (initFunctor_timedCellIndex k) i)

/-- The boundary of the cell is over the boundary of its beginning or an end of the time. -/
theorem mem_boundary_iff_cellSplit {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (f : ((representable.{0} (timedCellIndex k)).obj K).obj L) :
    f ∈ (representableBoundaryPresheaf.{0} (timedCellIndex k)).obj K ↔
      ¬ Function.Surjective (((cellSplit k).app K).app L f).2.down.toOrderHom ∨
        (((cellSplit k).app K).app L f).1 ∈
          (representableBoundaryPresheaf.{0} (cellIndex (k + 0) k)).obj
            ((initFunctor (k + 0)).op.obj K) := by
  refine (mem_representableBoundaryPresheaf_iff
    (a := timedCellIndex k) (m := K) f).trans (Iff.trans ?_ (or_congr Iff.rfl
      (mem_representableBoundaryPresheaf_iff (a := cellIndex (k + 0) k)
        (m := (initFunctor (k + 0)).op.obj K) _).symm))
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => exact Or.inl fun h ↦ hi ((surjective_comp_eqToHom _ _).1 h)
    | cast i =>
      refine Or.inr ⟨i, fun h ↦ hi ((surjective_comp_eqToHom _
        (congrFun (initFunctor_timedCellIndex k) i)).1 ?_)⟩
      rw [cellSplit_fst_apply] at h
      exact h
  · rintro (h | ⟨i, h⟩)
    · exact ⟨Fin.last (k + 0), fun hs ↦ h ((surjective_comp_eqToHom _ _).2 hs)⟩
    · refine ⟨i.castSucc, fun hs ↦ h ?_⟩
      rw [cellSplit_fst_apply]
      exact (surjective_comp_eqToHom _ _).2 hs

variable (k)

/-- The cell of a colour. -/
def colourSection (x : HalfColour) :
    representable.{0} (cellIndex (k + 0) k) ⟶ cellColoured HalfColour k where
  app _ :=
    { app := fun _ ↦ ↾fun g ↦ (g, ContinuousMap.const _ x)
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- The centred point of a colour with radius one half. -/
def centredPoint (x : HalfColour) :
    representable.{0} (cellIndex (k + 0) k) ⟶ (marginSub (halfPlanes k)).toDiagram :=
  colourSection k x ≫ marginCell (halfPlanes k)

variable {k}

/-- On the boundary of the cell there are strands alone. -/
theorem hasStrandsAlone_of_noPoint {K : (Fin (k + 0) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} {z : ((marginSub (halfPlanes k)).toDiagram.obj K).obj L}
    (h : (noPointSub (halfPlanes k)).Mem z) : (strandsAlone k).Mem z := by
  obtain ⟨I, rfl⟩ := h
  exact fun q ↦ q.2.elim

/-- A centred extremum has strands alone exactly on the boundary of the cell. -/
theorem mem_strandsAlone_centredPoint_iff (up : Bool) {K : (Fin (k + 0) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (g : ((representable.{0} (cellIndex (k + 0) k)).obj K).obj L) :
    (strandsAlone k).Mem (((centredPoint k (Sum.inr up)).app K).app L g) ↔
      g ∈ (representableBoundaryPresheaf.{0} (cellIndex (k + 0) k)).obj K := by
  constructor
  · intro h
    by_contra hg
    let u : C(ExtSimplex L.unop.len, HalfColour) := ContinuousMap.const _ (Sum.inr up)
    have e : ((marginCell (halfPlanes k)).app K).app L
        (g, (ContinuousMap.comp ⟨Sum.inl, continuous_inl⟩ (foldColours.comp u) :
          C(ExtSimplex L.unop.len, HalfColour))) =
        ((centredPoint k (Sum.inr up)).app K).app L g := by
      refine Eq.trans ?_ (strandsMap_marginMap h)
      exact ((marginMap_marginCell _ g _).symm.trans
        (congrArg _ (marginMap_marginCell foldColours g u).symm))
    have hn : ∀ v, ¬ (noPointSub (halfPlanes k)).Mem
        (((marginCell (halfPlanes k)).app K).app L (g, v)) :=
      fun v hv ↦ hg ((mem_noPointSub_marginCell_iff _).1 hv)
    have := ContinuousMap.congr_fun (congrArg Prod.snd (marginCell_injective (hn _) (hn _) e))
      (ExtSimplex.vertex 0)
    exact Sum.inl_ne_inr this
  · exact fun hg ↦ hasStrandsAlone_of_noPoint ((mem_noPointSub_marginCell_iff _).2 hg)

/-- Off the boundary centred points are those of one selection and colour. -/
theorem centredPoint_injective {x x' : HalfColour} {K : (Fin (k + 0) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} {g g' : ((representable.{0} (cellIndex (k + 0) k)).obj K).obj L}
    (hg : g ∉ (representableBoundaryPresheaf.{0} (cellIndex (k + 0) k)).obj K)
    (h : ((centredPoint k x).app K).app L g = ((centredPoint k x').app K).app L g') :
    g = g' ∧ x = x' := by
  have hn : ¬ (noPointSub (halfPlanes k)).Mem (((centredPoint k x).app K).app L g) :=
    fun hv ↦ hg ((mem_noPointSub_marginCell_iff _).1 hv)
  have e := marginCell_injective hn (h ▸ hn) h
  exact ⟨congrArg Prod.fst e,
    ContinuousMap.congr_fun (congrArg Prod.snd e) (ExtSimplex.vertex 0)⟩

variable (k)

/-- The strands with the two centred extrema. -/
def strandsWithExtrema : Sub (marginSub (halfPlanes k)).toDiagram :=
  Sub.union (Sub.union (strandsAlone k) (Sub.range (centredPoint k (Sum.inr true))))
    (Sub.range (centredPoint k (Sum.inr false)))

/-- They are the strands with the standard points. -/
theorem strandsWithExtrema_eq :
    strandsWithExtrema k = Sub.union (standardSub (halfPlanes k)) (strandsAlone k) := by
  refine Sub.ext fun {K L} z ↦ ⟨?_, ?_⟩
  · rintro ((h | ⟨g, rfl⟩) | ⟨g, rfl⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨((colourSection k (Sum.inr true)).app K).app L g, rfl⟩)
    · exact Or.inl (Or.inr ⟨((colourSection k (Sum.inr false)).app K).app L g, rfl⟩)
  · rintro ((h | ⟨⟨g, u⟩, rfl⟩) | h)
    · exact Or.inl (Or.inl (hasStrandsAlone_of_noPoint h))
    · let v : C(ExtSimplex L.unop.len, HalfColour) := u
      have := ExtSimplex.preconnectedSpace L.unop.len
      have hv : v = ContinuousMap.const _ (v (ExtSimplex.vertex 0)) :=
        ContinuousMap.ext fun _ ↦ PreconnectedSpace.constant this v.continuous
      obtain ⟨x, hx⟩ : ∃ x, u = ContinuousMap.const _ x := ⟨_, hv⟩
      subst hx
      rcases x with b | (_ | _)
      · exact Or.inl (Or.inl fun _ ↦ rfl)
      · exact Or.inr ⟨g, rfl⟩
      · exact Or.inl (Or.inr ⟨g, rfl⟩)
    · exact Or.inl (Or.inl h)

/-! ### In the cell of the time -/

/-- **The centred extremum in the cell of the time**: a minimum for `up = true`. -/
def halfCell (up : Bool) : representable.{0} (timedCellIndex k) ⟶ halfSource k :=
  cellSplit k ≫ (timesLast ⦋1⦌).map (centredPoint k (Sum.inr up))

variable {k}

/-- A centred extremum is among the faces exactly on the boundary of the cell. -/
theorem mem_halfFaces_halfCell_iff (up : Bool)
    {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (f : ((representable.{0} (timedCellIndex k)).obj K).obj L) :
    (halfFaces k).Mem (((halfCell k up).app K).app L f) ↔
      f ∈ (representableBoundaryPresheaf.{0} (timedCellIndex k)).obj K :=
  (or_congr Iff.rfl (mem_strandsAlone_centredPoint_iff up
    (((cellSplit k).app K).app L f).1)).trans (mem_boundary_iff_cellSplit f).symm

/-- Off the boundary centred extrema are those of one selection and kind. -/
theorem halfCell_injective {up up' : Bool} {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} {f f' : ((representable.{0} (timedCellIndex k)).obj K).obj L}
    (hf : f ∉ (representableBoundaryPresheaf.{0} (timedCellIndex k)).obj K)
    (h : ((halfCell k up).app K).app L f = ((halfCell k up').app K).app L f') :
    f = f' ∧ up = up' := by
  rw [mem_boundary_iff_cellSplit, not_or] at hf
  obtain ⟨e₁, e₂⟩ := centredPoint_injective (x := Sum.inr up) (x' := Sum.inr up') hf.2
    (congrArg Prod.fst h :)
  exact ⟨cellSplit_injective (Prod.ext e₁ (congrArg Prod.snd h :)), Sum.inr_injective e₂⟩

variable (k)

/-- The boundary of the cell of an extremum goes to the faces. -/
theorem mem_halfFaces_boundary (up : Bool) {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (x : ((representableBoundary.{0} (timedCellIndex k)).obj K).obj L) :
    (halfFaces k).Mem (((representableBoundaryι.{0} (timedCellIndex k) ≫
      halfCell k up).app K).app L x) :=
  (mem_halfFaces_halfCell_iff up _).2 x.2

/-- **The boundary of an extremum among the faces.** -/
def halfBoundary (up : Bool) :
    representableBoundary.{0} (timedCellIndex k) ⟶ (halfFaces k).toDiagram :=
  Sub.lift (representableBoundaryι.{0} (timedCellIndex k) ≫ halfCell k up) _
    (mem_halfFaces_boundary k up)

/-- **The faces with the minimum.** -/
def halfLower : Sub (halfSource k) :=
  Sub.union (halfFaces k) (Sub.range (halfCell k true))

/-- The faces among those with the minimum. -/
theorem halfFaces_le_halfLower : halfFaces k ≤ halfLower k :=
  Sub.le_union_left _ _

/-- The minimum is among the faces with the minimum. -/
theorem mem_halfLower_halfCell {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (f : ((representable.{0} (timedCellIndex k)).obj K).obj L) :
    (halfLower k).Mem (((halfCell k true).app K).app L f) :=
  Or.inr (Sub.mem_range _ f)

/-- The maximum misses the faces with the minimum off the boundary of the cell. -/
theorem mem_halfLower_halfCell_false_iff {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (f : ((representable.{0} (timedCellIndex k)).obj K).obj L) :
    (halfLower k).Mem (((halfCell k false).app K).app L f) ↔
      f ∈ (representableBoundaryPresheaf.{0} (timedCellIndex k)).obj K := by
  refine ⟨fun h ↦ h.elim (mem_halfFaces_halfCell_iff false f).1 fun ⟨f', hf'⟩ ↦ ?_,
    fun h ↦ Or.inl ((mem_halfFaces_halfCell_iff false f).2 h)⟩
  by_contra hf
  exact absurd (halfCell_injective hf hf'.symm).2 (by decide)

/-- **The boundary of the maximum among the faces with the minimum.** -/
abbrev halfLowerBoundary :
    representableBoundary.{0} (timedCellIndex k) ⟶ (halfLower k).toDiagram :=
  halfBoundary k false ≫ Sub.homOfLE (halfFaces_le_halfLower k)

/-- The square of the maximum. -/
theorem halfLowerBoundary_ι :
    halfLowerBoundary k ≫ (halfLower k).ι =
      representableBoundaryι.{0} (timedCellIndex k) ≫ halfCell k false :=
  rfl

/-- The faces with the two extrema are both ends of the time with the strands with extrema. -/
theorem union_halfLower_eq :
    Sub.union (halfLower k) (Sub.range (halfCell k false)) =
      Sub.edgeFrame (strandsWithExtrema k) := by
  refine Sub.ext fun {K L} z ↦ ⟨?_, ?_⟩
  · rintro (((h | h) | ⟨f, rfl⟩) | ⟨f, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr ⟨(((cellSplit k).app K).app L f).1, rfl⟩))
    · exact Or.inr (Or.inr ⟨(((cellSplit k).app K).app L f).1, rfl⟩)
  · rintro (h | (h | ⟨g, hg⟩) | ⟨g, hg⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · obtain ⟨f, hf⟩ := cellSplit_surjective (K := K) (L := L) (g, z.2)
      refine Or.inl (Or.inr ⟨f, ?_⟩)
      change ((((timesLast ⦋1⦌).map (centredPoint k (Sum.inr true))).app K).app L
        (((cellSplit k).app K).app L f)) = z
      rw [hf]
      exact Prod.ext hg rfl
    · obtain ⟨f, hf⟩ := cellSplit_surjective (K := K) (L := L) (g, z.2)
      refine Or.inr ⟨f, ?_⟩
      change ((((timesLast ⦋1⦌).map (centredPoint k (Sum.inr false))).app K).app L
        (((cellSplit k).app K).app L f)) = z
      rw [hf]
      exact Prod.ext hg rfl

/-- The faces with both extrema suffice. -/
theorem isLocal_union_halfLower_ι :
    IsLocal (Sub.union (halfLower k) (Sub.range (halfCell k false))).ι := by
  rw [union_halfLower_eq]
  refine Sub.isLocal_edgeFrame_ι ?_
  rw [strandsWithExtrema_eq]
  exact isLocal_standard_union_strands_ι k

/-- The maximum attached to the faces with the minimum. -/
theorem isPushout_halfLower_maximum :
    IsPushout (halfLowerBoundary k) (representableBoundaryι.{0} (timedCellIndex k))
      (Sub.homOfLE (Sub.le_union_left (halfLower k) (Sub.range (halfCell k false))))
      (Sub.lift (halfCell k false) (Sub.union (halfLower k) (Sub.range (halfCell k false)))
        fun f ↦ Or.inr (Sub.mem_range _ f)) :=
  Sub.isPushout_union_range (halfCell k false) (representableBoundaryι.{0} (timedCellIndex k))
    (halfLower k) (fun x ↦ Or.inl (mem_halfFaces_boundary k false x))
    (fun {_ _} _ _ e ↦ Subtype.ext e)
    (fun f h ↦ ⟨⟨f, (mem_halfLower_halfCell_false_iff k f).1 h⟩, rfl⟩)
    fun f _ hf _ h ↦ (halfCell_injective
      (fun hb ↦ hf ((mem_halfLower_halfCell_false_iff k f).2 hb)) h).1

/-- Out of the pushout the maps to the source are those to the union. -/
theorem halfLower_desc_eq :
    pushout.desc (halfLower k).ι (halfCell k false) (halfLowerBoundary_ι k) =
      (isPushout_halfLower_maximum k).isoPushout.inv ≫
        (Sub.union (halfLower k) (Sub.range (halfCell k false))).ι := by
  refine pushout.hom_ext ?_ ?_
  · rw [pushout.inl_desc]
    refine Eq.trans ?_ ((isPushout_halfLower_maximum k).inl_isoPushout_inv_assoc
      (Sub.union (halfLower k) (Sub.range (halfCell k false))).ι).symm
    rfl
  · rw [pushout.inr_desc]
    refine Eq.trans ?_ ((isPushout_halfLower_maximum k).inr_isoPushout_inv_assoc
      (Sub.union (halfLower k) (Sub.range (halfCell k false))).ι).symm
    rfl

instance mono_halfLower_desc :
    Mono (pushout.desc (halfLower k).ι (halfCell k false) (halfLowerBoundary_ι k)) := by
  rw [halfLower_desc_eq]
  exact mono_comp _ _

/-- **The faces with the minimum and the maximum attached suffice.** -/
theorem isLocal_halfLower_desc :
    IsLocal (pushout.desc (halfLower k).ι (halfCell k false) (halfLowerBoundary_ι k)) := by
  rw [halfLower_desc_eq]
  exact (isLocal_of_isIso _).comp (isLocal_union_halfLower_ι k)

end TangleGeneral.DimensionOne
