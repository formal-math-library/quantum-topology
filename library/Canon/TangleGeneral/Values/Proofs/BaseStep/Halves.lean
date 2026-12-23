import Canon.TangleGeneral.Values.Proofs.BaseStep
import Canon.TangleGeneral.Values.Proofs.BaseStep.FaceLift
import Canon.TangleGeneral.Values.Proofs.Cap.Seam
import Canon.TangleGeneral.Values.Proofs.Pointed.Bottom

/-!
# The halves of a sphere as sides of a cap

Read in a plane with a base object, the lower half of a boundary sphere is an edge out of the base,
the upper half one into it, and their common band the vertex between them.  These give the left
sides, the right short edge and the ends of the latter in the corner, constant at the base on the
bottom and the outer sides.  The bottom being idle, such left sides are under universal caps.

## Main definitions

* `TangleGeneral.Values.outerBase`: the bottom and the outer sides.
* `TangleGeneral.Values.lowerReading`, `upperReading`, `bandReading`: the maps `l`, `r` and `w` of
  `isWeakEquivalence_capPairs_of_plane`.
* `TangleGeneral.Values.sidesReading`: the map `c` to the sides.

## Main results

* `TangleGeneral.Values.lowerReading_band`, `upperReading_band`: they agree on the band.
* `TangleGeneral.Values.lowerReading_mem`: lower halves lie under universal caps.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (pairIndex cornerLeft cornerLeft_le cornerSides)
open CobordismLow.DimensionTwo (DualPart.cellIndex DualPart.IsAdjointable)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- **The bottom and the outer sides** of the corner, with their vertices. -/
def outerBase : Faces pairIndex :=
  cornerBase ⊓ CobordismLow.Local.avoiding (k := pairIndex) ({2} : Finset (Fin 4))
    ({1} : Finset (Fin 3))

/-- The bottom and the outer sides lie in the left sides. -/
theorem outerBase_le_left : outerBase ≤ cornerLeft :=
  inf_le_left.trans cornerBase_le_left

/-- The vertex between the short edges. -/
abbrev midVertex : op pairIndex ⟶ op (DualPart.cellIndex 0 0) :=
  pairMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)

/-- An end of an edge in the first direction. -/
abbrev edgeEnd (i : Fin 2) : op (DualPart.cellIndex 1 0) ⟶ op (DualPart.cellIndex 0 0) :=
  Quiver.Hom.op fun j ↦ match j with
    | 0 => SimplexCategory.const ⦋0⦌ ⦋1⦌ i
    | 1 => 𝟙 ⦋0⦌

variable {J : (Fin 2 → SimplexCategory)ᵒᵖ}

/-- A face with one vertex at the height of the top is a face of the vertex between the edges when
this vertex is that one. -/
theorem exists_midVertex_comp (g : op pairIndex ⟶ J)
    (h₀ : (labelledFace g).1 0 ⊆ ({2} : Finset (Fin 4)))
    (h₁ : (labelledFace g).1 1 ⊆ ({1} : Finset (Fin 3))) :
    ∃ a, midVertex ≫ a = g := by
  refine ⟨Quiver.Hom.op fun i ↦ match i with
    | 0 => SimplexCategory.const (J.unop 0) ⦋0⦌ 0
    | 1 => SimplexCategory.const (J.unop 1) ⦋0⦌ 0, Quiver.Hom.unop_inj (funext fun i ↦ ?_)⟩
  match i with
  | 0 => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦
      (Finset.mem_singleton.1 (h₀ ((mem_labelledFace_iff g 0 _).2 ⟨q, rfl⟩))).symm))
  | 1 => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦
      (Finset.mem_singleton.1 (h₁ ((mem_labelledFace_iff g 1 _).2 ⟨q, rfl⟩))).symm))

/-- A face through a vertex of an edge. -/
theorem exists_edgeEnd_comp_iff (i : Fin 2) (a : op (DualPart.cellIndex 1 0) ⟶ J) :
    (∃ c, edgeEnd i ≫ c = a) ↔ ∀ q, (a.unop 0).toOrderHom q = i := by
  refine ⟨fun ⟨c, hc⟩ q ↦ hc ▸ rfl, fun h ↦ ⟨Quiver.Hom.op fun j ↦ match j with
    | 0 => SimplexCategory.const (J.unop 0) ⦋0⦌ 0
    | 1 => a.unop 1, Quiver.Hom.unop_inj (funext fun j ↦ ?_)⟩⟩
  match j with
  | 0 => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ (h q).symm))
  | 1 => exact Category.comp_id (a.unop 1 : J.unop 1 ⟶ ⦋0⦌)

/-- A vertex of an edge is a monomorphism. -/
theorem edgeEnd_comp_injective (i : Fin 2) (c c' : op (DualPart.cellIndex 0 0) ⟶ J)
    (_ : edgeEnd i ≫ c = edgeEnd i ≫ c') : c = c' :=
  Quiver.Hom.unop_inj (funext fun j ↦ match j with
    | 0 => SimplexCategory.isTerminalZero.hom_ext _ _
    | 1 => SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The vertices of a face of an edge. -/
theorem mem_labelledFace_topEdge_comp {lo hi : Fin 4} (h : lo ≤ hi)
    (a : op (DualPart.cellIndex 1 0) ⟶ J) (x : Fin 4) :
    x ∈ (labelledFace (topEdge lo hi h ≫ a)).1 0 ↔
      ∃ q, (![lo, hi] : Fin 2 → Fin 4) ((a.unop 0).toOrderHom q) = x :=
  (mem_labelledFace_iff (topEdge lo hi h ≫ a) 0 x).trans <| exists_congr fun q ↦ by
    have hv : ∀ v : Fin 2, (SimplexCategory.mkOfLe (n := 3) lo hi h).toOrderHom v = ![lo, hi] v :=
      fun v ↦ match v with
      | 0 => rfl
      | 1 => rfl
    exact Iff.of_eq (congrArg (· = x) (hv _))

/-- A face avoids the vertex between the edges when it misses it. -/
theorem mem_avoiding_mid {g : op pairIndex ⟶ J} (h : (2 : Fin 4) ∉ (labelledFace g).1 0) :
    labelledFace g ∈ CobordismLow.Local.avoiding (k := pairIndex) ({2} : Finset (Fin 4))
      ({1} : Finset (Fin 3)) :=
  fun e ↦ h (e.2.1 (Finset.mem_singleton_self _))

/-- The vertices of the right short edge and its faces. -/
theorem subset_of_mem_rightEdge {g : op pairIndex ⟶ J} (hg : labelledFace g ∈ rightEdge) :
    (labelledFace g).1 0 ⊆ ({2, 3} : Finset (Fin 4)) ∧
      (labelledFace g).1 1 ⊆ ({1} : Finset (Fin 3)) := by
  constructor
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 (hg.1 0 hx)
    exact (by decide : ∀ v : Fin 2, (![2, 3] : Fin 2 → Fin 4) v ∈ ({2, 3} : Finset (Fin 4))) y
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 (hg.1 1 hx)
    exact (by decide : ∀ v : Fin 1, (![1] : Fin 1 → Fin 3) v ∈ ({1} : Finset (Fin 3))) y

/-- A face of the right short edge which misses the vertex between the edges is outer. -/
theorem mem_outerBase_of_rightEdge {g : op pairIndex ⟶ J} (hg : labelledFace g ∈ rightEdge)
    (h : (2 : Fin 4) ∉ (labelledFace g).1 0) : labelledFace g ∈ outerBase := by
  have h₁ : ¬({1, 2} : Finset (Fin 4)) ⊆ (labelledFace g).1 0 := fun e ↦
    h (e (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have h₂ : ¬({2, 3} : Finset (Fin 4)) ⊆ (labelledFace g).1 0 := fun e ↦
    h (e (Finset.mem_insert_self _ _))
  exact ⟨⟨⟨rightEdge_le hg, fun e ↦ h₂ e.2.1⟩, rightEdge_le hg, fun e ↦ h₁ e.2.1⟩,
    mem_avoiding_mid h⟩

/-- The right short edge is a face of itself. -/
theorem topEdge_mem_rightEdge : labelledFace (topEdge 2 3 (by decide)) ∈ rightEdge := by
  refine ⟨fun i x hx ↦ ?_, fun x _ ↦ Finset.mem_map.2 ⟨x, Finset.mem_univ _, rfl⟩⟩
  match i with
  | 0 =>
    obtain ⟨q, rfl⟩ := (mem_labelledFace_iff _ 0 _).1 hx
    exact Finset.mem_map.2 ⟨q, Finset.mem_univ _, match q with
      | 0 => rfl
      | 1 => rfl⟩
  | 1 =>
    obtain ⟨q, rfl⟩ := (mem_labelledFace_iff _ 1 _).1 hx
    exact Finset.mem_map.2 ⟨q, Finset.mem_univ _, match q with
      | 0 => rfl⟩

/-- The vertex between the edges ends the left one. -/
theorem midVertex_eq_left : midVertex = topEdge 1 2 (by decide) ≫ edgeEnd 1 :=
  Quiver.Hom.unop_inj (funext fun i ↦ match i with
    | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (_ : Fin 1) ↦ rfl))
    | 1 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (_ : Fin 1) ↦ rfl)))

/-- It starts the right one. -/
theorem midVertex_eq_right : midVertex = topEdge 2 3 (Fin.le_last 2) ≫ edgeEnd 0 :=
  Quiver.Hom.unop_inj (funext fun i ↦ match i with
    | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (_ : Fin 1) ↦ rfl))
    | 1 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (_ : Fin 1) ↦ rfl)))

/-- The vertex between the edges is one of their common faces. -/
theorem midVertex_mem : labelledFace midVertex ∈ cornerLeft ⊓ rightEdge := by
  have hr := rightEdge.lower (labelledFace_comp_le _ (edgeEnd 0)) topEdge_mem_rightEdge
  rw [← midVertex_eq_right] at hr
  refine ⟨⟨rightEdge_le hr, fun h ↦ ?_⟩, hr⟩
  obtain ⟨q, hq⟩ := (mem_labelledFace_iff midVertex 0 3).1
    (h.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  exact absurd hq (by revert q; decide)

variable (Y : Local.Diagram 2) (y : NUpleSimplicialSpace.Obj Y)

/-- The left sides are the outer ones with the left short edge attached. -/
instance isIso_outerLeftEdge :
    IsIso (basedFaceEval Y y outerBase_le_left _ topEdge_mem_cornerLeft) := by
  refine isIso_basedFaceEval Y y _ _ _ (fun g hg ↦ ?_)
    fun a a' e ↦ topEdge_comp_injective (by decide) a a' e
  rcases mem_cornerBase_or_of_left hg with h | h
  · by_cases h2 : (2 : Fin 4) ∈ (labelledFace g).1 0 ∧ (1 : Fin 3) ∈ (labelledFace g).1 1
    · obtain ⟨⟨⟨⟨⟨ha, hb⟩, h20⟩, -⟩, -⟩, -⟩ := hg
      refine Or.inr (exists_topEdge_comp (by decide) g ?_ ?_)
      · exact (by decide : ∀ a : Finset (Fin 4), a ⊆ {1, 2, 3} → 2 ∈ a → ¬({2, 3} ⊆ a) →
          a ⊆ {1, 2}) _ ha h2.1
            fun e ↦ h.1.2 ⟨zero_mem_labelledFace g, e, Finset.singleton_subset_iff.2 h2.2⟩
      · exact (by decide : ∀ b : Finset (Fin 3), b ⊆ {0, 1} → ¬({0} ⊆ b) → b ⊆ {1}) _ hb
          fun e ↦ h20 ⟨zero_mem_labelledFace g, Finset.singleton_subset_iff.2 h2.1, e⟩
    · exact Or.inl ⟨h, fun e ↦ h2 ⟨e.2.1 (Finset.mem_singleton_self _),
        e.2.2 (Finset.mem_singleton_self _)⟩⟩
  · exact Or.inr h

/-- The right short edge is its outer end with itself attached. -/
instance isIso_outerRightEdge :
    IsIso (basedFaceEval Y y (inf_le_left : rightEdge ⊓ outerBase ≤ rightEdge) _
      topEdge_mem_rightEdge) := by
  refine isIso_basedFaceEval Y y _ _ _ (fun g hg ↦ ?_)
    fun a a' e ↦ topEdge_comp_injective (by decide) a a' e
  by_cases h : (2 : Fin 4) ∈ (labelledFace g).1 0
  · exact Or.inr (exists_topEdge_comp (by decide) g (subset_of_mem_rightEdge hg).1
      (subset_of_mem_rightEdge hg).2)
  · exact Or.inl ⟨hg, mem_outerBase_of_rightEdge hg h⟩

/-- The ends of the right short edge are the outer one with the vertex between the edges. -/
instance isIso_outerMidVertex :
    IsIso (basedFaceEval Y y
      (inf_le_left : (cornerLeft ⊓ rightEdge) ⊓ outerBase ≤ cornerLeft ⊓ rightEdge) _
      midVertex_mem) := by
  refine isIso_basedFaceEval Y y _ _ _ (fun g hg ↦ ?_) fun a a' _ ↦ Quiver.Hom.unop_inj
    (funext fun i ↦ match i with
      | 0 => SimplexCategory.isTerminalZero.hom_ext _ _
      | 1 => SimplexCategory.isTerminalZero.hom_ext _ _)
  by_cases h : (2 : Fin 4) ∈ (labelledFace g).1 0
  · obtain ⟨h₀, h₁⟩ := subset_of_mem_rightEdge hg.2
    refine Or.inr (exists_midVertex_comp g ?_ h₁)
    refine (by decide : ∀ a : Finset (Fin 4), a ⊆ {2, 3} → ¬({2, 3} ⊆ a) → a ⊆ {2} ∨ 2 ∉ a)
      _ h₀ (fun e ↦ hg.1.2 ⟨zero_mem_labelledFace g, e, ?_⟩) |>.resolve_right (not_not_intro h)
    intro x hx
    obtain ⟨q, hq⟩ : ∃ q, (g.unop 1).toOrderHom q = (g.unop 1).toOrderHom 0 := ⟨0, rfl⟩
    have hm := (mem_labelledFace_iff g 1 _).2 ⟨0, rfl⟩
    rwa [Finset.mem_singleton.1 hx, ← Finset.mem_singleton.1 (h₁ hm)]
  · exact Or.inl ⟨hg, mem_outerBase_of_rightEdge hg.2 h⟩

/-- The outer part of the left short edge is its first end. -/
theorem faceTrace_outer_left {l : SimplexCategoryᵒᵖ}
    (a : ((Canon.mapSpace.corep (op (DualPart.cellIndex 1 0))).obj J).obj l) :
    (faceTrace outerBase (topEdge 1 2 (by decide)) topEdge_mem_cornerLeft).Mem a ↔
      ∃ c, edgeEnd 0 ≫ c = a := by
  rw [exists_edgeEnd_comp_iff]
  refine ⟨fun h q ↦ ?_, fun h ↦ ⟨(faceTrace_mem_iff_left a).2 fun p q ↦ (h p).trans (h q).symm,
    mem_avoiding_mid fun e ↦ ?_⟩⟩
  · by_contra hne
    have hc := (faceTrace_mem_iff_left a).1 h.1
    refine h.2 ⟨zero_mem_labelledFace _, Finset.singleton_subset_iff.2 ?_,
      Finset.singleton_subset_iff.2 ((mem_labelledFace_iff _ 1 _).2 ⟨0, rfl⟩)⟩
    refine (mem_labelledFace_topEdge_comp (lo := 1) (hi := 2) (by decide) a 2).2 ⟨q, ?_⟩
    exact (by decide : ∀ v : Fin 2, v ≠ 0 → (![1, 2] : Fin 2 → Fin 4) v = 2) _ hne
  · obtain ⟨q, hq⟩ := (mem_labelledFace_topEdge_comp (lo := 1) (hi := 2) (by decide) a 2).1 e
    rw [h q] at hq
    exact absurd hq (by decide)

/-- The outer part of the right short edge is its second end. -/
theorem faceTrace_outer_right {l : SimplexCategoryᵒᵖ}
    (a : ((Canon.mapSpace.corep (op (DualPart.cellIndex 1 0))).obj J).obj l) :
    (faceTrace (rightEdge ⊓ outerBase) (topEdge 2 3 (by decide)) topEdge_mem_rightEdge).Mem a ↔
      ∃ c, edgeEnd 1 ≫ c = a := by
  rw [exists_edgeEnd_comp_iff]
  refine ⟨fun h q ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    refine h.2.2 ⟨zero_mem_labelledFace _, Finset.singleton_subset_iff.2 ?_,
      Finset.singleton_subset_iff.2 ((mem_labelledFace_iff _ 1 _).2 ⟨0, rfl⟩)⟩
    refine (mem_labelledFace_topEdge_comp (lo := 2) (hi := 3) (by decide) a 2).2 ⟨q, ?_⟩
    exact (by decide : ∀ v : Fin 2, v ≠ 1 → (![2, 3] : Fin 2 → Fin 4) v = 2) _ hne
  · have hr := rightEdge.lower (labelledFace_comp_le _ a) topEdge_mem_rightEdge
    refine ⟨hr, mem_outerBase_of_rightEdge hr fun e ↦ ?_⟩
    obtain ⟨q, hq⟩ := (mem_labelledFace_topEdge_comp (lo := 2) (hi := 3) (by decide) a 2).1 e
    rw [h q] at hq
    exact absurd hq (by decide)

/-- The vertex between the edges has no outer part. -/
theorem faceTrace_outer_mid {l : SimplexCategoryᵒᵖ}
    (a : ((Canon.mapSpace.corep (op (DualPart.cellIndex 0 0))).obj J).obj l) :
    ¬(faceTrace ((cornerLeft ⊓ rightEdge) ⊓ outerBase) midVertex midVertex_mem).Mem a := fun h ↦
  h.2.2 ⟨zero_mem_labelledFace _,
    Finset.singleton_subset_iff.2 ((mem_labelledFace_iff _ 0 _).2 ⟨0, rfl⟩),
    Finset.singleton_subset_iff.2 ((mem_labelledFace_iff _ 1 _).2 ⟨0, rfl⟩)⟩

variable {Y} {y} {MU MV MW M : SSet.{0}}

/-- **The left sides of lower halves**, read by edges out of the base. -/
def lowerReading (eL : MU ⟶ Y.obj (op (DualPart.cellIndex 1 0)))
    (hL : eL ≫ Y.map (edgeEnd 0) = SSet.const (objPoint y _)) :
    MU ⟶ mapSpace (shape cornerLeft).toDiagram Y :=
  faceLift outerBase_le_left _ topEdge_mem_cornerLeft eL
    (eq_const_of_range y (edgeEnd 0) faceTrace_outer_left (edgeEnd_comp_injective 0) eL hL)

/-- **The right short edges of upper halves**, read by edges into the base. -/
def upperReading (eR : MV ⟶ Y.obj (op (DualPart.cellIndex 1 0)))
    (hR : eR ≫ Y.map (edgeEnd 1) = SSet.const (objPoint y _)) :
    MV ⟶ mapSpace (shape rightEdge).toDiagram Y :=
  faceLift (inf_le_left : rightEdge ⊓ outerBase ≤ rightEdge) _ topEdge_mem_rightEdge eR
    (eq_const_of_range y (edgeEnd 1) faceTrace_outer_right (edgeEnd_comp_injective 1) eR hR)

variable (y) in
/-- **The ends of the right short edge over a band**, read by the vertex between the halves. -/
def bandReading (eW : MW ⟶ Y.obj (op (DualPart.cellIndex 0 0))) :
    MW ⟶ mapSpace (shape (cornerLeft ⊓ rightEdge)).toDiagram Y :=
  faceLift (y := y) (inf_le_left : (cornerLeft ⊓ rightEdge) ⊓ outerBase ≤ cornerLeft ⊓ rightEdge)
    midVertex midVertex_mem eW
    (eq_const_of_isEmpty y faceTrace_outer_mid _)

variable {eL : MU ⟶ Y.obj (op (DualPart.cellIndex 1 0))}
  {hL : eL ≫ Y.map (edgeEnd 0) = SSet.const (objPoint y _)}
  {eR : MV ⟶ Y.obj (op (DualPart.cellIndex 1 0))}
  {hR : eR ≫ Y.map (edgeEnd 1) = SSet.const (objPoint y _)}
  {eW : MW ⟶ Y.obj (op (DualPart.cellIndex 0 0))} {u : MU ⟶ MW} {s : MV ⟶ MW}

/-- The lower half's left sides are outer at the base. -/
theorem lowerReading_outerBase :
    lowerReading eL hL ≫ mapSpace.precomp (shapeMap outerBase_le_left) Y =
      SSet.const (constVertex (shape outerBase).toDiagram y) :=
  faceLift_base _ _ _ _ _

/-- Lower halves have their edges on the left short one. -/
theorem lowerReading_faceEval :
    lowerReading eL hL ≫ faceEval (topEdge 1 2 (by decide)) topEdge_mem_cornerLeft = eL :=
  faceLift_faceEval _ _ _ _ _

/-- Upper halves have their edges on the right short one. -/
theorem upperReading_faceEval :
    upperReading eR hR ≫ faceEval (topEdge 2 3 (by decide)) topEdge_mem_rightEdge = eR :=
  faceLift_faceEval _ _ _ _ _

/-- Bands have their vertices between the short edges. -/
theorem bandReading_faceEval :
    bandReading y eW ≫ faceEval midVertex midVertex_mem = eW :=
  faceLift_faceEval _ _ _ _ _

/-- Bands are based at the outer end. -/
theorem bandReading_base :
    bandReading y eW ≫ mapSpace.precomp (shapeMap
        (inf_le_left : (cornerLeft ⊓ rightEdge) ⊓ outerBase ≤ cornerLeft ⊓ rightEdge)) Y =
      SSet.const (constVertex (shape ((cornerLeft ⊓ rightEdge) ⊓ outerBase)).toDiagram y) :=
  faceLift_base _ _ _ _ _

/-- **Lower halves read the band at their second end.** -/
theorem lowerReading_band (hu : eL ≫ Y.map (edgeEnd 1) = u ≫ eW) :
    lowerReading eL hL ≫
        mapSpace.precomp (shapeMap (inf_le_left : cornerLeft ⊓ rightEdge ≤ cornerLeft)) Y =
      u ≫ bandReading y eW := by
  refine hom_ext_based (y := y)
    (inf_le_left : (cornerLeft ⊓ rightEdge) ⊓ outerBase ≤ cornerLeft ⊓ rightEdge)
    midVertex midVertex_mem (precomp_base outerBase_le_left lowerReading_outerBase _ _ inf_le_right)
    ((Category.assoc _ _ _).trans ((congrArg (u ≫ ·) bandReading_base).trans (SSet.comp_const _ _)))
    ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_
    ((congrArg (u ≫ ·) bandReading_faceEval).symm.trans (Category.assoc _ _ _).symm))
  refine (congrArg (lowerReading eL hL ≫ ·) ((precomp_shapeMap_faceEval _ _ _).trans
    (faceEval_map _ (edgeEnd 1) topEdge_mem_cornerLeft midVertex_eq_left).symm)).trans ?_
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ Y.map (edgeEnd 1)) lowerReading_faceEval)).trans hu

/-- **Upper halves read the band at their first end.** -/
theorem upperReading_band (hs : eR ≫ Y.map (edgeEnd 0) = s ≫ eW) :
    upperReading eR hR ≫ edgeEndsMap Y = s ≫ bandReading y eW := by
  refine hom_ext_based (y := y)
    (inf_le_left : (cornerLeft ⊓ rightEdge) ⊓ outerBase ≤ cornerLeft ⊓ rightEdge)
    midVertex midVertex_mem (precomp_base (inf_le_left : rightEdge ⊓ outerBase ≤ rightEdge)
      (faceLift_base _ _ _ _ _) _ _ (inf_le_inf_right _ inf_le_right))
    ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·) bandReading_base).trans (SSet.comp_const _ _)))
    ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_
    ((congrArg (s ≫ ·) bandReading_faceEval).symm.trans (Category.assoc _ _ _).symm))
  refine (congrArg (upperReading eR hR ≫ ·) ((precomp_shapeMap_faceEval _ _ _).trans
    (faceEval_map _ (edgeEnd 0) topEdge_mem_rightEdge midVertex_eq_right).symm)).trans ?_
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ Y.map (edgeEnd 0)) upperReading_faceEval)).trans hs

variable {a : M ⟶ MU} {b : M ⟶ MV}
  (hL₀ : eL ≫ Y.map (edgeEnd 0) = SSet.const (objPoint y _))
  (hR₀ : eR ≫ Y.map (edgeEnd 1) = SSet.const (objPoint y _))
  (hu : eL ≫ Y.map (edgeEnd 1) = u ≫ eW) (hs : eR ≫ Y.map (edgeEnd 0) = s ≫ eW)
  (hab : a ≫ u = b ≫ s)

/-- **The sides of a pair of halves.** -/
def sidesReading : M ⟶ mapSpace (shape cornerSides).toDiagram Y :=
  (isPullback_cornerSides Y).lift (a ≫ lowerReading eL hL₀) (b ≫ upperReading eR hR₀)
    (by rw [Category.assoc, Category.assoc, lowerReading_band hu, upperReading_band hs,
      reassoc_of% hab])

/-- Their left sides are those of the lower half. -/
theorem sidesReading_left :
    sidesReading hL₀ hR₀ hu hs hab ≫ mapSpace.precomp (shapeMap cornerLeft_le) Y =
      a ≫ lowerReading eL hL₀ :=
  (isPullback_cornerSides Y).lift_fst _ _ _

/-- Their right short edge is that of the upper half. -/
theorem sidesReading_right :
    sidesReading hL₀ hR₀ hu hs hab ≫ mapSpace.precomp (shapeMap rightEdge_le) Y =
      b ≫ upperReading eR hR₀ :=
  (isPullback_cornerSides Y).lift_snd _ _ _

/-- The bottom is outer. -/
theorem bottom_mem_outerBase {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (hα : ∀ x, α.toOrderHom x = 1 ∨ α.toOrderHom x = 3) (hβ : ∀ x, β.toOrderHom x = 0) :
    labelledFace (pairMap α β) ∈ outerBase :=
  ⟨bottom_mem_cornerBase hα hβ, mem_avoiding_mid fun h ↦ by
    obtain ⟨q, hq⟩ := (mem_labelledFace_iff (pairMap α β) 0 2).1 h
    rcases hα q with e | e
    · exact absurd (e.symm.trans hq : (1 : Fin 4) = 2) (by decide)
    · exact absurd (e.symm.trans hq : (3 : Fin 4) = 2) (by decide)⟩

/-- **The bottom of maps based on the outer base is idle.** -/
theorem isIdleEdge_bottom_of_outer {t : Faces pairIndex} (hbt : outerBase ≤ t)
    {o : (mapSpace (shape t).toDiagram Y) _⦋0⦌}
    (ho : (mapSpace.precomp (shapeMap hbt) Y).app (op ⦋0⦌) o =
      constVertex (shape outerBase).toDiagram y) :
    IsIdleEdge (pairValue o (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
      (hbt (bottom_mem_outerBase (by decide) (by decide)))) := by
  refine ⟨pairValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
    (hbt (bottom_mem_outerBase (by decide) (by decide))), congrArg SSet.π₀.mk ?_⟩
  refine (faceValue_of_based hbt ho _ (bottom_mem_outerBase (by decide) (by decide))).trans
    ((faceValue_of_based hbt ho _ ?_).symm.trans
      (map_fst_pairValue o (α := SimplexCategory.const ⦋0⦌ ⦋3⦌ 1) (SimplexCategory.σ (0 : Fin 1))
        (h' := hbt (bottom_mem_outerBase (by decide) (by decide)))).symm)
  exact bottom_mem_outerBase (by decide) (by decide)

/-- **Lower halves lie under universal caps** of a plane with adjointable edges. -/
theorem lowerReading_mem (hY : IsPlane Y)
    (hadj : ∀ f, DualPart.IsAdjointable (NUpleSimplicialSpace.cells 1 Y) f) (z : MU _⦋0⦌) :
    SSet.π₀.mk ((lowerReading eL hL).app (op ⦋0⦌) z) ∈
      SSet.mapπ₀ (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) Y) '' capClasses hY := by
  obtain ⟨x, hx⟩ := isIdleEdge_bottom_of_outer outerBase_le_left
    ((NatTrans.comp_app_apply _ _ _ _).symm.trans ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (lowerReading_outerBase (hL := hL)) (op ⦋0⦌)) z).trans
        ((ConcreteCategory.congr_hom (SSet.const_app _ (op ⦋0⦌)) z).trans
          ((congrArg (fun t ↦ (mapSpace (shape outerBase).toDiagram Y).map t _)
            (Subsingleton.elim _ (𝟙 (op ⦋0⦌)))).trans (Functor.map_id_apply _ _ _)))))
  exact mem_image_capClasses_left hY hadj _ hx

end TangleGeneral.Values
