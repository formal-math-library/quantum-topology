import Canon.TangleGeneral.Values.Proofs.BaseStep.Gluing
import Canon.TangleGeneral.Values.Proofs.BaseStep.Halves
import Canon.TangleGeneral.Values.Proofs.BaseStep.LowerCaps

/-!
# The boundary of a cap from its triangle

Away from the bottom and the outer sides the boundary of the corner is the triangle on its top,
whose two outer vertices alone lie on these.  So triangles with both outer vertices at the base
object are boundaries of caps constant there on the bottom and the outer sides.  When the short
edges of the triangle are those of a pair of halves, the sides of such a boundary are those of the
pair.

## Main definitions

* `TangleGeneral.Values.boundaryReading`: the boundary of a cap with a given triangle.

## Main results

* `TangleGeneral.Values.boundaryReading_sides`: **its sides are those of the halves.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (pairIndex cornerLeft cornerLeft_le cornerSides cornerSides_le
  cornerBoundary)
open CobordismLow.DimensionTwo (DualPart.cellIndex DualPart.topVertices)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- Families of maps out of a part covered by the images of smaller multi-indices agree as soon as
they agree at each of these. -/
theorem hom_ext_of_ranges {N : ℕ} {J : (Fin N → SimplexCategory)ᵒᵖ}
    {T : Local.Sub (Canon.mapSpace.corep J)} {Y : Local.Diagram N} {M : SSet.{0}} {ι : Type}
    {J₀ : ι → (Fin N → SimplexCategory)ᵒᵖ} (φ : ∀ i, Canon.mapSpace.corep (J₀ i) ⟶ T.toDiagram)
    (hφ : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (a : (T.toDiagram.obj d).obj l), ∃ i c, ((φ i).app d).app l c = a)
    {g g' : M ⟶ mapSpace T.toDiagram Y}
    (h : ∀ i, g ≫ mapSpace.precomp (φ i) Y = g' ≫ mapSpace.precomp (φ i) Y) : g = g' := by
  ext l x
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  obtain ⟨i, c, hc⟩ := hφ z.1
  have key := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (ConcreteCategory.congr_hom (NatTrans.congr_app (h i) l) x) d) m)
    ((c, z.2) : ((Canon.mapSpace.corep (J₀ i) ⋙ tensorRight _).obj d).obj m)
  cases z
  subst hc
  exact key

/-- A vertex of a triangle in the first direction. -/
abbrev triangleVertex (v : Fin 3) :
    op (DualPart.cellIndex 2 0) ⟶ op (DualPart.cellIndex 0 0) :=
  Quiver.Hom.op fun j ↦ match j with
    | 0 => SimplexCategory.const ⦋0⦌ ⦋2⦌ v
    | 1 => 𝟙 ⦋0⦌

/-- An edge of a triangle in the first direction. -/
abbrev triangleEdge (v : Fin 3) :
    op (DualPart.cellIndex 2 0) ⟶ op (DualPart.cellIndex 1 0) :=
  Quiver.Hom.op fun j ↦ match j with
    | 0 => SimplexCategory.δ v
    | 1 => 𝟙 ⦋0⦌

/-- The triangle on the top of the corner. -/
abbrev topTriangle : op pairIndex ⟶ op (DualPart.cellIndex 2 0) :=
  pairMap (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)

/-- The bottom and the outer sides are in the boundary. -/
theorem outerBase_le_boundary : outerBase ≤ cornerBoundary :=
  outerBase_le_left.trans (cornerLeft_le.trans cornerSides_le)

variable {J : (Fin 2 → SimplexCategory)ᵒᵖ}

/-- A face of the boundary is outer or one of the triangle. -/
theorem mem_outerBase_or_topTriangle (g : op pairIndex ⟶ J)
    (hg : labelledFace g ∈ cornerBoundary) :
    labelledFace g ∈ outerBase ∨ ∃ a, topTriangle ≫ a = g := by
  by_cases h0 : (0 : Fin 3) ∈ (labelledFace g).1 1
  · have hc : (2 : Fin 4) ∉ (labelledFace g).1 0 := fun e ↦ hg.1.2 ⟨zero_mem_labelledFace g,
      Finset.singleton_subset_iff.2 e, Finset.singleton_subset_iff.2 h0⟩
    have hl : labelledFace g ∈ cornerSides := ⟨hg, fun e ↦
      hg.2 ⟨e.1, e.2.1, Finset.insert_subset h0 e.2.2⟩⟩
    exact Or.inl ⟨⟨⟨hl, fun e ↦ hc (e.2.1 (Finset.mem_insert_self _ _))⟩, hl, fun e ↦
      hc (e.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩, mem_avoiding_mid hc⟩
  · refine Or.inr ?_
    have hle : labelledFace g ∈ boxFaces DualPart.topVertices := by
      refine ⟨fun i x hx ↦ ?_, fun γ _ ↦ Finset.mem_map.2 ⟨γ, Finset.mem_univ _, rfl⟩⟩
      match i, x, hx with
      | 0, x, hx =>
        rcases (by decide : ∀ y : Fin 4, y ∈ ({1, 2, 3} : Finset (Fin 4)) →
          y = 1 ∨ y = 2 ∨ y = 3) x (hg.1.1.1 hx) with rfl | rfl | rfl
        exacts [Finset.mem_map.2 ⟨(0 : Fin 3), Finset.mem_univ _, rfl⟩,
          Finset.mem_map.2 ⟨(1 : Fin 3), Finset.mem_univ _, rfl⟩,
          Finset.mem_map.2 ⟨(2 : Fin 3), Finset.mem_univ _, rfl⟩]
      | 1, x, hx =>
        rcases (by decide : ∀ y : Fin 3, y ∈ ({0, 1} : Finset (Fin 3)) → y = 0 ∨ y = 1)
          x (hg.1.1.2 hx) with rfl | rfl
        exacts [absurd hx h0, Finset.mem_map.2 ⟨(0 : Fin 1), Finset.mem_univ _, rfl⟩]
    obtain ⟨a, ha⟩ := exists_boxMap_eq (v := DualPart.topVertices) (l := op ⦋0⦌) g hle
    exact ⟨a, (congrArg (· ≫ a) boxFace_topVertices.symm).trans ha⟩

/-- The outer part of the triangle is its two outer vertices. -/
theorem faceTrace_outer_top {l : SimplexCategoryᵒᵖ}
    (a : ((Canon.mapSpace.corep (op (DualPart.cellIndex 2 0))).obj J).obj l) :
    (faceTrace outerBase topTriangle topTriangle_mem_cornerBoundary).Mem a ↔
      ∃ (i : Fin 2) (c : op (DualPart.cellIndex 0 0) ⟶ J),
        triangleVertex (![0, 2] i) ≫ c = a := by
  have hmem : ∀ x : Fin 4, x ∈ (labelledFace (topTriangle ≫ a)).1 0 ↔
      ∃ q, (![1, 2, 3] : Fin 3 → Fin 4) ((a.unop 0).toOrderHom q) = x := fun x ↦
    (mem_labelledFace_iff (topTriangle ≫ a) 0 x).trans <| exists_congr fun q ↦ by
      have hv : ∀ v : Fin 3, (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide)
          (by decide)).toOrderHom v = ![1, 2, 3] v :=
        fun v ↦ match v with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
      exact Iff.of_eq (congrArg (· = x) (hv _))
  have h1 : ({1} : Finset (Fin 3)) ⊆ (labelledFace (topTriangle ≫ a)).1 1 :=
    Finset.singleton_subset_iff.2 ((mem_labelledFace_iff _ 1 _).2 ⟨0, rfl⟩)
  constructor
  · intro h
    obtain ⟨⟨⟨⟨-, hlong⟩, -⟩, -⟩, hmid⟩ := h
    have hne : ∀ q, (a.unop 0).toOrderHom q ≠ 1 := fun q e ↦ hmid ⟨zero_mem_labelledFace _,
      Finset.singleton_subset_iff.2 ((hmem 2).2 ⟨q, congrArg ![1, 2, 3] e⟩), h1⟩
    have hcon : ∀ q, (a.unop 0).toOrderHom q = (a.unop 0).toOrderHom 0 := fun q ↦ by
      by_contra e
      refine hlong ⟨zero_mem_labelledFace _, Finset.insert_subset ?_
        (Finset.singleton_subset_iff.2 ?_), h1⟩
      all_goals
        rcases (by decide : ∀ u v : Fin 3, u ≠ 1 → v ≠ 1 → u ≠ v →
          (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)) _ _ (hne q) (hne 0) e with ⟨hu, hv⟩ | ⟨hu, hv⟩
      exacts [(hmem 1).2 ⟨q, congrArg ![1, 2, 3] hu⟩, (hmem 1).2 ⟨0, congrArg ![1, 2, 3] hv⟩,
        (hmem 3).2 ⟨0, congrArg ![1, 2, 3] hv⟩, (hmem 3).2 ⟨q, congrArg ![1, 2, 3] hu⟩]
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, ![0, 2] i = (a.unop 0).toOrderHom 0 :=
      (by decide : ∀ v : Fin 3, v ≠ 1 → ∃ i : Fin 2, ![0, 2] i = v) _ (hne 0)
    refine ⟨i, Quiver.Hom.op fun j ↦ match j with
      | 0 => SimplexCategory.const (J.unop 0) ⦋0⦌ 0
      | 1 => a.unop 1, Quiver.Hom.unop_inj (funext fun j ↦ ?_)⟩
    match j with
    | 0 => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦
        hi.trans (hcon q).symm))
    | 1 => exact Category.comp_id (a.unop 1 : J.unop 1 ⟶ ⦋0⦌)
  · rintro ⟨i, c, rfl⟩
    have hbd := cornerBoundary.lower
      (labelledFace_comp_le topTriangle (triangleVertex (![0, 2] i) ≫ c))
      topTriangle_mem_cornerBoundary
    have hv : ∀ x, x ∈ (labelledFace (topTriangle ≫ triangleVertex (![0, 2] i) ≫ c)).1 0 →
        x = (![1, 2, 3] : Fin 3 → Fin 4) (![0, 2] i) := fun x hx ↦ by
      obtain ⟨q, hq⟩ := (hmem x).1 hx
      exact hq.symm
    have key : ∀ s : Finset (Fin 4), ((2 : Fin 4) ∈ s ∨ ({1, 3} : Finset (Fin 4)) ⊆ s) →
        ¬ s ⊆ (labelledFace (topTriangle ≫ triangleVertex (![0, 2] i) ≫ c)).1 0 :=
      fun s hs hsub ↦ by
      rcases hs with h2 | h13
      · exact (by decide : ∀ j : Fin 2, (2 : Fin 4) ≠ ![1, 2, 3] ((![0, 2] : Fin 2 → Fin 3) j)) i
          (hv _ (hsub h2))
      · exact (by decide : (1 : Fin 4) ≠ 3) ((hv _ (hsub (h13 (Finset.mem_insert_self _ _)))).trans
          (hv _ (hsub (h13 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))).symm)
    have hl : labelledFace (topTriangle ≫ triangleVertex (![0, 2] i) ≫ c) ∈ cornerSides :=
      ⟨hbd, fun e ↦ key _ (Or.inr (Finset.Subset.refl _)) e.2.1⟩
    exact ⟨⟨⟨hl, fun e ↦ key _ (Or.inl (by decide)) e.2.1⟩, hl,
      fun e ↦ key _ (Or.inl (by decide)) e.2.1⟩, fun e ↦ key _ (Or.inl (by decide)) e.2.1⟩

variable (Y : Local.Diagram 2) (y : NUpleSimplicialSpace.Obj Y)

/-- The boundary is its outer part with the triangle attached. -/
instance isIso_outerTriangle :
    IsIso (basedFaceEval Y y outerBase_le_boundary topTriangle topTriangle_mem_cornerBoundary) :=
  isIso_basedFaceEval Y y _ _ _ (fun g hg ↦ mem_outerBase_or_topTriangle g hg) fun a a' e ↦
    boxMap_injective (v := DualPart.topVertices) (l := op ⦋0⦌)
      ((congrArg (· ≫ a) boxFace_topVertices).trans
        (e.trans (congrArg (· ≫ a') boxFace_topVertices).symm) :)

variable {Y} {y} {N MU MV MW : SSet.{0}}

/-- Triangles with outer vertices at the base are constant on the outer part. -/
theorem eq_const_outer_top (eT : N ⟶ Y.obj (op (DualPart.cellIndex 2 0)))
    (hT : ∀ i : Fin 2, eT ≫ Y.map (triangleVertex (![0, 2] i)) = SSet.const (objPoint y _)) :
    (eT ≫ (mapSpace.evalCorep _ Y).inv) ≫
        mapSpace.precomp (faceTrace outerBase topTriangle topTriangle_mem_cornerBoundary).ι Y =
      SSet.const (constVertex _ y) := by
  refine hom_ext_of_ranges (J₀ := fun _ ↦ op (DualPart.cellIndex 0 0))
    (fun i ↦ Local.Sub.lift (Canon.mapSpace.corepMap (triangleVertex (![0, 2] i))) _ fun c ↦
      (faceTrace_outer_top _).2 ⟨i, c, rfl⟩)
    (fun a ↦ (faceTrace_outer_top a.1).1 a.2 |>.imp fun i ⟨c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩) fun i ↦ ?_
  rw [← cancel_mono (mapSpace.evalCorep (op (DualPart.cellIndex 0 0)) Y).hom,
    Category.assoc _ _ (mapSpace.precomp _ Y), ← mapSpace.precomp_comp, SSet.const_comp,
    precomp_constVertex, const_constVertex_evalCorep, Local.Sub.lift_ι, Category.assoc,
    mapSpace.precomp_corepMap, ← hT i]
  simp

/-- **The boundary of a cap with a given triangle**, constant on the bottom and the outer sides. -/
def boundaryReading (eT : N ⟶ Y.obj (op (DualPart.cellIndex 2 0)))
    (hT : ∀ i : Fin 2, eT ≫ Y.map (triangleVertex (![0, 2] i)) = SSet.const (objPoint y _)) :
    N ⟶ mapSpace (shape cornerBoundary).toDiagram Y :=
  faceLift outerBase_le_boundary topTriangle topTriangle_mem_cornerBoundary eT
    (eq_const_outer_top eT hT)

variable {eT : N ⟶ Y.obj (op (DualPart.cellIndex 2 0))}
  (hT : ∀ i : Fin 2, eT ≫ Y.map (triangleVertex (![0, 2] i)) = SSet.const (objPoint y _))

/-- Its triangle is the given one. -/
theorem boundaryReading_faceEval :
    boundaryReading eT hT ≫ faceEval topTriangle topTriangle_mem_cornerBoundary = eT :=
  faceLift_faceEval _ _ _ _ _

/-- The left short edge is the first short edge of the triangle. -/
theorem topEdge_eq_left : topEdge 1 2 (by decide) = topTriangle ≫ triangleEdge 2 :=
  Quiver.Hom.unop_inj (funext fun i ↦ match i with
    | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (x : Fin 2) ↦ by
        fin_cases x <;> rfl))
    | 1 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (_ : Fin 1) ↦ rfl)))

/-- The right short edge is the last short edge of the triangle. -/
theorem topEdge_eq_right : topEdge 2 3 (by decide) = topTriangle ≫ triangleEdge 0 :=
  Quiver.Hom.unop_inj (funext fun i ↦ match i with
    | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (x : Fin 2) ↦ by
        fin_cases x <;> rfl))
    | 1 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (_ : Fin 1) ↦ rfl)))

variable {eL : MU ⟶ Y.obj (op (DualPart.cellIndex 1 0))}
  {eR : MV ⟶ Y.obj (op (DualPart.cellIndex 1 0))}
  {eW : MW ⟶ Y.obj (op (DualPart.cellIndex 0 0))} {u : MU ⟶ MW} {s : MV ⟶ MW}
  {a : N ⟶ MU} {b : N ⟶ MV}
  (hL : eL ≫ Y.map (edgeEnd 0) = SSet.const (objPoint y _))
  (hR : eR ≫ Y.map (edgeEnd 1) = SSet.const (objPoint y _))
  (hu : eL ≫ Y.map (edgeEnd 1) = u ≫ eW) (hs : eR ≫ Y.map (edgeEnd 0) = s ≫ eW)
  (hab : a ≫ u = b ≫ s)

/-- **Its sides are those of the halves** when these are the short edges of the triangle. -/
theorem boundaryReading_sides (ha : eT ≫ Y.map (triangleEdge 2) = a ≫ eL)
    (hb : eT ≫ Y.map (triangleEdge 0) = b ≫ eR) :
    boundaryReading eT hT ≫ mapSpace.precomp (shapeMap cornerSides_le) Y =
      sidesReading hL hR hu hs hab := by
  have base : boundaryReading eT hT ≫ mapSpace.precomp (shapeMap outerBase_le_boundary) Y =
      SSet.const (constVertex (shape outerBase).toDiagram y) := faceLift_base _ _ _ _ _
  refine (isPullback_cornerSides Y).hom_ext ?_ ?_
  · rw [sidesReading_left, Category.assoc, ← mapSpace.precomp_comp]
    refine hom_ext_based (y := y) outerBase_le_left _ topEdge_mem_cornerLeft
      (precomp_base outerBase_le_boundary base (cornerLeft_le.trans cornerSides_le) _ le_rfl)
      ((Category.assoc _ _ _).trans
        ((congrArg (a ≫ ·) lowerReading_outerBase).trans (SSet.comp_const _ _))) ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_
      ((congrArg (a ≫ ·) lowerReading_faceEval).symm.trans (Category.assoc _ _ _).symm))
    refine (congrArg (boundaryReading eT hT ≫ ·) ((precomp_shapeMap_faceEval
      (cornerLeft_le.trans cornerSides_le) _ _).trans
      (faceEval_map _ (triangleEdge 2) topTriangle_mem_cornerBoundary topEdge_eq_left).symm)).trans
        ?_
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ Y.map (triangleEdge 2)) (boundaryReading_faceEval hT))).trans ha
  · rw [sidesReading_right, Category.assoc, ← mapSpace.precomp_comp]
    refine hom_ext_based (y := y) (inf_le_left : rightEdge ⊓ outerBase ≤ rightEdge) _
      topEdge_mem_rightEdge
      (precomp_base outerBase_le_boundary base (rightEdge_le.trans cornerSides_le) _ inf_le_right)
      ((Category.assoc _ _ _).trans
        ((congrArg (b ≫ ·) (faceLift_base _ _ _ _ _)).trans (SSet.comp_const _ _))) ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_
      ((congrArg (b ≫ ·) upperReading_faceEval).symm.trans (Category.assoc _ _ _).symm))
    refine (congrArg (boundaryReading eT hT ≫ ·) ((precomp_shapeMap_faceEval
      (rightEdge_le.trans cornerSides_le) _ _).trans
      (faceEval_map _ (triangleEdge 0) topTriangle_mem_cornerBoundary topEdge_eq_right).symm)).trans
        ?_
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ Y.map (triangleEdge 0)) (boundaryReading_faceEval hT))).trans hb

end TangleGeneral.Values
