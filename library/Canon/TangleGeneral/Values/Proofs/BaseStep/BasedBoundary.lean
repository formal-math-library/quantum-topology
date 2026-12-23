import Canon.TangleGeneral.Values.Proofs.BaseStep.Boundary
import Canon.TangleGeneral.Values.Proofs.Pointed.CornerEdges
import Canon.TangleGeneral.Values.Proofs.Pointed.SolidReverse

/-!
# Based boundaries from triangles at the base, and based edges

A triangle with all three vertices at the base object gives a boundary of a cap which is constant
there on the base of the corner, and so a based boundary.  An edge with both ends at the base gives
a based edge, uniquely.  Reading a plane backwards in its second direction keeps the triangles and
edges of its first one.

## Main definitions

* `TangleGeneral.Values.triangleBased`: the based boundary with a given triangle.
* `TangleGeneral.Values.basedEdge`: the based edge with a given value.
* `TangleGeneral.Values.basedEdgeMap`: based edges along a map of values keeping based ends.
* `TangleGeneral.Values.reversedBasedEdge`: based edges in a plane read backwards.

## Main results

* `TangleGeneral.Values.triangleBased_faceEval`: its values at the faces of the triangle.
* `TangleGeneral.Values.isIso_basedEdgeMap`
* `TangleGeneral.Values.reverse_comp_based`: reading backwards keeps faces at the base.
* `TangleGeneral.Values.isWeakEquivalence_triangleBased_reversed`: **a triangle with both short
  edges an equivalence** gives, read backwards, one to the based boundaries.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (pairIndex cornerBoundary)
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open CobordismGeneral.Values (revDirections revMap_of_ne)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- The vertex between the short edges is the middle one of the triangle on the top. -/
theorem midVertex_eq_topTriangle : midVertex = topTriangle ≫ triangleVertex 1 :=
  Quiver.Hom.unop_inj (funext fun i ↦ match i with
    | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (_ : Fin 1) ↦ rfl))
    | 1 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (_ : Fin 1) ↦ rfl)))

/-- It lies in the base of the corner. -/
theorem midVertex_mem_cornerBase : labelledFace midVertex ∈ cornerBase := by
  rw [midVertex_eq_left]
  exact (faceTrace_mem_iff_left (l := op ⦋0⦌) (h := topEdge_mem_cornerLeft) (edgeEnd 1)).2
    fun _ _ ↦ rfl

/-- The bottom and the outer sides lie in the base. -/
theorem outerBase_le_cornerBase : outerBase ≤ cornerBase :=
  inf_le_left

section Triangle

variable (Y : Local.Diagram 2) (y : NUpleSimplicialSpace.Obj Y)

/-- The base is its outer part with the vertex between the short edges attached. -/
instance isIso_outerBaseMid :
    IsIso (basedFaceEval Y y outerBase_le_cornerBase midVertex midVertex_mem_cornerBase) := by
  refine isIso_basedFaceEval Y y _ _ _ (fun g hg ↦ ?_) fun a a' _ ↦ Quiver.Hom.unop_inj
    (funext fun i ↦ match i with
      | 0 => SimplexCategory.isTerminalZero.hom_ext _ _
      | 1 => SimplexCategory.isTerminalZero.hom_ext _ _)
  by_cases h : (2 : Fin 4) ∈ (labelledFace g).1 0 ∧ (1 : Fin 3) ∈ (labelledFace g).1 1
  · obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, h2⟩, -⟩, -⟩, h23⟩, -, h12⟩ := hg
    have h₁ : ({1} : Finset (Fin 3)) ⊆ (labelledFace g).1 1 := Finset.singleton_subset_iff.2 h.2
    refine Or.inr (exists_midVertex_comp g ?_ ?_)
    · exact (by decide : ∀ a : Finset (Fin 4), a ⊆ {1, 2, 3} → ¬({2, 3} ⊆ a) → ¬({1, 2} ⊆ a) →
        2 ∈ a → a ⊆ {2}) _ ha (fun e ↦ h23 ⟨zero_mem_labelledFace g, e, h₁⟩)
        (fun e ↦ h12 ⟨zero_mem_labelledFace g, e, h₁⟩) h.1
    · exact (by decide : ∀ b : Finset (Fin 3), b ⊆ {0, 1} → ¬({0} ⊆ b) → b ⊆ {1}) _ hb
        fun e ↦ h2 ⟨zero_mem_labelledFace g, Finset.singleton_subset_iff.2 h.1, e⟩
  · exact Or.inl ⟨hg, fun e ↦ h ⟨e.2.1 (Finset.mem_singleton_self _),
      e.2.2 (Finset.mem_singleton_self _)⟩⟩

variable {Y y} {M : SSet.{0}} {eT : M ⟶ Y.obj (op (DualPart.cellIndex 2 0))}
  (hT : ∀ i : Fin 2, eT ≫ Y.map (triangleVertex (![0, 2] i)) = SSet.const (objPoint y _))
  (hmid : eT ≫ Y.map (triangleVertex 1) = SSet.const (objPoint y _))

include hmid in
/-- A triangle with all vertices at the base has a boundary based on the base of the corner. -/
theorem boundaryReading_cornerBase :
    boundaryReading eT hT ≫ mapSpace.precomp (shapeMap cornerBase_le_boundary) Y =
      SSet.const (constVertex (shape cornerBase).toDiagram y) := by
  refine hom_ext_based (y := y) outerBase_le_cornerBase midVertex midVertex_mem_cornerBase
    (precomp_base outerBase_le_boundary (faceLift_base _ _ _ _ _) cornerBase_le_boundary _ le_rfl)
    (by rw [SSet.const_comp, precomp_constVertex]) ?_
  refine ((Category.assoc _ _ _).trans (congrArg (boundaryReading eT hT ≫ ·)
    ((precomp_shapeMap_faceEval cornerBase_le_boundary _ _).trans
      (faceEval_map _ (triangleVertex 1) topTriangle_mem_cornerBoundary
        midVertex_eq_topTriangle).symm))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (boundaryReading_faceEval hT)).trans hmid)).trans ?_
  rw [faceEval, ← Category.assoc, SSet.const_comp, precomp_constVertex,
    const_constVertex_evalCorep]

/-- **The based boundary with a given triangle**, all three vertices at the base. -/
def triangleBased : M ⟶ basedMaps cornerBase_le_boundary Y y :=
  pullback.lift (boundaryReading eT hT) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
    ((boundaryReading_cornerBase hT hmid).trans (SSet.comp_const _ _).symm)

/-- Its boundary is that of the triangle. -/
theorem triangleBased_fst : triangleBased hT hmid ≫ pullback.fst _ _ = boundaryReading eT hT :=
  pullback.lift_fst _ _ _

/-- **Its values at the faces of the triangle.** -/
theorem triangleBased_faceEval {J : (Fin 2 → SimplexCategory)ᵒᵖ} {f : op pairIndex ⟶ J}
    (h : labelledFace f ∈ cornerBoundary) (a : op (DualPart.cellIndex 2 0) ⟶ J)
    (e : f = topTriangle ≫ a) :
    triangleBased hT hmid ≫ basedFaceEval Y y cornerBase_le_boundary f h ≫ pullback.fst _ _ ≫
        (mapSpace.evalCorep J Y).hom = eT ≫ Y.map a := by
  refine (congrArg (triangleBased hT hmid ≫ ·)
    ((pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (triangleBased_fst hT hmid))).trans ?_
  exact (congrArg (boundaryReading eT hT ≫ ·)
    (faceEval_map _ a topTriangle_mem_cornerBoundary e).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Y.map a) (boundaryReading_faceEval hT)))

end Triangle

section Edges

variable {Y Y' : Local.Diagram 2} {y : NUpleSimplicialSpace.Obj Y}
  {y' : NUpleSimplicialSpace.Obj Y'} {M : SSet.{0}} {J : (Fin 2 → SimplexCategory)ᵒᵖ}

/-- Based maps with the same value are equal. -/
theorem basedOn_hom_ext {S : Local.Sub (mapSpace.corep J)} {g g' : M ⟶ basedOn S Y y}
    (e : g ≫ pullback.fst _ _ ≫ (mapSpace.evalCorep J Y).hom =
      g' ≫ pullback.fst _ _ ≫ (mapSpace.evalCorep J Y).hom) : g = g' := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rwa [← cancel_mono (mapSpace.evalCorep J Y).hom, Category.assoc, Category.assoc]

variable {S : Local.Sub (mapSpace.corep (op (DualPart.cellIndex 1 0)))}
  (hS : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (a : ((mapSpace.corep (op (DualPart.cellIndex 1 0))).obj J).obj l),
    S.Mem a ↔ IsConstant (a.unop 0))

include hS in
/-- The ends of a based edge are the base. -/
theorem basedOn_edgeEnd (i : Fin 2) :
    ((pullback.fst _ _ : basedOn S Y y ⟶ _) ≫ (mapSpace.evalCorep _ Y).hom) ≫
        Y.map (edgeEnd i) = SSet.const (objPoint y _) := by
  have hm : ∀ {d : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (c : ((mapSpace.corep (op (DualPart.cellIndex 0 0))).obj d).obj l),
      S.Mem (((mapSpace.corepMap (edgeEnd i)).app d).app l c) := fun c ↦
    (hS _).2 fun _ _ ↦ rfl
  rw [Category.assoc, ← mapSpace.precomp_corepMap,
    show mapSpace.corepMap (edgeEnd i) = Local.Sub.lift (mapSpace.corepMap (edgeEnd i)) S hm ≫ S.ι
      from (Local.Sub.lift_ι _ _ hm).symm,
    mapSpace.precomp_comp, Category.assoc, ← Category.assoc, pullback.condition, Category.assoc,
    ← Category.assoc (SSet.const _), SSet.const_comp, precomp_constVertex,
    const_constVertex_evalCorep, SSet.comp_const]

variable (S y) in
include hS in
/-- **The based edge with a given value**, both ends at the base. -/
def basedEdge (e : M ⟶ Y.obj (op (DualPart.cellIndex 1 0)))
    (he : ∀ i, e ≫ Y.map (edgeEnd i) = SSet.const (objPoint y _)) : M ⟶ basedOn S Y y :=
  pullback.lift (e ≫ (mapSpace.evalCorep _ Y).inv) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
    (by
      rw [SSet.comp_const]
      refine hom_ext_of_ranges (J₀ := fun _ ↦ op (DualPart.cellIndex 0 0))
        (fun i ↦ Local.Sub.lift (mapSpace.corepMap (edgeEnd i)) S fun c ↦ (hS _).2 fun _ _ ↦ rfl)
        (fun a ↦ ?_) fun i ↦ ?_
      · obtain ⟨c, hc⟩ := (exists_edgeEnd_comp_iff ((a.1.unop 0).toOrderHom 0) a.1).2
          fun q ↦ (hS a.1).1 a.2 q 0
        exact ⟨_, c, Subtype.ext hc⟩
      · rw [← cancel_mono (mapSpace.evalCorep (op (DualPart.cellIndex 0 0)) Y).hom,
          Category.assoc _ _ (mapSpace.precomp _ Y), ← mapSpace.precomp_comp, SSet.const_comp,
          precomp_constVertex, const_constVertex_evalCorep, Local.Sub.lift_ι, Category.assoc,
          mapSpace.precomp_corepMap, ← he i]
        simp)

/-- Its value is the given one. -/
theorem basedEdge_value (e : M ⟶ Y.obj (op (DualPart.cellIndex 1 0)))
    (he : ∀ i, e ≫ Y.map (edgeEnd i) = SSet.const (objPoint y _)) :
    basedEdge y S hS e he ≫ pullback.fst _ _ ≫ (mapSpace.evalCorep _ Y).hom = e := by
  rw [basedEdge, pullback.lift_fst_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable (S) in
include hS in
/-- **Based edges along a map of values** keeping ends at the base. -/
def basedEdgeMap (φ : Y.obj (op (DualPart.cellIndex 1 0)) ⟶ Y'.obj (op (DualPart.cellIndex 1 0)))
    (hφ : ∀ {M : SSet.{0}} (e : M ⟶ Y.obj (op (DualPart.cellIndex 1 0))) (i : Fin 2),
      e ≫ Y.map (edgeEnd i) = SSet.const (objPoint y _) →
        (e ≫ φ) ≫ Y'.map (edgeEnd i) = SSet.const (objPoint y' _)) :
    basedOn S Y y ⟶ basedOn S Y' y' :=
  basedEdge y' S hS ((pullback.fst _ _ ≫ (mapSpace.evalCorep _ Y).hom) ≫ φ)
    fun i ↦ hφ _ i (basedOn_edgeEnd hS i)

/-- It is an isomorphism along one with an inverse keeping ends at the base. -/
theorem isIso_basedEdgeMap
    (φ : Y.obj (op (DualPart.cellIndex 1 0)) ≅ Y'.obj (op (DualPart.cellIndex 1 0)))
    (hφ : ∀ {M : SSet.{0}} (e : M ⟶ Y.obj (op (DualPart.cellIndex 1 0))) (i : Fin 2),
      e ≫ Y.map (edgeEnd i) = SSet.const (objPoint y _) →
        (e ≫ φ.hom) ≫ Y'.map (edgeEnd i) = SSet.const (objPoint y' _))
    (hφ' : ∀ {M : SSet.{0}} (e : M ⟶ Y'.obj (op (DualPart.cellIndex 1 0))) (i : Fin 2),
      e ≫ Y'.map (edgeEnd i) = SSet.const (objPoint y' _) →
        (e ≫ φ.inv) ≫ Y.map (edgeEnd i) = SSet.const (objPoint y _)) :
    IsIso (basedEdgeMap S hS φ.hom hφ) := by
  refine ⟨basedEdgeMap S hS φ.inv hφ', basedOn_hom_ext ?_, basedOn_hom_ext ?_⟩ <;>
    simp only [Category.assoc, basedEdgeMap, basedEdge_value, Category.id_comp]
  · rw [reassoc_of% basedEdge_value (y := y') hS, Category.assoc]
    simp
  · rw [reassoc_of% basedEdge_value (y := y) hS, Category.assoc]
    simp

end Edges

section Reverse

variable {Y Y' : Local.Diagram 2} {y : NUpleSimplicialSpace.Obj Y}
  {y' : NUpleSimplicialSpace.Obj Y'}

/-- Reading backwards in the second direction keeps maps of the first one. -/
theorem reverse_map_eq {a b : ℕ}
    (f : op (DualPart.cellIndex a 0) ⟶ op (DualPart.cellIndex b 0)) :
    (Values.reverse 1 Y).map f = Y.map f :=
  congrArg Y.map (Quiver.Hom.unop_inj (funext fun i ↦ match i with
    | 0 => revMap_of_ne (i := (1 : Fin 2)) f.unop (j := 0) (by decide)
    | 1 => SimplexCategory.isTerminalZero.hom_ext _ _))

variable (ρ : Values.reverse 1 Y ≅ Y')
  (hy : (ρ.hom.app (op (zeroIndex 2))).app (op ⦋0⦌) y = y')

include hy in
/-- It keeps the degenerate points. -/
theorem reverse_objPoint (a : ℕ) :
    (ρ.hom.app (op (DualPart.cellIndex a 0))).app (op ⦋0⦌)
      (objPoint y (op (DualPart.cellIndex a 0))) = objPoint y' _ := by
  subst hy
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (ρ.hom.naturality (toZero (DualPart.cellIndex a 0)).op) (op ⦋0⦌)) _)
  exact congrArg (fun t ↦ (ρ.hom.app _).app (op ⦋0⦌) ((Y.map t).app (op ⦋0⦌) y))
    (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))

include hy in
/-- **It keeps faces at the base.** -/
theorem reverse_comp_based {a b : ℕ} {M : SSet.{0}}
    {e : M ⟶ Y.obj (op (DualPart.cellIndex a 0))}
    {f : op (DualPart.cellIndex a 0) ⟶ op (DualPart.cellIndex b 0)}
    (he : e ≫ Y.map f = SSet.const (objPoint y _)) :
    (e ≫ ρ.hom.app (op (DualPart.cellIndex a 0))) ≫ Y'.map f = SSet.const (objPoint y' _) := by
  refine (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) ((ρ.hom.naturality f).symm.trans
    (congrArg (· ≫ _) (reverse_map_eq f)))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he).trans ?_)
  exact (SSet.const_comp _ _).trans (congrArg SSet.const (reverse_objPoint ρ hy b))

include hy in
/-- **And the other way round.** -/
theorem reverse_inv_comp_based {a b : ℕ} {M : SSet.{0}}
    {e : M ⟶ Y'.obj (op (DualPart.cellIndex a 0))}
    {f : op (DualPart.cellIndex a 0) ⟶ op (DualPart.cellIndex b 0)}
    (he : e ≫ Y'.map f = SSet.const (objPoint y' _)) :
    (e ≫ ρ.inv.app (op (DualPart.cellIndex a 0))) ≫ Y.map f = SSet.const (objPoint y _) := by
  refine (cancel_mono (ρ.hom.app (op (DualPart.cellIndex b 0)))).1 ?_
  refine Eq.trans ?_ ((SSet.const_comp _ _).trans
    (congrArg SSet.const (reverse_objPoint ρ hy b))).symm
  refine Eq.trans ?_ he
  refine (Category.assoc _ _ _).trans ((congrArg ((e ≫ ρ.inv.app _) ≫ ·)
    ((congrArg (· ≫ ρ.hom.app (op (DualPart.cellIndex b 0)))
      (reverse_map_eq (Y := Y) f).symm).trans
      (ρ.hom.naturality f))).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (e ≫ ·) (Iso.inv_hom_id_app_assoc ρ _ _))

variable {S : Local.Sub (mapSpace.corep (op (DualPart.cellIndex 1 0)))}
  (hS : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (a : ((mapSpace.corep (op (DualPart.cellIndex 1 0))).obj J).obj l),
    S.Mem a ↔ IsConstant (a.unop 0))

variable (S) in
include hy in
/-- **Based edges read backwards.** -/
def reversedBasedEdge : basedOn S Y y ⟶ basedOn S Y' y' :=
  basedEdgeMap (Y := Y) (y := y) S hS (ρ.app (op (DualPart.cellIndex 1 0))).hom
    fun _ _ he ↦ reverse_comp_based ρ hy he

/-- Its value is the value read backwards. -/
theorem reversedBasedEdge_value :
    reversedBasedEdge ρ hy S hS ≫ pullback.fst _ _ ≫ (mapSpace.evalCorep _ Y').hom =
      ((pullback.fst _ _ : basedOn S Y y ⟶ _) ≫ (mapSpace.evalCorep _ Y).hom) ≫
        ρ.hom.app (op (DualPart.cellIndex 1 0)) :=
  basedEdge_value hS _ fun i ↦ reverse_comp_based ρ hy (basedOn_edgeEnd hS i)

/-- It is an isomorphism. -/
theorem isIso_reversedBasedEdge : IsIso (reversedBasedEdge ρ hy S hS) :=
  isIso_basedEdgeMap (Y := Y) (y := y) hS (ρ.app (op (DualPart.cellIndex 1 0)))
    (fun _ _ he ↦ reverse_comp_based ρ hy he) fun _ _ he ↦ reverse_inv_comp_based ρ hy he

variable {M : SSet.{0}} {eT : M ⟶ Y.obj (op (DualPart.cellIndex 2 0))}
  (hT : ∀ i : Fin 2, (eT ≫ ρ.hom.app (op (DualPart.cellIndex 2 0))) ≫
    Y'.map (triangleVertex (![0, 2] i)) = SSet.const (objPoint y' _))
  (hmid : (eT ≫ ρ.hom.app (op (DualPart.cellIndex 2 0))) ≫ Y'.map (triangleVertex 1) =
    SSet.const (objPoint y' _))

/-- **The edges of a triangle read backwards are its edges read backwards.** -/
theorem triangleBased_reversed_faceEval {f : op pairIndex ⟶ op (DualPart.cellIndex 1 0)}
    (h : labelledFace f ∈ cornerBoundary)
    (a : op (DualPart.cellIndex 2 0) ⟶ op (DualPart.cellIndex 1 0)) (e : f = topTriangle ≫ a)
    (hS : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : ((mapSpace.corep (op (DualPart.cellIndex 1 0))).obj J).obj l),
      (faceTrace cornerBase f h).Mem z ↔ IsConstant (z.unop 0))
    (g : M ⟶ basedOn (faceTrace cornerBase f h) Y y)
    (hg : eT ≫ Y.map a = g ≫ pullback.fst _ _ ≫ (mapSpace.evalCorep _ Y).hom) :
    triangleBased hT hmid ≫ basedFaceEval Y' y' cornerBase_le_boundary f h =
      g ≫ reversedBasedEdge ρ hy _ hS := by
  refine basedOn_hom_ext ?_
  refine ((Category.assoc _ _ _).trans (triangleBased_faceEval _ _ h a e)).trans ?_
  rw [Category.assoc g, reversedBasedEdge_value]
  refine (Category.assoc _ _ _).trans ((congrArg (eT ≫ ·) ((ρ.hom.naturality a).symm.trans
    (congrArg (· ≫ _) (reverse_map_eq a)))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg).trans ?_)
  exact (Category.assoc _ _ _).trans rfl

variable (hY' : IsPlane Y')
  {gL : M ⟶ basedOn (faceTrace cornerBase (topEdge 1 2 (by decide))
    (CobordismLow.Local.cornerSides_le (CobordismLow.Local.cornerLeft_le topEdge_mem_cornerLeft)))
      Y y}
  (hgL : eT ≫ Y.map (triangleEdge 2) = gL ≫ pullback.fst _ _ ≫ (mapSpace.evalCorep _ Y).hom)
  {gR : M ⟶ basedOn (faceTrace cornerBase (topEdge 2 3 (by decide))
    (CobordismLow.Local.cornerSides_le rightEdge_mem_sides)) Y y}
  (hgR : eT ≫ Y.map (triangleEdge 0) = gR ≫ pullback.fst _ _ ≫ (mapSpace.evalCorep _ Y).hom)

include hy hgL hgR hY' in
/-- **A triangle with both short edges an equivalence** is one, read backwards, to the based
boundaries. -/
theorem isWeakEquivalence_triangleBased_reversed (hg : Canon.IsWeakEquivalence
    (CartesianMonoidalCategory.lift gL gR)) :
    Canon.IsWeakEquivalence (triangleBased hT hmid) := by
  refine (Bridge.isWeakEquivalence_iff _).2 (HigherCat.IsWeakEquivalence.of_comp_right
    ((Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_basedShortEdges hY' y'))
    ((Bridge.isWeakEquivalence_iff _).1 ?_))
  rw [CartesianMonoidalCategory.comp_lift,
    triangleBased_reversed_faceEval ρ hy hT hmid _ _ topEdge_eq_left
      (fun a ↦ faceTrace_mem_iff_left a) gL hgL,
    triangleBased_reversed_faceEval ρ hy hT hmid _ _ topEdge_eq_right
      (fun a ↦ faceTrace_mem_iff_right a) gR hgR, ← CartesianMonoidalCategory.lift_map]
  exact hg.comp (Canon.IsWeakEquivalence.tensorHom
    (@Canon.IsWeakEquivalence.of_isIso _ _ _ (isIso_reversedBasedEdge ρ hy _))
    (@Canon.IsWeakEquivalence.of_isIso _ _ _ (isIso_reversedBasedEdge ρ hy _)))

include hy hgL in
/-- Its left short edge is one when the edge is. -/
theorem isWeakEquivalence_comp_triangleBased_left {M' : SSet.{0}} (u : M' ⟶ M)
    (hu : Canon.IsWeakEquivalence (u ≫ gL)) :
    Canon.IsWeakEquivalence (u ≫ triangleBased hT hmid ≫
      basedFaceEval Y' y' cornerBase_le_boundary (topEdge 1 2 (by decide))
        (CobordismLow.Local.cornerSides_le
          (CobordismLow.Local.cornerLeft_le topEdge_mem_cornerLeft))) := by
  rw [triangleBased_reversed_faceEval ρ hy hT hmid _ _ topEdge_eq_left
    (fun a ↦ faceTrace_mem_iff_left a) gL hgL, ← Category.assoc]
  exact hu.comp (@Canon.IsWeakEquivalence.of_isIso _ _ _ (isIso_reversedBasedEdge ρ hy _))

end Reverse

end TangleGeneral.Values
