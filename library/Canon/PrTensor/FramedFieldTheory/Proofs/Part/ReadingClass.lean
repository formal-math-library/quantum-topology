/-
The markings of the vertices of a change of objects as markings of pointed cells.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.CellBijection
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointValues
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ReadingMarks
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedNaturality

/-!
# Markings at vertices

A vertex of the levels `(a, 0, …, 0)` of a change of objects is read as a pointed simplex of the
pinned 1-cells: its pinned cell, with the pinned edges of its new objects. Its markings are those
of the chain of this simplex.

## Main definitions and results

* `BraidedDualizability.FramedPart.valueSimplex`, `valueSimplex_simplex`, `valueSimplex_point`.
* `BraidedDualizability.FramedPart.valueMarking`, `bijective_valueMarking`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

/-- Families over the point are their values. -/
theorem isIso_evalPoint (Z : SSet.{u}) : IsIso (evalPoint Z) := by
  refine ⟨constFamily Δ[0] Z, ?_, constFamily_evalAt pointVertexZero Z⟩
  refine MonoidalClosed.uncurry_injective ?_
  have h : ∀ {K : SSet.{u}} (φ : K ⟶ (ihom (Δ[0] : SSet.{u})).obj Z),
      MonoidalClosed.uncurry φ = snd _ _ ≫ φ ≫ evalPoint Z := fun {K} φ => by
    rw [comp_evalPoint, ← Category.assoc]
    refine (Category.id_comp _).symm.trans (congrArg (· ≫ _) ?_)
    exact hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  rw [h, h, Category.assoc, constFamily_evalAt, Category.comp_id, Category.id_comp]

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- The evaluation at the point is bijective on cells between marks. -/
theorem bijective_cell_evalMarkMap (hY : ∀ a, IsSegalSpace (Y.obj a))
    (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
    {a b : MarkedBicat (isMarked_pinned_powerSpace hY hc 0)}
    (f g : MarkedArr (isMarked_pinned_powerSpace hY hc 0) a b) :
    Function.Bijective fun α : f.point ⟶ g.point =>
      (evalMarkMap hY hc pointVertexZero).cell α :=
  FramedPart.bijective_cell_pinnedMarkMap (powerEval Y pointVertexZero) hY hc
    (fun b => have : IsIso ((powerEval Y pointVertexZero).app (op ⦋0⦌) |>.app b) :=
      isIso_evalPoint _
      isWeakEquivalence_of_isIso _)
    (fun b => have : IsIso ((powerEval Y pointVertexZero).app (op ⦋1⦌) |>.app b) :=
      isIso_evalPoint _
      isWeakEquivalence_of_isIso _) f g

/-- The value at the point of a constant family. -/
theorem mapPoint_powerEval_familyPoint (z : (Δ[0] : SSet.{u}) ⟶ (Y _⦋0⦌) _⦋0⦌) :
    mapPoint (powerEval Y pointVertexZero) (familyPoint z) = SSet.yonedaEquiv z :=
  (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (curry_fst_evalPoint z))

namespace SimplexFamily

variable (hY : ∀ a, IsSegalSpace (Y.obj a))
  (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) {e : levelPoint Y 0} {a : ℕ}
  (F : SimplexFamily Y e (Δ[0] : SSet.{u}) a)

/-- The pointed simplex of the values of a family over the point. -/
def value : PointedSimplex (isMarked_pinned hY hc) a :=
  (F.pointed (isMarked_pinned_powerSpace hY hc 0)).image (evalMarkMap hY hc pointVertexZero)
    OrderHom.id

/-- The simplex of the values. -/
theorem value_simplex :
    (F.value hY hc).simplex = valuePoint F.simplex F.target F.path F.path_zero F.path_one := by
  have h : SimplexCategory.mkHom (OrderHom.id : Fin (a + 1) →o Fin (a + 1)) = 𝟙 (⦋a⦌) := rfl
  refine Eq.trans ?_ (mapPoint_powerEval_pinnedPowerPoint _ _ _ _ _)
  show levelMap _ _ = _
  rw [h]
  simp only [levelMap, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The base of the values. -/
theorem value_base : (F.value hY hc).base = e :=
  (mapPoint_powerEval_familyPoint _).trans (SSet.yonedaEquiv_const _)

/-- The markings of the chain of a family over the point as markings of that of its values. -/
def valueMarking (y : (F.pointed (isMarked_pinned_powerSpace hY hc 0)).chain.Marking) :
    (F.value hY hc).chain.Marking :=
  PointedChain.transportMarking
    (PointedSimplex.chain_image _ (evalMarkMap hY hc pointVertexZero) OrderHom.id)
    (y.image (evalMarkMap hY hc pointVertexZero) OrderHom.id)

/-- Markings of a family over the point are markings of its values. -/
theorem bijective_valueMarking : Function.Bijective (F.valueMarking hY hc) :=
  (PointedChain.bijective_transportMarking _).comp
    (ChainData.bijective_image (evalMarkMap hY hc pointVertexZero)
      (bijective_cell_evalMarkMap hY hc) _)

end SimplexFamily

end BraidedDualizability.FFT

namespace BraidedDualizability.FramedPart

/-- An equal composite has equal values. -/
theorem app_app_eq_of_comp_eq {X Y Z : SSet.{u}} {h : X ⟶ Y} {g : Y ⟶ Z} {f : X ⟶ Z}
    (e : h ≫ g = f) (x : X _⦋0⦌) : g.app (op ⦋0⦌) (h.app (op ⦋0⦌) x) = f.app (op ⦋0⦌) x :=
  (NatTrans.comp_app_apply h g _ x).symm.trans (congrArg (fun t => t.app (op ⦋0⦌) x) e)

/-- Paths in a power agree when their components agree. -/
theorem pathSpace_power_ext {K X : SSet.{u}} {a : SimplexCategoryᵒᵖ}
    {p q : K ⟶ pathSpace ((vertexPower.obj a).obj X)}
    (h : ∀ v, p ≫ (ihom Δ[1]).map (vertexPower.π a X v) =
      q ≫ (ihom Δ[1]).map (vertexPower.π a X v)) : p = q := by
  refine MonoidalClosed.uncurry_injective (vertexPower.hom_ext fun v => ?_)
  rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right, h v]

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} {m : SegalGamma} {a : ℕ}
  (x : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj ((m, op ⦋a⦌), op ⦋0⦌))

/-- The index of cells, relabelled as that of the levels `(a, 0, …, 0)`. -/
abbrev rowIndexHom (n : ℕ) (a : SimplexCategory) : cellIndex n a ⦋0⦌ ⟶
    (consFunctor (n + 1)).obj (a, (consFunctor n).obj (⦋0⦌, zeroIndex n)) :=
  (simplexIndexIso n a).hom ≫
    (consFunctor (n + 1)).map (Prod.mkHom (𝟙 a) (relabelFirst n (zeroIndex (n + 1))))

/-- The vertex at the index of cells. -/
def rowCell :
    (((repointed A (pointingTarget τ)).obj m).obj (op (cellIndex n ⦋a⦌ ⦋0⦌))) _⦋0⦌ :=
  (((repointed A (pointingTarget τ)).obj m).map (rowIndexHom n ⦋a⦌).op).app (op ⦋0⦌) x

/-- The components of the vertex. -/
abbrev rowPoint : ((pointedRow τ).obj (m, op ⦋a⦌)) _⦋0⦌ :=
  ((rowComparison τ).app (m, op ⦋a⦌)).app (op ⦋0⦌) x

/-- The element of a vertex. -/
abbrev vertexElement :
    (simplices (rowObjects (repointed A (pointingTarget τ)))).Elements :=
  ⟨((m, op ⦋a⦌), op ⦋0⦌), x⟩

theorem yonedaEquiv_elementMap_comp {Z : SSet.{u}} (f : (pointedRow τ).obj (m, op ⦋a⦌) ⟶ Z) :
    SSet.yonedaEquiv (elementMap (vertexElement x) ≫ f) = f.app (op ⦋0⦌) (rowPoint x) := by
  refine (SSet.yonedaEquiv_comp _ f).trans (congrArg (f.app (op ⦋0⦌)) ?_)
  exact (SSet.yonedaEquiv_comp _ _).trans
    (congrArg (((rowComparison τ).app (m, op ⦋a⦌)).app (op ⦋0⦌)) (Equiv.apply_symm_apply _ x))

/-- The relabelling of the later indices. -/
abbrev rowTail : (op (zeroIndex (n + 1)) : (Fin (n + 1) → SimplexCategory)ᵒᵖ) ⟶
    op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋0⦌ i.succ :=
  (Quiver.Hom.op (X := fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋0⦌ i.succ) (Y := zeroIndex (n + 1))
    fun _ => SimplexCategory.const _ ⦋0⦌ 0)

theorem repointedPoint_rowCell :
    repointedPoint (rowCell x) =
      ((hoPullbackFunctor (vertexLegs A) (markLegs A (pointingTarget τ))).map
        (Prod.mkHom (𝟙 (m, op ⦋a⦌)) rowTail)).app (op ⦋0⦌) (rowPoint x) := by
  let H := hoPullbackFunctor (vertexLegs A) (markLegs A (pointingTarget τ))
  let x : (H.obj ((m, op ⦋a⦌), op ((consFunctor n).obj (⦋0⦌, zeroIndex n)))) _⦋0⦌ := x
  refine (congrArg (fun t => t.app (op ⦋0⦌) x)
    (repointed_map_eq (pointingTarget τ) m (rowIndexHom n ⦋a⦌))).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => t.app (op ⦋0⦌) x) (H.map_comp
    (Prod.mkHom (𝟙 (m, op ⦋a⦌)) (relabelFirst n (zeroIndex (n + 1))).op)
    (Prod.mkHom (𝟙 (m, op ⦋a⦌)) rowTail)))
  refine congrArg (fun t => (H.map t).app (op ⦋0⦌) x) (Prod.ext (Prod.ext ?_ ?_) ?_)
  · exact (Category.comp_id _).symm
  · refine Eq.trans ?_ (Category.comp_id _).symm
    rfl
  · refine Quiver.Hom.unop_inj (funext fun i => ?_)
    refine Fin.cases ?_ (fun _ => ?_) i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

theorem repointedObject_rowCell (v : Fin (a + 1)) :
    repointedObject (rowCell x) v =
      SSet.yonedaEquiv (readPoint (elementMap (vertexElement x)) v) := by
  let H := hoPullbackFunctor (vertexLegs A) (markLegs A (pointingTarget τ))
  let s := hoPullbackFunctor.snd (vertexLegs A) (markLegs A (pointingTarget τ))
  rw [repointedObject, repointedPoint_rowCell]
  refine Eq.trans ?_ (yonedaEquiv_elementMap_comp x _).symm
  refine app_app_eq_of_comp_eq (?_ : _ = _) _
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ vertexPower.π (op ⦋a⦌) (Q.obj m) v) (s.naturality _)).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (s.app _ ≫ ·) ?_)
  refine (uncurry_vertexPowers_map_π (Q ⋙ Functor.const _) (𝟙 m) (𝟙 (op ⦋a⦌)) rowTail v).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.comp_id _).trans
    (CategoryTheory.Functor.map_id Q m))).trans (Category.comp_id _)

theorem repointedCell_rowCell :
    repointedCell (rowCell x) = SSet.yonedaEquiv (readCell (elementMap (vertexElement x))) := by
  let H := hoPullbackFunctor (vertexLegs A) (markLegs A (pointingTarget τ))
  let s := hoPullbackFunctor.fst (vertexLegs A) (markLegs A (pointingTarget τ))
  refine Eq.trans ?_ (yonedaEquiv_elementMap_comp x _).symm
  rw [repointedCell_eq, repointedPoint_rowCell]
  refine (congrArg (fun t => t.app (op ⦋0⦌) (rowPoint x)) (?_ :
    H.map (Prod.mkHom (𝟙 (m, op ⦋a⦌)) rowTail) ≫ s.app _ ≫
        (A.obj m).map (relabelFirst (n + 1) (cellIndex n ⦋a⦌ ⦋0⦌)).op =
      s.app _ ≫ (A.obj m).map (simplexIndexIso n ⦋a⦌).hom.op))
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (A.obj m).map _) (s.naturality _)).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (s.app _ ≫ ·) ?_)
  let k : (Fin (n + 1) → SimplexCategory)ᵒᵖ := op fun i => cellIndex n ⦋a⦌ ⦋0⦌ i.succ
  let c : (consFunctor (n + 1)).obj (⦋a⦌, k.unop) ⟶
      (consFunctor (n + 1)).obj (⦋a⦌, zeroIndex (n + 1)) :=
    (consFunctor (n + 1)).map (Prod.mkHom (𝟙 ⦋a⦌) rowTail.unop)
  refine Eq.trans (b := (A.obj m).map c.op ≫
    (A.obj m).map (relabelFirst (n + 1) (cellIndex n ⦋a⦌ ⦋0⦌)).op) ?_ ?_
  · refine congrArg (· ≫ _) ?_
    show (((A.map (𝟙 m)).app _) ≫ ((((splitFirst (n + 1)).obj (A.obj m)).map (𝟙 (op ⦋a⦌))).app _)) ≫
      (((splitFirst (n + 1)).obj (A.obj m)).obj (op ⦋a⦌)).map rowTail = _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      NatTrans.id_app]
    exact (congrArg (· ≫ _) (Category.comp_id _)).trans (Category.id_comp _)
  · refine ((A.obj m).map_comp _ _).symm.trans
      (congrArg (fun t => (A.obj m).map (Quiver.Hom.op t)) (funext fun i => ?_))
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (Category.comp_id (X := (⦋a⦌ : SimplexCategory)) (Y := ⦋a⦌) _).trans rfl
    · exact SimplexCategory.isTerminalZero.hom_ext _ _

theorem objectMark_rowCell (v : Fin (a + 1)) :
    objectMark (pointingTarget τ) m (repointedObject (rowCell x) v) =
      SSet.yonedaEquiv (pointEdgeMap (τ := τ) (readPoint (elementMap (vertexElement x)) v) ≫
        FFT.vertexMap ((A.obj m).cells 1) (1 : Fin 2)) := by
  let r := readPoint (elementMap (vertexElement x)) v
  let z₀ := (τ.app m).app (op ⦋0⦌) (SSet.yonedaEquiv r)
  have hcell : SSet.yonedaEquiv (pointEdgeMap (τ := τ) r) = pointCell z₀ :=
    (SSet.yonedaEquiv_comp _ _).trans (NatTrans.comp_app_apply _ _ _ _)
  refine Eq.trans (b := pointEnd z₀) ?_ ((SSet.yonedaEquiv_comp _ _).trans ((congrArg _ hcell).trans
    ((levelMap_ends (pointCell z₀)).2.trans (pointEnd_eq z₀).symm))).symm
  rw [repointedObject_rowCell]
  refine (map_app_map_app (A.obj m) (simplexIndexIso n ⦋0⦌).inv (simplexIndexIso n ⦋0⦌).hom
    (pointEnd z₀)).trans ?_
  rw [Iso.hom_inv_id, op_id, (A.obj m).map_id]
  rfl

theorem repointedPath_rowCell (v : Fin (a + 1)) :
    repointedPathMap (rowCell x) ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋a⦌) _ v) =
      readPath (elementMap (vertexElement x)) v := by
  let C : (SegalGamma × SimplexCategoryᵒᵖ) × (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
    Functor.uncurry.obj (Functor.uncurry.obj (zeroRow A ⋙ vertexPowers (n + 1)))
  let c : ((m, op ⦋a⦌), op (zeroIndex (n + 1))) ⟶
      ((m, op ⦋a⦌), op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋0⦌ i.succ) :=
    Prod.mkHom (𝟙 (m, op ⦋a⦌)) rowTail
  have hC : C.map c ≫ (vertexPower.obj (op ⦋a⦌)).map (zeroRowMap m ⦋a⦌ ⦋0⦌) ≫
      vertexPower.π (op ⦋a⦌) _ v = vertexPower.π (op ⦋a⦌) _ v ≫
        (A.obj m).map (simplexIndexIso n ⦋0⦌).hom.op := by
    refine (congrArg (C.map c ≫ ·) (vertexPower.map_π (zeroRowMap m ⦋a⦌ ⦋0⦌) v)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ zeroRowMap m ⦋a⦌ ⦋0⦌)
      (uncurry_vertexPowers_map_π (zeroRow A) (𝟙 m) (𝟙 (op ⦋a⦌)) rowTail v)).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (vertexPower.π (op ⦋a⦌) _ v ≫ ·) ?_)
    rw [show (zeroRow A).map (𝟙 m) = 𝟙 _ from CategoryTheory.Functor.map_id _ _, NatTrans.id_app]
    refine (congrArg (· ≫ zeroRowMap m ⦋a⦌ ⦋0⦌) (Category.id_comp _)).trans ?_
    refine ((A.obj m).map_comp _ _).symm.trans
      (congrArg (fun t => (A.obj m).map (Quiver.Hom.op t)) (funext fun i => ?_))
    refine Fin.cases ?_ (fun _ => ?_) i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _
  refine eq_of_comp_yonedaEquiv (Eq.trans ?_ (yonedaEquiv_elementMap_comp x _).symm)
  rw [repointedPathMap, repointedPoint_rowCell, Category.assoc, Category.assoc,
    ← (ihom Δ[1]).map_comp]
  refine (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (SSet.yonedaEquiv_const _)).trans ?_)
  refine (congrArg (((ihom Δ[1]).map _).app (op ⦋0⦌))
    (path_map_hoPullbackFunctor (vertexLegs A) (markLegs A (pointingTarget τ)) c
      (rowPoint x))).trans ?_
  refine (NatTrans.comp_app_apply ((ihom Δ[1]).map (C.map c)) _ _ _).symm.trans ?_
  refine Eq.trans ?_ (NatTrans.comp_app_apply (hoPullback.path _ _) _ _ (rowPoint x)).symm
  have e : (ihom Δ[1]).map (C.map c) ≫ (ihom Δ[1]).map ((vertexPower.obj (op ⦋a⦌)).map
      (zeroRowMap m ⦋a⦌ ⦋0⦌) ≫ vertexPower.π (op ⦋a⦌) _ v) = (ihom Δ[1]).map
        (vertexPower.π (op ⦋a⦌) _ v ≫ (A.obj m).map (simplexIndexIso n ⦋0⦌).hom.op) :=
    ((ihom Δ[1]).map_comp _ _).symm.trans (congrArg (ihom Δ[1]).map hC)
  exact ConcreteCategory.congr_hom (congrArg (fun t => t.app (op ⦋0⦌)) e) _

variable (hA : ∀ m, IsNUpleSegal (A.obj m))

include hA in
/-- The rows of the 1-cells are Segal spaces. -/
theorem cellsRow (m : SegalGamma) (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace (((A.obj m).cells 1).obj b) :=
  (hA m).isSegalSpace_cells_row (by omega) b

include hA in
/-- The columns of the 1-cells are Segal spaces. -/
theorem cellsColumn (m : SegalGamma) (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((A.obj m).cells 1 ⋙ (evaluation _ _).obj b) :=
  (hA m).isSegalSpace_cells_column one_pos (by omega) b

/-- The marked 1-cells. -/
abbrev cellsMarked (m : SegalGamma) : IsMarked (pinnedMark ((A.obj m).cells 1)) :=
  isMarked_pinned (cellsRow hA m) (cellsColumn hA m)

/-- **The pointed simplex of a vertex.** -/
def valueSimplex : FFT.PointedSimplex (cellsMarked hA m) a :=
  (readFamily (elementMap (vertexElement x))).value (cellsRow hA m) (cellsColumn hA m)

/-- The simplex is the pinned cell. -/
theorem valueSimplex_simplex : (valueSimplex x hA).simplex = repointedPin (rowCell x) := by
  refine (FFT.SimplexFamily.value_simplex _ _ _).trans
    (congrArg SSet.yonedaEquiv (hoPullback.hom_ext ?_ ?_ ?_))
  · refine (hoPullback.mk_fst _ _ _ _ _).trans (Eq.trans ?_ (hoPullback.mk_fst _ _ _ _ _).symm)
    rw [repointedCell_rowCell]
    exact eq_const_yonedaEquiv _
  · refine (hoPullback.mk_snd _ _ _ _ _).trans (Eq.trans ?_ (hoPullback.mk_snd _ _ _ _ _).symm)
    refine vertexPower.hom_ext fun v => ?_
    refine (vertexPower.lift_π _ _).trans (Eq.trans ?_ (vertexPower.lift_π _ _).symm)
    rw [objectMark_rowCell]
    rfl
  · refine (hoPullback.mk_path _ _ _ _ _).trans (Eq.trans ?_ (hoPullback.mk_path _ _ _ _ _).symm)
    refine pathSpace_power_ext fun v => ?_
    refine (pathSpace.ofHom_map _ _).trans ((congrArg pathSpace.ofHom
      (vertexPower.lift_π _ v)).trans ((FFT.ofHom_swapPath_evalPoint _).trans ?_))
    exact (repointedPath_rowCell x v).symm

/-- The base is the image of the unit. -/
theorem valueSimplex_base : (valueSimplex x hA).base = baseVertex A e m :=
  FFT.SimplexFamily.value_base _ _ _

/-- The points are the pinned edges of the new objects. -/
theorem valueSimplex_point (v : Fin (a + 1)) :
    (valueSimplex x hA).point v =
      pointEdge ((τ.app m).app (op ⦋0⦌) (repointedObject (rowCell x) v)) := by
  rw [repointedObject_rowCell]
  exact mapPoint_powerEval_pointEdge _ _ _
    ((readFamily (elementMap (vertexElement x))).pointPaths_zero v)
    ((readFamily (elementMap (vertexElement x))).pointPaths_one v) rfl rfl rfl rfl

/-- **The marking of the pointed simplex of a marked vertex.** -/
def valueMarking (y : (readingMarks hA).obj (vertexElement x)) :
    (valueSimplex x hA).chain.Marking :=
  (readFamily (elementMap (vertexElement x))).valueMarking (cellsRow hA m) (cellsColumn hA m) y

/-- Markings of a vertex are markings of its pointed simplex. -/
theorem bijective_valueMarking : Function.Bijective (valueMarking x hA) :=
  (readFamily (elementMap (vertexElement x))).bijective_valueMarking _ _

end BraidedDualizability.FramedPart

end
