import Canon.CobordismGeneral.Algebras.Proofs.Reflect.PinnedEdges
import Canon.CobordismLurie.HomotopyBicategory.Proofs.Comparison
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.LabelledArrows
import Canon.StandardForms.AnySize.Proofs.OnObjectsFixedEnds

/-!
# A family of objects in the homotopy 2-category

The full sub-(∞,2)-category on a family of objects of a 2-fold Segal space `X` has a bicategory of its
own, with the labels of the family as objects. It is the full sub-2-category of the homotopy
2-category of `X` on the objects of the family: both map to one bicategory, the second by a
biequivalence, the first by equivalences on categories of 1-morphisms, and a label goes where its
object goes.

## Main results

* `StandardForms.AnySize.isEquivalence_hom_onObjectsMarkMap`
* `StandardForms.AnySize.exists_fullSubBicategory`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge CobordismLurie CobordismLurie.HomotopyBicategory
open CobordismProgram.Noncompact (cellLevel labelledPins labelLeg labelRows labelsLeg labelsToMarks)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

noncomputable section

namespace StandardForms.AnySize

variable (X : NUpleSimplicialSpace.{w} 2) {ι : Type w}

/-- A level with the first entry apart as one of the cells. -/
def levelIso (a b : SimplexCategoryᵒᵖ) :
    X.obj (op ((consFunctor 1).obj (a.unop, fun _ => b.unop))) ≅ ((X.cells 1).obj a).obj b :=
  X.mapIso (cellLevel a.unop b.unop).op

/-- The marks of the labels. -/
def labelMarks (x : ι → X.Obj) (p : ι) : levelPoint (X.cells 1) 0 :=
  (levelIso X (op ⦋0⦌) (op ⦋0⦌)).hom.app (op ⦋0⦌)
    ((X.map (toZero ((consFunctor 1).obj (⦋0⦌, fun _ => ⦋0⦌))).op).app (op ⦋0⦌) (x p))

variable (x : ι → X.Obj)

/-- A level with the first entry apart keeps the vertices. -/
theorem levelIso_vertexLeg (a b : SimplexCategoryᵒᵖ) :
    (Functor.uncurry.map ((vertexMaps 1).app ((splitFirst 1).obj X))).app
          (a, op fun _ => b.unop) ≫
        (vertexPower.obj a).map (levelIso X (op ⦋0⦌) b).hom =
      (levelIso X a b).hom ≫ ((vertexLeg (X.cells 1)).app a).app b := by
  refine vertexPower.hom_ext fun v ↦ ?_
  have e : (cellLevel ⦋0⦌ b.unop).hom ≫
      (consFunctor 1).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ a.unop v)
        (𝟙 (fun _ : Fin 1 => b.unop))) =
      (cellIndexFunctor 1 2).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ a.unop v) (𝟙 b.unop)) ≫
        (cellLevel a.unop b.unop).hom :=
    funext fun i ↦ match i with
      | ⟨0, _⟩ => (Category.id_comp (SimplexCategory.const ⦋0⦌ a.unop v)).trans
          (Category.comp_id (SimplexCategory.const ⦋0⦌ a.unop v)).symm
      | ⟨1, _⟩ => rfl
  exact (mapOp_comp X _ _).symm.trans ((congrArg (fun t => X.map t.op) e).trans (mapOp_comp X _ _))

/-- A level with the first entry apart keeps the points of the labels. -/
theorem levelIso_labelLeg (a b : SimplexCategoryᵒᵖ) :
    (Functor.uncurry.map ((vertexPowers 1).map (labelPoints X x))).app (a, op fun _ => b.unop) ≫
        (vertexPower.obj a).map (levelIso X (op ⦋0⦌) b).hom =
      𝟙 _ ≫ ((labelLeg (labelMarks X x)).app a).app b := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun g ↦ funext fun v ↦ ?_)
  let i : ι := g v
  let c : SimplexCategory.mk 0 ⟶ ⦋0⦌ := 𝟙 _
  let φ : (cellIndexFunctor 1 2).obj (⦋0⦌, b.unop) ⟶
      (consFunctor 1).obj (⦋0⦌, fun _ => b.unop) := (cellLevel ⦋0⦌ b.unop).hom
  let φ₀ : (cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌) ⟶
      (consFunctor 1).obj (⦋0⦌, fun _ => ⦋0⦌) := (cellLevel ⦋0⦌ ⦋0⦌).hom
  let β : (cellIndexFunctor 1 2).obj (⦋0⦌, b.unop) ⟶ (cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌) :=
    (cellIndexFunctor 1 2).map
      (Prod.mkHom (𝟙 ⦋0⦌) (SimplexCategory.const b.unop ⦋0⦌ 0))
  let τ := toZero ((consFunctor 1).obj (⦋0⦌, fun _ : Fin 1 => b.unop))
  let τ₀ := toZero ((consFunctor 1).obj (⦋0⦌, fun _ : Fin 1 => ⦋0⦌))
  have key : ∀ {A B : Fin 2 → SimplexCategory} (f : A ⟶ B) (z : (X.obj (op B)) _⦋0⦌),
      (X.map f.op).app d ((X.obj (op B)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op z) =
        (X.obj (op A)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op ((X.map f.op).app _ z) :=
    fun f z ↦ ConcreteCategory.congr_hom ((X.map f.op).naturality _) z
  show (X.map φ.op).app d ((X.obj (op _)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      ((X.map τ.op).app (op ⦋0⦌) (x i))) =
    (X.map β.op).app d ((X.obj (op _)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      ((X.map φ₀.op).app (op ⦋0⦌) ((X.map τ₀.op).app (op ⦋0⦌) (x i))))
  rw [key, key]
  refine congrArg _ ?_
  have e : ∀ {A B D : Fin 2 → SimplexCategory} (f : A ⟶ B) (g : B ⟶ D)
      (z : (X.obj (op D)) _⦋0⦌), (X.map f.op).app (op ⦋0⦌) ((X.map g.op).app (op ⦋0⦌) z) =
        (X.map (f ≫ g).op).app (op ⦋0⦌) z := fun f g z ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (mapOp_comp X f g) (op ⦋0⦌)) z).symm
  rw [e, e, e]
  exact congrArg (fun t => (X.map t.op).app (op ⦋0⦌) (x i)) (hom_zeroIndex_ext _ _)

/-- The full sub-(∞,2)-category on a family as labelled pins, at one level. -/
def onObjectsLevel (a b : SimplexCategoryᵒᵖ) :
    ((onObjects X x).obj a).obj b ⟶ ((labelledPins (labelMarks X x)).obj a).obj b :=
  hoPullback.map (levelIso X a b).hom (𝟙 _) ((vertexPower.obj a).map (levelIso X (op ⦋0⦌) b).hom)
    (levelIso_vertexLeg X a b) (levelIso_labelLeg X x a b)

/-- The full sub-(∞,2)-category on a family as labelled pins. -/
def onObjectsPins : onObjects X x ⟶ labelledPins (labelMarks X x) where
  app a :=
    { app := onObjectsLevel X x a
      naturality := fun b b' ψ ↦ by
        simp only [onObjectsLevel, onObjects, labelledPins, hoPullbackRows, hoPullbackFunctor,
          Functor.comp_map, Functor.comp_obj, Functor.curry_obj_obj_map, Functor.whiskeringLeft]
        erw [hoPullback.map_comp, hoPullback.map_comp]
        refine hoPullback.map_congr _ _ ?_ ?_ ?_
        · have e : (cellIndexFunctor 1 2).map (Prod.mkHom (𝟙 a.unop) ψ.unop) ≫
              (cellLevel a.unop b.unop).hom = (cellLevel a.unop b'.unop).hom ≫
                (consFunctor 1).map (Prod.mkHom (𝟙 a.unop)
                  (fun _ => ψ.unop : (fun _ : Fin 1 => b'.unop) ⟶ (fun _ => b.unop))) :=
            funext fun i ↦ match i with
              | ⟨0, _⟩ => rfl
              | ⟨1, _⟩ => (Category.comp_id ψ.unop).trans (Category.id_comp ψ.unop).symm
          simp
          exact (mapOp_comp X _ _).symm.trans
            ((congrArg (fun t => X.map t.op) e.symm).trans (mapOp_comp X _ _))
        · simp
          rfl
        · simp
          refine ((vertexPower.obj a).map_comp _ _).symm.trans
            (Eq.trans (congrArg (vertexPower.obj a).map ?_) ((vertexPower.obj a).map_comp _ _))
          have e : (cellIndexFunctor 1 2).map (Prod.mkHom (𝟙 ⦋0⦌) ψ.unop) ≫
              (cellLevel ⦋0⦌ b.unop).hom = (cellLevel ⦋0⦌ b'.unop).hom ≫
                (consFunctor 1).map (Prod.mkHom (𝟙 ⦋0⦌)
                  (fun _ => ψ.unop : (fun _ : Fin 1 => b'.unop) ⟶ (fun _ => b.unop))) :=
            funext fun i ↦ match i with
              | ⟨0, _⟩ => rfl
              | ⟨1, _⟩ => (Category.comp_id ψ.unop).trans (Category.id_comp ψ.unop).symm
          exact (mapOp_comp X _ _).symm.trans
            ((congrArg (fun t => X.map t.op) e.symm).trans (mapOp_comp X _ _)) }
  naturality a a' φ := by
    refine NatTrans.ext (funext fun b ↦ ?_)
    simp only [onObjectsLevel, onObjects, labelledPins, hoPullbackRows, hoPullbackFunctor,
      hoPullbackFunctor.map, Functor.comp_map, Functor.comp_obj,
      Functor.whiskeringLeft, NatTrans.comp_app]
    erw [hoPullback.map_comp, hoPullback.map_comp]
    refine hoPullback.map_congr _ _ ?_ ?_ ?_
    · have e : (cellIndexFunctor 1 2).map (Prod.mkHom φ.unop (𝟙 b.unop)) ≫
          (cellLevel a.unop b.unop).hom = (cellLevel a'.unop b.unop).hom ≫
            (consFunctor 1).map (Prod.mkHom φ.unop (𝟙 (fun _ : Fin 1 => b.unop))) :=
        funext fun i ↦ match i with
          | ⟨0, _⟩ => (Category.comp_id φ.unop).trans (Category.id_comp φ.unop).symm
          | ⟨1, _⟩ => rfl
      simp
      exact (mapOp_comp X _ _).symm.trans
        ((congrArg (fun t => X.map t.op) e.symm).trans (mapOp_comp X _ _))
    · simp
      rfl
    · simp
      rfl
    all_goals exact ((Functor.uncurry.map _).naturality _).symm

/-- It consists of all the cells with these ends. -/
instance : IsIso (onObjectsPins X x) := by
  have : ∀ a, IsIso ((onObjectsPins X x).app a) := fun a ↦ by
    have : ∀ b, IsIso (((onObjectsPins X x).app a).app b) := fun b ↦ by
      have h₁ : IsComponentInclusion (levelIso X a b).hom := .of_isIso _
      have h₃ : IsComponentInclusion
          ((vertexPower.obj a).map (levelIso X (op ⦋0⦌) b).hom) := .of_isIso _
      refine h₁.isIso_hoPullback_map (.of_isIso (𝟙 _)) h₃ (levelIso_vertexLeg X a b)
        (levelIso_labelLeg X x a b) (fun y ↦ ⟨y, rfl⟩) fun y _ ↦
          ⟨((levelIso X a b).inv).app (op ⦋0⦌) y, ?_⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (levelIso X a b).inv_hom_id _) y
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The full sub-(∞,2)-category on a family in the pinned cells: labels go to the marks of their
objects. -/
def onObjectsToCells : onObjects X x ⟶ pinned (X.cells 1) :=
  onObjectsPins X x ≫ labelsToMarks (labelMarks X x)

/-- The labels of the vertices. -/
def onObjectsLabelsLeg : onObjects X x ⟶ vertexRows (discreteSpace ι) :=
  onObjectsPins X x ≫ labelsLeg (labelMarks X x)

/-- The labels of the vertices of a point. -/
abbrev labelsOn {a : ℕ} (y : levelPoint (onObjects X x) a) : Fin (a + 1) → ι :=
  (((onObjectsLabelsLeg X x).app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) y

/-- Labels go along operators. -/
theorem labelsOn_levelMap {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) (y : levelPoint (onObjects X x) a)
    (v : Fin (c + 1)) : labelsOn X x (levelMap θ y) v = labelsOn X x y (θ.toOrderHom v) :=
  congrFun (congrArg (fun f => (f.app (op ⦋0⦌)).app (op ⦋0⦌) y)
    ((onObjectsLabelsLeg X x).naturality θ.op)) v

/-- The label of an object is its mark. -/
theorem labelsOn_zero (y : levelPoint (onObjects X x) 0) :
    labelsOn X x y 0 = markOf (onObjectsMark X x) y :=
  congrFun (congrArg (fun t => t.app (op ⦋0⦌) y) ((hoPullback.map_snd _ _ _
    (levelIso_vertexLeg X (op ⦋0⦌) (op ⦋0⦌)) (levelIso_labelLeg X x (op ⦋0⦌) (op ⦋0⦌))).trans
      (Category.comp_id _))) (0 : Fin 1)

variable {X}

/-- The cells between labelled objects are levelwise the homotopy pullback of all cells along the
marks of the labels. -/
theorem isHomotopyPullback_onObjectsToCells (hr : ∀ a, IsSegalSpace ((X.cells 1).obj a))
    (a b : SimplexCategoryᵒᵖ) :
    IsHomotopyPullback (((onObjectsToCells X x).app a).app b)
      (((onObjectsLabelsLeg X x).app a).app b) (((marksLeg (X.cells 1)).app a).app b)
      (((labelRows (labelMarks X x)).app a).app b) := by
  have := (hr a).kanComplex_obj b
  have := (hr (op ⦋0⦌)).kanComplex_obj b
  have := discrete_kanComplex.{w} (levelPoint (X.cells 1) 0)
  have := discrete_kanComplex.{w} ι
  have : SSet.KanComplex ((marksRow (X.cells 1) a).obj b) :=
    kanComplex_vertexPower a (discrete.obj (levelPoint (X.cells 1) 0))
  have : SSet.KanComplex (((vertexRows (discreteSpace ι)).obj a).obj b) :=
    kanComplex_vertexPower a (discrete.obj ι)
  have : SSet.KanComplex (((vertexRows ((X.cells 1) _⦋0⦌)).obj a).obj b) :=
    kanComplex_vertexPower a (((X.cells 1) _⦋0⦌).obj b)
  have h := isHomotopyPullback_hoPullback_map_snd (((vertexLeg (X.cells 1)).app a).app b)
    (((markLeg (X.cells 1)).app a).app b) (((labelRows (labelMarks X x)).app a).app b)
  exact (isHomotopyPullback_iff_of_isWeakEquivalence
    (ω := ((onObjectsPins X x).app a).app b) (isWeakEquivalence_of_isIso _)
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) (isWeakEquivalence_id _)
    (Category.comp_id _) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.assoc _ _ _).trans ((congrArg (((onObjectsPins X x).app a).app b ≫ ·) h.w).trans
      (Category.assoc _ _ _).symm)) h.w).2 h

variable (hX : IsNFoldSegal X)

/-- The map of marked spaces from a family of objects to all objects. -/
def onObjectsMarkMap : MarkMap (isMarked_onObjects x hX.1) (isMarked_pinnedCells (n := 0) hX) where
  space := onObjectsToCells X x
  marks := labelMarks X x
  markOf_mapPoint y :=
    (congrFun (congrArg (fun t => t.app (op ⦋0⦌) y) (isHomotopyPullback_onObjectsToCells x
      (isSegalSpace_cellsOne_row (n := 0) hX) (op ⦋0⦌) (op ⦋0⦌)).w) (0 : Fin 1)).trans
        (congrArg (labelMarks X x) (labelsOn_zero X x y))

/-- The labels of a 1-morphism. -/
theorem labelsOn_edge {i j : MarkedBicat (isMarked_onObjects x hX.1)} (f : i ⟶ j) :
    labelsOn X x (MarkedArr.edge f) = ![i.mark, j.mark] := by
  funext v
  match v with
  | (0 : Fin 2) =>
    exact (labelsOn_levelMap X x (SimplexCategory.δ (1 : Fin 2)) (MarkedArr.edge f) 0).symm.trans
      ((labelsOn_zero X x _).trans (MarkedArr.start_eq f))
  | (1 : Fin 2) =>
    exact (labelsOn_levelMap X x (SimplexCategory.δ (0 : Fin 2)) (MarkedArr.edge f) 0).symm.trans
      ((labelsOn_zero X x _).trans (MarkedArr.end_eq f))

/-- A row of families of labels is constant discrete. -/
def labelsRowMap : (vertexRows (discreteSpace ι)).obj (op ⦋1⦌) ⟶ discreteSpace (Fin 2 → ι) where
  app _ := { app := fun _ => ↾fun x => x }

/-- **The 1-morphisms between two labels are those between their objects.** -/
theorem isEquivalence_hom_onObjectsMarkMap (i j : MarkedBicat (isMarked_onObjects x hX.1)) :
    ((onObjectsMarkMap x hX).homFunctor i j).IsEquivalence := by
  let R := (vertexRows (discreteSpace ι)).obj (op ⦋1⦌)
  let Λ := (onObjectsLabelsLeg X x).app (op ⦋1⦌)
  have hr := isSegalSpace_cellsOne_row (n := 0) hX
  have hR : IsSegalSpace R := isSegalSpace_comp_vertexPower_obj (isSegalSpace_discreteSpace _) _
  have hs : ∀ b, IsWeakEquivalence ((labelsRowMap (ι := ι)).app b) := fun b =>
    @isWeakEquivalence_of_isIso _ _ _ ⟨{ app := fun _ => ↾fun x => x }, rfl, rfl⟩
  have H := isHomotopyPullback_onObjectsToCells x hr (op ⦋1⦌)
  have bij := bijective_mapπ₀_pair (marksRowMap (X.cells 1) (op ⦋1⦌))
    ((isMarked_onObjects x hX.1).row _) (isSegalSpace_pinned_row hr _) hR
    (isSegalSpace_marksRow (X.cells 1) _) (isWeakEquivalence_marksRowMap (X.cells 1) _) H
  have hl : ∀ f g : i ⟶ j, labelsOn X x (MarkedArr.edge f) = labelsOn X x (MarkedArr.edge g) :=
    fun f g => (labelsOn_edge x hX f).trans (labelsOn_edge x hX g).symm
  have : ((onObjectsMarkMap x hX).homFunctor i j).Faithful :=
    ⟨fun {f g} c c' e => (bij (MarkedArr.edge f) (MarkedArr.edge g)).1 (Prod.ext e
      (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (arrow_ext_of_discrete labelsRowMap hR hs
        (a := (HoPoint.arrow c).map Λ) (b := (HoPoint.arrow c').map Λ) rfl rfl)).2)).2))⟩
  have : ((onObjectsMarkMap x hX).homFunctor i j).Full := by
    refine ⟨fun {f g} k => ?_⟩
    obtain ⟨d⟩ : Nonempty (SSet.π₀ (mapSpace R ((Λ.app (op ⦋0⦌)).app (op ⦋0⦌) (MarkedArr.edge f))
        ((Λ.app (op ⦋0⦌)).app (op ⦋0⦌) (MarkedArr.edge g)))) := by
      rw [show (Λ.app (op ⦋0⦌)).app (op ⦋0⦌) (MarkedArr.edge f) =
        (Λ.app (op ⦋0⦌)).app (op ⦋0⦌) (MarkedArr.edge g) from hl f g]
      exact ⟨SSet.π₀.mk (mapSpace.idPoint _ _)⟩
    obtain ⟨c, hc⟩ := (bij (MarkedArr.edge f) (MarkedArr.edge g)).2 (k, d)
    exact ⟨c, congrArg Prod.fst hc⟩
  have : ((onObjectsMarkMap x hX).homFunctor i j).EssSurj := by
    refine ⟨fun g => ?_⟩
    obtain ⟨e, he, hm⟩ := exists_point_of_cover
      (fun l => ((isSegalSpace_pinned_row hr _).kanComplex_obj l)) (fun l => hR.kanComplex_obj l)
      (fun l => (isSegalSpace_marksRow (X.cells 1) (op ⦋1⦌)).kanComplex_obj l) H
      (MarkedArr.edge g) ![i.mark, j.mark] (congrArg SSet.π₀.mk
        ((marksOf_edge hr (isSegalSpace_cellsOne_column (n := 0) hX) g).trans (funext fun v => by
          fin_cases v <;> rfl)))
    have hm' : labelsOn X x e = ![i.mark, j.mark] := funext fun v => by
      have : SSet.KanComplex (discrete.obj ι) := discrete_kanComplex _
      obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq (discrete.obj ι)
        (π₀_mk_app_eq (vertexPower.π (op ⦋1⦌) (discrete.obj ι) v) hm)
      exact γ.src_eq.symm.trans γ.tgt_eq
    let E : MarkedArr (isMarked_onObjects x hX.1) i j :=
      ⟨e, (labelsOn_zero X x _).symm.trans ((labelsOn_levelMap X x _ e 0).trans (congrFun hm' 0)),
        (labelsOn_zero X x _).symm.trans ((labelsOn_levelMap X x _ e 0).trans (congrFun hm' 1))⟩
    obtain ⟨k⟩ := HoPoint.nonempty_iso_of_π₀_eq
      (hZ := (isMarked_pinnedCells (n := 0) hX).isPinned.segal 1)
      (p := ⟨mapPoint (onObjectsToCells X x) e⟩) (q := MarkedArr.point g) he
    exact ⟨E, ⟨isoOfCell (f := (onObjectsMarkMap x hX).arr E) k⟩⟩
  exact {}

/-- The mark of a label is that of its object. -/
theorem labelMarks_eq_cellMark (p : ι) : labelMarks X x p = cellMark (n := 0) X (x p) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (mapOp_comp X _ _) (op ⦋0⦌))
    (x p)).symm.trans ?_
  exact congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) (x p)) (hom_zeroIndex_ext _ _)

/-- **The bicategory of a family of objects is a full sub-2-category of the homotopy 2-category.** Let
`X` be a 2-fold Segal space and `x` a family of its objects. The homotopy 2-category of `X` maps to a
bicategory by a biequivalence `G`, and the bicategory of the full sub-(∞,2)-category on the family maps
there by `F`, which is an equivalence on categories of 1-morphisms and sends a label to the image of
its object under `G`. -/
theorem exists_fullSubBicategory :
    ∃ (F : Pseudofunctor (MarkedBicat (isMarked_onObjects x hX.1))
        (MarkedBicat (isMarked_pinnedCells (n := 0) hX)))
      (G : Pseudofunctor (HomotopyBicategory (n := 0) X hX)
        (MarkedBicat (isMarked_pinnedCells (n := 0) hX))),
      (∀ i j, (F.toPrelaxFunctor.mapFunctor i j).IsEquivalence) ∧
      (∀ a b, (G.toPrelaxFunctor.mapFunctor a b).IsEquivalence) ∧ Function.Surjective G.obj ∧
      ∀ i, F.obj i = G.obj ⟨x i.mark⟩ :=
  ⟨(onObjectsMarkMap x hX).pseudofunctor, (cellsComparison (n := 0) hX).pseudofunctor,
    isEquivalence_hom_onObjectsMarkMap x hX, isEquivalence_hom_cellsComparison (n := 0) hX,
    surjective_obj_cellsComparison (n := 0) hX,
    fun i => congrArg MarkedBicat.mk (labelMarks_eq_cellMark x i.mark)⟩

end StandardForms.AnySize
