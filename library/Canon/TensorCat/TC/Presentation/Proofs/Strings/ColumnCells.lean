import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.MoritaExhaustive
import Canon.TensorCat.TC.Presentation.Proofs.Strings.AnchoredModel

/-!
# The cells of the replaced columns

The replaced columns of a diagram of strings are Segal spaces in all directions whose paths are the
equivalences of strings.  The anchored strings map to them, and the images of the cells of cell data
exhaust the components of their objects and of their morphisms of every dimension.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.

## Main definitions and results

* `Canon.TensorMoritaDiagram.columnMap`: the map of the anchored strings.
* `Canon.TensorMoritaCellData.isExhaustive_cellsMap_columnMap`: the cells exhaust the columns.
-/

universe w u

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial Opposite

namespace Canon

namespace MultiSimplicialSpace

variable {n : ℕ} {X B : MultiSimplicialSpace.{u} (n + 2)} (v : classify 1 X ⟶ B)
  [∀ k, SSet.Quasicategory ((directionVertices 1 X).obj k)] (x y : X.Object)

/-- The classified morphisms mapped to a space that the classification maps to. -/
def classifiedHomMap : classify 0 (Hom x y) ⟶
    Hom ((classifyObject 1 x).map v) ((classifyObject 1 y).map v) :=
  classifyHomSecond x y ≫ mapHom v _ _

variable (hX : IsInjectivelyFibrant X) (M N : (Hom x y).Object)
  [∀ k, SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj k)]

/-- The 2-morphisms mapped to a space that the classification maps to. -/
def homHomMap : Hom M N ⟶ Hom ((classifyObject 0 M).map (classifiedHomMap v x y))
    ((classifyObject 0 N).map (classifiedHomMap v x y)) :=
  homToClassify M N (isInjectivelyFibrant_hom x y hX) ≫ mapHom (classifiedHomMap v x y) _ _

section

variable (hv : IsLevelwiseWeakEquivalence v) (hB : IsInjectivelyFibrant B)
  (hXS : IsSegalAlong 1 X) (hE : HasFibrantEnds (classify 1 X))

include hv hB hXS hE hX

omit [∀ k, SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj k)] in
/-- The classified morphisms are weakly equivalent to the morphisms of a replacement of the
classification. -/
theorem isLevelwiseWeakEquivalence_classifiedHomMap :
    IsLevelwiseWeakEquivalence (classifiedHomMap v x y) := fun k ↦ by
  have := isIso_classifyHomSecond x y (preimage_core_secondVertices_le hX hXS x y)
  exact (IsWeakEquivalence.of_isIso ((classifyHomSecond x y).app k)).comp
    (isLevelwiseWeakEquivalence_mapHom_of_fibrant hv (kanComplex_classify hXS) hE hB _ _ k)

/-- The 2-morphisms are weakly equivalent to those of a replacement of the classification. -/
theorem isLevelwiseWeakEquivalence_homHomMap :
    IsLevelwiseWeakEquivalence (homHomMap v x y hX M N) := fun k ↦
  have hH := isSegalAlong_hom hX (j := 0) hXS x y
  (isLevelwiseWeakEquivalence_homToClassify M N _ hH.isSegalSpace_slice k).comp
    (isLevelwiseWeakEquivalence_mapHom_of_fibrant
      (isLevelwiseWeakEquivalence_classifiedHomMap v x y hX hv hB hXS hE)
      (kanComplex_classify hH) (hasFibrantEnds_classify hH) (isInjectivelyFibrant_hom _ _ hB)
      _ _ k)

end

omit [∀ k, SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj k)] in
variable {x y} in
/-- The classified morphism of a vertex of morphisms goes to the vertex it gives in the
classification in the second direction. -/
theorem classifyHomSecond_app_zero {k : MultiSimplex (n + 1)}
    (z : ((classify 0 (Hom x y)).obj (op k)) _⦋0⦌) (e : ((Hom x y).obj (op k)) _⦋0⦌)
    (hz : z.1 = ihomVertex (selfSimplex 0 e))
    (w : ((classify 1 X).obj (op ((MultiSimplex.cons (n + 1)).obj (⦋1⦌, k)))) _⦋0⦌)
    (hw : w.1 = ihomVertex (selfSimplex 1 (k := (MultiSimplex.cons (n + 1)).obj (⦋1⦌, k)) e.1)) :
    (((classifyHomSecond x y).app (op k)).app (op ⦋0⦌) z).1 = w := by
  let K := (MultiSimplex.cons (n + 1)).obj (⦋1⦌, k)
  refine Subtype.ext (Eq.trans ?_ hw.symm)
  refine (congrArg (((ihom (SSet.stdSimplex.{u}.obj (k 0))).map
    ((secondVertices X x y).app (op k))).app _) hz).trans
    ((ihom_map_app_ihomVertex _ _).trans (congrArg ihomVertex ?_))
  refine (SSet.yonedaEquiv_symm_comp _ _).trans
    (congrArg (SSet.yonedaEquiv (X := (directionVertices 1 X).obj (op K)) (n := k 0)).symm ?_)
  refine (Functor.map_comp_apply (X ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
    _ _ e.1).symm.trans ?_
  refine congrArg (fun g : (directionFunctor 1 K).obj (k 0) ⟶ K ↦
    (X.map g.op).app (op ⦋0⦌) e.1) (funext fun j ↦ ?_)
  cases j using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases with
    | zero => exact Category.id_comp (GammaSpace.directionSelf 0 k 0)
    | succ l => exact Category.id_comp (GammaSpace.directionSelf 0 k l.succ)

omit [∀ k, SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj k)] in
variable {x y} in
/-- The classified morphism of a vertex of morphisms goes to the vertex it gives. -/
theorem classifiedHomMap_app_zero {k : MultiSimplex (n + 1)}
    (z : ((classify 0 (Hom x y)).obj (op k)) _⦋0⦌) (e : ((Hom x y).obj (op k)) _⦋0⦌)
    (hz : z.1 = ihomVertex (selfSimplex 0 e))
    (w : ((classify 1 X).obj (op ((MultiSimplex.cons (n + 1)).obj (⦋1⦌, k)))) _⦋0⦌)
    (hw : w.1 = ihomVertex (selfSimplex 1 (k := (MultiSimplex.cons (n + 1)).obj (⦋1⦌, k)) e.1)) :
    (((classifiedHomMap v x y).app (op k)).app (op ⦋0⦌) z).1 =
      (v.app (op ((MultiSimplex.cons (n + 1)).obj (⦋1⦌, k)))).app (op ⦋0⦌) w :=
  congrArg ((v.app (op ((MultiSimplex.cons (n + 1)).obj (⦋1⦌, k)))).app (op ⦋0⦌))
    (classifyHomSecond_app_zero z e hz w hw)

omit [∀ k, SSet.Quasicategory ((directionVertices 1 X).obj k)] in
/-- Families of objects and of morphisms between them that exhaust a space with one direction
exhaust every injectively fibrant space weakly equivalent to it. -/
theorem exhausts_map_of_isLevelwiseWeakEquivalence {V V' : MultiSimplicialSpace.{u} 1} {Φ : V ⟶ V'}
    (hΦ : IsLevelwiseWeakEquivalence Φ) (hV : IsInjectivelyFibrant V)
    (hV' : IsInjectivelyFibrant V') {ι : Type*} {τ : ι → ι → Type*} (f : ι → V.Object)
    (t : ∀ {i j}, τ i j → (Hom (f i) (f j)).Object)
    (h : (Function.Surjective fun i ↦ SSet.π₀.mk (f i)) ∧
      (∀ i j, Function.Bijective fun a : τ i j ↦ SSet.π₀.mk (t a)) ∧
        ∀ {i j} (a : τ i j), IsWeakEquivalence
          (terminal.from (componentsSubcomplex _ {SSet.π₀.mk (t a)} : SSet))) :
    (Function.Surjective fun i ↦ SSet.π₀.mk ((f i).map Φ)) ∧
      (∀ i j, Function.Bijective fun a : τ i j ↦ SSet.π₀.mk ((t a).map (mapHom Φ _ _))) ∧
        ∀ {i j} (a : τ i j), IsWeakEquivalence (terminal.from
          (componentsSubcomplex _ {SSet.π₀.mk ((t a).map (mapHom Φ _ _))} : SSet)) := by
  have hΦ' : ∀ x y, IsLevelwiseWeakEquivalence (mapHom Φ x y) := fun x y ↦
    isLevelwiseWeakEquivalence_mapHom_of_fibrant hΦ hV.kanComplex_obj
      (fun l ↦ fibration_source_target hV l.unop) hV' x y
  refine ⟨fun c ↦ ?_, fun i j ↦ ⟨fun a b hab ↦ (h.2.1 i j).1 ((π₀_mk_map_iff (hΦ' _ _)).1 hab),
    fun c ↦ ?_⟩, fun {i j} a ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := c.mk_surjective
    obtain ⟨x, hx⟩ := exists_π₀_mk_map hΦ z
    obtain ⟨i, hi⟩ := h.1 (SSet.π₀.mk x)
    exact ⟨i, (π₀_mk_map _ hi).trans hx⟩
  · obtain ⟨z, rfl⟩ := c.mk_surjective
    obtain ⟨x, hx⟩ := exists_π₀_mk_map (hΦ' (f i) (f j)) z
    obtain ⟨a, ha⟩ := (h.2.1 i j).2 (SSet.π₀.mk x)
    exact ⟨a, (π₀_mk_map _ ha).trans hx⟩
  · have k₁ := (isInjectivelyFibrant_hom (f i) (f j) hV).kanComplex_obj (op (MultiSimplex.zero 0))
    have k₂ := (isInjectivelyFibrant_hom ((f i).map Φ) ((f j).map Φ) hV').kanComplex_obj
      (op (MultiSimplex.zero 0))
    exact @TensorMoritaCells.isWeakEquivalence_terminal_componentsSubcomplex _ _ k₁ k₂ _
      (hΦ' (f i) (f j) (op (MultiSimplex.zero 0))) (t a) (h.2.2 a)

end MultiSimplicialSpace

open MultiSimplicialSpace GammaSpace

attribute [local instance] BimoduleCategory.regular

/-- The objects of a diagram meet every component of objects of its replacement. -/
theorem GammaSpace.exists_π₀_mk_replaceObject (Y : GammaSpace.{w} 3)
    (z : (level (InjectiveReplacement.obj Y) 1).Object) :
    ∃ v, SSet.π₀.mk (replaceObject Y v) = SSet.π₀.mk z := by
  obtain ⟨c, hc⟩ := (InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y
    (SegalGamma.mk 1, op (MultiSimplex.zero 3))).bijective_mapπ₀.2 (SSet.π₀.mk z)
  obtain ⟨v, rfl⟩ := c.mk_surjective
  exact ⟨v, hc⟩

namespace TensorMoritaDiagram

variable (P : TensorMoritaDiagram.{w})

/-- Anchored strings give points of the replaced columns. -/
def columnMap : P.stringSpace.anchored ⟶ P.replacedColumns :=
  discreteLift (i := 1) (P.stringSpace.anchoredInclusion ≫ InjectiveReplacement.unit P.stringSpace)
      (hasConstantObjects_constantPart _ _ (by simp)) ≫
    InjectiveReplacement.unit P.columnStage

variable {P}

/-- The image of an anchored vertex over one point in the replaced columns. -/
theorem exists_columnMap_app {k : MultiSimplex 3}
    (x : (constantPart P.stringSpace.vertexSets {0, 1}).obj (SegalGamma.mk 1, op k)) :
    ∃ w : ((classify 1 (P.replacedStrings.level 1)).obj (op k)) _⦋0⦌,
      w.1 = ihomVertex (selfSimplex 1 (X := P.replacedStrings.level 1)
        (((InjectiveReplacement.unit P.stringSpace).app (SegalGamma.mk 1, op k)).app
          (op ⦋0⦌) x.1)) ∧
      (P.columnMap.app (SegalGamma.mk 1, op k)).app (op ⦋0⦌) x =
        (P.toReplacedColumns.app (op k)).app (op ⦋0⦌) w := by
  let p : SegalGamma × (MultiSimplex 3)ᵒᵖ := (SegalGamma.mk 1, op k)
  let L := discreteLift (i := 1)
    (P.stringSpace.anchoredInclusion ≫ InjectiveReplacement.unit P.stringSpace)
    (hasConstantObjects_constantPart _ _ (by simp))
  refine ⟨(L.app p).app (op ⦋0⦌) x, ?_, rfl⟩
  refine (congrArg Subtype.val (ofVertices_app_zero (X := (GammaSpace.classify 1
    P.replacedStrings).obj p) _ x)).trans ?_
  exact congrArg (fun z ↦ ihomVertex (selfSimplex 1 (X := P.replacedStrings.level 1)
    (((InjectiveReplacement.unit P.stringSpace).app p).app (op ⦋0⦌) z)))
      (ofVertices_app_zero (X := P.stringSpace.obj p) Subtype.val x)

section

variable {k : Type w} [Field k]
  [∀ l, SSet.Quasicategory ((directionVertices 1 (P.replacedStrings.level 1)).obj l)]
  [∀ (x y : (P.replacedStrings.level 1).Object) l,
    SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj l)]
  (hX : IsInjectivelyFibrant (P.replacedStrings.level 1))

/-- Cells of the replaced strings in the replaced columns. -/
def columnCells (A : TensorMoritaCells k P.replacedStrings) :
    TensorMoritaCells k P.replacedColumns :=
  ⟨fun C ↦ (classifyObject 1 (A.obj C)).map P.toReplacedColumns,
    fun M ↦ Object.map (classifiedHomMap P.toReplacedColumns _ _)
      (classifyObject 0 (A.bimodule M)),
    fun {_ _ M N} F ↦ Object.map (homHomMap P.toReplacedColumns _ _ hX
      (A.bimodule M) (A.bimodule N)) (A.functor F),
    fun {_ _ M N _ _} t ↦ Object.map (mapHom (homHomMap P.toReplacedColumns _ _ hX
      (A.bimodule M) (A.bimodule N)) _ _) (A.transformation t)⟩

/-- A vertex between two morphisms in the replaced columns. -/
theorem homHomMap_app_zero {x y : (P.replacedStrings.level 1).Object}
    {M N : (Hom x y).Object} {l : MultiSimplex 1} (e : ((Hom M N).obj (op l)) _⦋0⦌)
    (w : ((classify 1 (P.replacedStrings.level 1)).obj
      (op ((MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, l))))) _⦋0⦌)
    (hw : w.1 = ihomVertex (selfSimplex 1
      (k := (MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, l))) e.1.1)) :
    (((homHomMap P.toReplacedColumns x y hX M N).app (op l)).app (op ⦋0⦌) e).1.1 =
      (P.toReplacedColumns.app _).app (op ⦋0⦌) w :=
  classifiedHomMap_app_zero P.toReplacedColumns _ e.1
    ((homToClassify_app_zero M N (isInjectivelyFibrant_hom x y hX) (op l) e).trans
      (congrArg ihomVertex (yonedaEquiv_symm_sliceVerticesIso (Hom x y) (op l) e.1))) w hw

/-- The images of the cells of cell data are those of the replaced strings. -/
theorem _root_.Canon.TensorMoritaCellData.cellsMap_columnMap (d : TensorMoritaCellData k P) :
    d.cellsMap P.columnMap =
      P.columnCells hX (d.cells.map (InjectiveReplacement.unit P.stringSpace)) := by
  refine TensorMoritaCells.ext_vertices (fun C ↦ ?_) (fun {C D} M ↦ ?_) (fun {C D M N} F ↦ ?_)
    (fun {C D M N F G} t ↦ ?_)
  · obtain ⟨w, hw, e⟩ := exists_columnMap_app (P := P)
      (k := MultiSimplex.zero 3) (anchorObj (d.objCell C))
    refine e.trans (congrArg ((P.toReplacedColumns.app _).app (op ⦋0⦌))
      (Subtype.ext (hw.trans ?_)))
    exact congrArg ihomVertex (selfSimplex_object 1 _)
  · obtain ⟨w, hw, e⟩ := exists_columnMap_app (P := P) (anchorMorphism (d.bimoduleCell M)).1
    refine e.trans (classifiedHomMap_app_zero P.toReplacedColumns _
      ((d.cells.map (InjectiveReplacement.unit P.stringSpace)).bimodule M) ?_ w hw).symm
    exact congrArg ihomVertex (selfSimplex_object 0 _).symm
  · obtain ⟨w, hw, e⟩ := exists_columnMap_app (P := P) (anchorHom₂ (d.functorCell F)).1.1
    exact e.trans (homHomMap_app_zero hX
      ((d.cells.map (InjectiveReplacement.unit P.stringSpace)).functor F) w hw).symm
  · obtain ⟨w, hw, e⟩ := exists_columnMap_app (P := P) (anchorHom₃ (d.transformationCell t)).1.1.1
    exact e.trans (homHomMap_app_zero hX
      ((d.cells.map (InjectiveReplacement.unit P.stringSpace)).transformation t).1 w hw).symm

end

section

variable (hS : IsSegalAlong 1 (P.replacedStrings.level 1))

include hS

/-- The image of an anchored object is the object of the classification at it. -/
theorem columnMap_anchorObj (x : (P.stringSpace.level 1).Object) :
    have := quasicategory_directionVertices hS
    Object.map ((Functor.curry.map P.columnMap).app (SegalGamma.mk 1)) (anchorObj x) =
      replaceObject P.columnStage (classifyObject 1 (X := P.replacedStrings.level 1)
        (replaceObject P.stringSpace x)) := by
  have := quasicategory_directionVertices hS
  exact (discreteLift_anchorObj (A := P.replacedStrings) 1 _ _ _ x).trans
    (congrArg (fun w ↦ replaceObject P.columnStage
        (classifyObject 1 (X := P.replacedStrings.level 1) w))
      (anchoredInclusion_anchorObj _ x))

/-- Every component of objects of the replaced columns is that of an object of the diagram of
strings. -/
theorem exists_π₀_mk_columnMap (z : (P.replacedColumns.level 1).Object) :
    ∃ x : P.cat 1 0 0, SSet.π₀.mk
      (Object.map ((Functor.curry.map P.columnMap).app (SegalGamma.mk 1))
        (anchorObj (objPoint x : (P.stringSpace.level 1).Object))) = SSet.π₀.mk z := by
  have := quasicategory_directionVertices hS
  obtain ⟨v, hv⟩ := exists_π₀_mk_replaceObject P.columnStage z
  obtain ⟨u, rfl⟩ := exists_classifyObject (i := 1) (X := P.replacedStrings.level 1) v
  obtain ⟨s, hs⟩ := exists_π₀_mk_replaceObject P.stringSpace u
  obtain ⟨x, rfl⟩ : ∃ x : P.cat 1 0 0, (objPoint x : (P.stringSpace.level 1).Object) = s :=
    ⟨pointObj (A := P.cat 1 0 0) s, objPoint_pointObj (A := P.cat 1 0 0) s⟩
  refine ⟨x, (congrArg SSet.π₀.mk (columnMap_anchorObj hS _)).trans
    ((π₀_mk_replaceObject P.columnStage ?_).trans hv)⟩
  exact π₀_mk_classifyObject_of_π₀ (Y := P.replacedStrings.level 1)
    ((InjectiveReplacement.isInjectivelyFibrant P.kanComplex_stringSpace).gammaLevel
      (SegalGamma.mk 1)) hS hs

/-- The ends of a string over a point go to one component of the replaced columns. -/
theorem joinsEnds_columnMap (h : P.IsStringDiagram) :
    TensorMoritaCellData.JoinsEnds P.columnMap := fun f ↦ by
  have := quasicategory_directionVertices hS
  exact (congrArg SSet.π₀.mk (columnMap_anchorObj hS _)).trans
    ((π₀_mk_replaceObject P.columnStage (π₀_mk_classifyObject_string hS h f)).trans
      (congrArg SSet.π₀.mk (columnMap_anchorObj hS _)).symm)

end

section

variable {k : Type w} [Field k]
  [∀ l, SSet.Quasicategory ((directionVertices 1 (P.replacedStrings.level 1)).obj l)]
  [∀ (x y : (P.replacedStrings.level 1).Object) l,
    SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj l)]

/-- Cells exhaust the replaced columns once their objects do, their classified morphisms exhaust
those of the replaced strings, and they exhaust the higher morphisms of these. -/
theorem isExhaustive_columnCells (hX : IsInjectivelyFibrant (P.replacedStrings.level 1))
    (hB : IsInjectivelyFibrant (P.replacedColumns.level 1))
    (hS : IsSegalAlong 1 (P.replacedStrings.level 1))
    (hE : HasFibrantEnds (classify 1 (P.replacedStrings.level 1)))
    (A : TensorMoritaCells k P.replacedStrings)
    (h₁ : Function.Surjective fun C ↦ SSet.π₀.mk ((P.columnCells hX A).obj C))
    (h₂ : ∀ C D (w : (classify 0 (Hom (A.obj C) (A.obj D))).Object),
      ∃ M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier,
        SSet.π₀.mk (classifyObject 0 (A.bimodule M)) = SSet.π₀.mk w)
    (h₃ : ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
      (M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier),
      (Function.Surjective fun F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier ↦
          SSet.π₀.mk (A.functor F)) ∧
        (∀ F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier,
          Function.Bijective fun t : F ⟶ G ↦ SSet.π₀.mk (A.transformation t)) ∧
        ∀ {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier} (t : F ⟶ G),
          IsWeakEquivalence
            (terminal.from (componentsSubcomplex _ {SSet.π₀.mk (A.transformation t)} : SSet))) :
    (P.columnCells hX A).IsExhaustive := by
  have hu := P.isLevelwiseWeakEquivalence_toReplacedColumns
  have key := fun {C D : FiniteTensorCat.{w, w, w + 1} k}
      (M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier) ↦
    exhausts_map_of_isLevelwiseWeakEquivalence
      (isLevelwiseWeakEquivalence_homHomMap P.toReplacedColumns _ _ hX (A.bimodule M)
        (A.bimodule N) hu hB hS hE)
      (isInjectivelyFibrant_hom _ _ (isInjectivelyFibrant_hom _ _ hX))
      (isInjectivelyFibrant_hom _ _ (isInjectivelyFibrant_hom _ _ hB))
      (τ := fun F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier ↦ (F ⟶ G))
      (fun F ↦ A.functor F) (fun t ↦ A.transformation t) (h₃ M N)
  refine ⟨h₁, fun C D c ↦ ?_, fun M N ↦ (key M N).1, fun F G ↦ (key _ _).2.1 F G,
    fun t ↦ (key _ _).2.2 t⟩
  obtain ⟨z, rfl⟩ := c.mk_surjective
  obtain ⟨w, hw⟩ := exists_π₀_mk_map (isLevelwiseWeakEquivalence_classifiedHomMap
    P.toReplacedColumns (A.obj C) (A.obj D) hX hu hB hS hE) z
  obtain ⟨M, hM⟩ := h₂ C D w
  exact ⟨M, (π₀_mk_map _ hM).trans hw⟩

end

end TensorMoritaDiagram

namespace TensorMoritaCellData

open TensorMoritaDiagram

variable {k : Type w} [Field k] {P : TensorMoritaDiagram.{w}} (d : TensorMoritaCellData k P)

/-- The cells of cell data exhaust the replaced columns. -/
theorem isExhaustive_cellsMap_columnMap (h : P.IsStringDiagram) (hs : P.IsSegalDiagram) :
    (d.cellsMap P.columnMap).IsExhaustive := by
  have hE₁ := hs.hasFibrantEnds_stringSpace (P := P)
  have hE₂ := fun x y : (P.stringSpace.level 1).Object ↦ hs.hasFibrantEnds_hom (x := x) (y := y) h
  have hE₃ := fun (x y : (P.stringSpace.level 1).Object) (a b : (Hom x y).Object) ↦
    hs.hasFibrantEnds_hom₂ h a b
  have hS : IsSegalAlong 1 (P.replacedStrings.level 1) := h.isSegalAlong_replacedStrings 1
  have hX : IsInjectivelyFibrant (P.replacedStrings.level 1) :=
    P.isInjectivelyFibrant_replacedStrings.gammaLevel _
  have hB : IsInjectivelyFibrant (P.replacedColumns.level 1) :=
    h.isInjectivelyFibrant_replacedColumns.gammaLevel _
  have hobj : Function.Surjective fun C : FiniteTensorCat.{w, w, w + 1} k ↦
      SSet.π₀.mk ((d.cellsMap P.columnMap).obj C) := fun c ↦ by
    obtain ⟨z, rfl⟩ := c.mk_surjective
    obtain ⟨x, hx⟩ := exists_π₀_mk_columnMap hS z
    obtain ⟨C, f, hf₁, hf₀⟩ := d.exists_obj x
    have := joinsEnds_columnMap hS h f
    rw [hf₁, hf₀] at this
    exact ⟨C, this.symm.trans hx⟩
  have := quasicategory_directionVertices hS
  have : ∀ (x y : (P.replacedStrings.level 1).Object) l,
      SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj l) := fun x y ↦
    quasicategory_directionVertices (isSegalAlong_hom hX (j := 0) hS x y)
  have hT₂ : ∀ x y, IsLevelwiseWeakEquivalence (mapHom P.toReplacedStrings x y) := fun x y ↦
    isLevelwiseWeakEquivalence_mapHom_of_fibrant P.isLevelwiseWeakEquivalence_toReplacedStrings
      (fun _ ↦ P.kanComplex_stringSpace _) hE₁ hX x y
  have hT₃ : ∀ x y a b,
      IsLevelwiseWeakEquivalence (mapHom (mapHom P.toReplacedStrings x y) a b) := fun x y a b ↦
    isLevelwiseWeakEquivalence_mapHom_of_fibrant (hT₂ x y) (kanComplex_hom hE₁ x y) (hE₂ x y)
      (isInjectivelyFibrant_hom _ _ hX) a b
  have hT₄ : ∀ x y a b f g, IsLevelwiseWeakEquivalence
      (mapHom (mapHom (mapHom P.toReplacedStrings x y) a b) f g) := fun x y a b f g ↦
    isLevelwiseWeakEquivalence_mapHom_of_fibrant (hT₃ x y a b) (kanComplex_hom (hE₂ x y) a b)
      (hE₃ x y a b) (isInjectivelyFibrant_hom _ _ (isInjectivelyFibrant_hom _ _ hX)) f g
  rw [d.cellsMap_columnMap hX] at hobj ⊢
  exact isExhaustive_columnCells hX hB hS (hs.hasFibrantEnds_classify_replacedStrings h) _ hobj
    (fun C D w ↦ d.exists_π₀_mk_classifyObject_bimodule h (hT₂ _ _) w)
    fun M N ↦ TensorMoritaCells.exhausts_hom_map (η := InjectiveReplacement.unit P.stringSpace)
      (A := d.cells) M N hT₃ hT₄ hE₃
      (fun x y f g l ↦ fibration_source_target
        (isInjectivelyFibrant_hom f g (isInjectivelyFibrant_hom x y hX)) l.unop)
      (d.surjective_π₀_functorCell M N) d.bijective_π₀_transformationCell
      d.isWeakEquivalence_transformationCell

end TensorMoritaCellData

end Canon

end
