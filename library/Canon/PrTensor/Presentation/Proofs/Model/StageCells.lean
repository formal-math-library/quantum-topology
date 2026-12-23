import Canon.PrTensor.Presentation.Proofs.TensPort.AnchoredCells
import Canon.PrTensor.Presentation.Proofs.Model.MoritaCells

/-!
# The cells of `Tens` through the stages

The maps of morphism spaces of the two stages carry cells of the replaced strings to the space
of the diagram, and send those of cell data to the cells of that space.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe BrTensModel.Universe.MultiSimplicialSpace

open Canon Canon.MultiSimplicialSpace PrTensor

/-- Assignments of cells with the same underlying vertices are equal. -/
theorem TensCells.ext_vertices {k : Type u} [Field k] {Y : GammaSpace.{u + 1} 3}
    {A B : TensCells k Y} (h₀ : ∀ C, A.obj C = B.obj C)
    (h₁ : ∀ {C D : TensCat k}
      (M : BimodCatB C D),
      (A.bimodule M).1 = (B.bimodule M).1)
    (h₂ : ∀ {C D : TensCat k}
      {M N : BimodCatB C D}
      (F : M ⟶ N),
      (A.functor F).1.1 = (B.functor F).1.1)
    (h₃ : ∀ {C D : TensCat k}
      {M N : BimodCatB C D}
      {F G : M ⟶ N} (t : F ⟶ G),
      (A.transformation t).1.1.1 = (B.transformation t).1.1.1) : A = B := by
  obtain ⟨o, b, f, t⟩ := A
  obtain ⟨o', b', f', t'⟩ := B
  obtain rfl : o = o' := funext h₀
  obtain rfl : @b = @b' := funext fun C ↦ funext fun D ↦ funext fun M ↦ Subtype.ext (h₁ M)
  obtain rfl : @f = @f' := funext fun C ↦ funext fun D ↦ funext fun M ↦ funext fun N ↦
    funext fun F ↦ Subtype.ext (Subtype.ext (h₂ F))
  obtain rfl : @t = @t' := funext fun C ↦ funext fun D ↦ funext fun M ↦ funext fun N ↦
    funext fun F ↦ funext fun G ↦ funext fun s ↦ Subtype.ext (Subtype.ext (Subtype.ext (h₃ s)))
  rfl

/-- The image of a 1-morphism along a map of diagrams, as the value of the map. -/
theorem val_map_bimodule {k : Type u} [Field k] {Y Z : GammaSpace.{u + 1} 3} (η : Y ⟶ Z)
    (A : TensCells k Y) {C D : TensCat k} (M : BimodCatB C D) :
    ((A.map η).bimodule M).1 = (η.app (SegalGamma.mk 1, op ((MultiSimplex.cons 2).obj
      (⦋1⦌, MultiSimplex.zero 2)))).app (op ⦋0⦌) (A.bimodule M).1 := rfl

/-- The image of a 2-morphism along a map of diagrams, as the value of the map. -/
theorem val_map_functor {k : Type u} [Field k] {Y Z : GammaSpace.{u + 1} 3} (η : Y ⟶ Z)
    (A : TensCells k Y) {C D : TensCat k} {M N : BimodCatB C D} (F : M ⟶ N) :
    ((A.map η).functor F).1.1 = (η.app (SegalGamma.mk 1, op ((MultiSimplex.cons 2).obj
      (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1))))).app (op ⦋0⦌)
        (A.functor F).1.1 := rfl

/-- The image of a 3-morphism along a map of diagrams, as the value of the map. -/
theorem val_map_transformation {k : Type u} [Field k] {Y Z : GammaSpace.{u + 1} 3} (η : Y ⟶ Z)
    (A : TensCells k Y) {C D : TensCat k} {M N : BimodCatB C D} {F G : M ⟶ N} (t : F ⟶ G) :
    ((A.map η).transformation t).1.1.1 = (η.app (SegalGamma.mk 1, op ((MultiSimplex.cons 2).obj
      (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, (MultiSimplex.cons 0).obj
        (⦋1⦌, MultiSimplex.zero 0)))))).app (op ⦋0⦌) (A.transformation t).1.1.1 := rfl

/-- In dimension one `mapHom` carries a morphism as the map itself does. -/
theorem val_map_mapHom {X Y : MultiSimplicialSpace 1} (φ : X ⟶ Y) {x y : X.Object}
    (η : (Hom x y).Object) :
    (Object.map (mapHom φ x y) η).1 = (φ.app (op ((MultiSimplex.cons 0).obj
      (unop ((prodOpEquiv SimplexCategory).inverse.obj
        (op ⦋1⦌, op (unop (op (MultiSimplex.zero 0))))))))).app (op ⦋0⦌) η.1 := rfl

/-- A classified morphism of morphisms goes to the vertex given by two successive
classifications. -/
theorem val_map_stagesClassifiedHom {n : ℕ} {X B Y : MultiSimplicialSpace.{u} (n + 2)}
    [∀ l, SSet.Quasicategory ((directionVertices 0 B).obj l)]
    [∀ l, SSet.Quasicategory ((directionVertices 1 X).obj l)]
    [∀ (x y : X.Object) l, SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj l)]
    (f : classify 1 X ⟶ B) (g : classify 0 B ⟶ Y) (hB : IsInjectivelyFibrant B) {x y : X.Object}
    (e : (Hom x y).Object)
    (w₁ : ((classify 1 X).obj
      (op ((MultiSimplex.cons (n + 1)).obj (⦋1⦌, MultiSimplex.zero (n + 1))))) _⦋0⦌)
    (h₁ : w₁.1 = ihomVertex (selfSimplex 1
      (k := (MultiSimplex.cons (n + 1)).obj (⦋1⦌, MultiSimplex.zero (n + 1))) e.1))
    (w₂ : ((classify 0 B).obj
      (op ((MultiSimplex.cons (n + 1)).obj (⦋1⦌, MultiSimplex.zero (n + 1))))) _⦋0⦌)
    (h₂ : w₂.1 = ihomVertex (selfSimplex 0
      (k := (MultiSimplex.cons (n + 1)).obj (⦋1⦌, MultiSimplex.zero (n + 1)))
      ((f.app _).app (op ⦋0⦌) w₁))) :
    (Object.map (stagesClassifiedHom f g hB x y) (classifyObject 0 e)).1 =
      (g.app (op ((MultiSimplex.cons (n + 1)).obj (⦋1⦌, MultiSimplex.zero (n + 1))))).app
        (op ⦋0⦌) w₂ :=
  stagesClassifiedHom_app_zero f g hB _ e (congrArg ihomVertex (selfSimplex_object 0 _).symm)
    w₁ h₁ w₂ h₂

section

variable {k : Type u} [Field k] {P : BrTensModel.Universe.TensorMoritaDiagram.{u + 1}}
  [∀ l, SSet.Quasicategory ((directionVertices 1 (P.replacedStrings.level 1)).obj l)]
  [∀ l, SSet.Quasicategory ((directionVertices 0 (P.replacedColumns.level 1)).obj l)]
  [∀ (x y : (P.replacedStrings.level 1).Object) l,
    SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj l)]
  (hX : IsInjectivelyFibrant (P.replacedStrings.level 1))
  (hB : IsInjectivelyFibrant (P.replacedColumns.level 1))

/-- Cells of the replaced strings carried through the two stages. -/
def stageCells (A : TensCells k P.replacedStrings) :
    TensCells k P.moritaSpace :=
  ⟨fun C ↦ stagesObject P.toReplacedColumns P.toMoritaSpace (classifyObject 1 (A.obj C)),
    fun M ↦ Object.map (stagesClassifiedHom P.toReplacedColumns P.toMoritaSpace hB _ _)
      (classifyObject 0 (A.bimodule M)),
    fun {_ _ M N} F ↦ Object.map (stagesHomHom P.toReplacedColumns P.toMoritaSpace hB _ _ hX
      (A.bimodule M) (A.bimodule N)) (A.functor F),
    fun {_ _ M N _ _} t ↦ Object.map (mapHom (stagesHomHom P.toReplacedColumns P.toMoritaSpace hB
      _ _ hX (A.bimodule M) (A.bimodule N)) _ _) (A.transformation t)⟩

/-- A 2-morphism carried through the stages is the vertex given by the two classifications. -/
theorem val_stageCells_functor (A : TensCells k P.replacedStrings) {C D : TensCat k}
    {M N : BimodCatB C D} (F : M ⟶ N)
    (w₁ : ((classify 1 (P.replacedStrings.level 1)).obj (op ((MultiSimplex.cons 2).obj
      (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1))))) _⦋0⦌)
    (h₁ : w₁.1 = ihomVertex (selfSimplex 1 (k := (MultiSimplex.cons 2).obj
      (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1))) (A.functor F).1.1))
    (w₂ : ((classify 0 (P.replacedColumns.level 1)).obj (op ((MultiSimplex.cons 2).obj
      (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1))))) _⦋0⦌)
    (h₂ : w₂.1 = ihomVertex (selfSimplex 0 ((P.toReplacedColumns.app _).app (op ⦋0⦌) w₁))) :
    ((stageCells hX hB A).functor F).1.1 = (P.toMoritaSpace.app _).app (op ⦋0⦌) w₂ :=
  stagesHomHom_app_zero hX hB (A.functor F) w₁ h₁ w₂ h₂

/-- The cells of cell data are those of the replaced strings carried through the stages. -/
theorem CellData.cellsMap_anchoredMap (d : CellData k P) :
    d.cellsMap P.anchoredMap =
      stageCells hX hB (d.cells.map (InjectiveReplacement.unit P.stringSpace)) := by
  refine TensCells.ext_vertices (fun C ↦ ?_) (fun {C D} M ↦ ?_) (fun {C D M N} F ↦ ?_)
    (fun {C D M N F G} t ↦ ?_)
  · obtain ⟨w₁, w₂, e₁, e₂, e⟩ :=
      BrTensModel.Universe.TensorMoritaDiagram.exists_anchoredMap_app (P := P)
      (k := MultiSimplex.zero 3) (GammaSpace.anchorObj (d.objCell C))
    refine e.trans (congrArg ((P.toMoritaSpace.app _).app (op ⦋0⦌)) (Subtype.ext (e₂.trans ?_)))
    refine congrArg ihomVertex ((selfSimplex_object 0 _).trans ?_)
    refine congrArg (fun z : (P.replacedColumns.level 1).Object ↦
      SSet.const (objectVertex 0 z _)) (congrArg ((P.toReplacedColumns.app _).app (op ⦋0⦌))
        (Subtype.ext (e₁.trans ?_)))
    exact congrArg ihomVertex (selfSimplex_object 1 _)
  · obtain ⟨w₁, w₂, e₁, e₂, e⟩ :=
      BrTensModel.Universe.TensorMoritaDiagram.exists_anchoredMap_app (P := P)
      (GammaSpace.anchorMorphism (d.bimoduleCell M)).1
    exact ((val_map_bimodule P.anchoredMap d.cells.anchor M).trans e).trans
      (val_map_stagesClassifiedHom P.toReplacedColumns P.toMoritaSpace hB
      ((d.cells.map (InjectiveReplacement.unit P.stringSpace)).bimodule M) w₁ e₁ w₂ e₂).symm
  · obtain ⟨w₁, w₂, e₁, e₂, e⟩ :=
      BrTensModel.Universe.TensorMoritaDiagram.exists_anchoredMap_app (P := P)
      (k := (MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1)))
      (GammaSpace.anchorHom₂ (d.functorCell F)).1.1
    exact ((val_map_functor P.anchoredMap d.cells.anchor F).trans e).trans
      (val_stageCells_functor hX hB (d.cells.map (InjectiveReplacement.unit P.stringSpace)) F
        w₁ e₁ w₂ e₂).symm
  · obtain ⟨w₁, w₂, e₁, e₂, e⟩ :=
      BrTensModel.Universe.TensorMoritaDiagram.exists_anchoredMap_app (P := P)
      (k := (MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌,
        (MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0))))
      (GammaSpace.anchorHom₃ (d.transformationCell t)).1.1.1
    exact ((val_map_transformation P.anchoredMap d.cells.anchor t).trans e).trans
      ((congrArg (fun z ↦ z.1.1) (val_map_mapHom
      (stagesHomHom P.toReplacedColumns P.toMoritaSpace hB _ _ hX _ _)
      ((d.cells.map (InjectiveReplacement.unit P.stringSpace)).transformation t))).trans
        (stagesHomHom_app_zero hX hB
          ((d.cells.map (InjectiveReplacement.unit P.stringSpace)).transformation t).1
          w₁ e₁ w₂ e₂)).symm

end

end BraidedDualizability.TensModel

end
