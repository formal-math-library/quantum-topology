import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPaths
import Canon.TangleGeneral.Values.Proofs.Bridge.Cells
import Canon.TangleGeneral.Values.Proofs.Plane

/-!
# The chosen components of pairs and caps in a plane

A map out of the old data of a cancelling pair into a plane is unit data when its lower slab
carries the unit of an adjunction between the last two edges of the middle level and its upper
right box is invertible; a map out of the corner is a universal cap when its square carries such
a unit.  Only the Segal conditions of the plane enter these notions.

## Main definitions

* `TangleGeneral.Values.IsUnitData`, `IsUniversalCap`: unit data and universal caps.
* `TangleGeneral.Values.unitClasses`, `capClasses`, `regularClasses`: the chosen components.

## Main results

* `TangleGeneral.Values.IsUniversalCap.of_π₀_eq`, `mk_mem_capClasses_iff`
* `TangleGeneral.Values.unitClasses_inter_regularClasses`: among regular data those with a unit
  are those with a universal cap in the corner.
* `TangleGeneral.Values.π₀_mk_postcomp_mem_unitClasses`, `π₀_mk_postcomp_mem_capClasses`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart (cellIndex pairFace pairFace_mem pairFace_mem_old
  pairFace_mem_corner IsUnitSquare IsUnitSlab)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {Y Y' : Local.Diagram 2}

/-! ### The cells of a plane -/

/-- The rows of the cells of a plane are Segal spaces. -/
theorem IsPlane.isSegalSpace_row (hY : IsPlane Y) (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((NUpleSimplicialSpace.cells 1 Y).obj a) :=
  hY.segal.1.isSegalSpace_cells_row (by decide) a

/-- The columns of the cells of a plane are Segal spaces. -/
theorem IsPlane.isSegalSpace_column (hY : IsPlane Y) (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace (NUpleSimplicialSpace.cells 1 Y ⋙ (evaluation _ _).obj b) :=
  hY.segal.1.isSegalSpace_cells_column one_pos (by decide) b

/-- The rows of the cells of a plane are complete. -/
theorem IsPlane.isCompleteSegalSpace_row (hY : IsPlane Y) (a : SimplexCategoryᵒᵖ) :
    IsCompleteSegalSpace ((NUpleSimplicialSpace.cells 1 Y).obj a) :=
  CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row Nat.one_lt_two hY.complete a

/-- Restriction of the spaces of objects of a plane along an injection is a trivial fibration. -/
theorem IsPlane.rlp_map_column (hY : IsPlane Y) {c b : ℕ} (θ : ⦋c⦌ ⟶ ⦋b⦌)
    (hθ : Function.Injective θ.toOrderHom) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((NUpleSimplicialSpace.cells 1 Y _⦋0⦌).map θ.op) := by
  let H := NUpleSimplicialSpace.cells 1 Y
  have hw : ∀ b' : ℕ, IsWeakEquivalence ((H _⦋0⦌).map
      (SimplexCategory.const ⦋b'⦌ ⦋0⦌ 0).op) := fun b' => by
    let F := freezeFunctor (0 : Fin 2) (zeroIndex 2)
    have e₁ : DualPart.cellIndex 0 b' = F.obj (DualPart.cellIndex 0 b') :=
      funext fun j => by fin_cases j <;> rfl
    have e₀ : F.obj (zeroIndex 2) = DualPart.cellIndex 0 0 := funext fun j => by fin_cases j <;> rfl
    have h := (hY.segal.2 (0 : Fin 2) (zeroIndex 2)).isWeakEquivalence_map rfl
      (toZero (DualPart.cellIndex 0 b'))
    have hf : (cellIndexFunctor 1 2).map ((𝟙 ⦋0⦌, SimplexCategory.const ⦋b'⦌ ⦋0⦌ 0) :
        ((⦋0⦌, ⦋b'⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌)) =
        eqToHom e₁ ≫ F.map (toZero (DualPart.cellIndex 0 b')) ≫ eqToHom e₀ :=
      funext fun j => by fin_cases j <;> exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
    have h' : IsWeakEquivalence (Y.map ((cellIndexFunctor 1 2).map
        ((𝟙 ⦋0⦌, SimplexCategory.const ⦋b'⦌ ⦋0⦌ 0) :
          ((⦋0⦌, ⦋b'⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌))).op) := by
      rw [hf, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
      exact ((isWeakEquivalence_of_isIso _).comp h).comp (isWeakEquivalence_of_isIso _)
    exact h'
  have hwθ : IsWeakEquivalence ((H _⦋0⦌).map θ.op) := by
    refine IsWeakEquivalence.of_comp_left (hw b) ?_
    rw [← Functor.map_comp, ← op_comp]
    exact hw c
  let f : op (DualPart.cellIndex 0 b) ⟶ op (DualPart.cellIndex 0 c) := ((cellIndexFunctor 1 2).map
    ((𝟙 ⦋0⦌, θ) : ((⦋0⦌, ⦋c⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋b⦌))).op
  have hx : ∀ i, Mono (f.unop i) := fun i => SimplexCategory.mono_iff_injective.2 (by
    fin_cases i
    · exact Function.injective_id
    · exact hθ)
  have : Epi f := ⟨fun {d} g g' e => Quiver.Hom.unop_inj (funext fun i =>
    (hx i).right_cancellation _ _ (congrFun (congrArg Quiver.Hom.unop e) i))⟩
  have : Mono (mapSpace.corepMap f) := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (NatTrans.mono_iff_mono_app _).2 fun l => (mono_iff_injective _).2 fun g g' e =>
      (cancel_epi f).1 e
  have hfib : Fibration (Y.map f) := (SSet.modelCategoryQuillen.fibration_iff _).2
    (((fibrations SSet).arrow_mk_iso_iff (Arrow.isoMk (mapSpace.evalCorep _ Y)
      (mapSpace.evalCorep _ Y) (mapSpace.precomp_corepMap f Y).symm)).1
      ((SSet.modelCategoryQuillen.fibration_iff _).1
        (Canon.mapSpace.fibration_precomp (mapSpace.corepMap f) hY.fibrant)))
  have : Fibration ((H _⦋0⦌).map θ.op) := hfib
  have : SSet.KanComplex ((H _⦋0⦌) _⦋b⦌) := hY.fibrant.kanComplex_obj (op (DualPart.cellIndex 0 b))
  have : SSet.KanComplex ((H _⦋0⦌) _⦋c⦌) := hY.fibrant.kanComplex_obj (op (DualPart.cellIndex 0 c))
  exact ((Bridge.isWeakEquivalence_iff _).2 hwθ).rlp_of_fibration

/-! ### The values read by the notions -/

/-- The restriction to a face followed by a map of the target. -/
theorem faceEval_comp {N : ℕ} {K : Fin N → SimplexCategory} {Z : Local.Diagram N} {s : Faces K}
    {J J' : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J) (h : labelledFace f ∈ s) (a : J ⟶ J') :
    faceEval (Y := Z) f h ≫ Z.map a =
      faceEval (f ≫ a) (s.lower (labelledFace_comp_le f a) h) := by
  rw [faceEval, faceEval, Category.assoc, ← mapSpace.precomp_corepMap, ← Category.assoc,
    ← mapSpace.precomp_comp]
  refine congrArg (fun m ↦ mapSpace.precomp m Z ≫ _) ?_
  ext J'' l g
  exact Subtype.ext (Category.assoc f a g).symm

/-- Restrictions to equal faces are equal. -/
theorem faceEval_congr {N : ℕ} {K : Fin N → SimplexCategory} {Z : Local.Diagram N} {s : Faces K}
    {J : (Fin N → SimplexCategory)ᵒᵖ} {f f' : op K ⟶ J} (e : f = f') {h : labelledFace f ∈ s}
    {h' : labelledFace f' ∈ s} : faceEval (Y := Z) f h = faceEval f' h' := by
  subst e
  rfl

section Values

variable (o : (mapSpace (shape CobordismLow.Local.pairOld).toDiagram Y) _⦋0⦌)
  (y : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram Y) _⦋0⦌)

/-- The lower slab of a map out of the old data. -/
def lowerSlab : (((NUpleSimplicialSpace.cells 1 Y) _⦋2⦌) _⦋1⦌) _⦋0⦌ :=
  pairValue o (SimplexCategory.mkOfLeComp (n := 3) 0 1 3 (by decide) (by decide))
    (SimplexCategory.δ (2 : Fin 3))
    (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide))

/-- The middle level of a map out of the old data. -/
def middleLevel : levelPoint (NUpleSimplicialSpace.cells 1 Y) 3 :=
  pairValue o (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
    (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide))

/-- The lower left box of a map out of the old data. -/
def leftBox : HoArrow ((NUpleSimplicialSpace.cells 1 Y) _⦋1⦌) :=
  HoArrow.ofEdge (pairValue o (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
    (SimplexCategory.δ (2 : Fin 3))
    (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide)))

/-- The upper right box of a map out of the old data. -/
def rightBox : HoArrow ((NUpleSimplicialSpace.cells 1 Y) _⦋1⦌) :=
  HoArrow.ofEdge (pairValue o (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
    (SimplexCategory.δ (0 : Fin 3))
    (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide)))

/-- The square of a map out of the corner. -/
def capBox : ((NUpleSimplicialSpace.cells 1 Y _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
  pairValue y (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.δ (2 : Fin 3))
    (pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide)))

/-- The triangle on the top of a map out of the corner. -/
def capTop : levelPoint (NUpleSimplicialSpace.cells 1 Y) 2 :=
  pairValue y (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
    (pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)))

/-- The restriction of a map out of the old data to the corner. -/
abbrev toCorner (Y : Local.Diagram 2) :
    mapSpace (shape CobordismLow.Local.pairOld).toDiagram Y ⟶
      mapSpace (shape CobordismLow.Local.pairCorner).toDiagram Y :=
  mapSpace.precomp (shapeMap CobordismLow.Local.pairCorner_le_old) Y

/-- The first box of the lower slab is the lower left box. -/
theorem lowerSlab_left :
    (HoArrow.ofEdge (lowerSlab o)).map ((NUpleSimplicialSpace.cells 1 Y).δ 2) = leftBox o := by
  rw [HoArrow.map_ofEdge]
  refine congrArg HoArrow.ofEdge ((map_fst_pairValue o (SimplexCategory.δ (2 : Fin 3))
    (h' := pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
      (by decide))).trans ?_)
  exact pairValue_congr o (by decide) rfl

/-- The last box of the lower slab is the square of the corner. -/
theorem lowerSlab_right :
    (((NUpleSimplicialSpace.cells 1 Y).δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) (lowerSlab o) =
      capBox ((toCorner Y).app (op ⦋0⦌) o) :=
  (map_fst_pairValue o (SimplexCategory.δ (0 : Fin 3))
    (h' := pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
      (by decide))).trans (pairValue_congr o (by decide) rfl)

/-- The last triangle of the middle level is the triangle on the top of the corner. -/
theorem triangleOf_middleLevel :
    triangleOf (NUpleSimplicialSpace.cells 1 Y) (middleLevel o) 1 2 3 =
      capTop ((toCorner Y).app (op ⦋0⦌) o) :=
  (map_fst_pairValue o _
    (h' := pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
      (by decide))).trans (pairValue_congr o (by decide) rfl)

/-- The lower slab ends on the triangle of the middle level on its vertices. -/
theorem edgeTarget_lowerSlab :
    edgeTarget ((NUpleSimplicialSpace.cells 1 Y) _⦋2⦌) (lowerSlab o) =
      triangleOf (NUpleSimplicialSpace.cells 1 Y) (middleLevel o) 0 1 3 := by
  refine (map_snd_pairValue o (a := 2) (b := 1) (b' := 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    (h' := pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
      (by decide))).trans (Eq.trans ?_ (map_fst_pairValue o (a := 3) (a' := 2) (b := 0) _
      (h' := pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
        (by decide))).symm)
  exact pairValue_congr o (by decide) (by decide)

end Values

/-! ### The values as maps of the spaces of maps -/

section Eval

variable {s : Faces CobordismLow.Local.pairIndex}

/-- Restrictions to faces in the first direction. -/
theorem pairEval_fst {a a' b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    (h : labelledFace (pairMap α β) ∈ s) (h' : labelledFace (pairMap (θ ≫ α) β) ∈ s) :
    faceEval (Y := Y) (pairMap α β) h ≫
        ((NUpleSimplicialSpace.cells 1 Y).map θ.op).app (op ⦋b⦌) =
      faceEval (pairMap (θ ≫ α) β) h' := by
  change _ ≫ Y.map ((cellIndexFunctor 1 2).map
    ((θ, 𝟙 ⦋b⦌) : ((⦋a'⦌, ⦋b⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋b⦌))).op = _
  rw [faceEval_comp]
  exact faceEval_congr (Quiver.Hom.unop_inj (funext fun i ↦ by
    fin_cases i
    · rfl
    · exact Category.id_comp β))

/-- Restrictions to faces in the second direction. -/
theorem pairEval_snd {a b b' : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) (θ : ⦋b'⦌ ⟶ ⦋b⦌)
    (h : labelledFace (pairMap α β) ∈ s) (h' : labelledFace (pairMap α (θ ≫ β)) ∈ s) :
    faceEval (Y := Y) (pairMap α β) h ≫ (NUpleSimplicialSpace.cells 1 Y _⦋a⦌).map θ.op =
      faceEval (pairMap α (θ ≫ β)) h' := by
  change _ ≫ Y.map ((cellIndexFunctor 1 2).map
    ((𝟙 ⦋a⦌, θ) : ((⦋a⦌, ⦋b'⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋b⦌))).op = _
  rw [faceEval_comp]
  exact faceEval_congr (Quiver.Hom.unop_inj (funext fun i ↦ by
    fin_cases i
    · exact Category.id_comp α
    · rfl))

/-- The square of a map out of the corner lies onto the long side of its triangle. -/
theorem capBox_target :
    faceEval (Y := Y) (s := CobordismLow.Local.pairCorner)
        (pairMap (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
          (SimplexCategory.δ (2 : Fin 3)))
        (pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide))) ≫
      (NUpleSimplicialSpace.cells 1 Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
    faceEval (Y := Y) (s := CobordismLow.Local.pairCorner)
        (pairMap (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1))
        (pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide))) ≫
      ((NUpleSimplicialSpace.cells 1 Y).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) := by
  refine (pairEval_snd _ _ _ _
    (pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide)))).trans
    (Eq.trans ?_ (pairEval_fst _ _ _ _
      (pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)))).symm)
  exact faceEval_congr (congrArg₂ pairMap (by decide) (by decide))

/-- The ends of a path of maps give the ends of its restriction to a face. -/
theorem intervalVertex_comp_faceEval {y y' : (mapSpace (shape s).toDiagram Y) _⦋0⦌}
    (γ : SSet.Edge y y') {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    (f : op CobordismLow.Local.pairIndex ⟶ J) (h : labelledFace f ∈ s) :
    intervalVertex 0 ≫ SSet.yonedaEquiv.symm γ.edge ≫ faceEval f h =
        SSet.const (faceValue y f h) ∧
      intervalVertex 1 ≫ SSet.yonedaEquiv.symm γ.edge ≫ faceEval f h =
        SSet.const (faceValue y' f h) :=
  ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (intervalVertex_zero_comp_edge γ)).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const (faceEval_app_zero _ _ _)))),
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (intervalVertex_one_comp_edge γ)).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const (faceEval_app_zero _ _ _))))⟩

end Eval

/-! ### Unit data and universal caps -/

variable (hY : IsPlane Y)

/-- The lower slab carries the unit of an adjunction between the last two edges of the middle
level, its first side being invertible, and the upper right box is invertible. -/
def IsUnitData (o : (mapSpace (shape CobordismLow.Local.pairOld).toDiagram Y) _⦋0⦌) : Prop :=
  IsUnitSlab hY.isSegalSpace_row hY.isSegalSpace_column (lowerSlab o) (middleLevel o) ∧
    (rightBox o).IsIso

/-- The square of the corner carries the unit of an adjunction between the two short edges on its
top. -/
def IsUniversalCap (y : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram Y) _⦋0⦌) :
    Prop :=
  IsUnitSquare hY.isSegalSpace_row hY.isSegalSpace_column (capBox y) (capTop y)

/-- The components of maps out of the old data with unit data among their maps. -/
def unitClasses : Set (SSet.π₀ (mapSpace (shape CobordismLow.Local.pairOld).toDiagram Y)) :=
  {c | ∃ o, SSet.π₀.mk o = c ∧ IsUnitData hY o}

/-- The components of maps out of the corner with a universal cap among their maps. -/
def capClasses : Set (SSet.π₀ (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram Y)) :=
  {c | ∃ y, SSet.π₀.mk y = c ∧ IsUniversalCap hY y}

variable (Y) in
/-- The components of maps out of the old data all of whose maps have invertible regular
boxes. -/
def regularClasses : Set (SSet.π₀ (mapSpace (shape CobordismLow.Local.pairOld).toDiagram Y)) :=
  {c | ∀ o, SSet.π₀.mk o = c → (leftBox o).IsIso ∧ (rightBox o).IsIso}

variable {hY}

/-- **Universal caps depend only on the component.** -/
theorem IsUniversalCap.of_π₀_eq
    {y y' : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram Y) _⦋0⦌}
    (hy : IsUniversalCap hY y) (e : SSet.π₀.mk y = SSet.π₀.mk y') : IsUniversalCap hY y' := by
  have := Canon.mapSpace.kanComplex hY.fibrant
    (X := (shape CobordismLow.Local.pairCorner).toDiagram)
  obtain ⟨γ⟩ := Canon.nonempty_edge_of_π₀_mk_eq e
  obtain ⟨hU₀, hU₁⟩ := intervalVertex_comp_faceEval γ
    (pairMap (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.δ (2 : Fin 3)))
    (pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide)))
  obtain ⟨hz₀, hz₁⟩ := intervalVertex_comp_faceEval γ
    (pairMap (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1))
    (pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)))
  exact DualPart.IsUnitSquare.of_path hy _ _
    ((Category.assoc _ _ _).trans
      ((congrArg (SSet.yonedaEquiv.symm γ.edge ≫ ·) capBox_target).trans
        (Category.assoc _ _ _).symm))
    hU₀ hU₁ hz₀ hz₁

/-- A component of the corner is chosen when any of its maps is a universal cap. -/
theorem mk_mem_capClasses_iff
    {y : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram Y) _⦋0⦌} :
    SSet.π₀.mk y ∈ capClasses hY ↔ IsUniversalCap hY y :=
  ⟨fun ⟨_, e, h⟩ => h.of_π₀_eq e, fun h => ⟨y, rfl, h⟩⟩

/-- The corner of unit data has a universal cap. -/
theorem IsUnitData.corner {o : (mapSpace (shape CobordismLow.Local.pairOld).toDiagram Y) _⦋0⦌}
    (h : IsUnitData hY o) : IsUniversalCap hY ((toCorner Y).app (op ⦋0⦌) o) := by
  have h' := h.1.corner
  rwa [lowerSlab_right, triangleOf_middleLevel] at h'

/-- Old data with invertible regular boxes and a universal cap in the corner are unit data. -/
theorem IsUnitData.of_corner {o : (mapSpace (shape CobordismLow.Local.pairOld).toDiagram Y) _⦋0⦌}
    (hl : (leftBox o).IsIso) (hr : (rightBox o).IsIso)
    (h : IsUniversalCap hY ((toCorner Y).app (op ⦋0⦌) o)) : IsUnitData hY o := by
  refine ⟨DualPart.IsUnitSlab.of_corner (hY.rlp_map_column _ (Function.injective_of_subsingleton
    (α := Fin 1) _)) (edgeTarget_lowerSlab o) (by rwa [lowerSlab_left]) ?_, hr⟩
  rwa [lowerSlab_right, triangleOf_middleLevel]

variable (hY)

/-- **Among regular data those with a unit are those with a universal cap in the corner.** -/
theorem unitClasses_inter_regularClasses :
    unitClasses hY ∩ regularClasses Y =
      SSet.mapπ₀ (toCorner Y) ⁻¹' capClasses hY ∩ regularClasses Y := by
  refine Set.ext fun c ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨o, rfl, ho⟩, hc⟩
    exact ⟨⟨_, (SSet.mapπ₀_mk _ _).symm, ho.corner⟩, hc⟩
  · rintro ⟨hcap, hc⟩
    obtain ⟨o, rfl⟩ := SSet.π₀.mk_surjective c
    refine ⟨⟨o, rfl, .of_corner (hc o rfl).1 (hc o rfl).2 ?_⟩, hc⟩
    rwa [Set.mem_preimage, SSet.mapπ₀_mk, mk_mem_capClasses_iff] at hcap

variable {hY}

/-- The map of cells of a map of planes. -/
abbrev planeCellsMap (φ : Y ⟶ Y') :
    NUpleSimplicialSpace.cells 1 Y ⟶ NUpleSimplicialSpace.cells 1 Y' :=
  cellsMap 1 φ

/-- Maps of planes keep universal caps. -/
theorem IsUniversalCap.postcomp
    {y : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram Y) _⦋0⦌}
    (h : IsUniversalCap hY y) (φ : Y ⟶ Y') (hY' : IsPlane Y') :
    IsUniversalCap hY' ((mapSpace.postcomp _ φ).app (op ⦋0⦌) y) :=
  DualPart.IsUnitSquare.map h (planeCellsMap φ) hY'.isSegalSpace_row hY'.isSegalSpace_column

/-- Maps of planes keep unit data. -/
theorem IsUnitData.postcomp {o : (mapSpace (shape CobordismLow.Local.pairOld).toDiagram Y) _⦋0⦌}
    (h : IsUnitData hY o) (φ : Y ⟶ Y') (hY' : IsPlane Y') :
    IsUnitData hY' ((mapSpace.postcomp _ φ).app (op ⦋0⦌) o) := by
  refine ⟨DualPart.IsUnitSlab.map h.1 (planeCellsMap φ) hY'.isSegalSpace_row
    hY'.isSegalSpace_column, ?_⟩
  have := h.2.map ((planeCellsMap φ).app (op ⦋1⦌))
  rw [rightBox, HoArrow.map_ofEdge] at this
  exact this

/-- Maps of planes keep the components with unit data. -/
theorem π₀_mk_postcomp_mem_unitClasses (φ : Y ⟶ Y') (hY' : IsPlane Y')
    {c : SSet.π₀ (mapSpace (shape CobordismLow.Local.pairOld).toDiagram Y)}
    (hc : c ∈ unitClasses hY) :
    SSet.mapπ₀ (mapSpace.postcomp _ φ) c ∈ unitClasses hY' := by
  obtain ⟨o, rfl, h⟩ := hc
  exact ⟨_, (SSet.mapπ₀_mk _ o).symm, h.postcomp φ hY'⟩

/-- Maps of planes keep the components with a universal cap. -/
theorem π₀_mk_postcomp_mem_capClasses (φ : Y ⟶ Y') (hY' : IsPlane Y')
    {c : SSet.π₀ (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram Y)}
    (hc : c ∈ capClasses hY) :
    SSet.mapπ₀ (mapSpace.postcomp _ φ) c ∈ capClasses hY' := by
  obtain ⟨y, rfl, h⟩ := hc
  exact ⟨_, (SSet.mapπ₀_mk _ y).symm, h.postcomp φ hY'⟩

end TangleGeneral.Values

end
