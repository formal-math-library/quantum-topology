/-
Membership in the part on two classes of cells.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.ValidGoodPart
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Identities
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.LabelLifts

/-!
# The 1- and 2-cells of the part on two classes of cells

Let `V` and `G` be classes of 1- and 2-cells at `⟨1⟩` with the laws of a part, and suppose that
the identities of objects are in `V` and the identities of 1-cells in `V` are in `G`. Then only
the cell itself and its two faces have to be tested: a 1-cell is in the part exactly when its
images are in `V`, and a 2-cell exactly when its images are in `G` and its faces in the part. At
`⟨1⟩` the images can be left out.

* `BraidedDualizability.RigidField.CellUnits`: the identities are in the classes.
* `BraidedDualizability.RigidField.mem_cellPart_arrShape_iff`,
  `mem_cellPart_squareShape_iff`: cells in the part.
* `BraidedDualizability.RigidField.mem_cellPart_of_len_zero`: cells without length in the first
  direction are in the part.
* `BraidedDualizability.RigidField.mem_cellPart_arrShape_iff_mem`,
  `mem_cellPart_squareShape_iff_mem`: cells in the part at `⟨1⟩`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.RigidField

open FramedPart CobordismLow.DualLink

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4)
  (V : Set (((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌))
  (G : Set (((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌))

/-- The identity 1-cells are in the first class, the identity 2-cells of its members in the
second. -/
structure CellUnits : Prop where
  /-- The identity of an object is in the first class. -/
  obj_unit (x : ((C.obj (1 : ℕ)).obj (op (zeroIndex 4))) _⦋0⦌) :
    ((C.obj (1 : ℕ)).map (toZero arrShape).op).app (op ⦋0⦌) x ∈ V
  /-- The identity of a 1-cell of the first class is in the second. -/
  arr_unit (z : ((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌) : z ∈ V →
    ((C.obj (1 : ℕ)).map (cellIndexMap 2 (𝟙 ⦋1⦌) (SimplexCategory.σ (0 : Fin 1))).op).app
      (op ⦋0⦌) z ∈ G

variable {C V G}

/-- The sets of the part move along equalities of shapes. -/
theorem map_eqToHom_mem_cellClasses {m : SegalGamma} {σ τ : Fin 4 → SimplexCategory} (h : σ = τ)
    {w : ((C.obj m).obj (op τ)) _⦋0⦌} (hw : w ∈ cellClasses C V G m τ) :
    ((C.obj m).map (eqToHom h).op).app (op ⦋0⦌) w ∈ cellClasses C V G m σ := by
  subst h
  rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
  exact hw

/-- The sets of the part are made of components. -/
theorem cellClasses_congr (L : CellLaws C V G) (m : SegalGamma) (σ : Fin 4 → SimplexCategory)
    (_ : σ ∈ cellShapes) (x y : ((C.obj m).obj (op σ)) _⦋0⦌) (h : SSet.π₀.mk x = SSet.π₀.mk y)
    (hx : x ∈ cellClasses C V G m σ) : y ∈ cellClasses C V G m σ := by
  have move : ∀ {τ : Fin 4 → SimplexCategory} (e : τ = σ) (φ : m ⟶ (1 : ℕ)),
      SSet.π₀.mk (imageOfShape C φ e x) = SSet.π₀.mk (imageOfShape C φ e y) := fun e φ =>
    π₀_mk_app_eq _ (π₀_mk_app_eq _ h)
  exact ⟨fun e φ => L.arr_congr _ _ (move e φ) (hx.1 e φ),
    fun e φ => L.square_congr _ _ (move e φ) (hx.2 e φ)⟩

variable (hU : CellUnits C V G)
include hU

/-- The degenerate 1-cell on an object is in its set. -/
theorem CellUnits.toZero_arrShape_mem {m : SegalGamma}
    (y : ((C.obj m).obj (op (zeroIndex 4))) _⦋0⦌) :
    ((C.obj m).map (toZero arrShape).op).app (op ⦋0⦌) y ∈ cellClasses C V G m arrShape := by
  refine mem_cellClasses_arrShape.2 fun φ => ?_
  rw [map_app_naturality]
  exact hU.obj_unit _

/-- The degenerate 2-cell on a 1-cell of the class is in its set. -/
theorem CellUnits.degenerate_squareShape_mem {m : SegalGamma}
    {z : ((C.obj m).obj (op arrShape)) _⦋0⦌} (hz : z ∈ cellClasses C V G m arrShape) :
    ((C.obj m).map (cellIndexMap 2 (𝟙 ⦋1⦌) (SimplexCategory.σ (0 : Fin 1))).op).app (op ⦋0⦌) z ∈
      cellClasses C V G m squareShape := by
  refine mem_cellClasses_squareShape.2 fun φ => ?_
  rw [map_app_naturality]
  exact hU.arr_unit _ (mem_cellClasses_arrShape.1 hz φ)

/-- Every object is in the part. -/
theorem CellUnits.mem_cellPart_zeroIndex {m : SegalGamma}
    (y : ((C.obj m).obj (op (zeroIndex 4))) _⦋0⦌) :
    y ∈ cellPart cellShapes (cellClasses C V G) m (op (zeroIndex 4)) := by
  rw [mem_cellPart_zeroIndex_iff]
  intro σ hσ
  rcases mem_cellShapes.1 hσ with rfl | rfl
  · rw [← arrShape_eq]
    exact hU.toZero_arrShape_mem y
  · rw [← squareShape_eq, hom_zeroIndex_ext (toZero squareShape)
      (cellIndexMap 2 (𝟙 ⦋1⦌) (SimplexCategory.σ (0 : Fin 1)) ≫ toZero arrShape),
      ← map_map_point]
    exact hU.degenerate_squareShape_mem (hU.toZero_arrShape_mem y)

/-- Degenerate cells on cells of the part are in their sets. -/
theorem CellUnits.globularProj_mem (m : SegalGamma) (p : Fin 4)
    (hp : globularShape 4 (p + 1) ∈ cellShapes)
    (y : ((C.obj m).obj (op (globularShape 4 p))) _⦋0⦌)
    (hy : y ∈ faceSet cellShapes (cellClasses C V G) m (op (globularShape 4 p))) :
    ((C.obj m).map (globularProj p).op).app (op ⦋0⦌) y ∈
      cellClasses C V G m (globularShape 4 (p + 1)) := by
  have hp2 : (p : ℕ) = 0 ∨ (p : ℕ) = 1 := by
    by_contra h
    rcases mem_cellShapes.1 hp with h' | h' <;>
      exact absurd (congrArg SimplexCategory.len (congrFun h' 2))
        (by rw [globularShape_of_lt (show ((2 : Fin 4) : ℕ) < (p : ℕ) + 1 by
              change 2 < (p : ℕ) + 1
              omega)]
            decide)
  rcases hp2 with h | h
  · obtain rfl : p = 0 := Fin.ext h
    have h' := hU.mem_cellPart_zeroIndex
      (((C.obj m).map (eqToHom (globularShape_zero (n := 4)).symm).op).app (op ⦋0⦌) y)
    have := h' _ hp (globularProj (0 : Fin 4) ≫ eqToHom (globularShape_zero (n := 4)))
    rw [map_map_point, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at this
    exact this
  · obtain rfl : p = 1 := Fin.ext h
    have hz := hy _ arrShape_mem_cellShapes (eqToHom arrShape_eq) fun l => by
      rw [FramedPart.eqToHom_component]
      have : ∀ {a b : SimplexCategory} (h : a = b),
          Function.Injective (eqToHom h).toOrderHom := by
        rintro a _ rfl
        exact fun x y h => h
      exact this _
    have hs := map_eqToHom_mem_cellClasses squareShape_eq.symm (hU.degenerate_squareShape_mem hz)
    rw [map_map_point, map_map_point] at hs
    rw [globularProj_one]
    exact hs

variable (L : CellLaws C V G) (hC : IsSymmetricMonoidal C)
include L hC

/-- A 1-cell is in the part exactly when its images are in the class. -/
theorem mem_cellPart_arrShape_iff {m : SegalGamma} {z : ((C.obj m).obj (op arrShape)) _⦋0⦌} :
    z ∈ cellPart cellShapes (cellClasses C V G) m (op arrShape) ↔
      ∀ φ : m ⟶ (1 : ℕ), ((C.map φ).app _).app (op ⦋0⦌) z ∈ V := by
  refine ⟨fun h => mem_cellClasses_arrShape.1 (mem_of_mem_cellPart arrShape_mem_cellShapes h),
    fun h => ?_⟩
  have key : ∀ {σ : Fin 4 → SimplexCategory} (_ : σ = globularShape 4 1)
      (w : ((C.obj m).obj (op σ)) _⦋0⦌), w ∈ cellClasses C V G m σ →
        w ∈ cellPart cellShapes (cellClasses C V G) m (op σ) := by
    rintro σ rfl w hw
    refine (mem_cellPart_globularShape_succ_iff hC.1
      (fun σ hσ => exists_eq_globularShape_of_mem_cellShapes hσ) (cellClasses_congr L)
      hU.globularProj_mem (0 : Fin 4)).2 ⟨fun _ => hw, fun e => ?_⟩
    have : ∀ {τ : Fin 4 → SimplexCategory} (_ : τ = zeroIndex 4)
        (y : ((C.obj m).obj (op τ)) _⦋0⦌),
        y ∈ cellPart cellShapes (cellClasses C V G) m (op τ) := by
      rintro τ rfl y
      exact hU.mem_cellPart_zeroIndex y
    exact this globularShape_zero _
  exact key arrShape_eq z (mem_cellClasses_arrShape.2 h)

/-- Every point of a level of length zero in the first direction is in the part. -/
theorem mem_cellPart_of_len_zero {m : SegalGamma} {K : Fin 4 → SimplexCategory}
    (hK : (K 0).len = 0) (z : ((C.obj m).obj (op K)) _⦋0⦌) :
    z ∈ cellPart cellShapes (cellClasses C V G) m (op K) := by
  rw [cellPart_eq_faceSet hC.1 (fun σ hσ => exists_eq_globularShape_of_mem_cellShapes hσ)
    (cellClasses_congr L) hU.globularProj_mem]
  intro σ hσ v hv
  have h : σ 0 = ⦋1⦌ := by
    rcases mem_cellShapes.1 hσ with rfl | rfl <;> rfl
  have := Fintype.card_le_of_injective _ (hv 0)
  simp only [Fintype.card_fin, h, SimplexCategory.len_mk] at this
  omega

/-- A 2-cell is in the part exactly when its images are in the class and its two faces are in
the part. -/
theorem mem_cellPart_squareShape_iff {m : SegalGamma}
    {z : ((C.obj m).obj (op squareShape)) _⦋0⦌} :
    z ∈ cellPart cellShapes (cellClasses C V G) m (op squareShape) ↔
      (∀ φ : m ⟶ (1 : ℕ), ((C.map φ).app _).app (op ⦋0⦌) z ∈ G) ∧
        ∀ (e : Fin 2) (φ : m ⟶ (1 : ℕ)), ((C.map φ).app _).app (op ⦋0⦌)
          (((C.obj m).map (eqToHom arrShape_eq ≫ globularFace (1 : Fin 4) e ≫
            eqToHom squareShape_eq.symm).op).app (op ⦋0⦌) z) ∈ V := by
  constructor
  · exact fun h => ⟨mem_cellClasses_squareShape.1
        (mem_of_mem_cellPart squareShape_mem_cellShapes h),
      fun e => (mem_cellPart_arrShape_iff hU L hC).1 (map_mem_cellPart _ h)⟩
  rintro ⟨hG, hV⟩
  have key : ∀ {σ τ : Fin 4 → SimplexCategory} (h₂ : σ = globularShape 4 2)
      (h₁ : τ = globularShape 4 1) (w : ((C.obj m).obj (op σ)) _⦋0⦌),
      w ∈ cellClasses C V G m σ →
      (∀ e : Fin 2, ((C.obj m).map
        (eqToHom h₁ ≫ globularFace (1 : Fin 4) e ≫ eqToHom h₂.symm).op).app (op ⦋0⦌) w ∈
          cellPart cellShapes (cellClasses C V G) m (op τ)) →
        w ∈ cellPart cellShapes (cellClasses C V G) m (op σ) := by
    rintro σ τ rfl rfl w hw hf
    refine (mem_cellPart_globularShape_succ_iff hC.1
      (fun σ hσ => exists_eq_globularShape_of_mem_cellShapes hσ) (cellClasses_congr L)
      hU.globularProj_mem (1 : Fin 4)).2 ⟨fun _ => hw, fun e => ?_⟩
    have := hf e
    rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id] at this
    exact this
  exact key squareShape_eq arrShape_eq z (mem_cellClasses_squareShape.2 hG)
    fun e => (mem_cellPart_arrShape_iff hU L hC).2 (hV e)

/-- At `⟨1⟩` a 1-cell is in the part exactly when it is in the class. -/
theorem mem_cellPart_arrShape_iff_mem {z : ((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌} :
    z ∈ cellPart cellShapes (cellClasses C V G) (1 : ℕ) (op arrShape) ↔ z ∈ V := by
  rw [mem_cellPart_arrShape_iff hU L hC]
  refine ⟨fun h => ?_, fun h => L.arr_segal 1 z fun β => ?_⟩
  · have := h (𝟙 _)
    rw [CategoryTheory.Functor.map_id] at this
    exact this
  · rw [FramedPointing.segalMorphism_one_eq_id, CategoryTheory.Functor.map_id]
    exact h

/-- At `⟨1⟩` a 2-cell is in the part exactly when it is in its class and its two faces in
theirs. -/
theorem mem_cellPart_squareShape_iff_mem {z : ((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌} :
    z ∈ cellPart cellShapes (cellClasses C V G) (1 : ℕ) (op squareShape) ↔
      z ∈ G ∧ ∀ e : Fin 2, ((C.obj (1 : ℕ)).map (eqToHom arrShape_eq ≫
        globularFace (1 : Fin 4) e ≫ eqToHom squareShape_eq.symm).op).app (op ⦋0⦌) z ∈ V := by
  rw [mem_cellPart_squareShape_iff hU L hC]
  refine ⟨fun ⟨h, h'⟩ => ⟨?_, fun e => ?_⟩, fun ⟨h, h'⟩ => ⟨L.square_segal 1 z fun β => ?_,
    fun e => L.arr_segal 1 _ fun β => ?_⟩⟩
  · have := h (𝟙 _)
    rw [CategoryTheory.Functor.map_id] at this
    exact this
  · have := h' e (𝟙 _)
    rw [CategoryTheory.Functor.map_id] at this
    exact this
  · rw [FramedPointing.segalMorphism_one_eq_id, CategoryTheory.Functor.map_id]
    exact h
  · rw [FramedPointing.segalMorphism_one_eq_id, CategoryTheory.Functor.map_id]
    exact h' e

end BraidedDualizability.RigidField

end
