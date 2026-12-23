/-
The part of a symmetric monoidal space on classes of 1- and 2-cells.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Closure

/-!
# The part on a class of 1-cells and a class of 2-cells

Let `V` and `G` be classes of 1-cells and 2-cells at `⟨1⟩` of a symmetric monoidal 4-fold Segal
space. The points all whose 1-cells have their images at `⟨1⟩` in `V` and all whose 2-cells in
`G` form a symmetric monoidal part as soon as the classes are made of components, compose and
are tested at the Segal maps. The 3- and 4-cells of the part are arbitrary.

* `BraidedDualizability.RigidField.cellShapes`, `cellClasses`: the shapes and the sets.
* `BraidedDualizability.RigidField.CellLaws`: the laws of the two classes.
* `BraidedDualizability.RigidField.exists_cellClassesPart`: the part.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.RigidField

open FramedPart CobordismLow.DualLink

/-- The globular shapes of 1- and 2-cells. -/
def cellShapes : Set (Fin 4 → SimplexCategory) :=
  {globularShape 4 1, globularShape 4 2}

theorem mem_cellShapes {σ : Fin 4 → SimplexCategory} :
    σ ∈ cellShapes ↔ σ = globularShape 4 1 ∨ σ = globularShape 4 2 := by
  simp [cellShapes]

theorem exists_eq_globularShape_of_mem_cellShapes {σ : Fin 4 → SimplexCategory}
    (h : σ ∈ cellShapes) : ∃ j ≤ 4, σ = globularShape 4 j := by
  rcases mem_cellShapes.1 h with h | h <;> exact ⟨_, by decide, h⟩

theorem arrShape_mem_cellShapes : arrShape ∈ cellShapes :=
  mem_cellShapes.2 (Or.inl arrShape_eq)

theorem squareShape_mem_cellShapes : squareShape ∈ cellShapes :=
  mem_cellShapes.2 (Or.inr squareShape_eq)

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4)
  (V : Set (((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌))
  (G : Set (((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌))

/-- The image at `⟨1⟩` of a cell of a given shape. -/
abbrev imageOfShape {m : SegalGamma} {σ τ : Fin 4 → SimplexCategory} (φ : m ⟶ (1 : ℕ))
    (h : τ = σ) (z : ((C.obj m).obj (op σ)) _⦋0⦌) : ((C.obj (1 : ℕ)).obj (op τ)) _⦋0⦌ :=
  ((C.map φ).app (op τ)).app (op ⦋0⦌) (((C.obj m).map (eqToHom h).op).app (op ⦋0⦌) z)

/-- The cells of a shape all whose images at `⟨1⟩` are in the classes. -/
def cellClasses (m : SegalGamma) (σ : Fin 4 → SimplexCategory) :
    Set (((C.obj m).obj (op σ)) _⦋0⦌) :=
  {z | (∀ (h : arrShape = σ) (φ : m ⟶ (1 : ℕ)), imageOfShape C φ h z ∈ V) ∧
    ∀ (h : squareShape = σ) (φ : m ⟶ (1 : ℕ)), imageOfShape C φ h z ∈ G}

variable {C V G}

theorem imageOfShape_rfl {m : SegalGamma} {σ : Fin 4 → SimplexCategory} (φ : m ⟶ (1 : ℕ))
    (z : ((C.obj m).obj (op σ)) _⦋0⦌) :
    imageOfShape C φ rfl z = ((C.map φ).app (op σ)).app (op ⦋0⦌) z := by
  simp only [imageOfShape, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
  rfl

theorem mem_cellClasses_arrShape {m : SegalGamma}
    {z : ((C.obj m).obj (op arrShape)) _⦋0⦌} :
    z ∈ cellClasses C V G m arrShape ↔
      ∀ φ : m ⟶ (1 : ℕ), ((C.map φ).app _).app (op ⦋0⦌) z ∈ V :=
  ⟨fun h φ => imageOfShape_rfl φ z ▸ h.1 rfl φ, fun h => ⟨fun _ φ => (imageOfShape_rfl φ z).symm ▸
    h φ, fun h' => absurd h'.symm arrShape_ne_squareShape⟩⟩

theorem mem_cellClasses_squareShape {m : SegalGamma}
    {z : ((C.obj m).obj (op squareShape)) _⦋0⦌} :
    z ∈ cellClasses C V G m squareShape ↔
      ∀ φ : m ⟶ (1 : ℕ), ((C.map φ).app _).app (op ⦋0⦌) z ∈ G :=
  ⟨fun h φ => imageOfShape_rfl φ z ▸ h.2 rfl φ, fun h => ⟨fun h' => absurd h'
    arrShape_ne_squareShape, fun _ φ => (imageOfShape_rfl φ z).symm ▸ h φ⟩⟩

variable (C V G)

/-- The laws of two classes of cells under which they cut out a symmetric monoidal part. -/
structure CellLaws : Prop where
  /-- The 1-cells of the class form components. -/
  arr_congr (z z' : ((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌) :
    SSet.π₀.mk z = SSet.π₀.mk z' → z ∈ V → z' ∈ V
  /-- The 2-cells of the class form components. -/
  square_congr (z z' : ((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌) :
    SSet.π₀.mk z = SSet.π₀.mk z' → z ∈ G → z' ∈ G
  /-- The 1-cells of the class compose. -/
  arr_comp (z : ((C.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋2⦌ ⦋0⦌))) _⦋0⦌) :
    let face : Fin 3 → ((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌ := fun j =>
      ((C.obj (1 : ℕ)).map ((cellIndexFunctor 1 4).map
        (Prod.mkHom (SimplexCategory.δ j) (𝟙 ⦋0⦌))).op).app (op ⦋0⦌) z
    face 2 ∈ V → face 0 ∈ V → face 1 ∈ V
  /-- The 2-cells of the class compose horizontally. -/
  square_comp_zero (z : ((C.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋2⦌ ⦋1⦌))) _⦋0⦌) :
    let face : Fin 3 → ((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌ := fun j =>
      ((C.obj (1 : ℕ)).map ((cellIndexFunctor 1 4).map
        (Prod.mkHom (SimplexCategory.δ j) (𝟙 ⦋1⦌))).op).app (op ⦋0⦌) z
    face 2 ∈ G → face 0 ∈ G → face 1 ∈ G
  /-- The 2-cells of the class compose vertically. -/
  square_comp_one (z : ((C.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋2⦌))) _⦋0⦌) :
    let face : Fin 3 → ((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌ := fun j =>
      ((C.obj (1 : ℕ)).map ((cellIndexFunctor 1 4).map
        (Prod.mkHom (𝟙 ⦋1⦌) (SimplexCategory.δ j))).op).app (op ⦋0⦌) z
    face 2 ∈ G → face 0 ∈ G → face 1 ∈ G
  /-- The 1-cells of the class are tested at the Segal maps. -/
  arr_segal (m : ℕ) (z : ((C.obj m).obj (op arrShape)) _⦋0⦌) :
    (∀ β, ((C.map (SegalGamma.segalMorphism m β)).app _).app (op ⦋0⦌) z ∈ V) →
      ∀ φ : @Quiver.Hom SegalGamma _ m (1 : ℕ), ((C.map φ).app _).app (op ⦋0⦌) z ∈ V
  /-- The 2-cells of the class are tested at the Segal maps. -/
  square_segal (m : ℕ) (z : ((C.obj m).obj (op squareShape)) _⦋0⦌) :
    (∀ β, ((C.map (SegalGamma.segalMorphism m β)).app _).app (op ⦋0⦌) z ∈ G) →
      ∀ φ : @Quiver.Hom SegalGamma _ m (1 : ℕ), ((C.map φ).app _).app (op ⦋0⦌) z ∈ G

variable {C V G}

/-- Images at `⟨1⟩` commute with restrictions of cells. -/
theorem imageOfShape_map {m m' : SegalGamma} {σ τ : Fin 4 → SimplexCategory} (g : m ⟶ m')
    (φ : m' ⟶ (1 : ℕ)) (h : τ = σ) (z : ((C.obj m).obj (op σ)) _⦋0⦌) :
    imageOfShape C φ h (((C.map g).app (op σ)).app (op ⦋0⦌) z) = imageOfShape C (g ≫ φ) h z := by
  simp only [imageOfShape, Functor.map_comp, NatTrans.comp_app]
  exact congrArg (((C.map φ).app _).app _) (map_app_naturality C g _ z).symm

/-- A law of triangles at `⟨1⟩` gives it for all images. -/
theorem mem_cellClasses_of_triangle (F : SimplexCategory ⥤ (Fin 4 → SimplexCategory))
    (Pr : Set (((C.obj (1 : ℕ)).obj (op (F.obj ⦋1⦌))) _⦋0⦌))
    (law : ∀ w,
      ((C.obj (1 : ℕ)).map (F.map (SimplexCategory.δ (2 : Fin 3))).op).app (op ⦋0⦌) w ∈ Pr →
      ((C.obj (1 : ℕ)).map (F.map (SimplexCategory.δ (0 : Fin 3))).op).app (op ⦋0⦌) w ∈ Pr →
        ((C.obj (1 : ℕ)).map (F.map (SimplexCategory.δ (1 : Fin 3))).op).app (op ⦋0⦌) w ∈ Pr)
    {m : SegalGamma}
    (hPr : ∀ x : ((C.obj m).obj (op (F.obj ⦋1⦌))) _⦋0⦌,
      x ∈ cellClasses C V G m (F.obj ⦋1⦌) ↔
        ∀ φ : m ⟶ (1 : ℕ), ((C.map φ).app _).app (op ⦋0⦌) x ∈ Pr)
    (hmem : F.obj ⦋1⦌ ∈ cellShapes)
    (z : ((C.obj m).obj (op (F.obj ⦋2⦌))) _⦋0⦌) :
    let face : Fin 3 → ((C.obj m).obj (op (F.obj ⦋1⦌))) _⦋0⦌ :=
      fun j => ((C.obj m).map (F.map (SimplexCategory.δ j)).op).app (op ⦋0⦌) z
    face 2 ∈ cellPart cellShapes (cellClasses C V G) m _ →
      face 0 ∈ cellPart cellShapes (cellClasses C V G) m _ →
        face 1 ∈ cellClasses C V G m (F.obj ⦋1⦌) := by
  intro face h₂ h₀
  refine (hPr _).2 fun φ => ?_
  rw [map_app_naturality]
  refine law _ ?_ ?_
  · rw [← map_app_naturality]
    exact (hPr _).1 (mem_of_mem_cellPart hmem h₂) φ
  · rw [← map_app_naturality]
    exact (hPr _).1 (mem_of_mem_cellPart hmem h₀) φ

variable (L : CellLaws C V G)
include L

theorem CellLaws.comp_mem (m : SegalGamma) (i : Fin 4) (σ : Fin 4 → SimplexCategory)
    (hσ : σ ∈ cellShapes) (hi : σ i = ⦋1⦌)
    (z : ((C.obj m).obj (op ((sliceFunctor i σ).obj ⦋2⦌))) _⦋0⦌) :
    let face : Fin 3 → ((C.obj m).obj (op ((sliceFunctor i σ).obj ⦋1⦌))) _⦋0⦌ :=
      fun j => ((C.obj m).map ((sliceFunctor i σ).map (SimplexCategory.δ j)).op).app (op ⦋0⦌) z
    face 2 ∈ cellPart cellShapes (cellClasses C V G) m _ →
      face 0 ∈ cellPart cellShapes (cellClasses C V G) m _ →
        face 1 ∈ cellClasses C V G m ((sliceFunctor i σ).obj ⦋1⦌) := by
  rcases mem_cellShapes.1 hσ with rfl | rfl
  · obtain rfl : i = 0 := by
      have := congrArg SimplexCategory.len hi
      fin_cases i <;> simp_all [globularShape]
    have hF : sliceFunctor (0 : Fin 4) (globularShape 4 1) =
        Prod.sectL SimplexCategory ⦋0⦌ ⋙ cellIndexFunctor 1 4 :=
      arrShape_eq ▸ sliceFunctor_arrShape
    revert z
    generalize sliceFunctor (0 : Fin 4) (globularShape 4 1) = F at hF ⊢
    subst hF
    intro z
    exact mem_cellClasses_of_triangle (Prod.sectL SimplexCategory ⦋0⦌ ⋙ cellIndexFunctor 1 4) V
      L.arr_comp (fun _ => mem_cellClasses_arrShape) arrShape_mem_cellShapes z
  · have hi' : i = 0 ∨ i = 1 := by
      have := congrArg SimplexCategory.len hi
      fin_cases i <;> simp_all [globularShape]
    rcases hi' with rfl | rfl
    · have hF : sliceFunctor (0 : Fin 4) (globularShape 4 2) =
          Prod.sectL SimplexCategory ⦋1⦌ ⋙ cellIndexFunctor 1 4 :=
        squareShape_eq ▸ sliceFunctor_squareShape_zero
      revert z
      generalize sliceFunctor (0 : Fin 4) (globularShape 4 2) = F at hF ⊢
      subst hF
      intro z
      exact mem_cellClasses_of_triangle (Prod.sectL SimplexCategory ⦋1⦌ ⋙ cellIndexFunctor 1 4) G
        L.square_comp_zero (fun _ => mem_cellClasses_squareShape) squareShape_mem_cellShapes z
    · have hF : sliceFunctor (1 : Fin 4) (globularShape 4 2) =
          Prod.sectR ⦋1⦌ SimplexCategory ⋙ cellIndexFunctor 1 4 :=
        squareShape_eq ▸ sliceFunctor_squareShape_one
      revert z
      generalize sliceFunctor (1 : Fin 4) (globularShape 4 2) = F at hF ⊢
      subst hF
      intro z
      exact mem_cellClasses_of_triangle (Prod.sectR ⦋1⦌ SimplexCategory ⋙ cellIndexFunctor 1 4) G
        L.square_comp_one (fun _ => mem_cellClasses_squareShape) squareShape_mem_cellShapes z

/-- **The part on two classes of cells.** -/
theorem exists_cellClassesPart (hC : IsSymmetricMonoidal C) :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4) (ι : D ⟶ C),
      (∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
        ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
          z ∈ cellPart cellShapes (cellClasses C V G) m K) ∧
      (∀ m K, SSet.KanComplex ((D.obj m).obj K)) ∧ IsSymmetricMonoidal D := by
  refine exists_symmetricMonoidal_cellPart hC (fun m K => (hC.1 m).1.kanComplex_obj 0 K.unop)
    (fun σ hσ i => ?_) (fun m σ _ x y h hx => ?_) (fun {m m'} g σ hσ z hz => ?_) L.comp_mem
    (fun m σ hσ z hz => ?_)
  · obtain ⟨j, _, rfl⟩ := exists_eq_globularShape_of_mem_cellShapes hσ
    exact len_globularShape_le 4 j i
  · have move : ∀ {τ : Fin 4 → SimplexCategory} (e : τ = σ) (φ : m ⟶ (1 : ℕ)),
        SSet.π₀.mk (imageOfShape C φ e x) = SSet.π₀.mk (imageOfShape C φ e y) := fun e φ =>
      π₀_mk_app_eq _ (π₀_mk_app_eq _ h)
    exact ⟨fun e φ => L.arr_congr _ _ (move e φ) (hx.1 e φ),
      fun e φ => L.square_congr _ _ (move e φ) (hx.2 e φ)⟩
  · have hz := mem_of_mem_cellPart hσ hz
    refine ⟨fun h φ => ?_, fun h φ => ?_⟩
    · rw [imageOfShape_map]
      exact hz.1 h (g ≫ φ)
    · rw [imageOfShape_map]
      exact hz.2 h (g ≫ φ)
  · refine ⟨fun h => L.arr_segal m _ fun β => ?_, fun h => L.square_segal m _ fun β => ?_⟩
    · have := (mem_of_mem_cellPart hσ (hz β)).1 h (𝟙 _)
      rw [imageOfShape_map, Category.comp_id] at this
      exact this
    · have := (mem_of_mem_cellPart hσ (hz β)).2 h (𝟙 _)
      rw [imageOfShape_map, Category.comp_id] at this
      exact this

end BraidedDualizability.RigidField

end
