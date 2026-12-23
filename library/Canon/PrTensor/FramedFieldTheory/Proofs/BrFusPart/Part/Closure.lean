/-
The part of a pointed presented space on a class of pointed cells.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Predicates
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.CellPartMembership
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedMonoidal

/-!
# The part on valid 1-cells, good 2-cells and a class of 3-cells

Let `T` be a class of cells of `A⟨1⟩`, read at the shape of 3-cells. The points of the pointed
space all whose 1-cells are valid, 2-cells good and 3-cells in `T` at every image at `⟨1⟩` form a
symmetric monoidal 4-fold Segal space as soon as these cells form components, compose and are
tested at the Segal maps.

* `BraidedDualizability.RigidField.partShapes`, `partSet`: the shapes and the sets.
* `BraidedDualizability.RigidField.PartLaws`: the laws of the three classes.
* `BraidedDualizability.RigidField.exists_pointedPart`: the part.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

/-- The globular shapes of 1-, 2- and 3-cells. -/
def partShapes : Set (Fin 4 → SimplexCategory) :=
  {globularShape 4 1, globularShape 4 2, globularShape 4 3}

theorem mem_partShapes {σ : Fin 4 → SimplexCategory} :
    σ ∈ partShapes ↔
      σ = globularShape 4 1 ∨ σ = globularShape 4 2 ∨ σ = globularShape 4 3 := by
  simp [partShapes]

theorem exists_eq_globularShape_of_mem_partShapes {σ : Fin 4 → SimplexCategory}
    (h : σ ∈ partShapes) : ∃ j ≤ 4, σ = globularShape 4 j := by
  rcases mem_partShapes.1 h with h | h | h <;> exact ⟨_, by decide, h⟩

theorem arrShape_eq : arrShape = globularShape 4 1 :=
  funext fun i => by fin_cases i <;> rfl

theorem squareShape_eq : squareShape = globularShape 4 2 :=
  funext fun i => by fin_cases i <;> rfl

theorem arrShape_ne_squareShape : arrShape ≠ squareShape := fun h =>
  absurd (congrArg SimplexCategory.len (congrFun h 1)) (by decide)

theorem arrShape_ne_top : arrShape ≠ globularShape 4 3 := fun h =>
  absurd (congrArg SimplexCategory.len (congrFun h 1)) (by decide)

theorem squareShape_ne_top : squareShape ≠ globularShape 4 3 := fun h =>
  absurd (congrArg SimplexCategory.len (congrFun h 2)) (by decide)

/-- The slice of 1-cells in their direction. -/
theorem sliceFunctor_arrShape :
    sliceFunctor (0 : Fin 4) arrShape = Prod.sectL SimplexCategory ⦋0⦌ ⋙ cellIndexFunctor 1 4 := by
  refine Functor.pi_ext _ _ fun i => ?_
  fin_cases i <;> rfl

/-- The slice of 2-cells in the first direction. -/
theorem sliceFunctor_squareShape_zero :
    sliceFunctor (0 : Fin 4) squareShape =
      Prod.sectL SimplexCategory ⦋1⦌ ⋙ cellIndexFunctor 1 4 := by
  refine Functor.pi_ext _ _ fun i => ?_
  fin_cases i <;> rfl

/-- The slice of 2-cells in the second direction. -/
theorem sliceFunctor_squareShape_one :
    sliceFunctor (1 : Fin 4) squareShape =
      Prod.sectR ⦋1⦌ SimplexCategory ⋙ cellIndexFunctor 1 4 := by
  refine Functor.pi_ext _ _ fun i => ?_
  fin_cases i <;> rfl

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {e : (A.obj (0 : ℕ)).Obj}
  (hP : BrTensPresentation.IsStrictAtUnitTwo P e) (R : SubBrTens k)
  (T : Set (((A.obj (1 : ℕ)).obj (op (globularShape 4 3))) _⦋0⦌))

/-- A cell of the pointed space moved along an equality of shapes. -/
abbrev castCell {m : SegalGamma} {σ τ : Fin 4 → SimplexCategory} (h : τ = σ)
    (z : (((pointed P hP R).obj m).obj (op σ)) _⦋0⦌) :
    (((pointed P hP R).obj m).obj (op τ)) _⦋0⦌ :=
  (((pointed P hP R).obj m).map (eqToHom h).op).app (op ⦋0⦌) z

/-- The image in `A⟨1⟩` of a cell along a map to `⟨1⟩`. -/
abbrev imageCellAt {m : SegalGamma} {σ : Fin 4 → SimplexCategory} (φ : m ⟶ (1 : ℕ))
    (z : (((pointed P hP R).obj m).obj (op σ)) _⦋0⦌) :
    ((A.obj (1 : ℕ)).obj (op σ)) _⦋0⦌ :=
  (((repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ)).app (op σ)).app (op ⦋0⦌)
    ((((pointed P hP R).map φ).app (op σ)).app (op ⦋0⦌) z)

/-- The cells of a shape in the part: valid 1-cells, good 2-cells, 3-cells in the class. -/
def partSet (m : SegalGamma) (σ : Fin 4 → SimplexCategory) :
    Set ((((pointed P hP R).obj m).obj (op σ)) _⦋0⦌) :=
  {z | (∀ h : arrShape = σ, IsValidCellAt P hP R (castCell P hP R h z)) ∧
    (∀ h : squareShape = σ, IsGoodCellAt P hP R (castCell P hP R h z)) ∧
    ∀ h : globularShape 4 3 = σ, ∀ φ : m ⟶ (1 : ℕ),
      imageCellAt P hP R φ (castCell P hP R h z) ∈ T}

theorem mem_partSet_arrShape {m : SegalGamma}
    {z : (((pointed P hP R).obj m).obj (op arrShape)) _⦋0⦌} :
    z ∈ partSet P hP R T m arrShape ↔ IsValidCellAt P hP R z := by
  have hz : castCell P hP R rfl z = z := by
    simp only [castCell, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
    rfl
  exact ⟨fun h => hz ▸ h.1 rfl, fun h => ⟨fun _ => hz.symm ▸ h,
    fun h' => absurd h'.symm arrShape_ne_squareShape,
    fun h' => absurd h'.symm arrShape_ne_top⟩⟩

theorem mem_partSet_squareShape {m : SegalGamma}
    {z : (((pointed P hP R).obj m).obj (op squareShape)) _⦋0⦌} :
    z ∈ partSet P hP R T m squareShape ↔ IsGoodCellAt P hP R z := by
  have hz : castCell P hP R rfl z = z := by
    simp only [castCell, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
    rfl
  exact ⟨fun h => hz ▸ h.2.1 rfl, fun h => ⟨fun h' => absurd h' arrShape_ne_squareShape,
    fun _ => hz.symm ▸ h, fun h' => absurd h'.symm squareShape_ne_top⟩⟩

theorem mem_partSet_top {m : SegalGamma}
    {z : (((pointed P hP R).obj m).obj (op (globularShape 4 3))) _⦋0⦌} :
    z ∈ partSet P hP R T m (globularShape 4 3) ↔
      ∀ φ : m ⟶ (1 : ℕ), imageCellAt P hP R φ z ∈ T := by
  have hz : castCell P hP R rfl z = z := by
    simp only [castCell, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
    rfl
  exact ⟨fun h => hz ▸ h.2.2 rfl, fun h => ⟨fun h' => absurd h' arrShape_ne_top,
    fun h' => absurd h' squareShape_ne_top, fun _ => hz.symm ▸ h⟩⟩

/-- The laws of valid 1-cells, good 2-cells and the class of 3-cells under which they cut out
a symmetric monoidal part. -/
structure PartLaws : Prop where
  /-- Valid 1-cells form components. -/
  valid_congr (z z' : (((pointed P hP R).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌) :
    SSet.π₀.mk z = SSet.π₀.mk z' → IsValidCell P hP R z → IsValidCell P hP R z'
  /-- Good 2-cells form components. -/
  good_congr (z z' : (((pointed P hP R).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌) :
    SSet.π₀.mk z = SSet.π₀.mk z' → IsGoodCell P hP R z → IsGoodCell P hP R z'
  /-- The class of 3-cells is made of components. -/
  top_congr (w w' : ((A.obj (1 : ℕ)).obj (op (globularShape 4 3))) _⦋0⦌) :
    SSet.π₀.mk w = SSet.π₀.mk w' → w ∈ T → w' ∈ T
  /-- Valid 1-cells compose. -/
  valid_comp (z : (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋2⦌ ⦋0⦌))) _⦋0⦌) :
    let face : Fin 3 → (((pointed P hP R).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌ := fun j =>
      (((pointed P hP R).obj (1 : ℕ)).map ((cellIndexFunctor 1 4).map
        (Prod.mkHom (SimplexCategory.δ j) (𝟙 ⦋0⦌))).op).app (op ⦋0⦌) z
    IsValidCell P hP R (face 2) → IsValidCell P hP R (face 0) → IsValidCell P hP R (face 1)
  /-- Good 2-cells compose horizontally. -/
  good_comp_zero (z : (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋2⦌ ⦋1⦌))) _⦋0⦌) :
    let face : Fin 3 → (((pointed P hP R).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌ := fun j =>
      (((pointed P hP R).obj (1 : ℕ)).map ((cellIndexFunctor 1 4).map
        (Prod.mkHom (SimplexCategory.δ j) (𝟙 ⦋1⦌))).op).app (op ⦋0⦌) z
    IsGoodCell P hP R (face 2) → IsGoodCell P hP R (face 0) → IsGoodCell P hP R (face 1)
  /-- Good 2-cells compose vertically. -/
  good_comp_one (z : (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋2⦌))) _⦋0⦌) :
    let face : Fin 3 → (((pointed P hP R).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌ := fun j =>
      (((pointed P hP R).obj (1 : ℕ)).map ((cellIndexFunctor 1 4).map
        (Prod.mkHom (𝟙 ⦋1⦌) (SimplexCategory.δ j))).op).app (op ⦋0⦌) z
    IsGoodCell P hP R (face 2) → IsGoodCell P hP R (face 0) → IsGoodCell P hP R (face 1)
  /-- 3-cells of the class compose in every direction. -/
  top_comp (i : Fin 4) (hi : globularShape 4 3 i = ⦋1⦌)
      (w : ((A.obj (1 : ℕ)).obj (op ((sliceFunctor i (globularShape 4 3)).obj ⦋2⦌))) _⦋0⦌) :
    let face : Fin 3 → ((A.obj (1 : ℕ)).obj
        (op ((sliceFunctor i (globularShape 4 3)).obj ⦋1⦌))) _⦋0⦌ := fun j =>
      ((A.obj (1 : ℕ)).map ((sliceFunctor i (globularShape 4 3)).map
        (SimplexCategory.δ j)).op).app (op ⦋0⦌) w
    let inT : ((A.obj (1 : ℕ)).obj (op ((sliceFunctor i (globularShape 4 3)).obj ⦋1⦌))) _⦋0⦌ →
        Prop := fun x => ∀ h : globularShape 4 3 = (sliceFunctor i (globularShape 4 3)).obj ⦋1⦌,
      ((A.obj (1 : ℕ)).map (eqToHom h).op).app (op ⦋0⦌) x ∈ T
    inT (face 2) → inT (face 0) → inT (face 1)
  /-- Valid 1-cells are tested at the Segal maps. -/
  valid_segal (m : ℕ) (z : (((pointed P hP R).obj m).obj (op arrShape)) _⦋0⦌) :
    (∀ β, IsValidCell P hP R ((((pointed P hP R).map (SegalGamma.segalMorphism m β)).app
      (op arrShape)).app (op ⦋0⦌) z)) → IsValidCellAt P hP R z
  /-- Good 2-cells are tested at the Segal maps. -/
  good_segal (m : ℕ) (z : (((pointed P hP R).obj m).obj (op squareShape)) _⦋0⦌) :
    (∀ β, IsGoodCell P hP R ((((pointed P hP R).map (SegalGamma.segalMorphism m β)).app
      (op squareShape)).app (op ⦋0⦌) z)) → IsGoodCellAt P hP R z
  /-- The class of 3-cells is tested at the Segal maps. -/
  top_segal (m : ℕ) (w : ((A.obj m).obj (op (globularShape 4 3))) _⦋0⦌) :
    (∀ β, ((A.map (SegalGamma.segalMorphism m β)).app _).app (op ⦋0⦌) w ∈ T) →
      ∀ φ : @Quiver.Hom SegalGamma _ m (1 : ℕ), ((A.map φ).app _).app (op ⦋0⦌) w ∈ T
  /-- Products of points are points. -/
  points_segal (m : ℕ) (z : ((pointFibre A e).obj m) _⦋0⦌) :
    (∀ β, IsPointAt P hP R
      (((pointFibre A e).map (SegalGamma.segalMorphism m β)).app (op ⦋0⦌) z)) →
        IsPointAt P hP R z

variable {P hP R T}

/-- The pointed space is symmetric monoidal when products of points are points. -/
theorem PartLaws.isSymmetricMonoidal_pointed (L : PartLaws P hP R T) (hA : IsSymmetricMonoidal A) :
    IsSymmetricMonoidal (pointed P hP R) :=
  isSymmetricMonoidal_repointed hA (kanComplex_pointSpace P hP R hA)
    (isWeakEquivalence_pointSpace P hP R hA L.points_segal)

/-- Images at `⟨1⟩` commute with maps of levels. -/
theorem map_app_naturality {J : Type*} [Category J] {n : ℕ}
    (F : J ⥤ NUpleSimplicialSpace.{u + 1} n) {m m' : J} (φ : m ⟶ m')
    {K K' : (Fin n → SimplexCategory)ᵒᵖ} (f : K ⟶ K') (z : ((F.obj m).obj K) _⦋0⦌) :
    ((F.map φ).app K').app (op ⦋0⦌) (((F.obj m).map f).app (op ⦋0⦌) z) =
      ((F.obj m').map f).app (op ⦋0⦌) (((F.map φ).app K).app (op ⦋0⦌) z) :=
  congrArg (fun t => t.app (op ⦋0⦌) z) ((F.map φ).naturality f)

/-- Images in `A⟨1⟩` commute with maps of levels. -/
theorem imageCellAt_map {m : SegalGamma} {σ τ : Fin 4 → SimplexCategory} (φ : m ⟶ (1 : ℕ))
    (f : τ ⟶ σ) (z : (((pointed P hP R).obj m).obj (op σ)) _⦋0⦌) :
    imageCellAt P hP R φ ((((pointed P hP R).obj m).map f.op).app (op ⦋0⦌) z) =
      ((A.obj (1 : ℕ)).map f.op).app (op ⦋0⦌) (imageCellAt P hP R φ z) :=
  (congrArg ((((repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ)).app (op τ)).app
      (op ⦋0⦌))
    (map_app_naturality (pointed P hP R) φ f.op z)).trans
    (congrArg (fun t => t.app (op ⦋0⦌) ((((pointed P hP R).map φ).app (op σ)).app (op ⦋0⦌) z))
      (((repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ)).naturality f.op))

/-- Casts of shapes commute with maps of Segal's category. -/
theorem castCell_map {m m' : SegalGamma} {σ τ : Fin 4 → SimplexCategory} (g : m ⟶ m') (h : τ = σ)
    (z : (((pointed P hP R).obj m).obj (op σ)) _⦋0⦌) :
    castCell P hP R h ((((pointed P hP R).map g).app (op σ)).app (op ⦋0⦌) z) =
      (((pointed P hP R).map g).app (op τ)).app (op ⦋0⦌) (castCell P hP R h z) :=
  (map_app_naturality (pointed P hP R) g _ z).symm

/-- A law of triangles at `⟨1⟩` for a class of cells gives it for their images. -/
theorem mem_partSet_of_triangle (F : SimplexCategory ⥤ (Fin 4 → SimplexCategory))
    (Pr : ((((pointed P hP R).obj (1 : ℕ)).obj (op (F.obj ⦋1⦌))) _⦋0⦌) → Prop)
    (law : ∀ w, Pr ((((pointed P hP R).obj (1 : ℕ)).map
        (F.map (SimplexCategory.δ (2 : Fin 3))).op).app (op ⦋0⦌) w) →
      Pr ((((pointed P hP R).obj (1 : ℕ)).map
        (F.map (SimplexCategory.δ (0 : Fin 3))).op).app (op ⦋0⦌) w) →
      Pr ((((pointed P hP R).obj (1 : ℕ)).map
        (F.map (SimplexCategory.δ (1 : Fin 3))).op).app (op ⦋0⦌) w))
    {m : SegalGamma}
    (hPr : ∀ x : (((pointed P hP R).obj m).obj (op (F.obj ⦋1⦌))) _⦋0⦌,
      x ∈ partSet P hP R T m (F.obj ⦋1⦌) ↔ ∀ φ : m ⟶ (1 : ℕ),
        Pr ((((pointed P hP R).map φ).app (op (F.obj ⦋1⦌))).app (op ⦋0⦌) x))
    (hmem : F.obj ⦋1⦌ ∈ partShapes)
    (z : (((pointed P hP R).obj m).obj (op (F.obj ⦋2⦌))) _⦋0⦌) :
    let face : Fin 3 → (((pointed P hP R).obj m).obj (op (F.obj ⦋1⦌))) _⦋0⦌ :=
      fun j => (((pointed P hP R).obj m).map (F.map (SimplexCategory.δ j)).op).app (op ⦋0⦌) z
    face 2 ∈ cellPart partShapes (partSet P hP R T) m _ →
      face 0 ∈ cellPart partShapes (partSet P hP R T) m _ →
        face 1 ∈ partSet P hP R T m (F.obj ⦋1⦌) := by
  intro face h₂ h₀
  refine (hPr _).2 fun φ => ?_
  rw [map_app_naturality]
  refine law _ ?_ ?_
  · rw [← map_app_naturality]
    exact (hPr _).1 (mem_of_mem_cellPart hmem h₂) φ
  · rw [← map_app_naturality]
    exact (hPr _).1 (mem_of_mem_cellPart hmem h₀) φ

variable (L : PartLaws P hP R T)
include L

theorem PartLaws.partSet_congr (m : SegalGamma) (σ : Fin 4 → SimplexCategory)
    (x y : (((pointed P hP R).obj m).obj (op σ)) _⦋0⦌) (h : SSet.π₀.mk x = SSet.π₀.mk y)
    (hx : x ∈ partSet P hP R T m σ) : y ∈ partSet P hP R T m σ := by
  have move : ∀ {τ : Fin 4 → SimplexCategory} (e : τ = σ),
      SSet.π₀.mk (castCell P hP R e x) = SSet.π₀.mk (castCell P hP R e y) := fun e =>
    π₀_mk_app_eq _ h
  refine ⟨fun e φ => ?_, fun e φ => ?_, fun e φ => ?_⟩
  · exact L.valid_congr _ _ (π₀_mk_app_eq _ (move e)) (hx.1 e φ)
  · exact L.good_congr _ _ (π₀_mk_app_eq _ (move e)) (hx.2.1 e φ)
  · exact L.top_congr _ _ (π₀_mk_app_eq _ (π₀_mk_app_eq _ (move e))) (hx.2.2 e φ)

theorem PartLaws.arr_comp_mem (m : SegalGamma)
    (z : (((pointed P hP R).obj m).obj (op ((sliceFunctor (0 : Fin 4) (globularShape 4 1)).obj ⦋2⦌))) _⦋0⦌) :
    let face : Fin 3 → (((pointed P hP R).obj m).obj
        (op ((sliceFunctor (0 : Fin 4) (globularShape 4 1)).obj ⦋1⦌))) _⦋0⦌ :=
      fun j => (((pointed P hP R).obj m).map
        ((sliceFunctor (0 : Fin 4) (globularShape 4 1)).map (SimplexCategory.δ j)).op).app (op ⦋0⦌) z
    face 2 ∈ cellPart partShapes (partSet P hP R T) m _ →
      face 0 ∈ cellPart partShapes (partSet P hP R T) m _ →
        face 1 ∈ partSet P hP R T m ((sliceFunctor (0 : Fin 4) (globularShape 4 1)).obj ⦋1⦌) := by
  have hF : sliceFunctor (0 : Fin 4) (globularShape 4 1) = Prod.sectL SimplexCategory ⦋0⦌ ⋙ cellIndexFunctor 1 4 :=
    arrShape_eq ▸ sliceFunctor_arrShape
  revert z
  generalize sliceFunctor (0 : Fin 4) (globularShape 4 1) = F at hF ⊢
  subst hF
  intro z
  exact mem_partSet_of_triangle (Prod.sectL SimplexCategory ⦋0⦌ ⋙ cellIndexFunctor 1 4)
    (IsValidCell P hP R) L.valid_comp (fun _ => mem_partSet_arrShape P hP R T)
    (mem_partShapes.2 (Or.inl arrShape_eq) : arrShape ∈ partShapes) z

theorem PartLaws.square_comp_zero_mem (m : SegalGamma)
    (z : (((pointed P hP R).obj m).obj (op ((sliceFunctor (0 : Fin 4) (globularShape 4 2)).obj ⦋2⦌))) _⦋0⦌) :
    let face : Fin 3 → (((pointed P hP R).obj m).obj
        (op ((sliceFunctor (0 : Fin 4) (globularShape 4 2)).obj ⦋1⦌))) _⦋0⦌ :=
      fun j => (((pointed P hP R).obj m).map
        ((sliceFunctor (0 : Fin 4) (globularShape 4 2)).map (SimplexCategory.δ j)).op).app (op ⦋0⦌) z
    face 2 ∈ cellPart partShapes (partSet P hP R T) m _ →
      face 0 ∈ cellPart partShapes (partSet P hP R T) m _ →
        face 1 ∈ partSet P hP R T m ((sliceFunctor (0 : Fin 4) (globularShape 4 2)).obj ⦋1⦌) := by
  have hF : sliceFunctor (0 : Fin 4) (globularShape 4 2) = Prod.sectL SimplexCategory ⦋1⦌ ⋙ cellIndexFunctor 1 4 :=
    squareShape_eq ▸ sliceFunctor_squareShape_zero
  revert z
  generalize sliceFunctor (0 : Fin 4) (globularShape 4 2) = F at hF ⊢
  subst hF
  intro z
  exact mem_partSet_of_triangle (Prod.sectL SimplexCategory ⦋1⦌ ⋙ cellIndexFunctor 1 4)
    (IsGoodCell P hP R) L.good_comp_zero (fun _ => mem_partSet_squareShape P hP R T)
    (mem_partShapes.2 (Or.inr (Or.inl squareShape_eq)) : squareShape ∈ partShapes) z

theorem PartLaws.square_comp_one_mem (m : SegalGamma)
    (z : (((pointed P hP R).obj m).obj (op ((sliceFunctor (1 : Fin 4) (globularShape 4 2)).obj ⦋2⦌))) _⦋0⦌) :
    let face : Fin 3 → (((pointed P hP R).obj m).obj
        (op ((sliceFunctor (1 : Fin 4) (globularShape 4 2)).obj ⦋1⦌))) _⦋0⦌ :=
      fun j => (((pointed P hP R).obj m).map
        ((sliceFunctor (1 : Fin 4) (globularShape 4 2)).map (SimplexCategory.δ j)).op).app (op ⦋0⦌) z
    face 2 ∈ cellPart partShapes (partSet P hP R T) m _ →
      face 0 ∈ cellPart partShapes (partSet P hP R T) m _ →
        face 1 ∈ partSet P hP R T m ((sliceFunctor (1 : Fin 4) (globularShape 4 2)).obj ⦋1⦌) := by
  have hF : sliceFunctor (1 : Fin 4) (globularShape 4 2) = Prod.sectR ⦋1⦌ SimplexCategory ⋙ cellIndexFunctor 1 4 :=
    squareShape_eq ▸ sliceFunctor_squareShape_one
  revert z
  generalize sliceFunctor (1 : Fin 4) (globularShape 4 2) = F at hF ⊢
  subst hF
  intro z
  exact mem_partSet_of_triangle (Prod.sectR ⦋1⦌ SimplexCategory ⋙ cellIndexFunctor 1 4)
    (IsGoodCell P hP R) L.good_comp_one (fun _ => mem_partSet_squareShape P hP R T)
    (mem_partShapes.2 (Or.inr (Or.inl squareShape_eq)) : squareShape ∈ partShapes) z

theorem PartLaws.top_comp_mem (m : SegalGamma) (i : Fin 4)
    (hi : globularShape 4 3 i = ⦋1⦌)
    (z : (((pointed P hP R).obj m).obj (op ((sliceFunctor i (globularShape 4 3)).obj ⦋2⦌))) _⦋0⦌) :
    let face : Fin 3 → (((pointed P hP R).obj m).obj
        (op ((sliceFunctor i (globularShape 4 3)).obj ⦋1⦌))) _⦋0⦌ :=
      fun j => (((pointed P hP R).obj m).map
        ((sliceFunctor i (globularShape 4 3)).map (SimplexCategory.δ j)).op).app (op ⦋0⦌) z
    face 2 ∈ cellPart partShapes (partSet P hP R T) m _ →
      face 0 ∈ cellPart partShapes (partSet P hP R T) m _ →
        face 1 ∈ partSet P hP R T m ((sliceFunctor i (globularShape 4 3)).obj ⦋1⦌) := by
  intro face h₂ h₀
  have hS : (sliceFunctor i (globularShape 4 3)).obj ⦋1⦌ = globularShape 4 3 := funext fun j => by
    by_cases h : j = i
    · subst h
      simp [sliceFunctor, hi]
    · simp [sliceFunctor, h]
  have hmem : (sliceFunctor i (globularShape 4 3)).obj ⦋1⦌ ∈ partShapes :=
    mem_partShapes.2 (Or.inr (Or.inr hS))
  refine ⟨fun h => absurd (h.trans hS) arrShape_ne_top,
    fun h => absurd (h.trans hS) squareShape_ne_top, fun h φ => ?_⟩
  rw [imageCellAt_map, imageCellAt_map]
  refine L.top_comp i hi (imageCellAt P hP R φ z) ?_ ?_ h
  · intro h'
    dsimp only
    rw [← imageCellAt_map, ← imageCellAt_map]
    exact (mem_of_mem_cellPart hmem h₂).2.2 h' φ
  · intro h'
    dsimp only
    rw [← imageCellAt_map, ← imageCellAt_map]
    exact (mem_of_mem_cellPart hmem h₀).2.2 h' φ

theorem PartLaws.comp_mem_partSet (m : SegalGamma) (i : Fin 4) (σ : Fin 4 → SimplexCategory)
    (hσ : σ ∈ partShapes) (hi : σ i = ⦋1⦌)
    (z : (((pointed P hP R).obj m).obj (op ((sliceFunctor i σ).obj ⦋2⦌))) _⦋0⦌) :
    let face : Fin 3 → (((pointed P hP R).obj m).obj (op ((sliceFunctor i σ).obj ⦋1⦌))) _⦋0⦌ :=
      fun j => (((pointed P hP R).obj m).map
        ((sliceFunctor i σ).map (SimplexCategory.δ j)).op).app (op ⦋0⦌) z
    face 2 ∈ cellPart partShapes (partSet P hP R T) m _ →
      face 0 ∈ cellPart partShapes (partSet P hP R T) m _ →
        face 1 ∈ partSet P hP R T m ((sliceFunctor i σ).obj ⦋1⦌) := by
  rcases mem_partShapes.1 hσ with rfl | rfl | rfl
  · obtain rfl : i = 0 := by
      have := congrArg SimplexCategory.len hi
      fin_cases i <;> simp_all [globularShape]
    exact L.arr_comp_mem m z
  · have hi' : i = 0 ∨ i = 1 := by
      have := congrArg SimplexCategory.len hi
      fin_cases i <;> simp_all [globularShape]
    rcases hi' with rfl | rfl
    · exact L.square_comp_zero_mem m z
    · exact L.square_comp_one_mem m z
  · exact L.top_comp_mem m i hi z

/-- **The part on valid 1-cells, good 2-cells and 3-cells of the class.** -/
theorem exists_pointedPart (hA : IsSymmetricMonoidal A) :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4) (ι : D ⟶ pointed P hP R),
      (∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
        ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
          z ∈ cellPart partShapes (partSet P hP R T) m K) ∧
      (∀ m K, SSet.KanComplex ((D.obj m).obj K)) ∧ IsSymmetricMonoidal D := by
  have hC := L.isSymmetricMonoidal_pointed hA
  have comp : ∀ {m m' m'' : SegalGamma} (g : m ⟶ m') (φ : m' ⟶ m'') {σ}
      (z : (((pointed P hP R).obj m).obj σ) _⦋0⦌),
      (((pointed P hP R).map φ).app σ).app (op ⦋0⦌)
          ((((pointed P hP R).map g).app σ).app (op ⦋0⦌) z) =
        (((pointed P hP R).map (g ≫ φ)).app σ).app (op ⦋0⦌) z := fun g φ σ z => by
    rw [Functor.map_comp, NatTrans.comp_app, NatTrans.comp_app_apply]
  refine exists_symmetricMonoidal_cellPart hC (fun m K => (hC.1 m).1.kanComplex_obj 0 K.unop)
    (fun σ hσ i => ?_) (fun m σ _ => L.partSet_congr m σ) (fun {m m'} g σ hσ z hz => ?_)
    L.comp_mem_partSet (fun m σ hσ z hz => ?_)
  · obtain ⟨j, _, rfl⟩ := exists_eq_globularShape_of_mem_partShapes hσ
    exact len_globularShape_le 4 j i
  · have hz := mem_of_mem_cellPart hσ hz
    refine ⟨fun h φ => ?_, fun h φ => ?_, fun h φ => ?_⟩
    · rw [castCell_map, comp]
      exact hz.1 h (g ≫ φ)
    · rw [castCell_map, comp]
      exact hz.2.1 h (g ≫ φ)
    · rw [castCell_map, imageCellAt, comp]
      exact hz.2.2 h (g ≫ φ)
  · refine ⟨fun h => L.valid_segal m _ fun β => ?_, fun h => L.good_segal m _ fun β => ?_,
      fun h => ?_⟩
    · rw [← castCell_map]
      have := (mem_of_mem_cellPart hσ (hz β)).1 h (𝟙 _)
      rwa [CategoryTheory.Functor.map_id] at this
    · rw [← castCell_map]
      have := (mem_of_mem_cellPart hσ (hz β)).2.1 h (𝟙 _)
      rwa [CategoryTheory.Functor.map_id] at this
    · have hι : ∀ (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ))
          (x : (((pointed P hP R).obj m).obj (op (globularShape 4 3))) _⦋0⦌),
          imageCellAt P hP R φ x = ((A.map φ).app _).app (op ⦋0⦌)
            ((((repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app m).app _).app
              (op ⦋0⦌) x) :=
        fun φ x => congrArg (fun t => (t.app _).app (op ⦋0⦌) x)
          ((repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).naturality φ)
      intro φ
      rw [hι]
      refine L.top_segal m _ (fun β => ?_) φ
      rw [← hι]
      have := (mem_of_mem_cellPart hσ (hz β)).2.2 h (𝟙 _)
      simp only [imageCellAt, CategoryTheory.Functor.map_id] at this
      rw [imageCellAt, ← castCell_map]
      exact this

end BraidedDualizability.RigidField

end
