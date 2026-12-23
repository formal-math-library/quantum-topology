/-
Degenerate cells of pointed objects and valid 1-cells.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.TopClass
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedNaturality
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.PartMap
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Laws

/-!
# Identities of the part

The 1-cell on an object of the pointed space is pointed by the identity of its point, so it is
valid, and the 2-cell on a valid 1-cell is good at its pointing. Degenerate 3-cells have
adjointable lifts. So every degenerate cell on a cell of the part is in the part, and every object
is.

* `BraidedDualizability.RigidField.isValidCell_degenerate`, `isGoodCell_degenerate`: identities.
* `BraidedDualizability.RigidField.globularProj_mem_partSet`: degenerate cells of the part.
* `BraidedDualizability.RigidField.mem_cellPart_zeroIndex`: objects are in the part.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}

/-- An identity of a point has a valid pointing. -/
theorem exists_valid_pointing_of_degenerate
    (hone : ∀ i : (oneLabels P).Bicat (markedComparison P.complete), R.obj i.val.1 →
      IsOneIn P (markedComparison P.complete) R (pointLabel P (markedComparison P.complete) i))
    {q q' : ((pointFibre A e).obj (1 : ℕ)) _⦋0⦌} (hqq : q = q')
    (hq : IsPoint P (markedComparison P.complete) R (unitArr P hP q))
    {f : (⟨pointEnd q⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨pointEnd q'⟩}
    (p : levelPoint (pinned ((A.obj (1 : ℕ)).cells 1)) 0)
    (hf : f.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) p) :
    ∃ π : unitArr P hP q' ⟶ unitArr P hP q ≫ f,
      IsValid P (markedComparison P.complete) R π := by
  subst hqq
  obtain ⟨i⟩ := nonempty_iso_id_of_eq_degenerate
    (fun a => P.complete.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => P.complete.1.1.isSegalSpace_cells_column one_pos (by omega) b) f p hf
  exact ⟨_, (hq.isValid_id hone).comp_iso ((ρ_ _).symm ≪≫ whiskerLeftIso _ i.symm)⟩

/-- The points at the vertices of a degenerate 1-cell. -/
theorem vertexPointAt_degenerate
    (y : (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋0⦌ ⦋0⦌))) _⦋0⦌) (v : Fin 2) :
    vertexPointAt P hP R (restrictPoint (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌) y) v =
      ((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌) (repointedObject y 0) :=
  congrArg (((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌))
    ((repointedObject_restrictPoint _ _ y v).trans
      (congrArg (repointedObject y) (Subsingleton.elim (α := Fin 1) _ _)))

/-- The pinned cell of a degenerate 1-cell is degenerate. -/
theorem repointedPin_degenerate
    (y : (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋0⦌ ⦋0⦌))) _⦋0⦌) :
    repointedPin (restrictPoint (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌) y) =
      levelMap (SimplexCategory.σ (0 : Fin 1)) (repointedPin y) := by
  refine (repointedPin_restrictPoint _ _ y).trans ?_
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The marks of the ends of a degenerate 1-cell. -/
theorem markOf_degenerate
    (y : (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋0⦌ ⦋0⦌))) _⦋0⦌) (v : Fin 2) :
    markOf (pinnedMark ((A.obj (1 : ℕ)).cells 1)) (levelMap (SimplexCategory.δ v)
        (repointedPin (restrictPoint (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌) y))) =
      pointEnd (((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌) (repointedObject y 0)) :=
  (congrArg (markOf _) ((congrArg (levelMap (SimplexCategory.δ v))
    (repointedPin_degenerate y)).trans
      ((IsPinned.levelMap_levelMap (by fin_cases v <;> decide) _).trans
        (levelMap_const_self _)))).trans
    ((markOf_repointedPin y).trans (objectMark_pointSpaceTarget _))

/-- A cell whose pinned cell is a validly pointed 1-morphism is valid. -/
theorem isValidCell_of_edge (z : (((pointed P hP R).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌)
    {q q' : ((pointFibre A e).obj (1 : ℕ)) _⦋0⦌} (h₀ : vertexPointAt P hP R z 0 = q)
    (h₁ : vertexPointAt P hP R z 1 = q')
    (f : (⟨pointEnd q⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨pointEnd q'⟩)
    (hf : f.edge = repointedPin z) (π : unitArr P hP q' ⟶ unitArr P hP q ≫ f)
    (hπ : IsValid P (markedComparison P.complete) R π) : IsValidCell P hP R z := by
  subst h₀ h₁
  exact ⟨f, hf, π, hπ⟩

/-- **The 1-cell on an object is valid.** -/
theorem isValidCell_degenerate
    (hone : ∀ i : (oneLabels P).Bicat (markedComparison P.complete), R.obj i.val.1 →
      IsOneIn P (markedComparison P.complete) R (pointLabel P (markedComparison P.complete) i))
    (y : (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋0⦌ ⦋0⦌))) _⦋0⦌) :
    IsValidCell P hP R (restrictPoint (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌) y) := by
  let f : (⟨pointEnd (((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌) (repointedObject y 0))⟩ :
      levelHomotopyBicat P.complete.1.1) ⟶ ⟨pointEnd _⟩ :=
    ⟨_, markOf_degenerate y 1, markOf_degenerate y 0⟩
  obtain ⟨π, hπ⟩ := exists_valid_pointing_of_degenerate hone rfl
    (isPoint_vertexPointAt y 0) (f := f) (repointedPin y) (repointedPin_degenerate y)
  exact isValidCell_of_edge _ (vertexPointAt_degenerate y 0) (vertexPointAt_degenerate y 1) f rfl
    π hπ

/-- A cell whose pinned cell is the identity of a validly pointed 1-morphism is good. -/
theorem isGoodCell_of_id (z : (((pointed P hP R).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌)
    {q q' : ((pointFibre A e).obj (1 : ℕ)) _⦋0⦌} (h₀ : vertexPointAt P hP R z 0 = q)
    (h₁ : vertexPointAt P hP R z 1 = q')
    (f : (⟨pointEnd q⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨pointEnd q'⟩)
    (π : unitArr P hP q' ⟶ unitArr P hP q ≫ f) (hπ : IsValid P (markedComparison P.complete) R π)
    (hf : HoPoint.arrow (𝟙 f) = HoArrow.ofEdge (repointedPin z)) : IsGoodCell P hP R z := by
  subst h₀ h₁
  refine ⟨f, f, 𝟙 f, π, π, hf, ?_⟩
  rw [Bicategory.whiskerLeft_id]
  exact hπ.isGood_id

/-- **The 2-cell on a valid 1-cell is good.** -/
theorem isGoodCell_degenerate (z : (((pointed P hP R).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌)
    (h : IsValidCell P hP R z) :
    IsGoodCell P hP R (restrictPoint (𝟙 ⦋1⦌) (SimplexCategory.σ (0 : Fin 1)) z) := by
  obtain ⟨f, hf, π, hπ⟩ := h
  let s := restrictPoint (𝟙 ⦋1⦌) (SimplexCategory.σ (0 : Fin 1)) z
  have hv : ∀ v : Fin 2, vertexPointAt P hP R s v = vertexPointAt P hP R z v := fun v =>
    congrArg (((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌))
      (repointedObject_restrictPoint _ _ z v)
  refine isGoodCell_of_id s (hv 0) (hv 1) f π hπ ?_
  have hpin : repointedPin s = (((pinned ((A.obj (1 : ℕ)).cells 1)).obj (op ⦋1⦌)).σ
      (0 : Fin 1)).app (op ⦋0⦌) (repointedPin z) := by
    refine (repointedPin_restrictPoint _ _ z).trans ?_
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  rw [hpin, ← HoArrow.id_eq_ofEdge, ← hf]
  rfl

/-- A restriction between indices of objects is the identity of the object. -/
theorem map_toZero_eq {m : SegalGamma} {σ τ : Fin 4 → SimplexCategory} (f : σ ⟶ τ)
    (y : (((pointed P hP R).obj m).obj (op (zeroIndex 4))) _⦋0⦌) :
    (((pointed P hP R).obj m).map f.op).app (op ⦋0⦌)
        ((((pointed P hP R).obj m).map (toZero τ).op).app (op ⦋0⦌) y) =
      (((pointed P hP R).obj m).map (toZero σ).op).app (op ⦋0⦌) y := by
  rw [map_map_point, hom_zeroIndex_ext (f ≫ toZero τ) (toZero σ)]

/-- The 1-cell on an object is valid at every image. -/
theorem isValidCellAt_toZero
    (hone : ∀ i : (oneLabels P).Bicat (markedComparison P.complete), R.obj i.val.1 →
      IsOneIn P (markedComparison P.complete) R (pointLabel P (markedComparison P.complete) i))
    {m : SegalGamma} (y : (((pointed P hP R).obj m).obj (op (zeroIndex 4))) _⦋0⦌) :
    IsValidCellAt P hP R ((((pointed P hP R).obj m).map (toZero arrShape).op).app (op ⦋0⦌) y) :=
  fun φ => by
    rw [map_app_naturality, ← map_toZero_eq (cellIndexMap 2 (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌))]
    exact isValidCell_degenerate hone _

/-- The 2-cell on a valid 1-cell is good at every image. -/
theorem isGoodCellAt_degenerate {m : SegalGamma}
    {z : (((pointed P hP R).obj m).obj (op arrShape)) _⦋0⦌} (h : IsValidCellAt P hP R z) :
    IsGoodCellAt P hP R
      (restrictPoint (𝟙 ⦋1⦌) (SimplexCategory.σ (0 : Fin 1)) z) := fun φ => by
  rw [restrictPoint, map_app_naturality]
  exact isGoodCell_degenerate _ (h φ)

/-- A degenerate 3-cell is in the class. -/
theorem imageCellAt_mem_topSet (hA : IsSymmetricMonoidalComplete A) {m : SegalGamma}
    {σ : Fin 4 → SimplexCategory} (hσ : σ 0 = ⦋0⦌ ∨ σ 1 = ⦋0⦌ ∨ σ 2 = ⦋0⦌)
    (v : globularShape 4 3 ⟶ σ) (z : (((pointed P hP R).obj m).obj (op σ)) _⦋0⦌)
    (φ : m ⟶ (1 : ℕ)) :
    imageCellAt P hP R φ ((((pointed P hP R).obj m).map v.op).app (op ⦋0⦌) z) ∈ topSet A := by
  rw [imageCellAt_map]
  exact hasAdjointLiftAt_of_flat (hA.2 _) v hσ _

/-- **Objects are in the part.** -/
theorem mem_cellPart_zeroIndex (hA : IsSymmetricMonoidalComplete A)
    (hone : ∀ i : (oneLabels P).Bicat (markedComparison P.complete), R.obj i.val.1 →
      IsOneIn P (markedComparison P.complete) R (pointLabel P (markedComparison P.complete) i))
    {m : SegalGamma} (y : (((pointed P hP R).obj m).obj (op (zeroIndex 4))) _⦋0⦌) :
    y ∈ cellPart partShapes (partSet P hP R (topSet A)) m (op (zeroIndex 4)) := by
  rw [mem_cellPart_zeroIndex_iff]
  intro σ hσ
  rcases mem_partShapes.1 hσ with rfl | rfl | rfl
  · rw [← arrShape_eq, mem_partSet_arrShape]
    exact isValidCellAt_toZero hone y
  · rw [← squareShape_eq, mem_partSet_squareShape,
      ← map_toZero_eq (cellIndexMap 2 (𝟙 ⦋1⦌) (SimplexCategory.σ (0 : Fin 1)))]
    exact isGoodCellAt_degenerate (isValidCellAt_toZero hone y)
  · rw [mem_partSet_top]
    exact imageCellAt_mem_topSet hA (Or.inl rfl) _ y

/-- The degeneracy of objects to 1-cells, as a map of indices of cells. -/
theorem globularProj_one :
    globularProj (1 : Fin 4) = eqToHom squareShape_eq.symm ≫
      cellIndexMap 2 (𝟙 ⦋1⦌) (SimplexCategory.σ (0 : Fin 1)) ≫ eqToHom arrShape_eq := by
  funext i
  rw [Pi.comp_apply, Pi.comp_apply, eqToHom_component, eqToHom_component]
  fin_cases i <;> (ext x : 3; fin_cases x <;> rfl)

/-- The sets of the part move along equalities of shapes. -/
theorem map_eqToHom_mem_partSet {T : Set (((A.obj (1 : ℕ)).obj (op (globularShape 4 3))) _⦋0⦌)}
    {m : SegalGamma} {σ τ : Fin 4 → SimplexCategory} (h : σ = τ)
    {w : (((pointed P hP R).obj m).obj (op τ)) _⦋0⦌} (hw : w ∈ partSet P hP R T m τ) :
    (((pointed P hP R).obj m).map (eqToHom h).op).app (op ⦋0⦌) w ∈ partSet P hP R T m σ := by
  subst h
  rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
  exact hw

/-- **Degenerate cells on cells of the part are in their sets.** -/
theorem globularProj_mem_partSet (hA : IsSymmetricMonoidalComplete A)
    (hone : ∀ i : (oneLabels P).Bicat (markedComparison P.complete), R.obj i.val.1 →
      IsOneIn P (markedComparison P.complete) R (pointLabel P (markedComparison P.complete) i))
    (m : SegalGamma) (p : Fin 4) (hp : globularShape 4 (p + 1) ∈ partShapes)
    (y : (((pointed P hP R).obj m).obj (op (globularShape 4 p))) _⦋0⦌)
    (hy : y ∈ faceSet partShapes (partSet P hP R (topSet A)) m (op (globularShape 4 p))) :
    (((pointed P hP R).obj m).map (globularProj p).op).app (op ⦋0⦌) y ∈
      partSet P hP R (topSet A) m (globularShape 4 (p + 1)) := by
  match p with
  | 0 =>
    have h := mem_cellPart_zeroIndex (R := R) hA hone
      ((((pointed P hP R).obj m).map (eqToHom (globularShape_zero (n := 4)).symm).op).app
        (op ⦋0⦌) y)
    have := h _ hp (globularProj (0 : Fin 4) ≫ eqToHom (globularShape_zero (n := 4)))
    rw [map_map_point, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at this
    exact this
  | 1 =>
    have hz := hy _ (mem_partShapes.2 (Or.inl arrShape_eq)) (eqToHom arrShape_eq) fun l => by
      rw [eqToHom_component]
      have : ∀ {a b : SimplexCategory} (h : a = b), Function.Injective (eqToHom h).toOrderHom := by
        rintro a _ rfl
        exact fun x y h => h
      exact this _
    rw [mem_partSet_arrShape] at hz
    have hs := map_eqToHom_mem_partSet squareShape_eq.symm
      ((mem_partSet_squareShape P hP R (topSet A)).2 (isGoodCellAt_degenerate hz))
    rw [restrictPoint, map_map_point, map_map_point] at hs
    rw [globularProj_one]
    exact hs
  | 2 =>
    exact (mem_partSet_top P hP R (topSet A)).2 fun φ =>
      imageCellAt_mem_topSet hA (Or.inr (Or.inr rfl)) _ y φ
  | 3 =>
    exact absurd hp (by
      rw [mem_partShapes]
      rintro (h | h | h) <;>
        exact absurd (congrArg SimplexCategory.len (congrFun h 3)) (by decide))

end BraidedDualizability.RigidField

end
