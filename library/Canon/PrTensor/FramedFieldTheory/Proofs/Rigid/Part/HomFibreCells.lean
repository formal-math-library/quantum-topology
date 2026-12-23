/-
Cells of the fibres of the part over spaces of arrows.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.FibreCells
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.MarkedSpace
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.ThreeValues
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.ValidGoodPart

/-!
# Cells of the fibres of the part over spaces of arrows

A part of the marked space on classes of 1- and 2-cells holds a 3-cell as soon as it holds its two
faces. So, over the space of arrows between two points, the cells of such a part map injectively
and fully to the cells of arrows.

## Main results

* `BraidedDualizability.RigidField.mem_cellPart_cellShapes_of_faces`
* `BraidedDualizability.RigidField.isHomotopyPullback_markedSpaceι_one`
* `BraidedDualizability.RigidField.injectiveOnCells_fullOnCells_cellsMap_arrowFibreFst`

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  PrTensor MonoidalCategory CartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

namespace BraidedDualizability.RigidField

open Reading FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}

/-- The index `(1, 1, b, 0)` of the cells between arrows. -/
abbrev cellOverArrow (b : SimplexCategory) : Fin 4 → SimplexCategory :=
  (consFunctor 3).obj (⦋1⦌, (cellIndexFunctor 1 3).obj (⦋1⦌, b))

/-- The two faces in the third direction. -/
abbrev faceOverArrow (e : Fin 2) : cellOverArrow ⦋0⦌ ⟶ cellOverArrow ⦋1⦌ :=
  (consFunctor 3).map (Prod.mkHom (𝟙 ⦋1⦌)
    ((cellIndexFunctor 1 3).map (Prod.mkHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ e))))

/-- A map from a shape of 1- or 2-cells to a 3-cell factors through one of its faces. -/
theorem exists_eq_comp_faceOverArrow {σ : Fin 4 → SimplexCategory} (hσ : σ ∈ cellShapes)
    (v : σ ⟶ cellOverArrow ⦋1⦌) :
    ∃ (e : Fin 2) (v' : σ ⟶ cellOverArrow ⦋0⦌), v' ≫ faceOverArrow e = v := by
  have h₂ : σ 2 = ⦋0⦌ := by
    rcases mem_cellShapes.1 hσ with rfl | rfl <;> rfl
  refine ⟨(eqToHom h₂.symm ≫ v 2).toOrderHom 0, fun l =>
    match l with
    | 0 => v 0
    | 1 => v 1
    | 2 => SimplexCategory.const (σ 2) ⦋0⦌ 0
    | 3 => v 3, funext fun l => ?_⟩
  fin_cases l
  · exact Category.comp_id (obj := SimplexCategory) _
  · exact Category.comp_id (obj := SimplexCategory) _
  · have key : ∀ {a : SimplexCategory} (h : a = ⦋0⦌) (w : a ⟶ ⦋1⦌),
        SimplexCategory.const a ⦋0⦌ 0 ≫
          SimplexCategory.const ⦋0⦌ ⦋1⦌ ((eqToHom h.symm ≫ w).toOrderHom 0) = w := by
      rintro a rfl w
      ext x : 3
      fin_cases x
      rfl
    exact key h₂ _
  · exact Category.comp_id (obj := SimplexCategory) _

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {Q : ∀ (m : SegalGamma) (σ : Fin 4 → SimplexCategory), Set (((C.obj m).obj (op σ)) _⦋0⦌)}

/-- A 3-cell is in a part on classes of 1- and 2-cells when its two faces are. -/
theorem mem_cellPart_cellShapes_of_faces {m : SegalGamma}
    {z : ((C.obj m).obj (op (cellOverArrow ⦋1⦌))) _⦋0⦌}
    (h : ∀ e, ((C.obj m).map (faceOverArrow e).op).app (op ⦋0⦌) z ∈
      cellPart cellShapes Q m (op (cellOverArrow ⦋0⦌))) :
    z ∈ cellPart cellShapes Q m (op (cellOverArrow ⦋1⦌)) := by
  intro σ hσ v
  obtain ⟨e, v', rfl⟩ := exists_eq_comp_faceOverArrow hσ v
  rw [op_comp, Functor.map_comp, NatTrans.comp_app_apply]
  exact h e σ hσ v'

/-- Along a map cartesian over the vertices of the second direction, the fibres of a part on
classes of 1- and 2-cells over a space of arrows are injective and full on cells. -/
theorem injectiveOnCells_fullOnCells_cellsMap_cellPartFibre {X : NUpleSimplicialSpace.{u + 1} 4}
    (μ : C.obj (1 : ℕ) ⟶ X) (hX : IsNFoldSegal X) (hC : IsNFoldSegal (C.obj (1 : ℕ)))
    (hμ : ∀ k : Fin 2 → SimplexCategory,
      IsHomotopyPullback (((curryMap μ).app (op ⦋1⦌)).app ((firstSlice k).obj (op ⦋1⦌)))
        (endsMap (firstSlice k ⋙ (C.obj (1 : ℕ)).curry _⦋1⦌))
        (endsMap (firstSlice k ⋙ X.curry _⦋1⦌))
        (((curryMap μ).app (op ⦋1⦌)).app ((firstSlice k).obj (op ⦋0⦌)) ⊗ₘ
          ((curryMap μ).app (op ⦋1⦌)).app ((firstSlice k).obj (op ⦋0⦌))))
    {D : NUpleSimplicialSpace.{u + 1} 4} (ι : D ⟶ C.obj (1 : ℕ))
    (hinc : ∀ K, IsComponentInclusion (ι.app K))
    (hrange : ∀ K z, z ∈ Set.range ((ι.app K).app (op ⦋0⦌)) ↔
      z ∈ cellPart cellShapes Q (1 : ℕ) K)
    {H : NUpleSimplicialSpace.{u + 1} 3} (hH : IsNFoldSegal H) (f : H ⟶ X.curry _⦋1⦌) :
    InjectiveOnCells (Bridge.cellsMap 1 (hoPullbackFunctor.fst f
        ((curryMap (ι ≫ μ)).app (op ⦋1⦌)))) ∧
      FullOnCells (Bridge.cellsMap 1 (hoPullbackFunctor.fst f
        ((curryMap (ι ≫ μ)).app (op ⦋1⦌)))) := by
  rw [curryMap_comp, NatTrans.comp_app]
  refine injectiveOnCells_fullOnCells_cellsMap_hoPullbackFunctor_fst (n := 1) f _ hH
    (hC.curry_obj ⦋1⦌) (hX.curry_obj ⦋1⦌) hμ _
    (fun K => hinc (op ((consFunctor 3).obj (⦋1⦌, K.unop)))) ?_
  intro z hz
  exact (hrange (op (cellOverArrow ⦋1⦌)) _).2
    (mem_cellPart_cellShapes_of_faces fun j => (hrange (op (cellOverArrow ⦋0⦌)) _).1 (hz j))

variable {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {S : SubBrTens k} {hA : IsSymmetricMonoidal A}

/-- The marked part of a diagram of fourfold spaces is cartesian over the vertices of the second
direction, for any data equal to its space, its target and its map. -/
theorem isHomotopyPullback_markedPartι_one_four
    {B B' C' : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    {M : SegalGamma × SimplexCategoryᵒᵖ ⥤ SSet.{u + 1}} {p : M ⟶ rowObjects (n := 2) B}
    (hC : C' = markedPart B p) (h : B' = B) {μ : C' ⟶ B'} (hμ : HEq μ (markedPartι B p))
    (hB : ∀ K, SSet.KanComplex ((B'.obj (1 : ℕ)).obj K)) (hp : ∀ x, IsCovering (p.app x))
    (k : Fin 2 → SimplexCategory) :
    IsHomotopyPullback
      (((curryMap (μ.app (1 : ℕ))).app (op ⦋1⦌)).app ((firstSlice k).obj (op ⦋1⦌)))
      (endsMap (firstSlice k ⋙ (C'.obj (1 : ℕ)).curry _⦋1⦌))
      (endsMap (firstSlice k ⋙ (B'.obj (1 : ℕ)).curry _⦋1⦌))
      (((curryMap (μ.app (1 : ℕ))).app (op ⦋1⦌)).app ((firstSlice k).obj (op ⦋0⦌)) ⊗ₘ
        ((curryMap (μ.app (1 : ℕ))).app (op ⦋1⦌)).app ((firstSlice k).obj (op ⦋0⦌))) := by
  subst hC h
  obtain rfl := eq_of_heq hμ
  have h' := isHomotopyPullback_markedPartι_one hB hp k
  simp only [Nat.reduceAdd] at h' ⊢
  with_reducible exact h'

/-- The map forgetting markings is cartesian over the vertices of the second direction. -/
theorem isHomotopyPullback_markedSpaceι_one (hB : IsSymmetricMonoidal (pointed P hP S))
    (k : Fin 2 → SimplexCategory) :
    IsHomotopyPullback
      (((curryMap ((markedSpaceι P hP S hA).app (1 : ℕ))).app (op ⦋1⦌)).app
        ((firstSlice k).obj (op ⦋1⦌)))
      (endsMap (firstSlice k ⋙ ((markedSpace P hP S hA).obj (1 : ℕ)).curry _⦋1⦌))
      (endsMap (firstSlice k ⋙ ((pointed P hP S).obj (1 : ℕ)).curry _⦋1⦌))
      (((curryMap ((markedSpaceι P hP S hA).app (1 : ℕ))).app (op ⦋1⦌)).app
          ((firstSlice k).obj (op ⦋0⦌)) ⊗ₘ
        ((curryMap ((markedSpaceι P hP S hA).app (1 : ℕ))).app (op ⦋1⦌)).app
          ((firstSlice k).obj (op ⦋0⦌))) := by
  exact isHomotopyPullback_markedPartι_one_four (C' := markedSpace P hP S hA)
    (B' := pointed P hP S) (μ := markedSpaceι P hP S hA)
    (p := markingsProj (readingMarks (τ := pointSpaceι P hP S) fun m => (hA.1 m).1))
    rfl rfl HEq.rfl (fun K => (hB.1 (1 : ℕ)).1.kanComplex_obj 0 K.unop)
    (isCovering_markingsProj (F := readingMarks (τ := pointSpaceι P hP S) fun m => (hA.1 m).1)
      (isTransported_readingMarks (τ := pointSpaceι P hP S) fun m => (hA.1 m).1)) k

/-- **Cells of the fibres.** Over the space of arrows between two points the part is injective
and full on cells. -/
theorem injectiveOnCells_fullOnCells_cellsMap_arrowFibreFst
    (hB : IsSymmetricMonoidal (pointed P hP S))
    {V : Set ((((markedSpace P hP S hA).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌)}
    {G : Set ((((markedSpace P hP S hA).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌)}
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (ι : D ⟶ markedSpace P hP S hA)
    (hinc : ∀ K, IsComponentInclusion ((ι.app (1 : ℕ)).app K))
    (hrange : ∀ K z, z ∈ Set.range (((ι.app (1 : ℕ)).app K).app (op ⦋0⦌)) ↔
      z ∈ cellPart cellShapes (cellClasses (markedSpace P hP S hA) V G) (1 : ℕ) K)
    (Φ : ∀ q : Fin 2 → ((pointSpace P hP S).obj (1 : ℕ)) _⦋0⦌,
      (A.obj (1 : ℕ)).homSpace (markedEnd (pointSpaceTarget P hP S) (1 : ℕ) (q 0))
          (markedEnd (pointSpaceTarget P hP S) (1 : ℕ) (q 1)) ⟶
        ((pointed P hP S).obj (1 : ℕ)).curry _⦋1⦌)
    (q : Fin 2 → ((pointSpace P hP S).obj (1 : ℕ)) _⦋0⦌) :
    InjectiveOnCells (Bridge.cellsMap 1 (arrowFibreFst (pointSpaceTarget P hP S)
        ((ι ≫ markedSpaceι P hP S hA).app (1 : ℕ)) Φ q)) ∧
      FullOnCells (Bridge.cellsMap 1 (arrowFibreFst (pointSpaceTarget P hP S)
        ((ι ≫ markedSpaceι P hP S hA).app (1 : ℕ)) Φ q)) := by
  exact injectiveOnCells_fullOnCells_cellsMap_cellPartFibre (C := markedSpace P hP S hA)
    ((markedSpaceι P hP S hA).app (1 : ℕ)) (hB.1 (1 : ℕ))
    ((isSymmetricMonoidal_markedSpace hA (isPointAt_of_segal hP)).1 (1 : ℕ))
    (isHomotopyPullback_markedSpaceι_one hB)
    (ι.app (1 : ℕ)) hinc hrange (P.complete.1.homSpace _ _) (Φ q)

end BraidedDualizability.RigidField

end
