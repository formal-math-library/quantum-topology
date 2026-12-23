import Canon.CobordismLurie.DualizablePart.Proofs.Bicat.Classes
import Canon.StandardForms.AnySize.ConformalNets.Proofs.AdjointsAmong
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Proofs.CellClasses

/-!
# Adjunctions of the homotopy 2-category among the cells of the bar construction

In a symmetric monoidal complete n-fold Segal space of any universe, an adjunction of the homotopy
2-category of the value at `⟨1⟩` whose unit and counit are classes of 1-morphisms with one adjoint
on both sides gives an adjunction cell of the bar construction, whose unit and counit have one
adjoint on both sides.

## Main definitions

* `StandardForms.AnySize.IsAmbidextrousClass`: a class of `k`-morphisms with one adjoint on both
  sides.

## Main results

* `StandardForms.AnySize.exists_cells_of_hasCellAdjunction`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLurie.DualizablePart hiding raise HasAdjointsAmong isFullyDualizable_of_adjointsAmong
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Dualizable

noncomputable section

namespace StandardForms.AnySize

/-- A degenerate arrow between two objects of the value at `⟨1⟩`, among the cells of the bar
construction. -/
theorem deloopingCells_homCells {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (N + 1)}
    {x y : (C.obj (1 : ℕ)).Obj} {K : Fin N → SimplexCategory}
    (μ : (cellIndexFunctor 1 N).obj (⦋1⦌, ⦋0⦌) ⟶ K)
    (z : (((C.obj (1 : ℕ)).homSpace x y).obj (op K)) _⦋0⦌) :
    (((homCells (C.obj (1 : ℕ)) x y one_pos ≫ deloopingCells C (j := 1 + 1) (by omega)).app
      (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((((C.obj (1 : ℕ)).homSpace x y).map μ.op).app (op ⦋0⦌) z) =
      ((deloopingSpace C).map ((cellIndexSuccIso (1 + 1) (N + 1) (by omega)).inv.app (⦋1⦌, ⦋0⦌) ≫
          (Canon.MultiSimplex.cons (N + 1)).map (Prod.mkHom (𝟙 ⦋1⦌)
            ((cellIndexSuccIso 1 N one_pos).inv.app (⦋1⦌, ⦋0⦌) ≫
              (consIso N).hom.app (⦋1⦌, (cellIndexFunctor 1 N).obj (⦋1⦌, ⦋0⦌)) ≫
              (consFunctor N).map (Prod.mkHom (𝟙 ⦋1⦌) μ)))).op).app (op ⦋0⦌)
        (((joinFirstLevel (SegalGamma.ofSimplex ⋙ C)).app _).app (op ⦋0⦌)
          ((((C.obj (1 : ℕ)).underArrow x y).app (op K)).app
            (op ⦋0⦌) z)) := by
  refine (comp_app_point (homCells (C.obj (1 : ℕ)) x y one_pos)
    (deloopingCells C (j := 1 + 1) (by omega)) _).trans ?_
  refine (congrArg ((((deloopingCells C (j := 1 + 1) (by omega)).app (op ⦋1⦌)).app
    (op ⦋0⦌)).app (op ⦋0⦌)) (homCells_app_map (C.obj (1 : ℕ)) x y one_pos ⦋1⦌ ⦋0⦌ μ z)).trans ?_
  exact deloopingCells_app_map C (by omega) ⦋1⦌ ⦋0⦌ _ _

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1 + 2)}
  (hC : IsCompleteNFoldSegal (C.obj (1 : ℕ))) {x y : (C.obj (1 : ℕ)).Obj}
  {p q : ((C.obj (1 : ℕ)).homSpace x y).Obj}
  (a : (((C.obj (1 : ℕ)).homSpace x y).homSpace p q).Obj)

/-- **The component under the cell of an arrow between two arrows is the class of that arrow.** -/
theorem raise_cellClass_arrFunctor_map :
    raise (cellClass (pinnedι ((C.obj (1 : ℕ)).cells 1) ≫ deloopingCells C one_pos)
        ((arrFunctor hC x y).map (hoCat.homMk a))) =
      arrClass (n := n) (X := NUpleSimplicialSpace.homSpace (n := n + 1 + 1) (C.obj (1 : ℕ)) x y)
        (isCompleteNFoldSegal_homSpace (n := n + 1 + 1) hC x y)
        (homCells (N := n + 1 + 1) (C.obj (1 : ℕ)) x y one_pos ≫
          deloopingCells C (j := 1 + 1) (by omega)) a := by
  refine (congrArg raise (cellClass_arrFunctor_map hC _ a)).trans ?_
  refine Eq.trans ?_ (arrClass_eq _ _ a).symm
  refine (congrArg (fun c => raise (SSet.mapπ₀ _ (SSet.mapπ₀ _ c)))
    (edgeClass_zeroArrow a)).trans ?_
  refine ((congrArg raise ((congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ _)).trans
    (SSet.mapπ₀_mk _ _))).trans (SSet.mapπ₀_mk _ _)).trans (congrArg SSet.π₀.mk ?_)
  refine (congrArg (fun e => ((deloopingSpace C).map _).app (op ⦋0⦌)
    ((((deloopingCells C one_pos).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) e))
    (arrowsPlace_apply (op ⦋1⦌) _)).trans ?_
  refine (congrArg (((deloopingSpace C).map _).app (op ⦋0⦌))
    (deloopingCells_app_map C one_pos ⦋1⦌ ⦋1⦌ (cellPlaceInv ⦋1⦌ ⦋1⦌) _)).trans
      ((map_map_app_point (deloopingSpace C) _ _ _).trans ?_)
  refine Eq.trans ?_ (deloopingCells_homCells (N := n + 1 + 1) (C := C) (x := x) (y := y) _ _).symm
  refine congrArg (fun v => ((deloopingSpace C).map (Quiver.Hom.op v)).app (op ⦋0⦌) _) ?_
  funext i
  have key : ∀ {K L M : Fin (n + 1 + 2 + 1) → SimplexCategory} (h : K = L) (u : L ⟶ M) (i),
      (eqToHom h ≫ u) i = eqToHom (congrFun h i) ≫ u i := by
    rintro K _ M rfl u i
    rfl
  refine (key _ _ i).trans ?_
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      induction i using Fin.cases with
      | zero => rfl
      | succ i => exact Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _

/-- An adjunction between two classes of `k`-morphisms. -/
def AreAdjointClasses {N k : ℕ} {Z : NUpleSimplicialSpace.{w} N}
    (c d : SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌)) : Prop :=
  ∃ (ω : levelPoint (Z.cells k) 4) (η ε : HoArrow ((Z.cells k) _⦋1⦌)),
    UnitCounitCellOf (Z.cells k) ω η ε ∧ SSet.π₀.mk (edgeOf (Z.cells k) ω 1 2) = c ∧
      SSet.π₀.mk (edgeOf (Z.cells k) ω 2 3) = d

/-- A class of `k`-morphisms with one adjoint on both sides. -/
def IsAmbidextrousClass {N k : ℕ} {Z : NUpleSimplicialSpace.{w} N}
    (c : SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌)) : Prop :=
  ∃ d, AreAdjointClasses c d ∧ AreAdjointClasses d c

open CobordismLurie FieldTheoryResults

/-- A 2-morphism that is the class of a 1-morphism with one adjoint on both sides gives a class of
3-morphisms of this kind. -/
theorem isAmbidextrousClass_raise (hC : IsCompleteNFoldSegal (C.obj (1 : ℕ)))
    (h₂ : IsCompleteSegalSpace (((deloopingSpace C).cells (1 + 1)) _⦋1⦌))
    (h₃ : IsCompleteSegalSpace (((deloopingSpace C).cells (1 + 1 + 1)) _⦋1⦌))
    {a b : HomotopyBicategory (C.obj (1 : ℕ)) hC.1} {f g : a ⟶ b} {η : f ⟶ g}
    (h : IsAmbidextrousCell η) :
    IsAmbidextrousClass (raise (cellClass (pinnedι ((C.obj (1 : ℕ)).cells 1) ≫
      deloopingCells C one_pos) (((HomotopyBicategory.cellsComparison hC.1).hom a b).map η))) := by
  obtain ⟨f', g', i, j, w, v, ⟨hwv⟩, ⟨hvw⟩, rfl⟩ := h
  rw [cellClass_map_conj _ h₂, cellOf, cellClass_cellsComparison_map hC,
    raise_cellClass_arrFunctor_map]
  have key {p q : ((C.obj (1 : ℕ)).homSpace a.obj b.obj).Obj}
      {w : (⟨p⟩ : HomotopyBicategory ((C.obj (1 : ℕ)).homSpace a.obj b.obj)
        (hC.1.homSpace a.obj b.obj)) ⟶ ⟨q⟩} {v : (⟨q⟩ : HomotopyBicategory
          ((C.obj (1 : ℕ)).homSpace a.obj b.obj) (hC.1.homSpace a.obj b.obj)) ⟶ ⟨p⟩}
      (k : Bicategory.Adjunction w v) :=
    exists_arrClass_cells_of_adjunction (n := n)
      (X := NUpleSimplicialSpace.homSpace (n := n + 1 + 1) (C.obj (1 : ℕ)) a.obj b.obj)
      (isCompleteNFoldSegal_homSpace (n := n + 1 + 1) hC a.obj b.obj)
      (homCells (N := n + 1 + 1) (C.obj (1 : ℕ)) a.obj b.obj one_pos ≫
        deloopingCells C (j := 1 + 1) (by omega)) h₃ k
  exact ⟨_, key hwv, key hvw⟩

/-- **An adjunction through cells with two-sided adjoints**, among the cells of the bar
construction. -/
theorem exists_cells_of_hasCellAdjunction (hC : IsCompleteNFoldSegal (C.obj (1 : ℕ)))
    (h₂ : IsCompleteSegalSpace (((deloopingSpace C).cells (1 + 1)) _⦋1⦌))
    (h₃ : IsCompleteSegalSpace (((deloopingSpace C).cells (1 + 1 + 1)) _⦋1⦌))
    {a b : HomotopyBicategory (C.obj (1 : ℕ)) hC.1} {f : a ⟶ b} {g : b ⟶ a}
    (h : HasCellAdjunction f g) :
    ∃ (ω : levelPoint ((deloopingSpace C).cells (1 + 1)) 4)
      (u v : HoArrow (((deloopingSpace C).cells (1 + 1)) _⦋1⦌)),
      UnitCounitCellOf ((deloopingSpace C).cells (1 + 1)) ω u v ∧
      SSet.π₀.mk (edgeOf ((deloopingSpace C).cells (1 + 1)) ω 1 2) =
        arrClass hC (deloopingCells C one_pos) (HomotopyBicategory.Hom.arrow f) ∧
      SSet.π₀.mk (edgeOf ((deloopingSpace C).cells (1 + 1)) ω 2 3) =
        arrClass hC (deloopingCells C one_pos) (HomotopyBicategory.Hom.arrow g) ∧
      IsAmbidextrousClass (raise u.edgeClass) ∧ IsAmbidextrousClass (raise v.edgeClass) := by
  obtain ⟨η, ε, _, _, hη, hε⟩ := h
  obtain ⟨ω, u, v, hω, hf, hg, hu, hv⟩ :=
    exists_arrClass_cells_of_zigzag hC (deloopingCells C one_pos) h₂ η ε
  exact ⟨ω, u, v, hω, hf, hg, hu ▸ isAmbidextrousClass_raise hC h₂ h₃ hη,
    hv ▸ isAmbidextrousClass_raise hC h₂ h₃ hε⟩

end StandardForms.AnySize
