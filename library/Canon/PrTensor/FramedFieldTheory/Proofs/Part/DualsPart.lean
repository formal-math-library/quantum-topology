/-
Adjoints of the higher cells of n-fold Segal spaces.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Zigzags
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.HigherCat.Truncation
import Canon.Lemmas.BraidedDualizability.AdjointAlongBase
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.ExtendedTheories
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.AdjointLift
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PinnedFaithful
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedCells

/-!
# Adjoints of the higher cells of n-fold Segal spaces

Truncations of n-fold Segal spaces are n-fold Segal spaces, and their spaces of arrows reach
those of the original up to paths. So higher cells have adjoints as soon as the cells of all
spaces of arrows have them.

## Main results

* `BraidedDualizability.FramedPart.admitsAdjointCells_succ_of_forall_homSpace`
-/

universe u v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  MonoidalCategory CartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart
open TensorCat.TCPresentation (homSpaceArrow)
open scoped Bicategory

namespace BraidedDualizability.FramedPart

variable {n : ℕ}

/-- The truncation of an (n+1)-fold Segal space is an n-fold Segal space. -/
theorem isNFoldSegal_truncation {X : NUpleSimplicialSpace.{u} (n + 1)} (h : IsNFoldSegal X) :
    IsNFoldSegal ((truncation n 1).obj X) := by
  have hpi : ∀ {P : Type} [Category.{0} P] (F G : P ⥤ (Fin (n + 1) → SimplexCategory)),
      (∀ j : Fin n, F ⋙ Pi.eval (fun _ => SimplexCategory) j.castSucc =
        G ⋙ Pi.eval (fun _ => SimplexCategory) j.castSucc) →
      F ⋙ Pi.eval (fun _ => SimplexCategory) (Fin.last n) =
        G ⋙ Pi.eval (fun _ => SimplexCategory) (Fin.last n) → F = G := fun F G h₁ h₂ =>
    Functor.pi_ext _ _ fun j => Fin.lastCases h₂ h₁ j
  constructor
  · intro i k
    have e : sliceFunctor i k ⋙ appendZeroFunctor n 1 =
        sliceFunctor i.castSucc (Fin.snoc k ⦋0⦌) := hpi _ _
      (fun j => by
        simp only [Functor.assoc, appendZeroFunctor_comp_eval_castSucc, sliceFunctor,
          Functor.pi'_eval, Fin.castSucc_inj, Fin.snoc_castSucc])
      (by
        simp only [Functor.assoc, appendZeroFunctor_comp_eval_last, sliceFunctor,
          Functor.pi'_eval, if_neg (Fin.castSucc_lt_last i).ne', Fin.snoc_last]
        rfl)
    change IsSegalSpace ((sliceFunctor i k ⋙ appendZeroFunctor n 1).op ⋙ X)
    rw [e]
    exact h.1 _ _
  · intro i k
    have e : freezeFunctor i k ⋙ appendZeroFunctor n 1 =
        appendZeroFunctor n 1 ⋙ freezeFunctor i.castSucc (Fin.snoc k ⦋0⦌) := hpi _ _
      (fun j => by
        simp only [Functor.assoc, appendZeroFunctor_comp_eval_castSucc, freezeFunctor,
          Functor.pi'_eval, Fin.castSucc_inj, Fin.castSucc_lt_castSucc_iff, Fin.snoc_castSucc]
        split_ifs <;> first | rfl | exact (appendZeroFunctor_comp_eval_castSucc n j).symm)
      (by
        simp only [Functor.assoc, appendZeroFunctor_comp_eval_last, freezeFunctor,
          Functor.pi'_eval, if_neg (Fin.castSucc_lt_last i).not_gt,
          if_neg (Fin.castSucc_lt_last i).ne']
        rfl)
    change IsEssentiallyConstant ((freezeFunctor i k ⋙ appendZeroFunctor n 1).op ⋙ X)
    rw [e]
    exact (h.2 i.castSucc (Fin.snoc k ⦋0⦌)).comp (appendZeroFunctor n 1)

section OneUp

variable {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- Every point of a level `(1, k)` of an n-fold Segal space, complete or not, is up to a path
an arrow between two objects. -/
theorem exists_homSpace_lift_of_isNFoldSegal (hX : IsNFoldSegal X)
    (k : Fin n → SimplexCategory) (p : ((X.curry _⦋1⦌).obj (op k)) _⦋0⦌) :
    ∃ (x y : X.Obj) (z : ((X.homSpace x y).obj (op k)) _⦋0⦌),
      ((homSpaceArrow X x y).app (op k)).app (op ⦋0⦌) z = p := by
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj (op k)) := hX.1.kanComplex_obj 0 _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op k)) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj (op k)) ((X.curry _⦋0⦌).obj (op k))
  have h : IsWeakEquivalence (X.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op) :=
    CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular (i := (0 : Fin (n + 1)))
      (hX.2 0) _ (fun m hm => absurd hm (Fin.not_lt_zero m)) rfl rfl
  have ends : ∀ v : ((X.curry _⦋0⦌).obj (op k)) _⦋0⦌, ∃ x : X.Obj,
      SSet.π₀.mk ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op).app (op ⦋0⦌) x) =
        SSet.π₀.mk v := fun v => by
    obtain ⟨c, hc⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk v)
    obtain ⟨x, rfl⟩ := c.mk_surjective
    exact ⟨x, (SSet.mapπ₀_mk _ _).symm.trans hc⟩
  obtain ⟨x, ex⟩ :=
    ends (((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op k)).app (op ⦋0⦌) p)
  obtain ⟨y, ey⟩ :=
    ends (((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op k)).app (op ⦋0⦌) p)
  have point : ∀ w : X.Obj,
      ((X.objPoint w).app (op k)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) =
        (X.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op).app (op ⦋0⦌) w := fun w =>
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans (SSet.yonedaEquiv_const _))
  obtain ⟨z, hz⟩ := exists_hoPullback_point
    ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op k))
    ((lift (X.objPoint x) (X.objPoint y)).app (op k))
    (a := p) (b := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
    (π₀_mk_prod_eq (A := (X.curry _⦋0⦌).obj (op k)) (B := (X.curry _⦋0⦌).obj (op k))
      (ex.symm.trans (congrArg SSet.π₀.mk (point x).symm))
      (ey.symm.trans (congrArg SSet.π₀.mk (point y).symm)))
  exact ⟨x, y, z, hz⟩

/-- **One degree up, without completeness.** Adjoints for the `j`-cells of all spaces of arrows
give adjoints for the `(j + 1)`-cells. -/
theorem admitsAdjointCells_succ_of_forall_homSpace (hX : IsNFoldSegal X) {j : ℕ} (hj : 0 < j)
    (h : ∀ x y, AdmitsAdjointCells ((X.homSpace x y).cells j)) :
    AdmitsAdjointCells (X.cells (j + 1)) := by
  intro c
  let m := (levelOneIndexIso j n hj).app (⦋1⦌, ⦋0⦌)
  obtain ⟨x, y, z, hz⟩ := exists_homSpace_lift_of_isNFoldSegal hX
    ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)) ((X.map m.hom.op).app (op ⦋0⦌) c)
  refine hasAdjointCells_succ_of_homSpace hj (h x y z) (congrArg SSet.π₀.mk ?_)
  refine (congrArg ((X.map m.inv.op).app (op ⦋0⦌)) hz).trans ?_
  refine (map_app_map_app X m.hom m.inv c).trans ?_
  rw [m.inv_hom_id, op_id, CategoryTheory.Functor.map_id]
  rfl

end OneUp

variable {D A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (hD : IsSymmetricMonoidal D)

include hD in
/-- The rows of the 1-cells are Segal spaces. -/
theorem isSegalSpace_cells_row_one (m : SegalGamma) (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace (((D.obj m).cells 1).obj a) :=
  (hD.1 m).1.isSegalSpace_cells_row (by omega) a

include hD in
/-- The columns of the 1-cells are Segal spaces. -/
theorem isSegalSpace_cells_column_one (m : SegalGamma) (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((D.obj m).cells 1 ⋙ (evaluation _ _).obj b) :=
  (hD.1 m).1.isSegalSpace_cells_column one_pos (by omega) b

end BraidedDualizability.FramedPart
