/-
Cells of a change of objects.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.HigherCells
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellsPlace
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.CellBijection
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedHoms

/-!
# Cells of a change of objects

A change of objects is cartesian over the vertices of the first direction, so it is bijective on
1- and 2-cells. It moves the ends of higher cells, and is injective there only after the ends
are fixed: in spaces of arrows, where it is a weak equivalence, and whose adjoints give adjoints
of cells one dimension up without completeness.

## Main results

* `BraidedDualizability.FramedPart.bijectiveOnCells_cellsMap_repointedι`
* `BraidedDualizability.FramedPart.bijectiveOnCells_of_isWeakEquivalence`
* `BraidedDualizability.FramedPart.hasAdjointCells_succ_of_homSpace`
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  MonoidalCategory CartesianMonoidalCategory
open TensorCat.TCPresentation (homSpaceArrow)

namespace BraidedDualizability.FramedPart

/-- The power by the vertices of `⦋1⦌` is the product of two copies. -/
theorem isIso_lift_vertexPower_π (W : SSet.{u}) :
    IsIso (lift (vertexPower.π (a := op ⦋1⦌) W (0 : Fin 2))
      (vertexPower.π (a := op ⦋1⦌) W (1 : Fin 2))) := by
  refine ⟨vertexPower.lift (op ⦋1⦌) (fun v : Fin 2 => if v = 0 then fst W W else snd W W),
    vertexPower.hom_ext fun v => ?_, ?_⟩
  · rw [Category.assoc, vertexPower.lift_π, Category.id_comp]
    obtain rfl | rfl := Fin.exists_fin_two.1 ⟨v, rfl⟩
    · exact (congrArg (lift _ _ ≫ ·) (if_pos rfl)).trans (lift_fst _ _)
    · exact (congrArg (lift _ _ ≫ ·) (if_neg (by decide))).trans (lift_snd _ _)
  · ext : 1
    · rw [Category.assoc, lift_fst, Category.id_comp, vertexPower.lift_π]
      exact if_pos rfl
    · rw [Category.assoc, lift_snd, Category.id_comp, vertexPower.lift_π]
      exact if_neg (by decide)

variable {n : ℕ}

/-- A map whose level `(1, k)` is a homotopy pullback along the squares of its level `(0, k)` is
cartesian over the vertices of its bisimplicial space of 1- and 2-cells. -/
theorem isHomotopyPullback_cellsMap_one {X X' : NUpleSimplicialSpace.{u} (n + 1 + 1)} (φ : X' ⟶ X)
    (b : SimplexCategoryᵒᵖ)
    (h : IsHomotopyPullback (((curryMap φ).app (op ⦋1⦌)).app ((onePlace n).op.obj b))
      (lift ((X'.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app ((onePlace n).op.obj b))
        ((X'.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app ((onePlace n).op.obj b)))
      (lift ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app ((onePlace n).op.obj b))
        ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app ((onePlace n).op.obj b)))
      (((curryMap φ).app (op ⦋0⦌)).app ((onePlace n).op.obj b) ⊗ₘ
        ((curryMap φ).app (op ⦋0⦌)).app ((onePlace n).op.obj b))) :
    IsHomotopyPullback (((cellsMap 1 φ).app (op ⦋1⦌)).app b)
      (((vertexLeg (X'.cells 1)).app (op ⦋1⦌)).app b)
      (((vertexLeg (X.cells 1)).app (op ⦋1⦌)).app b)
      (((vertexRowsMap ((cellsMap 1 φ).app (op ⦋0⦌))).app (op ⦋1⦌)).app b) := by
  let θ : ∀ (Z : NUpleSimplicialSpace.{u} (n + 2)) (a : SimplexCategoryᵒᵖ),
      ((Z.cells 1).obj a).obj b ⟶ (Z.curry.obj a).obj ((onePlace n).op.obj b) :=
    fun Z a => ((cellsPlace Z).hom.app a).app b
  let pair := fun Z : NUpleSimplicialSpace.{u} (n + 2) =>
    lift (vertexPower.π (a := op ⦋1⦌) (((Z.cells 1) _⦋0⦌).obj b) (0 : Fin 2) ≫ θ Z (op ⦋0⦌))
      (vertexPower.π (a := op ⦋1⦌) (((Z.cells 1) _⦋0⦌).obj b) (1 : Fin 2) ≫ θ Z (op ⦋0⦌))
  have hθ : ∀ Z a, IsIso (θ Z a) := fun Z a =>
    (((cellsPlace Z).app a).app b).isIso_hom
  have hpair : ∀ Z, IsWeakEquivalence (pair Z) := fun Z => by
    have := isIso_lift_vertexPower_π (((Z.cells 1) _⦋0⦌).obj b)
    have := hθ Z (op ⦋0⦌)
    have e : pair Z = lift (vertexPower.π (a := op ⦋1⦌) _ (0 : Fin 2))
        (vertexPower.π (a := op ⦋1⦌) _ (1 : Fin 2)) ≫ (θ Z (op ⦋0⦌) ⊗ₘ θ Z (op ⦋0⦌)) :=
      (lift_map _ _ _ _).symm
    rw [e]
    exact isWeakEquivalence_of_isIso _
  have hv : ∀ (Z : NUpleSimplicialSpace.{u} (n + 2)),
      ((vertexLeg (Z.cells 1)).app (op ⦋1⦌)).app b ≫ pair Z = θ Z (op ⦋1⦌) ≫
        lift ((Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app ((onePlace n).op.obj b))
          ((Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app ((onePlace n).op.obj b)) := by
    intro Z
    have hnat := fun v : Fin 2 => congrArg (fun t => NatTrans.app t b)
      ((cellsPlace Z).hom.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)
    rw [comp_lift, comp_lift]
    congr 1
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (vertexPower.lift_π _ _)).trans (hnat 0))
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (vertexPower.lift_π _ _)).trans (hnat 1))
  have hn : ∀ a, ((cellsMap 1 φ).app a).app b ≫ θ X a =
      θ X' a ≫ ((curryMap φ).app a).app ((onePlace n).op.obj b) := fun a =>
    congrArg (fun t => (t.app a).app b) (cellsMap_comp_cellsPlace φ)
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (γ := pair X)
    (@isWeakEquivalence_of_isIso _ _ _ (hθ X' (op ⦋1⦌)))
    (@isWeakEquivalence_of_isIso _ _ _ (hθ X (op ⦋1⦌))) (hpair X') (hpair X) (hn _) (hv X')
    (hv X) ?_ ?_ h.w).2 h
  · rw [lift_map, comp_lift]
    congr 1
    · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (vertexPower.map_π _ _))).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (hn _)).trans (Category.assoc _ _ _).symm))
    · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (vertexPower.map_π _ _))).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (hn _)).trans (Category.assoc _ _ _).symm))
  · exact congrArg (fun t => (t.app (op ⦋1⦌)).app b) (vertexLeg_naturality (cellsMap 1 φ)).symm

variable {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 1 + 1)}
  {Q : J ⥤ SSet.{u}} {g : Q ⟶ A ⋙ objectSpace (n + 1)}

/-- A change of objects is cartesian over the vertices of the 1- and 2-cells. -/
theorem isHomotopyPullback_cellsMap_repointedι {j : J} [SSet.KanComplex (Q.obj j)]
    (hA : ∀ K, SSet.KanComplex ((A.obj j).obj K)) (b : SimplexCategoryᵒᵖ) :
    IsHomotopyPullback (((cellsMap 1 ((repointedι A g).app j)).app (op ⦋1⦌)).app b)
      (((vertexLeg (((repointed A g).obj j).cells 1)).app (op ⦋1⦌)).app b)
      (((vertexLeg ((A.obj j).cells 1)).app (op ⦋1⦌)).app b)
      (((vertexRowsMap ((cellsMap 1 ((repointedι A g).app j)).app (op ⦋0⦌))).app
        (op ⦋1⦌)).app b) := by
  let k := (onePlace n).op.obj b
  have : SSet.KanComplex (((A.obj j).curry _⦋1⦌).obj k) := hA _
  have : SSet.KanComplex (((A.obj j).curry _⦋0⦌).obj k) := hA _
  have := kanComplex_tensor (((A.obj j).curry _⦋0⦌).obj k) (((A.obj j).curry _⦋0⦌).obj k)
  have : SSet.KanComplex ((((repointed A g).obj j).curry _⦋0⦌).obj k) :=
    kanComplex_repointed hA _
  have := kanComplex_tensor ((((repointed A g).obj j).curry _⦋0⦌).obj k)
    ((((repointed A g).obj j).curry _⦋0⦌).obj k)
  have sq := isPullback_repointedι_levelOne (A := A) (g := g) j k
  have := fibration_repointedι_zero_tensor (g := g) hA k
  have hs := isWeakEquivalence_hoPullback_lift_of_isPullback sq
  have hp := (isHomotopyPullback_iff sq.w.symm).2 hs
  exact isHomotopyPullback_cellsMap_one ((repointedι A g).app j) b hp

/-- A change of objects of a uple Segal space is bijective on 1- and 2-cells. -/
theorem bijectiveOnCells_cellsMap_repointedι {j : J} [SSet.KanComplex (Q.obj j)]
    (hA : IsNUpleSegal (A.obj j)) :
    BijectiveOnCells (cellsMap 1 ((repointedι A g).app j)) :=
  bijectiveOnCells_of_isHomotopyPullback
    (fun a => hA.isSegalSpace_cells_row (by omega) a)
    (fun a => (isNUpleSegal_repointed hA).isSegalSpace_cells_row (by omega) a)
    (fun b => isHomotopyPullback_cellsMap_repointedι
      (fun K => hA.kanComplex_obj 0 K.unop) b)

/-- A change of objects of a uple Segal space is injective on 1- and 2-cells. -/
theorem injectiveOnCells_cellsMap_repointedι {j : J} [SSet.KanComplex (Q.obj j)]
    (hA : IsNUpleSegal (A.obj j)) :
    InjectiveOnCells (cellsMap 1 ((repointedι A g).app j)) :=
  (bijectiveOnCells_cellsMap_repointedι hA).injectiveOnCells

/-- A levelwise weak equivalence is bijective on cells. -/
theorem bijectiveOnCells_of_isWeakEquivalence {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}
    {ψ : Y' ⟶ Y} (hY : ∀ a, IsSegalSpace (Y.obj a)) (hY' : ∀ a, IsSegalSpace (Y'.obj a))
    (hψ : ∀ a b, IsWeakEquivalence ((ψ.app a).app b)) : BijectiveOnCells ψ :=
  bijectiveOnCells_of_isHomotopyPullback hY hY' fun b =>
    isHomotopyPullback_vertexLeg_of_isWeakEquivalence hY' hY b (hψ _ b) (hψ _ b)

/-- **One degree up, one cell at a time.** Without completeness: a `(j + 1)`-cell has adjoints as
soon as a cell of a space of arrows over its class has adjoints there. -/
theorem hasAdjointCells_succ_of_homSpace {X : NUpleSimplicialSpace.{u} (n + 1)} {j : ℕ}
    (hj : 0 < j) {x y : X.Obj} {c : levelPoint (X.cells (j + 1)) 1}
    {z : levelPoint ((X.homSpace x y).cells j) 1}
    (hz : HasAdjointCells ((X.homSpace x y).cells j) z)
    (e : SSet.π₀.mk (mapPoint (levelOneCellsMap hj X)
      (mapPoint (cellsMap j (homSpaceArrow X x y)) z)) = SSet.π₀.mk c) :
    HasAdjointCells (X.cells (j + 1)) c :=
  ((hz.map (cellsMap j (homSpaceArrow X x y))).map (levelOneCellsMap hj X)).congr e

end BraidedDualizability.FramedPart
