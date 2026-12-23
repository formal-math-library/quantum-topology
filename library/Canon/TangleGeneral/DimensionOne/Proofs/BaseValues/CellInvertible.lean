import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.TimedDegenerate
import Canon.TangleGeneral.Values.Proofs.BirthPath.UnitIff

/-!
# Configurations with intervals of time have invertible values at the cell

In a diagram every square of whose plane is degenerate in the time up to paths, a point over the
cell with one interval in every direction has invertible value in every plane it is sent to.
Configurations with intervals of time are such a diagram: so the values at the far end of the
paths of births, read from configurations, are invertible.

## Main results

* `TangleGeneral.Values.isIso_cubeValue_of_degenerate`: degenerate squares give invertible values.
* `TangleGeneral.DimensionOne.isIso_cubeValue_timedLabelled`
-/

open CategoryTheory Simplicial Opposite
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismLow.DimensionTwo.Generation (isIso_ofEdge_of_π₀_mk_eq_σ)
open CobordismGeneral.Generation (cubeIndex)
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

namespace Values

variable {j : ℕ} {W Z : Local.Diagram (j + 2)}

/-- **Degenerate squares give invertible values.**  If every square of the plane of `W` is
degenerate in the time up to paths, every value at the cell read through `W` is invertible. -/
theorem isIso_cubeValue_of_degenerate (hY : IsPlane (plane j Z))
    (hW : ∀ x : (((NUpleSimplicialSpace.cells 1 (plane j W)) _⦋1⦌) _⦋1⦌) _⦋0⦌,
      ∃ z : (((NUpleSimplicialSpace.cells 1 (plane j W)) _⦋1⦌) _⦋0⦌) _⦋0⦌,
        SSet.π₀.mk x = SSet.π₀.mk
          ((((NUpleSimplicialSpace.cells 1 (plane j W)) _⦋1⦌).σ (0 : Fin 1)).app (op ⦋0⦌) z))
    (n : HigherCat.representable.{0} (cubeIndex (j + 2)) ⟶ W) (w : (mapSpace W Z) _⦋0⦌) :
    (HoArrow.ofEdge (X := NUpleSimplicialSpace.cells 1 (plane j Z) _⦋1⦌)
      ((mapSpace.precomp n Z ≫ cubeValue j Z).app (op ⦋0⦌) w)).IsIso := by
  let ψ : W ⟶ Z := Local.insertAt W (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ w
  let K := (planeIndex j).op.obj (op (cellIndex 1 1))
  let m : mapSpace.corep K ⟶ W :=
    (Canon.mapSpace.corepMap (planeCube j).op ≫ corepToRepresentable (cubeIndex (j + 2))) ≫ n
  obtain ⟨z, hz⟩ := hW ((m.app K).app (op ⦋0⦌) (𝟙 K))
  have e₀ : mapSpace.precomp n Z ≫ cubeValue j Z =
      mapSpace.precomp m Z ≫ (mapSpace.evalCorep K Z).hom := by
    rw [cubeValue, ← Category.assoc, ← Canon.mapSpace.precomp_comp]
  have key : (mapSpace.precomp n Z ≫ cubeValue j Z).app (op ⦋0⦌) w =
      (ψ.app K).app (op ⦋0⦌) ((m.app K).app (op ⦋0⦌) (𝟙 K)) := by
    rw [e₀]
    exact congrArg (fun t ↦ (w.app K).app (op ⦋0⦌) ((m.app K).app (op ⦋0⦌) (𝟙 K), t))
      (SSet.stdSimplex.ext _ _ fun i ↦ Subsingleton.elim (α := Fin 1) _ _)
  refine isIso_ofEdge_of_π₀_mk_eq_σ
    (fun k ↦ (hY.isSegalSpace_row (op ⦋1⦌)).kanComplex_obj (op ⦋k⦌))
    (x := (ψ.app ((planeIndex j).op.obj (op (cellIndex 1 0)))).app (op ⦋0⦌) z) ?_
  rw [key]
  have e := congrArg (SSet.mapπ₀ (ψ.app K)) hz
  refine ((SSet.mapπ₀_mk _ _).symm.trans e).trans
    ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (ψ.naturality _) (op ⦋0⦌)) z

end Values

namespace DimensionOne

variable {j : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + (j + 1))
    (EuclideanSpace ℝ (Fin 0 ⊕ Fin ((j + 1) + 0))))}
  {Z : Local.Diagram (j + 2)}

/-- **A configuration with intervals of time over the cell is invertible in the plane**, after
every map out of the configurations. -/
theorem isIso_cubeValue_timedLabelled (hY : Values.IsPlane (Values.plane j Z))
    (n : HigherCat.representable.{0} (cubeIndex (j + 2)) ⟶
      timedLabelled (k := j + 1) (n := 0) a)
    (w : (mapSpace (timedLabelled (k := j + 1) (n := 0) a) Z) _⦋0⦌) :
    (HoArrow.ofEdge (X := NUpleSimplicialSpace.cells 1 (Values.plane j Z) _⦋1⦌)
      ((mapSpace.precomp n Z ≫ Values.cubeValue j Z).app (op ⦋0⦌) w)).IsIso :=
  Values.isIso_cubeValue_of_degenerate hY (fun x ↦ exists_degenerate_timedLabelled x) n w

end DimensionOne

end TangleGeneral
