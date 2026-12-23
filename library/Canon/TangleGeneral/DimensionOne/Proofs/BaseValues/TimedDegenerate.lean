import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.TimedValues
import Canon.TangleGeneral.Values.Proofs.Forced.Members
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.IdleEdges
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.RegularDegenerate

/-!
# Boxes of configurations with intervals of time are degenerate

Configurations with intervals of time are, up to a levelwise weak equivalence, configurations
which do not see the time.  So every square of them in the plane is degenerate in the time up to
paths, and every map out of them makes the regular boxes of old data invertible.  An edge on
which a configuration is empty is idle.

## Main results

* `TangleGeneral.DimensionOne.exists_degenerate_timedLabelled`, `isDegenerateBox_timedLabelled`
* `TangleGeneral.DimensionOne.isInvertibleBox_timedLabelled`: invertible in every plane.
* `TangleGeneral.DimensionOne.isIdleEdge_timedLabelled`: empty edges are idle.
-/

open CategoryTheory Simplicial Opposite
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open TangleGeneral.Values (Faces shape plane planeIndex IsDegenerateBox IsPlane pairValue)
open TangleGeneral.Slices (forgetTime)
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + (j + 1))
    (EuclideanSpace ℝ (Fin 0 ⊕ Fin ((j + 1) + 0))))}
  {s : Faces CobordismLow.Local.pairIndex}
  (v : (shape s).toDiagram ⟶ plane j (timedLabelled (k := j + 1) (n := 0) a))
  {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} {h}

/-- **Every square of configurations with intervals of time is degenerate** in the time up to
paths. -/
theorem exists_degenerate_timedLabelled
    (x : (((NUpleSimplicialSpace.cells 1
      (plane j (timedLabelled (k := j + 1) (n := 0) a))) _⦋1⦌) _⦋1⦌) _⦋0⦌) :
    ∃ z : (((NUpleSimplicialSpace.cells 1
        (plane j (timedLabelled (k := j + 1) (n := 0) a))) _⦋1⦌) _⦋0⦌) _⦋0⦌,
      SSet.π₀.mk x = SSet.π₀.mk ((((NUpleSimplicialSpace.cells 1
        (plane j (timedLabelled (k := j + 1) (n := 0) a))) _⦋1⦌).σ (0 : Fin 1)).app
          (op ⦋0⦌) z) := by
  let R : Local.Sub (timedLabelled (k := j + 1) (n := 0) a) :=
    Local.Sub.ofMem (fun _ ↦ True) (fun _ _ h ↦ h)
      fun _ _ _ h ↦ h
  let φ : forgetTime (j + 1) 0 ⋙ Labels.Labelled a ⟶ R.toDiagram :=
    Local.Sub.lift (withPointTime a) R fun _ ↦ trivial
  have hι : ∀ K, IsIso (R.ι.app K) := fun K ↦ by
    have : ∀ L, IsIso ((R.ι.app K).app L) := fun L ↦ (isIso_iff_bijective _).2
      ⟨fun _ _ e ↦ Subtype.ext e, fun z ↦ ⟨⟨z, trivial⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  refine Values.exists_degenerate_of_forgetTime φ (fun K ↦ ?_) x (trivial : R.Mem _)
  refine HigherCat.IsWeakEquivalence.of_comp_right (g := R.ι.app K)
    (HigherCat.isWeakEquivalence_of_isIso _) ?_
  exact isWeakEquivalence_withPointTime a K

/-- **Every box of configurations with intervals of time is degenerate** in the time up to
paths. -/
theorem isDegenerateBox_timedLabelled : IsDegenerateBox v α β h :=
  exists_degenerate_timedLabelled _

/-- **A map out of configurations with intervals of time makes every box invertible.** -/
theorem isInvertibleBox_timedLabelled {Y : Local.Diagram 2} (hY : IsPlane Y)
    (φ : plane j (timedLabelled (k := j + 1) (n := 0) a) ⟶ Y) :
    Values.IsInvertibleBox (mapSpace.ofHom (v ≫ φ)) α β h :=
  Values.isInvertibleBox_of_member v φ hY (isDegenerateBox_timedLabelled v)

/-- **An edge with an empty configuration is idle** in every target. -/
theorem isIdleEdge_timedLabelled {Y : Local.Diagram 2}
    (φ : plane j (timedLabelled (k := j + 1) (n := 0) a) ⟶ Y)
    {β₀ : ⦋0⦌ ⟶ ⦋2⦌} {h₀} (hM : (pairValue (mapSpace.ofHom v) α β₀ h₀).1.M = ∅) :
    Values.IsIdleEdge (pairValue (mapSpace.ofHom (v ≫ φ)) α β₀ h₀) := by
  refine Values.isIdleEdge_of_member v φ (Values.isIdleEdge_of_intN (timedEmpty a)
    (I := Fin.lastCases (pairValue (mapSpace.ofHom v) α β₀ h₀).2
      (pairValue (mapSpace.ofHom v) α β₀ h₀).1.I) ?_)
  refine Prod.ext (Labels.LabelledSimplex.ext_label (HigherBord.PBordSimplex.ext
    (funext fun i ↦ ?_) hM) fun q hq _ ↦ absurd (hM ▸ hq) (Set.notMem_empty _)) ?_
  · exact (Fin.lastCases_castSucc (motive := fun i : Fin (j + 1 + 0 + 1) ↦
      HigherBord.IntSimplex (((planeIndex j).obj (cellIndex 1 0) i).len) 0) (i := i)).symm
  · exact (Fin.lastCases_last (motive := fun i : Fin (j + 1 + 0 + 1) ↦
      HigherBord.IntSimplex (((planeIndex j).obj (cellIndex 1 0) i).len) 0)).symm

end TangleGeneral.DimensionOne
