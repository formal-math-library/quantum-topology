/-
The mapping class group as a finite extension of the stabiliser of a cut system: proofs.
-/
import Canon.Lemmas.GroupTheory.FiniteExtension
import Canon.Surface.CutSystem.Action.Proofs.FinitelyPresented
import Canon.Surface.CutSystem.Action.Proofs.StabiliserFG
import Canon.Surface.CutSystem.Action.Proofs.Transitive
import Canon.Surface.CutSystem.Action.Statements

/-!
# Finite presentability through cut systems: proofs

## Main results

* `Surface.HomeoMod.isPretransitive_and_exists_coprod_lift_proved`
-/

open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- Mapping classes act transitively on cut systems, and the mapping class group is a finite
extension of the stabiliser of each.

Route: departs from the derivation of Hatcher and Thurston, which reads generators and relators off
the complex of cut systems; that this complex is connected and simply connected, and the
presentation of a group by its action on such a complex, are not used. Transitivity is by twists
(`Surface.CutSystem.isPretransitive`); the group is finitely presented
(`Surface.HomeoMod.isFinitelyPresented_proved`) and the stabiliser finitely generated
(`Surface.CutSystem.fg_stabilizer`), so it is a finite extension of it
(`Group.IsFinitelyPresented.exists_coprod_freeGroup`). -/
theorem HomeoMod.isPretransitive_and_exists_coprod_lift_proved [CompactSpace S]
    (Sg : ClosedOriented S g) (hg : 1 ≤ g) :
    MulAction.IsPretransitive (HomeoMod Sg.orientation (∅ : Set S)) (CutSystem S g) ∧
      ∀ v : CutSystem S g, ∃ (k : ℕ) (h : Fin k → HomeoMod Sg.orientation (∅ : Set S)),
        Function.Surjective (Monoid.Coprod.lift
            (MulAction.stabilizer (HomeoMod Sg.orientation (∅ : Set S)) v).subtype
            (FreeGroup.lift h)) ∧
          (Monoid.Coprod.lift
            (MulAction.stabilizer (HomeoMod Sg.orientation (∅ : Set S)) v).subtype
            (FreeGroup.lift h)).ker.IsFinitelyNormallyGenerated := by
  have := Sg.isOfType.t2Space
  refine ⟨CutSystem.isPretransitive Sg.orientation, fun v => ?_⟩
  have := HomeoMod.isFinitelyPresented_proved Sg hg
  have := CutSystem.fg_stabilizer Sg hg v
  exact Group.IsFinitelyPresented.exists_coprod_freeGroup _

end Surface
