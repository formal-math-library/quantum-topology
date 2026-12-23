import Canon.Topology.Category.DeltaGenerated.Quillen.Header
import Canon.Topology.Category.DeltaGenerated.Quillen.Pi

universe u

open CategoryTheory HomotopicalAlgebra Topology unitInterval MorphismProperty

namespace DeltaGeneratedQuillen

open DeltaGenerated

/-- The module's weak homotopy equivalences, read through `pi0Map` and `piMap` (by definition). -/
theorem weakHomotopyEquivalences_iff {X Y : DeltaGenerated.{u}} (f : X ⟶ Y) :
    weakHomotopyEquivalences f ↔ Function.Bijective (pi0Map f.hom.hom) ∧
      ∀ (n : ℕ) (x : X), Function.Bijective (piMap f.hom.hom (x := x) rfl n) :=
  Iff.rfl

/-- P1: the weak homotopy equivalences are closed under retracts. -/
def P1_weq_retracts : Prop := weakHomotopyEquivalences.{u}.IsStableUnderRetracts

/-- P1: identities are weak homotopy equivalences. -/
def P1_weq_id : Prop := weakHomotopyEquivalences.{u}.ContainsIdentities

/-- P1: isomorphisms are weak homotopy equivalences. -/
def P1_weq_iso : Prop := isomorphisms DeltaGenerated.{u} ≤ weakHomotopyEquivalences.{u}

/-- P1: the weak homotopy equivalences are closed under retracts, proved. -/
theorem p1_weq_retracts : P1_weq_retracts.{u} := by
  refine ⟨fun {X Y Z W f g} h hg => ?_⟩
  have hX : h.r.left.hom.hom.comp h.i.left.hom.hom = ContinuousMap.id X :=
    congrArg (fun φ => φ.hom.hom) h.retract_left
  have hY : h.r.right.hom.hom.comp h.i.right.hom.hom = ContinuousMap.id Y :=
    congrArg (fun φ => φ.hom.hom) h.retract_right
  have hi : g.hom.hom.comp h.i.left.hom.hom = h.i.right.hom.hom.comp f.hom.hom :=
    congrArg (fun φ => φ.hom.hom) h.i_w
  have hr : f.hom.hom.comp h.r.left.hom.hom = h.r.right.hom.hom.comp g.hom.hom :=
    congrArg (fun φ => φ.hom.hom) h.r_w
  exact ⟨bijective_pi0Map_of_retract _ _ _ _ hX hY hi hr hg.1,
    fun n x => bijective_piMap_of_retract _ _ _ _ hX hY hi hr x n (hg.2 n _)⟩

/-- P1: identities are weak homotopy equivalences, proved. -/
theorem p1_weq_id : P1_weq_id.{u} := by
  refine ⟨fun X => ⟨?_, fun n x => ?_⟩⟩
  · change Function.Bijective (pi0Map (ContinuousMap.id X))
    rw [pi0Map_id]
    exact Function.bijective_id
  · exact (congrArg Function.Bijective (piMap_id x rfl n)).mpr Function.bijective_id

/-- P1: isomorphisms are weak homotopy equivalences, proved (identities and retracts). -/
theorem p1_weq_iso : P1_weq_iso.{u} := by
  have : weakHomotopyEquivalences.{u}.IsStableUnderRetracts := p1_weq_retracts
  have : weakHomotopyEquivalences.{u}.ContainsIdentities := p1_weq_id
  exact isomorphisms_le_of_containsIdentities _

end DeltaGeneratedQuillen
