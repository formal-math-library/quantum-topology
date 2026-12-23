/-
Tests for `Canon.Published2.OrientedDiagram.ConnectedSum`.
-/
import Canon.Diagram.ConnectedSumClosure
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Diagram.ConnectSumCounts
import Canon.Lemmas.Diagram.PlaneSum
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Published2.OrientedDiagram.ConnectedSum

/-!
# Tests for the connected sum of oriented link diagrams

* The arcs, overcrossings and directions of the sum.
* The writhe is additive, and a state of the sum has one circle less than its parts together.
* The sum of two plane diagrams of knots, drawn side by side and joined, is given by such a sum of
  their codes.
* Two trefoils with opposite crossings: a knot diagram with six crossings and writhe zero.
-/

namespace Published2.OrientedDiagram.Sanity

open Diagram

variable {X Y : Σ D : PD, D.Orientation} (a : {a : X.1.Dart // X.2.out a = true})
  (b : {b : Y.1.Dart // Y.2.out b = true})

/-- The darts of the first diagram, in the sum. -/
def left (d : X.1.Dart) : (connectedSum X Y a b).1.Dart := (Fin.castAdd Y.1.numCrossings d.1, d.2)

/-- The darts of the second diagram, in the sum. -/
def right (d : Y.1.Dart) : (connectedSum X Y a b).1.Dart := (Fin.natAdd X.1.numCrossings d.1, d.2)

/-- The two new arcs. -/
theorem edge_left_right :
    (connectedSum X Y a b).1.edge (left a b a) = right a b (Y.1.edge b) ∧
      (connectedSum X Y a b).1.edge (right a b b) = left a b (X.1.edge a) :=
  ⟨PD.connectSum_edge_sumInl_self, PD.connectSum_edge_sumInr_self⟩

/-- All other arcs are kept. -/
theorem edge_of_ne :
    (∀ d, d ≠ a.1 → d ≠ X.1.edge a →
      (connectedSum X Y a b).1.edge (left a b d) = left a b (X.1.edge d)) ∧
    ∀ d, d ≠ b.1 → d ≠ Y.1.edge b →
      (connectedSum X Y a b).1.edge (right a b d) = right a b (Y.1.edge d) :=
  ⟨fun _ h₁ h₂ => PD.connectSum_edge_sumInl_of_ne h₁ h₂,
    fun _ h₁ h₂ => PD.connectSum_edge_sumInr_of_ne h₁ h₂⟩

/-- The overcrossings and the directions are kept. -/
theorem isOver_out :
    (∀ d, (connectedSum X Y a b).1.isOver (left a b d) = X.1.isOver d ∧
      (connectedSum X Y a b).2.out (left a b d) = X.2.out d) ∧
    ∀ d, (connectedSum X Y a b).1.isOver (right a b d) = Y.1.isOver d ∧
      (connectedSum X Y a b).2.out (right a b d) = Y.2.out d :=
  ⟨fun d => ⟨PD.connectSum_isOver_sumInl d, PD.Orientation.connectSum_out_sumInl
    (h := a.2.trans b.2.symm) d⟩,
    fun d => ⟨PD.connectSum_isOver_sumInr d, PD.Orientation.connectSum_out_sumInr
      (h := a.2.trans b.2.symm) d⟩⟩

/-- The writhe of the sum is the sum of the writhes. -/
theorem writhe_connectedSum :
    (connectedSum X Y a b).1.writhe (connectedSum X Y a b).2 =
      X.1.writhe X.2 + Y.1.writhe Y.2 := by
  refine (Fin.sum_univ_add _).trans (congrArg₂ (· + ·) ?_ ?_) <;>
    refine Finset.sum_congr rfl fun c _ => ?_ <;>
      simp [connectedSum, PD.sign, PD.oddOver, PD.connectSum, PD.Orientation.connectSum, PD.sumDart]

/-- A state of the sum has one circle less than its parts on the two diagrams. -/
theorem numCircles_connectedSum (s : (connectedSum X Y a b).1.State) :
    (connectedSum X Y a b).1.numCircles s + 1 =
      X.1.numCircles (fun c => s (Fin.castAdd Y.1.numCrossings c)) +
        Y.1.numCircles fun c => s (Fin.natAdd X.1.numCrossings c) :=
  PD.numCircles_connectSum_add_one s

/-- The sum of two diagrams is a sum in the sense of the library, which forgets the directions. -/
theorem isConnectedSumOf {P : PD → Prop} (hX : X.1.IsConnectedSumOf P)
    (hY : Y.1.IsConnectedSumOf P) : (connectedSum X Y a b).1.IsConnectedSumOf P :=
  .sum a.1 b.1 hX hY ⟨rfl, .refl _, 0, fun c i => by simp; rfl,
    fun c i => by simp; rfl⟩

/-- If a plane diagram of a knot is made of two such diagrams side by side, each with a crossing,
then its code is a connected sum of their codes. -/
theorem exists_presents {D₁ D₂ D : PlaneDiagram 1} (h : D₁.IsPlaneSum D₂ D)
    (h₁ : X.1.Presents X.2 D₁) (h₂ : Y.1.Presents Y.2 D₂) (hX : X.1.numCrossings ≠ 0)
    (hY : Y.1.numCrossings ≠ 0) :
    ∃ a b, (connectedSum X Y a b).1.Presents (connectedSum X Y a b).2 D := by
  obtain ⟨a, b, ha, hb, hab⟩ := h.exists_presents_connectSum h₁ h₂ hX hY
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩

/-- The order of the two diagrams does not matter, up to a relabelling. -/
theorem isoCarrying_comm :
    PD.IsoCarrying (connectedSum X Y a b).1 (connectedSum Y X b a).1 (connectedSum X Y a b).2.out
      (connectedSum Y X b a).2.out := by
  have key : ∀ d : (connectedSum X Y a b).1.Dart,
      (∃ d₁ : X.1.Dart, d = left a b d₁) ∨ ∃ d₂ : Y.1.Dart, d = right a b d₂ := by
    rintro ⟨c, i⟩
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · exact .inl ⟨(c, i), rfl⟩
    · exact .inr ⟨(c, i), rfl⟩
  let φ : (connectedSum X Y a b).1.Dart → (connectedSum Y X b a).1.Dart :=
    fun d => (finAddFlip d.1, d.2)
  have hl : ∀ d, φ (left a b d) = right b a d := fun d => by simp [φ, left, right]
  have hr : ∀ d, φ (right a b d) = left b a d := fun d => by simp [φ, left, right]
  have he : ∀ d, (connectedSum Y X b a).1.edge (φ d) = φ ((connectedSum X Y a b).1.edge d) := by
    intro d
    obtain ⟨d, rfl⟩ | ⟨d, rfl⟩ := key d
    · rw [hl]
      by_cases h₁ : d = a
      · rw [h₁, (edge_left_right a b).1, (edge_left_right b a).2, hr]
      by_cases h₂ : d = X.1.edge a
      · rw [h₂, ← (edge_left_right a b).2, ← (edge_left_right b a).1, PD.edge_edge, PD.edge_edge, hr]
      · rw [(edge_of_ne a b).1 d h₁ h₂, (edge_of_ne b a).2 d h₁ h₂, hl]
    · rw [hr]
      by_cases h₁ : d = b
      · rw [h₁, (edge_left_right a b).2, (edge_left_right b a).1, hl]
      by_cases h₂ : d = Y.1.edge b
      · rw [h₂, ← (edge_left_right a b).1, ← (edge_left_right b a).2, PD.edge_edge, PD.edge_edge, hl]
      · rw [(edge_of_ne a b).2 d h₁ h₂, (edge_of_ne b a).1 d h₁ h₂, hr]
  have ho : ∀ d, (connectedSum Y X b a).1.isOver (φ d) = (connectedSum X Y a b).1.isOver d ∧
      (connectedSum Y X b a).2.out (φ d) = (connectedSum X Y a b).2.out d := by
    intro d
    obtain ⟨d, rfl⟩ | ⟨d, rfl⟩ := key d
    · rw [hl, ((isOver_out a b).1 d).1, ((isOver_out a b).1 d).2]
      exact (isOver_out b a).2 d
    · rw [hr, ((isOver_out a b).2 d).1, ((isOver_out a b).2 d).2]
      exact (isOver_out b a).1 d
  refine ⟨Nat.add_comm _ _, finAddFlip, 0, fun c i => ?_, fun c i => ?_, fun c i => ?_⟩
  · rw [Pi.zero_apply, Pi.zero_apply, add_zero, add_zero]
    exact he (c, i)
  · rw [Pi.zero_apply, add_zero]
    exact (ho (c, i)).1
  · rw [Pi.zero_apply, add_zero]
    exact (ho (c, i)).2

/-- The sum of a trefoil and that with the opposite crossings is a diagram of a knot with six
crossings and writhe `0`. -/
theorem connectedSum_trefoil (Z : Σ D : PD, D.Orientation)
    (hZ : Z = connectedSum ⟨Example.trefoilCode true, Example.trefoilCodeOrientation true⟩
      ⟨Example.trefoilCode false, Example.trefoilCodeOrientation false⟩ ⟨((0 : Fin 3), 2), rfl⟩
      ⟨((0 : Fin 3), 2), rfl⟩) :
    Z.1.numCrossings = 6 ∧ Z.1.numComponentsB = 1 ∧ Z.1.writhe Z.2 = 0 := by
  subst hZ
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

/-- The arc that left the crossing `0` of the first trefoil at the dart `2` and went to the crossing
`2` now goes to the crossing `2` of the second trefoil, which has the number `5`. -/
theorem edge_trefoil :
    ((connectedSum ⟨Example.trefoilCode true, Example.trefoilCodeOrientation true⟩
      ⟨Example.trefoilCode false, Example.trefoilCodeOrientation false⟩ ⟨((0 : Fin 3), 2), rfl⟩
      ⟨((0 : Fin 3), 2), rfl⟩).1.edge ((0 : Fin 6), 2)).1.val = 5 := by
  decide +kernel

end Published2.OrientedDiagram.Sanity
