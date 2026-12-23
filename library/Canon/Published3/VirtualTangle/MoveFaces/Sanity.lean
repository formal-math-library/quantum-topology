/-
Tests for the faces of Reidemeister moves.
-/
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Links3.VirtualTangle.OfPD
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdLocalCode
import Canon.Published3.VirtualTangle.MoveFaces

/-!
# Tests for kinks, bigons and triangles

* For link diagrams in the plane these are the faces of the official Reidemeister moves: a curl, a
  bigon or a triangle that can be moved.
* They do not depend on the record of the diagram.
* Examples: a strand with a kink; two strands that cross twice, with a removable bigon unless they
  are linked; and three strands that cross in pairs.
* The virtual Hopf link has one crossing and no kink.
-/

namespace Published3.VirtualTangleDiagram
namespace MoveFacesSanity

open BarNatan BarNatan.TangleDiagram Diagram

/-! ### Link diagrams in the plane -/

/-- A link diagram in the plane has a curl that can be removed exactly at its kinks. -/
theorem addsCurl_iff (D D' : PD) : (∃ positive, PD.AddsCurl positive D D') ↔
    ∃ x : D'.Dart, (ofPD D').IsKink (dartOfPD D' x) ∧ D'.Erases [x.1] D := by
  constructor
  · rintro ⟨positive, d, h, -, he⟩
    exact ⟨d, (isSide_dartOfPD d d).2 (by rw [← h, D'.edge_edge]), he⟩
  · rintro ⟨x, h, he⟩
    have h1 := (isSide_dartOfPD x x).1 h
    exact ⟨!D'.isOver x, x, by rw [← D'.edge_edge (D'.rot x), h1], (Bool.not_not _).symm, he⟩

/-- In a link diagram in the plane the second Reidemeister move removes exactly the bigons. -/
theorem addsBigon_iff (D D' : PD) : PD.AddsBigon D D' ↔
    ∃ x y : D'.Dart, (ofPD D').IsBigon (dartOfPD D' x) (dartOfPD D' y) ∧
      D'.Erases [x.1, y.1] D := by
  have key : ∀ x y : D'.Dart, (D'.isOver x ≠ D'.isOver y ↔ D'.isOver (D'.rot x) = D'.isOver y) := by
    intro x y
    rw [show D'.isOver (D'.rot x) = !D'.isOver x from D'.isOver_rot x.1 x.2]
    cases D'.isOver x <;> cases D'.isOver y <;> simp
  refine exists_congr fun x => exists_congr fun y => ?_
  simp only [IsBigon, isSide_dartOfPD, rot_dartOfPD, isOver_dartOfPD, ← key, and_assoc]
  rfl

/-- In a link diagram in the plane the third Reidemeister move applies exactly at the triangles. -/
theorem flipsTriangle_iff (D D' : PD) : PD.FlipsTriangle D D' ↔
    ∃ x y z : D.Dart, (ofPD D).IsTriangle (dartOfPD D x) (dartOfPD D y) (dartOfPD D z) ∧
      D.FlipsAt x y z D' := by
  have hrot : ∀ x : D.Dart, D.isOver (D.rot x) = !D.isOver x := fun x => D.isOver_rot x.1 x.2
  have hflip : ∀ {x y z : D.Dart}, x.1 ≠ y.1 → y.1 ≠ z.1 → x.1 ≠ z.1 → D.FlipsAt x y z D' →
      D.FlipsAt y z x D' := by
    intro x y z h₁ h₂ h₃ h
    have he : D.flipEdge y z x = D.flipEdge x y z := by
      funext d
      rw [PD.flipEdge, PD.flipEdge, GlFoam.DrawnDiagram.trianglePerm_rotate D h₁ h₂ h₃]
    rw [PD.FlipsAt, he]
    exact h
  simp only [IsTriangle, isSide_dartOfPD, rot_dartOfPD, isOver_dartOfPD, hrot]
  constructor
  · rintro ⟨a, b, c, hab, hbc, hac, ha, hb, hc, ho, hf⟩
    have hcases : (!D.isOver a) = true ∧ D.isOver b = true ∨
        (!D.isOver b) = true ∧ D.isOver c = true ∨ (!D.isOver c) = true ∧ D.isOver a = true := by
      revert ho
      cases D.isOver a <;> cases D.isOver b <;> cases D.isOver c <;> simp
    rcases hcases with h | h | h
    · exact ⟨a, b, c, ⟨⟨hab, hbc, hac.symm⟩, ⟨ha, hb, hc⟩, h⟩, hf⟩
    · exact ⟨b, c, a, ⟨⟨hbc, hac.symm, hab⟩, ⟨hb, hc, ha⟩, h⟩, hflip hab hbc hac hf⟩
    · exact ⟨c, a, b, ⟨⟨hac.symm, hab, hbc⟩, ⟨hc, ha, hb⟩, h⟩,
        hflip hbc hac.symm hab.symm (hflip hab hbc hac hf)⟩
  · rintro ⟨x, y, z, ⟨⟨hxy, hyz, hzx⟩, ⟨hx, hy, hz⟩, h₁, h₂⟩, hf⟩
    refine ⟨x, y, z, hxy, hyz, hzx.symm, hx, hy, hz, fun h => ?_, hf⟩
    rw [h.1, h₂] at h₁
    exact absurd h₁ (by decide)

/-! ### Two records of one diagram -/

/-- The kinks, bigons and triangles do not depend on the record of a diagram. -/
theorem exists_equiv_of_isIso {k : ℕ} {D D' : VirtualTangleDiagram k} (h : IsIso D D') :
    ∃ φ : D.Dart → D'.Dart, (∀ x, D'.IsKink (φ x) ↔ D.IsKink x) ∧
      (∀ x y, D'.IsBigon (φ x) (φ y) ↔ D.IsBigon x y) ∧
      ∀ x y z, D'.IsTriangle (φ x) (φ y) (φ z) ↔ D.IsTriangle x y z := by
  obtain ⟨-, e, r, hp, ho⟩ := h
  let φ : D.Dart → D'.Dart := fun x => ⟨e x.1, x.2 + r x.1⟩
  have hinj : Function.Injective φ := by
    rintro ⟨c, i⟩ ⟨c', i'⟩ hc
    obtain rfl : c = c' := e.injective (congrArg Sigma.fst hc)
    exact congrArg (Sigma.mk c) (add_right_cancel (congrArg (fun y : D'.Dart => y.2) hc))
  have hrot : ∀ x, φ (D.rot x) = D'.rot (φ x) := fun x =>
    congrArg (Sigma.mk (e x.1)) (add_right_comm x.2 1 (r x.1))
  have hover : ∀ x, D'.isOver (φ x) = D.isOver x := by
    have key : ∀ (i j : Fin 4) (b : Bool), (decide (i + j = 1 ∨ i + j = 3) ==
      (b != decide (j = 1 ∨ j = 3))) = (decide (i = 1 ∨ i = 3) == b) := by decide
    intro x
    rw [isOver, ho]
    exact key x.2 (r x.1) (D.oddOver x.1)
  have hside : ∀ x y, D'.IsSide (φ x) (φ y) ↔ D.IsSide x y := by
    intro x y
    have h1 : D'.arcs.pair (Sum.inr (φ (D.rot x))) =
        Sum.map id φ (D.arcs.pair (Sum.inr (D.rot x))) := hp (Sum.inr (D.rot x))
    rw [IsSide, ← hrot, h1]
    exact (Sum.map_injective.2 ⟨Function.injective_id, hinj⟩).eq_iff (b := Sum.inr y)
  have hne : ∀ x y, (φ x).1 ≠ (φ y).1 ↔ x.1 ≠ y.1 := fun x y => e.injective.ne_iff
  refine ⟨φ, fun x => hside x x, fun x y => ?_, fun x y z => ?_⟩
  · simp only [IsBigon, hside, hne, ← hrot, hover]
  · simp only [IsTriangle, hside, hne, ← hrot, hover]

/-! ### Examples -/

/-- Example: in a strand with a kink, the kink is the only face with one side; and the virtual Hopf
link, which has one crossing too, has no kink. -/
theorem isKink_curl (p : Fin 4) :
    (IsKink (k := 2) ⟨1, tableArcs 2 1 ![4, 5, 3, 2, 0, 1] (by decide) (by decide),
      fun _ => true⟩ ⟨0, p⟩ ↔ p = 0) ∧
    ¬ IsKink (k := 0) ⟨1, tableArcs 0 1 ![2, 3, 0, 1] (by decide) (by decide),
      fun _ => true⟩ ⟨0, p⟩ := by
  unfold IsKink IsSide
  decide +revert

/-- Example: two strands that cross twice enclose a face with two sides.  It is a removable bigon if
one strand is over at both crossings, and not if the strands are linked. -/
theorem isBigon_iff (a b : Bool) :
    IsBigon (k := 4) ⟨2, tableArcs 4 2 ![6, 7, 10, 11, 9, 8, 0, 1, 5, 4, 2, 3] (by decide)
      (by decide), ![a, b]⟩ ⟨0, 0⟩ ⟨1, 0⟩ ↔ a ≠ b := by
  unfold IsBigon IsSide
  decide +revert

/-- Example: three strands that cross in pairs enclose a face with three sides.  The strand along
the first side can be moved across the third crossing if it is over at both ends.  The first two
crossings are not joined by a bigon. -/
theorem isTriangle_iff (a b c : Bool) :
    (IsTriangle (k := 6) ⟨3, tableArcs 6 3
      ![8, 9, 12, 13, 16, 17, 15, 10, 0, 1, 7, 14, 2, 3, 11, 6, 4, 5] (by decide) (by decide),
      ![a, b, c]⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩ ↔ a = true ∧ b = false) ∧
    ¬ IsBigon (k := 6) ⟨3, tableArcs 6 3
      ![8, 9, 12, 13, 16, 17, 15, 10, 0, 1, 7, 14, 2, 3, 11, 6, 4, 5] (by decide) (by decide),
      ![a, b, c]⟩ ⟨0, 0⟩ ⟨1, 0⟩ := by
  unfold IsTriangle IsBigon IsSide
  decide +revert

end MoveFacesSanity
end Published3.VirtualTangleDiagram
