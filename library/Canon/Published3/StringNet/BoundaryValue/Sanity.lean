/-
Tests for boundary values of coloured graphs.
-/
import Canon.Published3.StringNet.BoundaryValue
import Mathlib.Analysis.Complex.Circle
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for boundary values of coloured graphs

* Different points with a colour each form one boundary value; for instance two points of the
  circle.
* There are `m ^ n` boundary values with `n` given points and `m` colours.
* A surface without boundary has the trivial boundary value alone.
-/

namespace Published3.BoundaryValueSanity

variable {S C : Type*}

/-- Boundary values with the same points are equal when every point has the same colour. -/
theorem eq_of_colour {V W : BoundaryValue S C} (h : V.points = W.points)
    (hc : ∀ b (hb : b ∈ V.points), V.colour ⟨b, hb⟩ = W.colour ⟨b, h ▸ hb⟩) : V = W := by
  obtain ⟨B, c⟩ := V
  obtain ⟨B', c'⟩ := W
  obtain rfl : B = B' := h
  rw [BoundaryValue.mk.injEq]
  exact ⟨rfl, heq_of_eq (funext fun b => hc b b.2)⟩

/-- **Example.**  Different points `p i` with the colours `X i` form exactly one boundary value. -/
theorem existsUnique_family {ι : Type*} [Fintype ι] {p : ι → S} (hp : Function.Injective p)
    (X : ι → C) : ∃! V : BoundaryValue S C, (∀ b, b ∈ V.points ↔ ∃ i, p i = b) ∧
      ∀ i (h : p i ∈ V.points), V.colour ⟨p i, h⟩ = X i := by
  classical
  refine ⟨⟨Finset.univ.map ⟨p, hp⟩, fun b => X (Finset.mem_map.1 b.2).choose⟩, ⟨by simp, ?_⟩, ?_⟩
  · intro i h
    exact congrArg X (hp (Finset.mem_map.1 h).choose_spec.2)
  · rintro W ⟨hW, hc⟩
    refine eq_of_colour (Finset.ext fun b => by simp [hW]) fun b hb => ?_
    obtain ⟨i, rfl⟩ := (hW b).1 hb
    rw [hc]
    exact congrArg X (hp (Finset.mem_map.1 (Finset.mem_map_of_mem ⟨p, hp⟩
      (Finset.mem_univ i))).choose_spec.2).symm

/-- **Example.**  The points `1` and `-1` of the circle with the colours `X` and `Y`. -/
theorem exists_circle (X Y : C) : ∃ V : BoundaryValue Circle C, V.points.card = 2 ∧
    ∀ b : V.points, ((b : Circle) = 1 → V.colour b = X) ∧ ((b : Circle) = -1 → V.colour b = Y) := by
  classical
  have h : (-1 : Circle) ≠ 1 := fun h => by
    have := congrArg (fun z : Circle => (z : ℂ).re) h
    norm_num at this
  exact ⟨⟨{1, -1}, fun b => if (b : Circle) = 1 then X else Y⟩, Finset.card_pair h.symm,
    fun b => ⟨fun hb => if_pos hb, fun hb => if_neg (hb.trans_ne h)⟩⟩

/-- **Value.**  With `n` given points and `m` colours there are `m ^ n` boundary values. -/
theorem card_boundaryValue (B : Finset S) :
    Nat.card {V : BoundaryValue S C // V.points = B} = Nat.card C ^ B.card := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_fun]
  refine Nat.card_congr ⟨fun V b => V.1.colour ⟨b, V.2.symm ▸ b.2⟩, fun c => ⟨⟨B, c⟩, rfl⟩, ?_, ?_⟩
  · rintro ⟨V, rfl⟩
    rfl
  · intro c
    rfl

/-- **Property.**  On a surface without boundary there is the trivial boundary value alone. -/
theorem existsUnique_of_isEmpty [IsEmpty S] : ∃! V : BoundaryValue S C, V.points = ∅ :=
  ⟨⟨∅, fun b => isEmptyElim (b : S)⟩, rfl, fun _ h => eq_of_colour h fun b => isEmptyElim b⟩

end Published3.BoundaryValueSanity
