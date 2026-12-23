/-
Tests for flyping circles and their tangles.
-/
import Canon.Lemmas.Diagram.FlypeExamples
import Canon.Published3.Diagram.FlypingCircle

/-!
# Tests for flyping circles

* The flypes of a link diagram are the flypes along its flyping circles and, for a diagram in
  several pieces, those that carry a crossing over to another piece: `isFlype_iff_exists`.
* A circle has two sides, and the two tangles together have all crossings but the one on the
  circle: `exists_otherSide`, `card_inside_add_card_inside`.  A diagram without crossings has no
  flyping circle: `isEmpty_of_numCrossings_eq_zero`.
* The circle close to a crossing, which cuts off two parallel strands: `exists_adjacent`,
  `isTangle_parallel`.
* The closed braid diagram `sixThree` of the knot `6_3` with the circle through its crossing `4`
  round the crossings `0` and `1`, which form a row of two half twists: `isTangle_twist`.  Tangles
  that it does not cut off: `not_isTangle_twist_false`, `not_isTangle_lyingTwist`.
* The diagram `threeKinks`, in which a circle crosses one edge twice: `isTangle_kink`,
  `isTangle_kinkBelow`.
* The tangle of a circle is determined up to the numbering of its crossings and their ends, and
  has the crossings on the chosen side: `IsTangle.numCrossings_eq`, `IsTangle.exists_relabelling`.
-/

namespace Published3.FlypingCircle

open Diagram Diagram.FlypeExample

variable {D D' : PD}

/-! ### Flyping circles -/

/-- One diagram is obtained from another by a flype exactly when it is a code of the result of the
flype along a flyping circle, or of a flype that carries a crossing over to another piece of the
diagram or to a component without crossings. -/
theorem isFlype_iff_exists : D.IsFlype D' ↔
    (∃ (γ : FlypingCircle D) (D₁ : PD) (e : D.Crossing ≃ D₁.Crossing),
      D.IsFlypeVia D₁ e γ.crossing γ.corner γ.first γ.second γ.inside ∧ D₁.Iso D') ∨
    ∃ (D₁ : PD) (e : D.Crossing ≃ D₁.Crossing) (c : D.Crossing) (j : ZMod 4)
      (S : Finset D.Crossing),
      ((∃ y₁ y₂ : D.Dart, D.IsFlypeAcross D₁ e c j y₁ y₂ S) ∨ D.IsFlypeAcrossLoop D₁ e c j S) ∧
        D₁.Iso D' := by
  constructor
  · rintro ⟨_, _, D₁, e, c, j, S, h, hi⟩
    by_contra hn
    have h₁ : ∀ y₁ y₂ : D.Dart, ¬ D.IsFlypeVia D₁ e c j y₁ y₂ S := fun y₁ y₂ h =>
      hn (.inl ⟨⟨c, j, y₁, y₂, S, h.1, h.2.1⟩, D₁, e, h, hi⟩)
    have h₂ : ∀ y₁ y₂ : D.Dart, ¬ D.IsFlypeAcross D₁ e c j y₁ y₂ S := fun y₁ y₂ h =>
      hn (.inr ⟨D₁, e, c, j, S, .inl ⟨y₁, y₂, h⟩, hi⟩)
    have h₃ : ¬ D.IsFlypeAcrossLoop D₁ e c j S := fun h =>
      hn (.inr ⟨D₁, e, c, j, S, .inr h, hi⟩)
    simp [h₁, h₂, h₃] at h
  · rintro (⟨γ, D₁, e, h, hi⟩ | ⟨D₁, e, c, j, S, ⟨y₁, y₂, h⟩ | h, hi⟩)
    · refine ⟨D.planar.out, D'.planar.out, D₁, e, γ.crossing, γ.corner, γ.inside, ?_, hi⟩
      first
        | exact .inl ⟨_, _, h⟩
        | exact .inl ⟨_, _, .inl h⟩
        | grind
    · refine ⟨D.planar.out, D'.planar.out, D₁, e, c, j, S, ?_, hi⟩
      first
        | exact .inr (.inl ⟨_, _, h⟩)
        | exact .inl ⟨_, _, .inr h⟩
        | grind
    · refine ⟨D.planar.out, D'.planar.out, D₁, e, c, j, S, ?_, hi⟩
      first
        | exact .inr (.inr h)
        | exact .inr h
        | grind

/-- A diagram without crossings has no flyping circle. -/
theorem isEmpty_of_numCrossings_eq_zero (h : D.numCrossings = 0) : IsEmpty (FlypingCircle D) :=
  ⟨fun γ => (Fin.cast h γ.crossing).elim0⟩

/-- The crossing of the circle lies on neither side. -/
theorem crossing_notMem_inside (γ : FlypingCircle D) : γ.crossing ∉ γ.inside :=
  γ.isFlypeTangle.1

/-- A flyping circle has two sides: the same circle with the other side chosen is a flyping
circle, whose crossings are the crossings that lie neither on the circle nor on its first side. -/
theorem exists_otherSide (γ : FlypingCircle D) : ∃ γ' : FlypingCircle D,
    γ'.crossing = γ.crossing ∧ γ'.corner = γ.corner + 2 ∧ γ'.first = D.edge γ.second ∧
      γ'.second = D.edge γ.first ∧ γ'.inside = (insert γ.crossing γ.inside)ᶜ := by
  obtain ⟨c, j, y₁, y₂, S, ⟨hne, h₁, h₂, h₃⟩, hc, hS, hy⟩ := γ
  have hside : ∀ d : D.Dart, D.flypeSide c (j + 2) (insert c S)ᶜ d = !D.flypeSide c j S d := by
    rintro ⟨x, i⟩
    have key : ∀ i j : ZMod 4, (decide (i = j + 2 + 1) || decide (i = j + 2 + 2)) =
        !(decide (i = j + 1) || decide (i = j + 2)) := by decide
    by_cases hx : x = c
    · subst hx
      simp [PD.flypeSide, hc, key]
    · simp [PD.flypeSide, hx]
  have e₁ : j + 2 + 1 = j + 3 := by ring
  have e₃ : j + 2 + 3 = j + 1 := by
    rw [add_assoc]
    exact congrArg (j + ·) (by decide)
  refine ⟨⟨c, j + 2, D.edge y₂, D.edge y₁, (insert c S)ᶜ, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
    rfl, rfl, rfl, rfl, rfl⟩
  · exact fun h => hne (by rw [← D.edge_edge y₂, ← h, D.edge_edge])
  · rw [e₁]
    exact h₃.symm
  · rw [D.edge_edge]
    exact h₂.symm
  · rw [D.edge_edge, e₃]
    exact h₁.symm
  · simp
  · intro d d₁ d₂ d₃ d₄
    rw [D.edge_edge] at d₃ d₄
    rw [hside, hside, hS d d₄ d₃ d₂ d₁]
  · simp only [hside, D.edge_edge]
    by_cases h : y₂ = D.edge y₁
    · rw [if_pos h] at hy
      have h' : D.edge y₂ = y₁ := by rw [h, D.edge_edge]
      rw [if_pos h.symm, h', ← h, hy]
    · rw [if_neg h] at hy
      have h' : D.edge y₁ ≠ y₂ := fun h' => h h'.symm
      rw [if_neg h']
      simp [hy]

/-- The crossing on the circle and the crossings on its two sides are all the crossings. -/
theorem card_inside_add_card_inside {γ γ' : FlypingCircle D}
    (h : γ'.inside = (insert γ.crossing γ.inside)ᶜ) :
    γ.inside.card + γ'.inside.card + 1 = D.numCrossings := by
  have h₁ := Finset.card_compl_add_card (insert γ.crossing γ.inside)
  rw [← h, Finset.card_insert_of_notMem γ.isFlypeTangle.1, Fintype.card_fin] at h₁
  omega

/-! ### The tangle of a flyping circle -/

/-- The tangle of a flyping circle has the crossings on the chosen side. -/
theorem IsTangle.numCrossings_eq {γ : FlypingCircle D} {T : TangleB.PD 2 2} (h : γ.IsTangle T) :
    T.numCrossings = γ.inside.card := by
  obtain ⟨e, -⟩ := h
  simpa using Fintype.card_congr e

/-- The tangle of a flyping circle is determined by the circle, up to the numbering of the crossings
and of the four ends at each crossing: any two codes of it differ by such a renumbering. -/
theorem IsTangle.exists_relabelling {γ : FlypingCircle D} {T T' : TangleB.PD 2 2}
    (h : γ.IsTangle T) (h' : γ.IsTangle T') :
    ∃ (e : T.Crossing ≃ T'.Crossing) (r : T.Crossing → ZMod 4),
      (∀ d, T'.edge (Sum.map (fun x => (e x.1, x.2 + r x.1)) id d) =
        Sum.map (fun x => (e x.1, x.2 + r x.1)) id (T.edge d)) ∧
      ∀ x, T'.isOver (e x.1, x.2 + r x.1) = T.isOver x := by
  obtain ⟨e, r, he, ho, -⟩ := h
  obtain ⟨e', r', he', ho', -⟩ := h'
  have key : ∀ x : T.Crossing × ZMod 4,
      ((e' (e'.symm (e x.1)) : D.Crossing), x.2 + (r x.1 - r' (e'.symm (e x.1))) +
        r' (e'.symm (e x.1))) = ((e x.1 : D.Crossing), x.2 + r x.1) := fun x => by
    rw [Equiv.apply_symm_apply, add_assoc, sub_add_cancel]
  have hinj : Function.Injective
      (Sum.map (fun x : T'.Crossing × ZMod 4 => ((e' x.1 : D.Crossing), x.2 + r' x.1))
        (id : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2)) := by
    refine Function.Injective.sumMap ?_ Function.injective_id
    rintro ⟨x, i⟩ ⟨y, k⟩ hxy
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hxy
    obtain rfl : x = y := e'.injective (Subtype.ext h₁)
    exact Prod.ext rfl (add_right_cancel h₂)
  have hmap : ∀ d : T.Dart, Sum.map (fun x => ((e' x.1 : D.Crossing), x.2 + r' x.1)) id
      (Sum.map (fun x => (e'.symm (e x.1), x.2 + (r x.1 - r' (e'.symm (e x.1))))) id d) =
        Sum.map (fun x => ((e x.1 : D.Crossing), x.2 + r x.1)) (id : Fin 2 ⊕ Fin 2 → _) d := by
    rintro (x | x)
    · exact congrArg Sum.inl (key x)
    · rfl
  refine ⟨e.trans e'.symm, fun x => r x - r' (e'.symm (e x)), fun d => hinj ?_, fun x => ?_⟩
  · exact (he' _).trans ((congrArg γ.arc (hmap d)).trans ((he d).symm.trans (hmap _).symm))
  · exact (ho' _).trans ((congrArg D.isOver (key x)).trans (ho x).symm)

/-- A tangle diagram is the tangle of a flyping circle when its crossings are named by the crossings
on the chosen side, without a turn of their ends, and its arcs and strands in front agree. -/
theorem isTangle_of_injective {γ : FlypingCircle D} {T : TangleB.PD 2 2}
    (f : T.Crossing → D.Crossing) (hf : f.Injective) (hS : ∀ c, c ∈ γ.inside ↔ ∃ x, f x = c)
    (he : ∀ d, Sum.map (fun x => (f x.1, x.2)) id (T.edge d) =
      γ.arc (Sum.map (fun x => (f x.1, x.2)) id d))
    (ho : ∀ x, T.isOver x = D.isOver (f x.1, x.2)) (hl : T.loops ≤ D.loops) : γ.IsTangle T := by
  refine ⟨Equiv.ofBijective (fun x => ⟨f x, (hS _).2 ⟨x, rfl⟩⟩)
    ⟨fun x y h => hf (Subtype.ext_iff.1 h), fun c => ?_⟩, fun _ => 0, fun d => ?_, fun x => ?_, hl⟩
  · obtain ⟨x, hx⟩ := (hS c).1 c.2
    exact ⟨x, Subtype.ext hx⟩
  · simp only [add_zero]
    exact he d
  · simp only [add_zero]
    exact ho x

/-! ### The circle close to a crossing -/

/-- Two strands that run side by side from left to right, without a crossing. -/
def parallel : TangleB.PD 2 2 where
  numCrossings := 0
  edge
    | .inl x => .inl x
    | .inr (.inl i) => .inr (.inl (i + 1))
    | .inr (.inr i) => .inr (.inr (i + 1))
  edge_edge := by decide
  edge_ne := by decide
  oddOver := Fin.elim0
  loops := 0

/-- Close to a crossing there is, for each of its corners, a flyping circle that crosses the two
edges at the corner right next to the crossing and has no crossing on one side. -/
theorem exists_adjacent (c : D.Crossing) (j : ZMod 4) : ∃ γ : FlypingCircle D,
    γ.crossing = c ∧ γ.corner = j ∧ γ.first = (c, j + 1) ∧ γ.second = (c, j + 2) ∧
      γ.inside = ∅ := by
  have h₁ : ∀ j : ZMod 4, j + 2 ≠ j + 1 ∧ j + 1 + 1 = j + 2 ∧ j + 2 + 1 = j + 3 := by decide
  have hside : ∀ d, D.flypeSide c j ∅ d = true ↔ d = (c, j + 1) ∨ d = (c, j + 2) := fun d => by
    simp [PD.flypeSide]
  refine ⟨⟨c, j, (c, j + 1), (c, j + 2), ∅, ⟨fun h => (h₁ j).1 (congrArg Prod.snd h), .refl _ _,
    ⟨1, ?_⟩, ⟨1, ?_⟩⟩, Finset.notMem_empty c, fun d d₁ d₂ d₃ d₄ => ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
  · rw [zpow_one]
    show D.rot (D.edge (D.edge (c, j + 1))) = _
    rw [D.edge_edge, PD.rot, (h₁ j).2.1]
  · rw [zpow_one]
    show D.rot (D.edge (D.edge (c, j + 2))) = _
    rw [D.edge_edge, PD.rot, (h₁ j).2.2]
  · refine Bool.eq_iff_iff.2 ((hside _).trans (.trans ?_ (hside d).symm))
    refine iff_of_false ?_ (not_or_intro d₁ d₂)
    rintro (h | h)
    · exact d₃ (by rw [← h, D.edge_edge])
    · exact d₄ (by rw [← h, D.edge_edge])
  · split_ifs with h
    · exact ((hside _).2 (.inr rfl)).trans ((hside _).2 (.inl rfl)).symm
    · refine ⟨(hside _).2 (.inl rfl), (hside _).2 (.inr rfl), ?_, ?_⟩ <;>
        refine Bool.eq_false_iff.2 fun h' => ((hside _).1 h').elim (fun h' => ?_) fun h' => ?_
      · exact D.edge_ne _ h'
      · exact h h'.symm
      · exact h (by rw [← h', D.edge_edge])
      · exact D.edge_ne _ h'

/-- The circle close to a crossing cuts off two parallel strands without a crossing. -/
theorem isTangle_parallel {γ : FlypingCircle D} (h₁ : γ.first = (γ.crossing, γ.corner + 1))
    (h₂ : γ.second = (γ.crossing, γ.corner + 2)) (hS : γ.inside = ∅) : γ.IsTangle parallel := by
  have hj : ∀ j : ZMod 4, j + 2 ≠ j + 1 := by decide
  refine isTangle_of_injective Fin.elim0 (fun x => x.elim0) (fun c => ?_) ?_ (fun x => x.1.elim0)
    (Nat.zero_le _)
  · exact iff_of_false (by simp [hS]) fun ⟨x, _⟩ => x.elim0
  · have hs₁ : D.flypeSide γ.crossing γ.corner γ.inside (γ.crossing, γ.corner + 1) = true := by
      simp [PD.flypeSide]
    have hs₂ : D.flypeSide γ.crossing γ.corner γ.inside (γ.crossing, γ.corner + 2) = true := by
      simp [PD.flypeSide]
    rintro (⟨x, _⟩ | i | i)
    · exact x.elim0
    · fin_cases i
      · simp [parallel, arc, arcEnd, h₁]
      · simp only [parallel, arc, arcStart]
        simp [h₁, hs₁]
    · fin_cases i
      · simp [parallel, arc, arcEnd, h₁, h₂, hj]
      · simp [parallel, arc, arcStart, h₂, hj, hs₂]

/-! ### A row of two half twists -/

/-- The circle of the diagram `sixThree` that passes through the crossing `4` and goes round the
crossings `0` and `1`. -/
def sixThreeCircle : FlypingCircle sixThree :=
  ⟨4, 0, (1, 3), (0, 0), {0, 1}, by decide, by decide⟩

/-- The circles of `sixThree` through the crossing `4`, from its corner `0`, that have the crossings
`0` and `1` on the chosen side: there is only one, and its direction gives the order of the edges.
-/
theorem first_eq_and_second_eq {γ : FlypingCircle sixThree} (hc : γ.crossing = 4)
    (hj : γ.corner = 0) (hS : γ.inside = {0, 1}) : γ.first = (1, 3) ∧ γ.second = (0, 0) := by
  obtain ⟨c, j, y₁, y₂, S, h, h'⟩ := γ
  obtain rfl : c = 4 := hc
  obtain rfl : j = 0 := hj
  obtain rfl : S = {0, 1} := hS
  revert y₁ y₂
  decide +kernel

/-- The tangle diagram of two strands twisted round each other by two half twists, one crossing
above the other, with `l` closed components beside them.  With `b` the strands through the ends `1`
and `3` are in front. -/
def twist (b : Bool) (l : ℕ) : TangleB.PD 2 2 where
  numCrossings := 2
  edge
    | .inl (0, 0) => .inr (.inr 1)
    | .inl (0, 1) => .inr (.inr 0)
    | .inl (0, 2) => .inl (1, 1)
    | .inl (0, 3) => .inl (1, 0)
    | .inl (1, 0) => .inl (0, 3)
    | .inl (1, 1) => .inl (0, 2)
    | .inl (1, 2) => .inr (.inl 0)
    | .inl (1, 3) => .inr (.inl 1)
    | .inr (.inl 0) => .inl (1, 2)
    | .inr (.inl 1) => .inl (1, 3)
    | .inr (.inr 0) => .inl (0, 1)
    | .inr (.inr 1) => .inl (0, 0)
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => b
  loops := l

/-- The row of two half twists laid on its side: one crossing beside the other. -/
def lyingTwist (b : Bool) : TangleB.PD 2 2 where
  numCrossings := 2
  edge
    | .inl (0, 0) => .inl (1, 1)
    | .inl (0, 1) => .inr (.inr 0)
    | .inl (0, 2) => .inr (.inl 0)
    | .inl (0, 3) => .inl (1, 2)
    | .inl (1, 0) => .inr (.inr 1)
    | .inl (1, 1) => .inl (0, 0)
    | .inl (1, 2) => .inl (0, 3)
    | .inl (1, 3) => .inr (.inl 1)
    | .inr (.inl 0) => .inl (0, 2)
    | .inr (.inl 1) => .inl (1, 3)
    | .inr (.inr 0) => .inl (0, 1)
    | .inr (.inr 1) => .inl (1, 0)
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => b
  loops := 0

/-- The circle of `sixThree` cuts off a row of two half twists. -/
theorem isTangle_twist : sixThreeCircle.IsTangle (twist true 0) := by decide +kernel

/-- The strands in front matter: with both crossings changed, the row of two half twists is not the
tangle of the circle. -/
theorem not_isTangle_twist_false : ¬ sixThreeCircle.IsTangle (twist false 0) := by decide +kernel

/-- The diagram `sixThree` has no closed component without crossings, and so neither has the tangle.
-/
theorem not_isTangle_twist_one : ¬ sixThreeCircle.IsTangle (twist true 1) := by decide +kernel

/-- The same row of two half twists laid on its side is not the tangle of the circle: the positions
of the four ends matter. -/
theorem not_isTangle_lyingTwist (b : Bool) : ¬ sixThreeCircle.IsTangle (lyingTwist b) := by
  revert b
  decide +kernel

/-! ### Circles that cross one edge twice -/

/-- The circle of the diagram `threeKinks` that passes through the crossing `1`, crosses twice the
edge with the ends `(0, 1)` and `(1, 0)`, and goes round the crossing `2`. -/
def threeKinksCircle : FlypingCircle threeKinks :=
  ⟨1, 0, (0, 1), (1, 0), {2}, by decide, by decide⟩

/-- The same circle with the other side chosen, on which both ends of the edge lie. -/
def threeKinksOtherCircle : FlypingCircle threeKinks :=
  ⟨1, 2, (0, 1), (1, 0), {0}, by decide, by decide⟩

/-- The tangle diagram with a kink at the end points on the left and a strand that joins the end
points on the right. -/
def kink : TangleB.PD 2 2 where
  numCrossings := 1
  edge
    | .inl (0, 0) => .inl (0, 1)
    | .inl (0, 1) => .inl (0, 0)
    | .inl (0, 2) => .inr (.inl 0)
    | .inl (0, 3) => .inr (.inr 0)
    | .inr (.inl 0) => .inl (0, 2)
    | .inr (.inl 1) => .inr (.inr 1)
    | .inr (.inr 0) => .inl (0, 3)
    | .inr (.inr 1) => .inr (.inl 1)
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => true
  loops := 0

/-- The tangle diagram with a kink on the strand between the end points at the bottom and a strand
without crossings between the end points on top. -/
def kinkBelow : TangleB.PD 2 2 where
  numCrossings := 1
  edge
    | .inl (0, 0) => .inr (.inl 0)
    | .inl (0, 1) => .inr (.inl 1)
    | .inl (0, 2) => .inl (0, 3)
    | .inl (0, 3) => .inl (0, 2)
    | .inr (.inl 0) => .inl (0, 0)
    | .inr (.inl 1) => .inl (0, 1)
    | .inr (.inr 0) => .inr (.inr 1)
    | .inr (.inr 1) => .inr (.inr 0)
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => true
  loops := 0

/-- A piece of the edge that the circle crosses twice runs through the disc, if the ends of this
edge lie outside. -/
theorem isTangle_kink : threeKinksCircle.IsTangle kink := by decide +kernel

/-- On the other side of the same circle the edge ends at the crossing of the circle and at a
crossing of the tangle. -/
theorem isTangle_kinkBelow : threeKinksOtherCircle.IsTangle kinkBelow := by decide +kernel

end Published3.FlypingCircle
