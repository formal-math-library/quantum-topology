import Canon.Published.Tangle.EmptyDiagram
import Canon.Lemmas.Khovanov.ArcAlgebra.VerticalStack
import Canon.Lemmas.Khovanov.ArcAlgebra.VerticalUnit
import Canon.Lemmas.Tangle.SmallCodes
import Canon.TemperleyLieb.Compose
import Canon.Tangle.Presents

/-!
# Tests for the empty tangle diagram

The empty diagram is the only diagram from no points to no points without crossings and circles,
and the diagram of a circle is a different one. It is the diagram of vertical strands for the
number `0` of strands, so stacking it above or below a diagram changes nothing. A tangle in space
has the empty diagram exactly when it has no components at all. The Kauffman bracket of the empty
diagram is `1`.
-/

namespace Published.Tangle

namespace EmptyDiagramSanity

open TangleB

/-- A diagram without end points is the empty diagram exactly when it has no crossings and no
circles. -/
theorem eq_emptyDiagram_iff (D : PD 0 0) :
    D = emptyDiagram ↔ D.numCrossings = 0 ∧ D.loops = 0 := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨h1, h2⟩
  obtain ⟨n, edge, _, _, ov, k, _⟩ := D
  change n = 0 at h1
  change k = 0 at h2
  subst h1 h2
  have he : edge = id := by
    funext d
    rcases d with x | x | x
    · exact x.1.elim0
    · exact x.elim0
    · exact x.elim0
  have ho : ov = fun c => c.elim0 := funext fun c => c.elim0
  subst he ho
  rfl

/-- The diagram of a circle is not empty. -/
theorem circle_ne_emptyDiagram : PD.Example.circles 1 ≠ emptyDiagram := fun h =>
  one_ne_zero ((eq_emptyDiagram_iff _).1 h).2

/-- The diagram of the Hopf link is not empty. -/
theorem hopf_ne_emptyDiagram : PD.Example.hopf ≠ emptyDiagram := fun h =>
  two_ne_zero ((eq_emptyDiagram_iff _).1 h).1

/-- The empty diagram is the diagram of `0` vertical strands, the identity of the object `0`. -/
theorem vertical_zero : KhovanovArc.vertical 0 = emptyDiagram :=
  (eq_emptyDiagram_iff _).2 ⟨rfl, rfl⟩

/-- Two diagrams with equally many crossings, circles and the same arcs and strands in front are
equal. -/
theorem eq_of_cast {a b : ℕ} {D D' : PD a b} (h : D'.numCrossings = D.numCrossings)
    (he : ∀ x : D'.Dart, (Sum.map (Prod.map (Fin.cast h) id) id (D'.edge x) : D.Dart) =
      D.edge (Sum.map (Prod.map (Fin.cast h) id) id x))
    (hl : D'.loops = D.loops) (ho : ∀ k, D'.oddOver k = D.oddOver (Fin.cast h k)) : D' = D := by
  obtain ⟨n, edge, _, _, ov, k, _⟩ := D
  obtain ⟨n', edge', _, _, ov', k', _⟩ := D'
  change n' = n at h
  change k' = k at hl
  subst h hl
  have hid : (Sum.map (Prod.map (Fin.cast rfl) id) id :
      (Fin n' × ZMod 4) ⊕ (Fin a ⊕ Fin b) → (Fin n' × ZMod 4) ⊕ (Fin a ⊕ Fin b)) = id := by
    funext x
    rcases x with x | x <;> rfl
  have h1 : edge' = edge := by
    funext x
    have := he x
    change Sum.map (Prod.map (Fin.cast rfl) id) id (edge' x) =
      edge (Sum.map (Prod.map (Fin.cast rfl) id) id x) at this
    rwa [hid] at this
  have h2 : ov' = ov := funext ho
  subst h1 h2
  rfl

/-- The empty diagram stacked above a diagram gives that diagram back. -/
theorem emptyDiagram_stack {a : ℕ} (D : PD a 0) : emptyDiagram.stack D = D := by
  rw [← vertical_zero]
  obtain ⟨h1, h2, h3⟩ := KhovanovArc.vertical_stack (m := 0) D
  exact eq_of_cast (Nat.zero_add _) h1 h2 h3

/-- The empty diagram stacked below a diagram gives that diagram back. -/
theorem stack_emptyDiagram {b : ℕ} (D : PD 0 b) : D.stack emptyDiagram = D := by
  rw [← vertical_zero]
  obtain ⟨h1, h2, h3⟩ := KhovanovArc.stack_vertical (n := 0) D
  exact eq_of_cast (Nat.add_zero _) h1 h2 h3

/-- The Kauffman bracket of the empty diagram is `1`, the identity diagram on no strands. -/
theorem bracket_emptyDiagram :
    emptyDiagram.bracket = Finsupp.single (TemperleyLiebB.Diagram.id 0) 1 := by
  have h (s : emptyDiagram.State) :
      emptyDiagram.partner s = (TemperleyLiebB.Diagram.id 0).1 := by
    funext x
    rcases x with x | x <;> exact x.elim0
  have hs (s : emptyDiagram.State) : TemperleyLiebB.IsDiagram (emptyDiagram.partner s) :=
    h s ▸ (TemperleyLiebB.Diagram.id 0).2
  have hd (s : emptyDiagram.State) : emptyDiagram.pairing s (hs s) = TemperleyLiebB.Diagram.id 0 :=
    Subtype.ext (h s)
  have hn (s : emptyDiagram.State) : emptyDiagram.numCircles s = 0 := rfl
  have hc (s : emptyDiagram.State) : (Finset.univ.filter fun c => s c = true).card = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => c.elim0)
  unfold PD.bracket
  rw [Finset.sum_eq_single (fun c => Fin.elim0 c : emptyDiagram.State)]
  · rw [dif_pos (hs _), hd, hn, hc, pow_zero, pow_zero, mul_one]
  · exact fun s _ hne => absurd (funext fun c => c.elim0) hne
  · exact fun hne => absurd (Finset.mem_univ _) hne

/-- A tangle in space has the empty diagram exactly when it has no arcs and no circles. -/
theorem presents_emptyDiagram_iff (o : emptyDiagram.Orientation) {k l : ℕ} (T : TangleB k l) :
    emptyDiagram.Presents o T ↔ k = 0 ∧ l = 0 := by
  constructor
  · rintro ⟨-, comp, par, -, -, -, -, -, hc, -, -, hb, -, -, ht, -, hl⟩
    have h1 : T.crossings = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨c, -, -⟩ := hc.surjOn hx
      exact c.elim0
    constructor
    · by_contra hk
      obtain h | h := (T.arc_zero_mem ⟨0, Nat.pos_of_ne_zero hk⟩).2.2.2
      · exact (hb (⟨0, Nat.pos_of_ne_zero hk⟩, false) h).choose.elim0
      · exact (ht (⟨0, Nat.pos_of_ne_zero hk⟩, false) h).choose.elim0
    · rw [h1] at hl
      have h2 : Nat.card {j : Fin l // ∀ t, proj (T.circle j t) ∉ (∅ : Set (ℝ × ℝ))} = l := by
        rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun j t => Set.notMem_empty _), Nat.card_fin]
      exact (hl.trans h2).symm
  · rintro ⟨rfl, rfl⟩
    have hcar : T.carrier = ∅ := by
      simp [carrier]
    have hjet : T.jets = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun j hj => ?_
      rcases hj with ⟨i, -⟩ | ⟨i, -⟩ <;> exact i.elim0
    have hcr : T.crossings = ∅ := by
      simp [crossings, hcar]
    refine ⟨⟨by simp [hjet], by simp [hjet], by simp [hcar]⟩, Sum.elim (fun x => x.1.elim0)
      (Sum.elim Fin.elim0 Fin.elim0), fun _ => 0, fun x => x.1.elim0,
      fun _ => ⟨le_rfl, zero_le_one⟩, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, ?_,
      fun i => i.elim0, fun i => i.elim0, fun e => e.1.elim0, fun i => i.elim0, fun i => i.elim0,
      fun e => e.1.elim0, ?_, ?_⟩
    · rw [hcr]
      exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun x hx => absurd hx (Set.notMem_empty x)⟩
    · rintro (x | i | i)
      · exact x.1.elim0
      · exact i.elim0
      · exact i.elim0
    · rw [Nat.card_of_isEmpty]
      rfl

end EmptyDiagramSanity

end Published.Tangle
