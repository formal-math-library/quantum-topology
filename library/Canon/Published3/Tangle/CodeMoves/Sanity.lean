/-
Tests for the Reidemeister moves on codes of tangle diagrams.
-/
import Canon.Published3.Tangle.CodeMoves
import Canon.Lemmas.Links3.Tangle.CodeMoves
import Canon.Lemmas.Links3.Tangle.OrientedExamples
import Canon.Diagram.ReidemeisterEquivalence
import Canon.Diagram.TriangleMove
import Mathlib.Tactic

/-!
# Tests for the Reidemeister moves on codes of tangle diagrams

The moves are performed on small diagrams: a curl, two strands of which one is pushed over the
other, and the braid relation.  Every move keeps the directions at the end points and changes the
numbers of crossings and the writhe as it should; a full twist and three strands that do not lie in
layers allow no move.  On diagrams without end points the moves are those of link diagrams.
-/

namespace Published3

namespace TangleCode

namespace Checks

open TangleB TangleB.PD.Example

variable {a b : ℕ}

/-! ### Signs of crossings -/

/-- The sign of a crossing can be read off at any of its four ends. -/
theorem isPositive_eq (X : OrientedCode a b) (x : X.1.Crossing × ZMod 4) :
    isPositive X x.1 =
      ((X.2.out (.inl x) == X.2.out (.inl (next x))) != X.1.isOver (next x)) := by
  have key : ∀ f : ZMod 4 → Bool, (∀ i, f (i + 2) = !f i) → ∀ (s : ZMod 4) (ov : Bool),
      ((f 0 == f 1) != ov) =
        ((f s == f (s + 1)) != (decide (s + 1 = 1 ∨ s + 1 = 3) == ov)) := by decide
  exact key (fun i => X.2.out (.inl (x.1, i))) (fun i => X.2.out_opp (x.1, i)) x.2 (X.1.oddOver x.1)

/-- The writhe of an oriented diagram: the number of positive crossings minus the number of negative
ones. -/
def writhe (X : OrientedCode a b) : ℤ := ∑ c, if isPositive X c then 1 else -1

/-- A correspondence of crossings that keeps the strands in front and the directions keeps the
signs. -/
theorem isPositive_carry {X Y : OrientedCode a b} {f : X.1.Crossing → Y.1.Crossing}
    {r : X.1.Crossing → ZMod 4} (ho : ∀ u, Y.1.isOver (f u.1, u.2 + r u.1) = X.1.isOver u)
    (hd : ∀ d, Y.2.out (carry f r d) = X.2.out d) (c : X.1.Crossing) :
    isPositive Y (f c) = isPositive X c := by
  have h0 := hd (.inl (c, 0))
  have h1 := hd (.inl (c, 1))
  have h2 := ho (c, 1)
  have h3 : next (f c, 0 + r c) = (f c, 1 + r c) := Prod.ext rfl (by simp only [next]; ring)
  rw [isPositive_eq Y (f c, 0 + r c), isPositive_eq X (c, 0), h3]
  exact congrArg₂ (fun p q => p != q) (congrArg₂ (fun p q => p == q) h0 h1) h2

/-- When crossings are erased, the writhe loses their signs. -/
theorem writhe_of_erases {X Y : OrientedCode a b} {cs : List Y.1.Crossing} (hcs : cs.Nodup)
    (h : Erases Y cs X) :
    writhe Y = writhe X + (cs.map fun c => if isPositive Y c then 1 else -1).sum := by
  obtain ⟨-, f, r, hf, hc, -, ho, hd⟩ := h
  have hu : (Finset.univ : Finset Y.1.Crossing) = Finset.univ.map ⟨f, hf⟩ ∪ cs.toFinset := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
      true_and, List.mem_toFinset, true_iff]
    by_cases h : c ∈ cs
    · exact Or.inr h
    · rw [hc] at h
      push Not at h
      exact Or.inl h
  have hdis : Disjoint (Finset.univ.map ⟨f, hf⟩) cs.toFinset := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at h1
    obtain ⟨k, hk⟩ := h1
    exact (hc c).1 (List.mem_toFinset.1 h2) k hk
  rw [writhe, hu, Finset.sum_union hdis, Finset.sum_map, writhe, List.sum_toFinset _ hcs]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by
    rw [Function.Embedding.coeFn_mk, isPositive_carry ho hd]

/-- The first move adds a crossing of the sign that its form tells. -/
theorem writhe_curl {X Y : OrientedCode a b} {ccw firstOver : Bool}
    (h : IsOrientedMove (.inl (ccw, firstOver)) X Y) :
    writhe Y = writhe X + if ccw = firstOver then -1 else 1 := by
  obtain ⟨x, hx, hout, hover, he⟩ := h
  rw [writhe_of_erases (List.nodup_singleton _) he]
  have h1 : Y.2.out (.inl (next x)) = !ccw := by rw [← hx, Y.2.out_edge, hout]
  have h2 : Y.1.isOver (next x) = !Y.1.isOver x := by
    have key : ∀ (i : ZMod 4) (v : Bool),
        (decide (i + 1 = 1 ∨ i + 1 = 3) == v) = !(decide (i = 1 ∨ i = 3) == v) := by decide
    exact key x.2 _
  have h3 : isPositive Y x.1 = (ccw != firstOver) := by
    rw [isPositive_eq Y x, hout, h1, h2]
    revert hover
    cases ccw <;> simp [h2]
  rw [List.map_singleton, List.sum_singleton, h3]
  cases ccw <;> cases firstOver <;> simp

/-- At neighbouring ends of a crossing the strands are different, and one of them is in front. -/
theorem isOver_next (D : PD a b) (x : D.Crossing × ZMod 4) : D.isOver (next x) = !D.isOver x := by
  have key : ∀ (i : ZMod 4) (v : Bool),
      (decide (i + 1 = 1 ∨ i + 1 = 3) == v) = !(decide (i = 1 ∨ i = 3) == v) := by decide
  exact key x.2 _

/-- The second move adds a positive and a negative crossing. -/
theorem writhe_bigon {X Y : OrientedCode a b} {parallel firstPositive : Bool}
    (h : IsOrientedMove (.inr (.inl (parallel, firstPositive))) X Y) : writhe Y = writhe X := by
  obtain ⟨x, y, hxy, h1, h2, hx, hy, -, -, he⟩ := h
  have hxn : Y.2.out (.inl (next x)) = !Y.2.out (.inl y) := by rw [← h1, Y.2.out_edge, Bool.not_not]
  have hyn : Y.2.out (.inl (next y)) = !Y.2.out (.inl x) := by rw [← h2, Y.2.out_edge, Bool.not_not]
  have h3 : isPositive Y y.1 = !isPositive Y x.1 := by
    rw [isPositive_eq Y x, isPositive_eq Y y, isOver_next, isOver_next, hx, hy, hxn, hyn]
    cases Y.2.out (.inl x) <;> cases Y.2.out (.inl y) <;> rfl
  rw [writhe_of_erases (List.nodup_cons.2 ⟨fun h => hxy (List.mem_singleton.1 h).symm,
    List.nodup_singleton _⟩) he]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h3]
  cases isPositive Y x.1 <;> simp

/-- The third move keeps the crossings and their signs. -/
theorem writhe_triangle {X Y : OrientedCode a b} {tm tb mb : Bool}
    (h : IsOrientedMove (.inr (.inr (tm, tb, mb))) X Y) : writhe Y = writhe X := by
  obtain ⟨x, y, z, e, r, Ψ, ⟨-, -, -, -, -, -, -, ho, -⟩, hd, -⟩ := h
  exact (Fintype.sum_equiv e _ _ fun c => by rw [isPositive_carry ho hd]).symm

/-- Erasing crossings leaves the others. -/
theorem numCrossings_of_erases {X Y : OrientedCode a b} {cs : List Y.1.Crossing} (hcs : cs.Nodup)
    (h : Erases Y cs X) : Y.1.numCrossings = X.1.numCrossings + cs.length := by
  obtain ⟨-, f, r, hf, hc, -⟩ := h
  have h1 : (Finset.univ.image f)ᶜ = cs.toFinset := by
    ext c
    simp [hc]
  have h2 := Finset.card_compl_add_card (Finset.univ.image f)
  rw [h1, List.toFinset_card_of_nodup hcs, Finset.card_image_of_injective _ hf, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin] at h2
  omega

/-- The first move adds one crossing, the second move two, and the third move none. -/
theorem numCrossings_of_isOrientedMove {X Y : OrientedCode a b}
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} (h : IsOrientedMove τ X Y) :
    Y.1.numCrossings =
      X.1.numCrossings + Sum.elim (fun _ => 1) (Sum.elim (fun _ => 2) fun _ => 0) τ := by
  rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩
  · obtain ⟨x, -, -, -, he⟩ := h
    exact numCrossings_of_erases (List.nodup_singleton _) he
  · obtain ⟨x, y, hxy, -, -, -, -, -, -, he⟩ := h
    exact numCrossings_of_erases (List.nodup_cons.2 ⟨fun h => hxy (List.mem_singleton.1 h).symm,
      List.nodup_singleton _⟩) he
  · obtain ⟨x, y, z, e, r, Ψ, -⟩ := h
    simpa using (Fintype.card_congr e).symm

/-! ### Examples -/

/-- Removing all crossings of a diagram leaves vertical strands when the arcs, pulled straight, join
the end points that lie above each other. -/
theorem erases_strandsUp {n : ℕ} {Y : OrientedCode n n} {cs : List Y.1.Crossing}
    (hcs : ∀ c, c ∈ cs) (hl : (straighten Y.1 cs).2 = 0)
    (he : ∀ p, (straighten Y.1 cs).1 (.inr p) = .inr p.swap)
    (hd : ∀ p, Y.2.out (.inr p) = p.isLeft) : Erases Y cs (strandsUp n) := by
  refine ⟨hl.symm, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0,
    fun c => ⟨fun _ k => k.elim0, fun _ => hcs c⟩, ?_, fun u => u.1.elim0, ?_⟩
  · rintro (x | p)
    exacts [x.1.elim0, he p]
  · rintro (x | p | p)
    exacts [x.1.elim0, hd _, hd _]

/-- A diagram without closed components without crossings has none of either direction. -/
theorem loopsAmong_of_loops_eq_zero {X Y : OrientedCode a b} (h : Y.1.loops = 0) :
    LoopsAmong Y X := by
  intro s
  rw [Finset.card_eq_zero.2]
  · exact Nat.zero_le _
  · rw [Finset.filter_eq_empty_iff]
    exact fun i => (Fin.cast h i).elim0

/-- A strand directed upwards with a curl on its right, whose loop is run through clockwise, differs
from the straight strand by a first move. -/
theorem isOrientedReidemeisterMove_curl (ov : Bool) :
    IsOrientedReidemeisterMove (.inl (false, ov)) (strandsUp 1) ⟨curl ov, curlUp ov⟩ := by
  refine Or.inl ⟨⟨((0 : Fin 1), 0), rfl, rfl, ?_, erases_strandsUp ?_ ?_ ?_ ?_⟩,
    loopsAmong_of_loops_eq_zero rfl⟩ <;> revert ov <;> decide

/-- Two strands of which the left one is pushed over the right one differ from two straight strands
by a second move. -/
theorem isOrientedReidemeisterMove_bigon :
    IsOrientedReidemeisterMove (.inr (.inl (true, true))) (strandsUp 2) ⟨bigon, bigonUp⟩ := by
  refine Or.inl ⟨⟨((0 : Fin 2), 1), ((1 : Fin 2), 3), by decide, rfl, rfl, by decide, by decide,
    rfl, by decide, erases_strandsUp ?_ ?_ ?_ ?_⟩, loopsAmong_of_loops_eq_zero rfl⟩ <;> decide

/-- The third move at the triangle of the first braid diagram gives the second one.  On the strand
from the left bottom end point, for instance, the crossing `1` now comes before the crossing `0`. -/
theorem isTriplePointMoveAt_braid :
    IsTriplePointMoveAt (leftBraid fun _ => true).1 (rightBraid fun _ => true).1 ((0 : Fin 3), 1)
      ((2 : Fin 3), 3) ((1 : Fin 3), 2) (Equiv.refl (Fin 3)) (fun _ => 0) braidEnds :=
  ⟨by decide, by decide, by decide, rfl, rfl, rfl, by decide, by decide, by decide, by decide, rfl⟩

/-- The relation of the braid group for two neighbouring generators is a third move: it carries one
strand across the crossing of the other two. -/
theorem isOrientedReidemeisterMove_braid :
    IsOrientedReidemeisterMove (.inr (.inr (true, true, true))) (leftBraid fun _ => true)
      (rightBraid fun _ => true) :=
  Or.inl ⟨⟨_, _, _, _, _, _, isTriplePointMoveAt_braid, by decide, by decide, by decide, by decide,
    by decide, by decide⟩, loopsAmong_of_loops_eq_zero rfl⟩

/-- Three strands that do not lie in layers, each of them passing over the next: no third move can
be performed on this diagram. -/
theorem not_isTriplePointMoveAt (D' : PD 3 3) (x y z : Fin 3 × ZMod 4) (e) (r) (Ψ) :
    ¬ IsTriplePointMoveAt (leftBraid ![true, false, true]).1 D' x y z e r Ψ := by
  rintro ⟨-, -, -, h1, h2, h3, h4, -⟩
  let ov (x : Fin 3 × ZMod 4) : Bool :=
    decide (x.2 = 1 ∨ x.2 = 3) == (![true, false, true] : Fin 3 → Bool) x.1
  have key : ∀ x y : Fin 3 × ZMod 4, braid.edge (.inl (next x)) = .inl y → ∀ z : Fin 3 × ZMod 4,
      braid.edge (.inl (next y)) = .inl z → braid.edge (.inl (next z)) = .inl x →
        ov x = ov y ∧ ov y = ov z := by
    decide
  exact h4 (key x y h1 z h2 h3)

/-- A full twist is not undone by a Reidemeister move: no strand lies on top at both crossings. -/
theorem not_isOrientedReidemeisterMove_fullTwist (τ) :
    ¬ IsOrientedReidemeisterMove τ (strandsUp 2) fullTwist := by
  have hw : writhe fullTwist = 2 := by decide
  have hw' : writhe (strandsUp 2) = 0 := by decide
  have h2 : (strandsUp 2).1.numCrossings = 0 := rfl
  have h3 : fullTwist.1.numCrossings = 2 := rfl
  rintro (⟨h, -⟩ | ⟨h, -⟩)
  · have h1 := numCrossings_of_isOrientedMove h
    rw [h2, h3] at h1
    rcases τ with τ | τ | τ
    · exact absurd h1 (by simp)
    · have := writhe_bigon h
      omega
    · exact absurd h1 (by simp)
  · have h1 := numCrossings_of_isOrientedMove h
    omega

/-- A first move makes a figure eight of a circle, whatever the direction of the circle. -/
theorem isOrientedReidemeisterMove_figureEight (ccw : Bool) :
    IsOrientedReidemeisterMove (.inl (true, false)) (circle ccw) figureEight := by
  refine Or.inl ⟨⟨((0 : Fin 1), 0), rfl, rfl, by decide, rfl, fun c => c.elim0, fun c => c.elim0,
    fun c => c.elim0, fun c => ⟨fun _ k => k.elim0, fun _ => ?_⟩, fun d => isEmptyElim d,
    fun u => u.1.elim0, fun d => isEmptyElim d⟩, loopsAmong_of_loops_eq_zero rfl⟩
  exact List.mem_singleton.2 (Subsingleton.elim (α := Fin 1) _ _)

/-! ### Steps -/

/-- A renumbering of the crossings and of their ends can be undone. -/
theorem carry_symm {n m : ℕ} (e : Fin n ≃ Fin m) (r : Fin n → ZMod 4) :
    (∀ d : (Fin m × ZMod 4) ⊕ (Fin a ⊕ Fin b),
      carry e r (carry e.symm (fun k => -r (e.symm k)) d) = d) ∧
      ∀ d : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b),
        carry e.symm (fun k => -r (e.symm k)) (carry e r d) = d := by
  refine ⟨?_, ?_⟩ <;> rintro (⟨k, i⟩ | p)
  · exact congrArg Sum.inl (Prod.ext (e.apply_symm_apply k) (neg_add_cancel_right i _))
  · rfl
  · refine congrArg Sum.inl (Prod.ext (e.symm_apply_apply k) ?_)
    show i + r k + -r (e.symm (e k)) = i
    rw [e.symm_apply_apply, add_neg_cancel_right]
  · rfl

/-- Undoing a renumbering that takes one oriented diagram to another. -/
theorem carry_symm_of_carry {X Y : OrientedCode a b} {e : X.1.Crossing ≃ Y.1.Crossing}
    {r : X.1.Crossing → ZMod 4} (he : ∀ d, Y.1.edge (carry e r d) = carry e r (X.1.edge d))
    (ho : ∀ u, Y.1.isOver (e u.1, u.2 + r u.1) = X.1.isOver u)
    (hd : ∀ d, Y.2.out (carry e r d) = X.2.out d) :
    (∀ d, X.1.edge (carry e.symm (fun k => -r (e.symm k)) d) =
      carry e.symm (fun k => -r (e.symm k)) (Y.1.edge d)) ∧
      (∀ u, X.1.isOver (e.symm u.1, u.2 + -r (e.symm u.1)) = Y.1.isOver u) ∧
      ∀ d, X.2.out (carry e.symm (fun k => -r (e.symm k)) d) = Y.2.out d := by
  obtain ⟨h1, h2⟩ := carry_symm (a := a) (b := b) e r
  refine ⟨fun d => ?_, fun u => ?_, fun d => ?_⟩
  · have h := he (carry e.symm (fun k => -r (e.symm k)) d)
    rw [h1] at h
    rw [h, h2]
  · rw [← ho]
    exact congrArg Y.1.isOver
      (Prod.ext (e.apply_symm_apply u.1) (neg_add_cancel_right u.2 (r (e.symm u.1))))
  · rw [← hd, h1]

/-- Two oriented diagrams are records of one diagram when a renumbering of the crossings and of
their ends takes one to the other. -/
theorem erases_nil_iff {X Y : OrientedCode a b} : Erases X [] Y ↔ Y.1.loops = X.1.loops ∧
    ∃ (e : X.1.Crossing ≃ Y.1.Crossing) (r : X.1.Crossing → ZMod 4),
      (∀ d, Y.1.edge (carry e r d) = carry e r (X.1.edge d)) ∧
      (∀ u, Y.1.isOver (e u.1, u.2 + r u.1) = X.1.isOver u) ∧
      ∀ d, Y.2.out (carry e r d) = X.2.out d := by
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨f, r, hf, hc, he, ho, hd⟩
    have hs : Function.Surjective f := fun c => by
      have := (hc c).not.1 List.not_mem_nil
      push Not at this
      exact this
    exact ⟨_, _, carry_symm_of_carry (e := Equiv.ofBijective f ⟨hf, hs⟩) he ho hd⟩
  · rintro ⟨e, r, he, ho, hd⟩
    exact ⟨e.symm, _, e.symm.injective, fun c => ⟨fun h => absurd h List.not_mem_nil,
      fun h => absurd (e.symm_apply_apply c) (h (e c))⟩, carry_symm_of_carry he ho hd⟩

/-- Being records of one diagram is a symmetric relation. -/
theorem erases_nil_symm {X Y : OrientedCode a b} (h : Erases X [] Y) : Erases Y [] X := by
  obtain ⟨hl, e, r, he, ho, hd⟩ := erases_nil_iff.1 h
  exact erases_nil_iff.2 ⟨hl.symm, _, _, carry_symm_of_carry he ho hd⟩

/-- The closed components without crossings of either direction are as many in both diagrams if
their total number is the same and those of one diagram are among those of the other. -/
theorem loopsAmong_symm {X Y : OrientedCode a b} (hl : Y.1.loops = X.1.loops)
    (h : LoopsAmong X Y) : LoopsAmong Y X := by
  have hsum : ∀ Z : OrientedCode a b, (Finset.univ.filter fun i => Z.2.loopDir i = true).card +
      (Finset.univ.filter fun i => Z.2.loopDir i = false).card = Z.1.loops := fun Z => by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => Z.2.loopDir i = true)
    simpa using this
  have h1 := h true
  have h2 := h false
  have h3 := hsum X
  have h4 := hsum Y
  intro s
  cases s <;> omega

/-- Every diagram is one step away from itself. -/
theorem isStep_refl (X : OrientedCode a b) : IsStep X X := by
  have h : ∀ d : X.1.Dart, carry (Equiv.refl X.1.Crossing) (fun _ => 0) d = d := by
    rintro (⟨c, i⟩ | p)
    · exact congrArg Sum.inl (Prod.ext rfl (add_zero i))
    · rfl
  exact Or.inl ⟨erases_nil_iff.2 ⟨rfl, Equiv.refl _, fun _ => 0, fun d => by rw [h, h],
    fun u => congrArg X.1.isOver (Prod.ext rfl (add_zero u.2)), fun d => by rw [h]⟩,
    fun _ => le_rfl⟩

/-- Steps can be taken in both directions. -/
theorem isStep_symm {X Y : OrientedCode a b} (h : IsStep X Y) : IsStep Y X := by
  rcases h with ⟨h, hl⟩ | ⟨τ, h⟩
  · exact Or.inl ⟨erases_nil_symm h, loopsAmong_symm h.1 hl⟩
  · exact Or.inr ⟨τ, h.symm⟩

/-- A step keeps the directions of the strands at the end points of the tangle. -/
theorem out_endPoint_of_isStep {X Y : OrientedCode a b} (h : IsStep X Y) (p : Fin a ⊕ Fin b) :
    Y.2.out (.inr p) = X.2.out (.inr p) := by
  have key : ∀ {X Y : OrientedCode a b} {τ}, IsOrientedMove τ X Y →
      Y.2.out (.inr p) = X.2.out (.inr p) := by
    rintro X Y (τ | τ | τ) h
    · obtain ⟨x, -, -, -, -, f, r, -, -, -, -, hd⟩ := h
      exact hd (.inr p)
    · obtain ⟨x, y, -, -, -, -, -, -, -, -, f, r, -, -, -, -, hd⟩ := h
      exact hd (.inr p)
    · obtain ⟨x, y, z, e, r, Ψ, -, hd, -⟩ := h
      exact hd (.inr p)
  rcases h with ⟨⟨-, f, r, -, -, -, -, hd⟩, -⟩ | ⟨τ, ⟨h, -⟩ | ⟨h, -⟩⟩
  · exact (hd (.inr p)).symm
  · exact key h
  · exact (key h).symm

/-! ### Codes without end points -/

/-- On codes without end points, the third move at a given triangle is that of link diagram codes.
-/
theorem isTriplePointMoveAt_ofLinkCode {D D' : Diagram.PD} {x y z : D.Dart}
    {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4} {Ψ : D.Dart → D'.Dart} :
    IsTriplePointMoveAt (PD.ofLinkCode D) (PD.ofLinkCode D') x y z e r (Sum.map Ψ id) ↔
      D.IsOmega3At D' x y z e r Ψ := by
  have hD := isOver_ofLinkCode D
  have hD' := isOver_ofLinkCode D'
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Sum.inl_injective.eq_iff
    (and_congr Sum.inl_injective.eq_iff (and_congr Sum.inl_injective.eq_iff (and_congr ?_
    (and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl)))))))))
  · rw [hD, hD, hD]
  · exact forall_congr' fun u => by rw [hD, hD']
  · refine ⟨fun h u => Sum.inl_injective (h (.inl u)), fun h => ?_⟩
    rintro (u | p)
    exacts [congrArg Sum.inl (h u), isEmptyElim p]
  · refine ⟨fun h u => Sum.inl_injective (h (.inl u)), fun h => ?_⟩
    rintro (u | p)
    exacts [congrArg Sum.inl (h u), isEmptyElim p]

/-- On codes without end points, the oriented moves are those of link diagram codes. -/
theorem isOrientedReidemeisterMove_link (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)
    (X Y : Σ D : Diagram.PD, D.Orientation) :
    IsOrientedReidemeisterMove τ (ofLink X) (ofLink Y) ↔
      Diagram.PD.IsOrientedReidemeisterMove τ X Y :=
  isOrientedReidemeisterMove_ofLink τ X Y

/-- A step between codes without end points is a renumbering or a Reidemeister move of link diagram
codes. -/
theorem isStep_link {X Y : Σ D : Diagram.PD, D.Orientation} (h : IsStep (ofLink X) (ofLink Y)) :
    Diagram.PD.OrientedReidemeisterEquivalent Set.univ X Y := by
  refine Relation.ReflTransGen.single ?_
  rcases h with ⟨h, -⟩ | ⟨τ, h⟩
  · obtain ⟨hl, e, r, he, ho, hd⟩ := erases_nil_iff.1 h
    exact Or.inl ⟨hl.symm, e, r, fun c i => Sum.inl_injective (he (.inl (c, i))), fun c i =>
      (isOver_ofLinkCode Y.1 _).symm.trans ((ho (c, i)).trans (isOver_ofLinkCode X.1 (c, i))),
      fun c i => hd (.inl (c, i))⟩
  · exact Or.inr ⟨τ, Set.mem_univ τ, (isOrientedReidemeisterMove_ofLink τ X Y).1 h⟩

end Checks

end TangleCode

end Published3
