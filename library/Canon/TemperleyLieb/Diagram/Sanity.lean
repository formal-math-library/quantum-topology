import Canon.TemperleyLieb.Diagram
import Canon.Lemmas.Combinatorics.NoncrossingMatching
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Tests for Temperley–Lieb diagrams and their stacking

Examples: the identity diagram on any number of strands, the generators `u₁`, `u₂` on three
strands, cup and cap.  Non-examples: a crossing, a pairing with a fixed point, a map that is not an
involution.  Values: the number of diagrams (a Catalan number), and the products of generators
with their closed loops, also between strips of different widths.

The laws of stacking are proved for all numbers of points, from the definition alone:
* `isDiagram_stack`: the stack of two diagrams is a diagram;
* `stack_idPartner_left`, `stack_idPartner_right`: the identity diagram is a unit on both sides;
* `stack_assoc`: stacking is associative, and the numbers of closed loops add up;
* `stack_flipPartner`: reflection in a horizontal line reverses stacking;
* `colMatrix_mul`, `card_colourings_stack`: the pairing and the number of loops of a stack are
  read off from the colourings of the points that are constant on arcs, which is what the laws
  are derived from.
* `exists_diagram_cupCapPartner_eq`, `stack_cupCapPartner_of_arc`, `stack_cupCapPartner_self`: on
  any number of strands the generators are diagrams, a diagram with an arc joining the top points
  `i` and `i + 1` absorbs the generator `u_i` at the price of one closed loop, and
  `u_i u_i = β u_i`.
-/

namespace TemperleyLiebB.Sanity

/-! ### Pairings used in the tests -/

/-- The pairing that joins the bottom points `a` and `b`, the top points `a` and `b`, and every
other bottom point to the top point above it.  For neighbours `a`, `b` this is a generator of the
Temperley–Lieb algebra. -/
def cupCap {n : ℕ} (a b : Fin n) : Fin n ⊕ Fin n → Fin n ⊕ Fin n :=
  Sum.elim (fun x => if x = a then Sum.inl b else if x = b then Sum.inl a else Sum.inr x)
    (fun x => if x = a then Sum.inr b else if x = b then Sum.inr a else Sum.inl x)

/-- The pairing of the first generator on three strands. -/
def gen₁ : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 :=
  cupCap 0 1

/-- The pairing of the second generator on three strands. -/
def gen₂ : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 :=
  cupCap 1 2

/-- The pairing of two strands that cross: each bottom point is joined to the other top point. -/
def crossing : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 :=
  Sum.elim (fun x => Sum.inr x.rev) (fun x => Sum.inl x.rev)

/-- The pairing of two points on the top edge with each other, and no bottom points: a cup. -/
def cup : Fin 0 ⊕ Fin 2 → Fin 0 ⊕ Fin 2 :=
  Sum.elim (fun x => Sum.inl x) (fun x => Sum.inr x.rev)

/-- The pairing of two points on the bottom edge with each other, and no top points: a cap. -/
def cap : Fin 2 ⊕ Fin 0 → Fin 2 ⊕ Fin 0 :=
  Sum.elim (fun x => Sum.inl x.rev) (fun x => Sum.inr x)

/-- Four points on the top edge, the outer two joined and the inner two joined. -/
def nested : Fin 0 ⊕ Fin 4 → Fin 0 ⊕ Fin 4 :=
  Sum.elim (fun x => Sum.inl x) (fun x => Sum.inr x.rev)

/-- Four points on the top edge, the first joined to the third and the second to the fourth. -/
def interlaced : Fin 0 ⊕ Fin 4 → Fin 0 ⊕ Fin 4 :=
  Sum.elim (fun x => Sum.inl x) (fun x => Sum.inr (x + 2))

/-- The pairing of `u₂` stacked above `u₁`: the bottom arc of `u₁`, the top arc of `u₂`, and
the third bottom point joined to the first top point. -/
def gen₁₂ : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3
  | Sum.inl 0 => Sum.inl 1
  | Sum.inl 1 => Sum.inl 0
  | Sum.inl 2 => Sum.inr 0
  | Sum.inr 0 => Sum.inl 2
  | Sum.inr 1 => Sum.inr 2
  | Sum.inr 2 => Sum.inr 1

/-- The pairing of `u₁` stacked above `u₂`: the bottom arc of `u₂`, the top arc of `u₁`, and
the first bottom point joined to the third top point. -/
def gen₂₁ : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3
  | Sum.inl 0 => Sum.inr 2
  | Sum.inl 1 => Sum.inl 2
  | Sum.inl 2 => Sum.inl 1
  | Sum.inr 0 => Sum.inr 1
  | Sum.inr 1 => Sum.inr 0
  | Sum.inr 2 => Sum.inl 0

/-! ### Diagrams -/

/-- The identity pairing is crossingless, for every number of strands. -/
theorem isDiagram_idPartner (n : ℕ) : IsDiagram (idPartner n) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (x | x) <;> rfl
  · rintro (x | x) h <;> simp [idPartner] at h
  · rintro (x | x) (y | y) <;> simp only [idPartner, Sum.swap_inl, Sum.swap_inr, boundaryPos] <;>
      omega

/-- The identity diagram on `n` strands. -/
def one (n : ℕ) : Diagram n n :=
  ⟨idPartner n, isDiagram_idPartner n⟩

/-- In the identity diagram the `i`-th bottom point is joined to the `i`-th top point. -/
theorem one_apply_inl (n : ℕ) (i : Fin n) : (one n).1 (Sum.inl i) = Sum.inr i :=
  rfl

/-- The first generator on three strands is a diagram. -/
def u₁ : Diagram 3 3 :=
  ⟨gen₁, by decide⟩

/-- The second generator on three strands is a diagram. -/
def u₂ : Diagram 3 3 :=
  ⟨gen₂, by decide⟩

/-- The cup is a diagram from no points to two points. -/
def cupDiagram : Diagram 0 2 :=
  ⟨cup, by decide⟩

/-- The cap is a diagram from two points to no points. -/
def capDiagram : Diagram 2 0 :=
  ⟨cap, by decide⟩

/-- Nested arcs do not cross. -/
def nestedDiagram : Diagram 0 4 :=
  ⟨nested, by decide⟩

/-- The product `u₁ u₂` on three strands is a diagram. -/
def u₁₂ : Diagram 3 3 :=
  ⟨gen₁₂, by decide⟩

/-- The product `u₂ u₁` on three strands is a diagram. -/
def u₂₁ : Diagram 3 3 :=
  ⟨gen₂₁, by decide⟩

/-- Two crossing strands are not a diagram. -/
theorem crossing_not_diagram (d : Diagram 2 2) : d.1 ≠ crossing := by
  revert d; decide

/-- Interlaced arcs are not a diagram. -/
theorem interlaced_not_diagram (d : Diagram 0 4) : d.1 ≠ interlaced := by
  revert d; decide

/-- On three strands, joining the outer two bottom points makes the middle strand cross. -/
theorem cupCap_outer_not_diagram (d : Diagram 3 3) (h : d.1 (Sum.inl 0) = Sum.inl 2) :
    d.1 (Sum.inl 1) ≠ Sum.inr 1 := by
  intro h1
  have h3 := d.2.2.2 (Sum.inl 0) (Sum.inl 1)
  rw [h, h1] at h3
  exact h3 (by decide) (by decide) (by decide)

/-- A pairing of a diagram has no fixed point: the identity map is not a diagram. -/
theorem id_not_diagram (d : Diagram 1 1) : d.1 ≠ id := by
  revert d; decide

/-- A pairing of a diagram is an involution: a map that sends everything to one of two points
is not a diagram. -/
theorem not_involutive_not_diagram (d : Diagram 2 1) :
    d.1 ≠ Sum.elim (fun x => Sum.inl x.rev) (fun _ => Sum.inl 0) := by
  revert d; decide

/-- A diagram joins its points in pairs, so their number is even. -/
theorem even_of_diagram {m n : ℕ} (d : Diagram m n) : Even (m + n) := by
  obtain ⟨f, hinv, hfix, -⟩ := d
  by_contra hodd
  have h2 : ¬ 2 ∣ Fintype.card (Fin m ⊕ Fin n) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact fun h => hodd (even_iff_two_dvd.mpr h)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) h2
    (σ := Function.Involutive.toPerm f hinv) (by
      ext x
      simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      exact hinv x)
  exact hfix a ha

/-- There is exactly one diagram without points. -/
theorem card_diagram_zero_zero : Fintype.card (Diagram 0 0) = 1 := by decide

/-- There is exactly one diagram on one strand. -/
theorem card_diagram_one_one : Fintype.card (Diagram 1 1) = 1 := by decide

/-- There are two diagrams on two strands. -/
theorem card_diagram_two_two : Fintype.card (Diagram 2 2) = 2 := by decide

/-- There is one way to join two points of the top edge. -/
theorem card_diagram_zero_two : Fintype.card (Diagram 0 2) = 1 := by decide

/-- There are two crossingless ways to join four points of the top edge in pairs. -/
theorem card_diagram_zero_four : Fintype.card (Diagram 0 4) = 2 := by decide

/-- Moving a point from one edge to the other does not change the count: one bottom and three
top points also have two diagrams. -/
theorem card_diagram_one_three : Fintype.card (Diagram 1 3) = 2 := by decide

/-- An odd number of points cannot be joined in pairs. -/
theorem card_diagram_two_one : Fintype.card (Diagram 2 1) = 0 := by decide

/-- The number of diagrams with `m` bottom and `n` top points is the Catalan number
`catalan ((m + n) / 2)` when `m + n` is even, and there is no diagram when it is odd: read along
the boundary, a diagram is a non-crossing perfect matching of `m + n` points on a line. -/
theorem card_diagram (m n : ℕ) :
    Fintype.card (Diagram m n) = if Even (m + n) then catalan ((m + n) / 2) else 0 := by
  have hinj : Function.Injective (boundaryPos : Fin m ⊕ Fin n → ℕ) := by
    rintro (i | j) (i' | j') h <;> simp only [boundaryPos] at h
    · exact congrArg _ (Fin.ext h)
    · omega
    · omega
    · exact congrArg _ (Fin.ext (by omega))
  have hlt : ∀ w : Fin m ⊕ Fin n, boundaryPos w < Fintype.card (Fin m ⊕ Fin n) := by
    rintro (i | j) <;> simp only [boundaryPos, Fintype.card_sum, Fintype.card_fin] <;> omega
  have h := NoncrossingMatching.natCard_of_numbering boundaryPos hinj hlt
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, NoncrossingMatching.count_eq] at h
  rw [← Nat.card_eq_fintype_card]
  exact h

/-- There are `catalan n` diagrams on `n` strands, the dimension of the Temperley–Lieb algebra
on `n` strands. -/
theorem card_diagram_self (n : ℕ) : Fintype.card (Diagram n n) = catalan n := by
  rw [card_diagram, if_pos ⟨n, rfl⟩, ← two_mul, Nat.mul_div_cancel_left n two_pos]

/-- There are five diagrams on three strands. -/
theorem card_diagram_three_three : Fintype.card (Diagram 3 3) = 5 := by
  rw [card_diagram_self, catalan_three]

/-- There are fourteen diagrams on four strands. -/
theorem card_diagram_four_four : Fintype.card (Diagram 4 4) = 14 := by
  rw [card_diagram_self, catalan_eq_centralBinom_div]
  decide

/-- Six points of the top edge can be joined without crossings in five ways, as many as there
are diagrams on three strands. -/
theorem card_diagram_zero_six : Fintype.card (Diagram 0 6) = 5 := by
  rw [card_diagram, if_pos (by decide), catalan_three]

/-- The generator pairings of the module on three strands are those of `u₁` and `u₂`. -/
theorem cupCapPartner_three :
    u₁.1 = cupCapPartner 0 (by decide) ∧ u₂.1 = cupCapPartner 1 (by decide) := by
  decide

/-- The three generators on four strands are diagrams. -/
theorem exists_diagram_cupCapPartner :
    (∃ d : Diagram 4 4, d.1 = cupCapPartner 0 (by decide)) ∧
      (∃ d : Diagram 4 4, d.1 = cupCapPartner 1 (by decide)) ∧
      ∃ d : Diagram 4 4, d.1 = cupCapPartner 2 (by decide) :=
  ⟨⟨⟨_, by decide⟩, rfl⟩, ⟨⟨_, by decide⟩, rfl⟩, ⟨⟨_, by decide⟩, rfl⟩⟩

/-- Reflecting the first generator on three strands in a vertical line gives the second. -/
theorem mirror_u₁ (x : Fin 3 ⊕ Fin 3) :
    Sum.map Fin.rev Fin.rev (u₁.1 (Sum.map Fin.rev Fin.rev x)) = u₂.1 x := by
  revert x
  decide

/-- The two diagrams on two strands are the identity and the generator. -/
theorem diagram_two_two (d : Diagram 2 2) : d.1 = idPartner 2 ∨ d.1 = cupCap 0 1 := by
  revert d; decide

/-! ### Stacking -/

/-- The identity stacked on the identity is the identity, with no closed loop. -/
theorem stack_id_id : stack (idPartner 3) (idPartner 3) = (idPartner 3, 0) := by decide

/-- The identity below a generator changes nothing. -/
theorem stack_id_gen₁ : stack (idPartner 3) gen₁ = (gen₁, 0) := by decide

/-- The identity above a generator changes nothing. -/
theorem stack_gen₁_id : stack gen₁ (idPartner 3) = (gen₁, 0) := by decide

/-- `u₁ u₁ = β u₁`: a generator stacked on itself is itself, with one closed loop. -/
theorem stack_gen₁_gen₁ : stack gen₁ gen₁ = (gen₁, 1) := by decide

/-- `u₂ u₂ = β u₂`. -/
theorem stack_gen₂_gen₂ : stack gen₂ gen₂ = (gen₂, 1) := by decide

/-- The second argument of `stack` is the upper diagram: with `u₂` above `u₁`, the bottom arc is
that of `u₁` and the top arc is that of `u₂`; no loop is formed. -/
theorem stack_gen₁_gen₂ : stack gen₁ gen₂ = (gen₁₂, 0) := by decide

/-- With `u₁` above `u₂` the result is the mirror image. -/
theorem stack_gen₂_gen₁ : stack gen₂ gen₁ = (gen₂₁, 0) := by decide

/-- Stacking is not commutative. -/
theorem stack_gen₁_gen₂_ne : (stack gen₁ gen₂).1 ≠ (stack gen₂ gen₁).1 := by decide

/-- `u₁ u₂ u₁ = u₁`, with no closed loop, in both bracketings. -/
theorem stack_gen₁_gen₂_gen₁ :
    stack (stack gen₁ gen₂).1 gen₁ = (gen₁, 0) ∧ stack gen₁ (stack gen₂ gen₁).1 = (gen₁, 0) := by
  decide

/-- `u₂ u₁ u₂ = u₂`, with no closed loop. -/
theorem stack_gen₂_gen₁_gen₂ : stack (stack gen₂ gen₁).1 gen₂ = (gen₂, 0) := by decide

/-- Every diagram on three strands is a product of generators: the five diagrams are the
identity, `u₁`, `u₂`, `u₁ u₂` and `u₂ u₁`. -/
theorem diagram_three_three (d : Diagram 3 3) :
    d.1 = idPartner 3 ∨ d.1 = gen₁ ∨ d.1 = gen₂ ∨ d.1 = (stack gen₁ gen₂).1 ∨
      d.1 = (stack gen₂ gen₁).1 := by
  have hS : ({one 3, u₁, u₂, u₁₂, u₂₁} : Finset (Diagram 3 3)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [card_diagram_three_three]
    decide
  have hd := Finset.mem_univ d
  rw [← hS] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [stack_gen₁_gen₂]; rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [stack_gen₂_gen₁]; rfl))))

/-- Generators that are far apart commute: `u₁ u₃ = u₃ u₁` on four strands. -/
theorem stack_far_comm :
    stack (cupCap (0 : Fin 4) 1) (cupCap 2 3) = stack (cupCap (2 : Fin 4) 3) (cupCap 0 1) := by
  decide

/-- The product `u₁ u₃` on four strands, stacked on itself, has two closed loops. -/
theorem stack_two_loops :
    (stack (stack (cupCap (0 : Fin 4) 1) (cupCap 2 3)).1
      (stack (cupCap (0 : Fin 4) 1) (cupCap 2 3)).1).2 = 2 := by
  decide

/-- A cap above a cup closes one loop and leaves no point. -/
theorem stack_cup_cap : (stack cup cap).2 = 1 := by decide

/-- A cup above a cap is the generator on two strands, with no closed loop. -/
theorem stack_cap_cup : stack cap cup = (cupCap 0 1, 0) := by decide

/-- Stacking three diagrams in the two possible orders gives the same pairing and the same
total number of closed loops. -/
theorem stack_assoc_example :
    (stack (stack gen₁ gen₁).1 gen₂).1 = (stack gen₁ (stack gen₁ gen₂).1).1 ∧
      (stack gen₁ gen₁).2 + (stack (stack gen₁ gen₁).1 gen₂).2 =
        (stack gen₁ gen₂).2 + (stack gen₁ (stack gen₁ gen₂).1).2 := by
  decide

/-- The stack of two diagrams on two strands is again a diagram. -/
theorem isDiagram_stack_two (a b : Diagram 2 2) : IsDiagram (stack a.1 b.1).1 := by
  revert a b; decide

/-! ### Stacking strips of different widths -/

/-- A strand with a cup to its right: one bottom point joined to the first of three top points,
whose other two are joined. -/
def strandCup : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3
  | Sum.inl _ => Sum.inr 0
  | Sum.inr 0 => Sum.inl 0
  | Sum.inr 1 => Sum.inr 2
  | Sum.inr 2 => Sum.inr 1

/-- A strand with a cup to its left: one bottom point joined to the last of three top points,
whose other two are joined. -/
def cupStrand : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3
  | Sum.inl _ => Sum.inr 2
  | Sum.inr 0 => Sum.inr 1
  | Sum.inr 1 => Sum.inr 0
  | Sum.inr 2 => Sum.inl 0

/-- Four points on the top edge, the first two joined and the last two joined. -/
def sideBySide : Fin 0 ⊕ Fin 4 → Fin 0 ⊕ Fin 4
  | Sum.inl x => Sum.inl x
  | Sum.inr 0 => Sum.inr 1
  | Sum.inr 1 => Sum.inr 0
  | Sum.inr 2 => Sum.inr 3
  | Sum.inr 3 => Sum.inr 2

/-- The pairings of a strand beside a cup, on either side, and of two cups side by side are
diagrams. -/
theorem exists_diagram_strandCup :
    (∃ d : Diagram 1 3, d.1 = strandCup) ∧ (∃ d : Diagram 1 3, d.1 = cupStrand) ∧
      ∃ d : Diagram 0 4, d.1 = sideBySide :=
  ⟨⟨⟨_, by decide⟩, rfl⟩, ⟨⟨_, by decide⟩, rfl⟩, ⟨⟨_, by decide⟩, rfl⟩⟩

/-- Two vertical strands above a cup: the cup, with no closed loop (no bottom points, two middle
points, two top points). -/
theorem stack_cup_id : stack cup (idPartner 2) = (cup, 0) := by decide

/-- A cap above two vertical strands: the cap, with no closed loop. -/
theorem stack_id_cap : stack (idPartner 2) cap = (cap, 0) := by decide

/-- The generator on two strands above a cup: its lower arc closes the cup to a loop and its
upper arc remains. -/
theorem stack_cup_gen : stack cup (cupCap (0 : Fin 2) 1) = (cup, 1) := by decide

/-- A cap above the generator on two strands: the cap, with one closed loop. -/
theorem stack_gen_cap : stack (cupCap (0 : Fin 2) 1) cap = (cap, 1) := by decide

/-- The first generator on three strands above a strand with a cup to its right pulls the
strand through: the result is the strand with a cup to its left (one bottom point, three middle
points, three top points). -/
theorem stack_strandCup_gen₁ : stack strandCup gen₁ = (cupStrand, 0) := by decide

/-- The second generator above a strand with a cup to its right: the cup is closed to a loop
and replaced by the upper arc of the generator. -/
theorem stack_strandCup_gen₂ : stack strandCup gen₂ = (strandCup, 1) := by decide

/-- The zigzag is a straight strand: a strand with a cup to its right, below a strand with a cap
to its left, is one vertical strand with no closed loop. -/
theorem stack_strandCup_flip_cupStrand :
    stack strandCup (flipPartner cupStrand) = (idPartner 1, 0) := by decide

/-- A strand with a cup below the same strand with a cap: a vertical strand and one loop. -/
theorem stack_strandCup_flip_strandCup :
    stack strandCup (flipPartner strandCup) = (idPartner 1, 1) := by decide

/-- The other order gives a diagram on three strands: a strand with a cap to its right below a
strand with a cup to its right is the second generator (three bottom points, one middle point,
three top points). -/
theorem stack_flip_strandCup_strandCup :
    stack (flipPartner strandCup) strandCup = (gen₂, 0) := by decide

/-- Nested cups closed by two caps side by side form one loop, which runs through all four
middle points; closed by nested caps they form two loops. -/
theorem stack_nested_sideBySide :
    (stack nested (flipPartner sideBySide)).2 = 1 ∧ (stack nested (flipPartner nested)).2 = 2 := by
  decide

/-! ### Splicing a pairing

The general laws of stacking are proved here from the definition alone.  This section follows
one splice; the next ones follow the whole procedure, first through the colourings of the
points that are constant on arcs, then through the order of the points along the boundary. -/

section Splice

variable {W : Type*} [DecidableEq W]

/-- `σ` is a pairing of the points outside `D`: an involution whose fixed points are exactly
the points of `D`. -/
def IsPairing (σ : W → W) (D : Set W) : Prop :=
  (∀ w, σ (σ w) = w) ∧ ∀ w, σ w = w ↔ w ∈ D

/-- A splice fixes the two points that it joins. -/
theorem splice_left_right (σ : W → W) (y y' : W) :
    splice σ y y' y = y ∧ splice σ y y' y' = y' := by
  simp [splice]

/-- Away from the two joined points and their partners a splice changes nothing. -/
theorem splice_of_ne {σ : W → W} {y y' w : W} (h1 : w ≠ y) (h2 : w ≠ y') (h3 : σ w ≠ y)
    (h4 : σ w ≠ y') : splice σ y y' w = σ w := by
  simp [splice, h1, h2, h3, h4]

/-- A splice sends the partner of the first joined point to the partner of the second. -/
theorem splice_apply_left {s : W → W} {y y' : W} (hs : ∀ w, s (s w) = w) (hy : s y ≠ y)
    (hyy' : s y ≠ y') : splice s y y' (s y) = s y' := by
  simp [splice, hy, hyy', hs]

/-- A splice sends the partner of the second joined point to the partner of the first. -/
theorem splice_apply_right {s : W → W} {y y' : W} (hs : ∀ w, s (s w) = w) (hy' : s y' ≠ y')
    (hyy' : s y' ≠ y) (hne : y ≠ y') : splice s y y' (s y') = s y := by
  simp [splice, hy', hyy', hs, hne.symm]

/-- One splice keeps a pairing a pairing, and retires the two joined points. -/
theorem isPairing_splice {σ : W → W} {D : Set W} (h : IsPairing σ D) {y y' : W} (hy : y ∉ D)
    (hy' : y' ∉ D) (hne : y ≠ y') : IsPairing (splice σ y y') (insert y (insert y' D)) := by
  obtain ⟨hinv, hfix⟩ := h
  refine ⟨fun w => ?_, fun w => ?_⟩
  · unfold splice
    grind
  · unfold splice
    simp only [Set.mem_insert_iff]
    grind

/-- The points of a list of pairs. -/
def pairPoints (L : List (W × W)) : Set W :=
  {w | ∃ y ∈ L, w = y.1 ∨ w = y.2}

/-- A list of pairs of points may be joined in turn, starting from a pairing with retired set
`D`, when its points are distinct and none is retired. -/
def Joinable (D : Set W) : List (W × W) → Prop
  | [] => True
  | y :: L => y.1 ∉ D ∧ y.2 ∉ D ∧ y.1 ≠ y.2 ∧ Joinable (insert y.1 (insert y.2 D)) L

/-- Joining a list of pairs keeps a pairing a pairing and retires exactly their points. -/
theorem isPairing_foldl_joinStep (L : List (W × W)) :
    ∀ (σ : W → W) (n : ℕ) (D : Set W), IsPairing σ D → Joinable D L →
      IsPairing (L.foldl joinStep (σ, n)).1 (D ∪ pairPoints L) := by
  induction L with
  | nil =>
    intro σ n D h _
    have : D ∪ pairPoints ([] : List (W × W)) = D := by
      ext w; simp [pairPoints]
    rw [this]
    exact h
  | cons y L ih =>
    intro σ n D h hj
    obtain ⟨h1, h2, h3, h4⟩ := hj
    have := ih (splice σ y.1 y.2) (if σ y.1 = y.2 then n + 1 else n) _
      (isPairing_splice h h1 h2 h3) h4
    have e : D ∪ pairPoints (y :: L) = insert y.1 (insert y.2 D) ∪ pairPoints L := by
      ext w
      simp only [pairPoints, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff,
        exists_eq_or_imp]
      grind
    rw [e]
    exact this

omit [DecidableEq W] in
/-- A family of pairs of distinct points, none of them retired, can be joined in turn. -/
theorem joinable_map_finRange :
    ∀ (m : ℕ) (g : Fin m → W × W) (D : Set W), (∀ j, (g j).1 ∉ D ∧ (g j).2 ∉ D) →
      (∀ i j, (g i).1 ≠ (g j).2) → (∀ i j, (g i).1 = (g j).1 → i = j) →
      (∀ i j, (g i).2 = (g j).2 → i = j) → Joinable D ((List.finRange m).map g) := by
  intro m
  induction m with
  | zero => intro g D _ _ _ _; simp [Joinable]
  | succ m ih =>
    intro g D hD h12 h1 h2
    rw [List.finRange_succ, List.map_cons, List.map_map]
    refine ⟨(hD 0).1, (hD 0).2, h12 0 0, ?_⟩
    refine ih (fun j => g j.succ) _ (fun j => ⟨?_, ?_⟩) (fun i j => h12 i.succ j.succ)
      (fun i j e => Fin.succ_injective _ (h1 _ _ e)) (fun i j e => Fin.succ_injective _ (h2 _ _ e))
    · simp only [Set.mem_insert_iff, not_or]
      exact ⟨fun e => Fin.succ_ne_zero j (h1 _ _ e), h12 j.succ 0, (hD j.succ).1⟩
    · simp only [Set.mem_insert_iff, not_or]
      exact ⟨fun e => h12 0 j.succ e.symm, fun e => Fin.succ_ne_zero j (h2 _ _ e), (hD j.succ).2⟩

end Splice

/-! ### Colourings that are constant on arcs -/

section Colouring

variable {W : Type*} {C : Type*}

/-- A colouring is compatible with a pairing when the two ends of every arc have one colour. -/
def Compat (σ : W → W) (c : W → C) : Prop :=
  ∀ w, c (σ w) = c w

open Classical in
/-- The weight of a colouring: `1` if it is compatible with the pairing, else `0`. -/
noncomputable def wt (σ : W → W) (c : W → C) : ℕ :=
  if Compat σ c then 1 else 0

/-- Colour the two points `y`, `y'` with `a`: the result is compatible with `σ` exactly when the
colouring is compatible with the spliced pairing and, unless `y`, `y'` are the two ends of one
arc, `a` is the colour of the partner of `y`. -/
theorem compat_update_iff [DecidableEq W] {σ : W → W} {D : Set W} (h : IsPairing σ D) {y y' : W}
    (hy : y ∉ D) (hy' : y' ∉ D) (hne : y ≠ y') (c : W → C) (a : C) :
    Compat σ (Function.update (Function.update c y a) y' a) ↔
      Compat (splice σ y y') c ∧ (σ y ≠ y' → a = c (σ y)) := by
  obtain ⟨hinv, hfix⟩ := h
  unfold Compat splice
  simp only [Function.update_apply]
  constructor
  · intro H
    refine ⟨fun w => ?_, fun hn => ?_⟩
    · have := H w
      have := H y
      have := H y'
      grind
    · have := H y
      grind
  · rintro ⟨H, H'⟩ w
    have := H w
    have := H (σ y)
    have := H (σ y')
    grind

/-- Summing the weight over the colour given to two joined points: the weight of the spliced
pairing, times the number of colours if the two points were the ends of one arc. -/
theorem sum_wt_update [DecidableEq W] [Fintype C] {σ : W → W} {D : Set W} (h : IsPairing σ D)
    {y y' : W} (hy : y ∉ D) (hy' : y' ∉ D) (hne : y ≠ y') (c : W → C) :
    ∑ a : C, wt σ (Function.update (Function.update c y a) y' a) =
      (if σ y = y' then Fintype.card C else 1) * wt (splice σ y y') c := by
  classical
  simp only [wt, compat_update_iff h hy hy' hne]
  by_cases hl : σ y = y'
  · simp [hl]
  · simp only [hl, ne_eq, not_false_eq_true, forall_const, if_false, one_mul]
    by_cases hc : Compat (splice σ y y') c
    · simp [hc]
    · simp [hc]

/-- The sum of `f` over all ways to give one colour to the two points of each listed pair. -/
def sumOver [DecidableEq W] [Fintype C] : List (W × W) → ((W → C) → ℕ) → (W → C) → ℕ
  | [], f, c => f c
  | y :: L, f, c =>
    sumOver L (fun c' => ∑ a : C, f (Function.update (Function.update c' y.1 a) y.2 a)) c

/-- `sumOver` is linear in the summand. -/
theorem sumOver_mul_left [DecidableEq W] [Fintype C] (L : List (W × W)) :
    ∀ (k : ℕ) (f : (W → C) → ℕ) (c : W → C),
      sumOver L (fun c' => k * f c') c = k * sumOver L f c := by
  induction L with
  | nil => intro k f c; rfl
  | cons y L ih =>
    intro k f c
    simp only [sumOver, ← Finset.mul_sum]
    exact ih k _ c

/-- Joining a list of pairs, summed over the colours of the joined points: the weight of the
resulting pairing times (number of colours) ^ (loops closed on the way). -/
theorem sumOver_wt [DecidableEq W] [Fintype C] (L : List (W × W)) :
    ∀ (σ : W → W) (n : ℕ) (D : Set W), IsPairing σ D → Joinable D L → ∀ c : W → C,
      Fintype.card C ^ n * sumOver L (wt σ) c =
        Fintype.card C ^ (L.foldl joinStep (σ, n)).2 * wt (L.foldl joinStep (σ, n)).1 c := by
  induction L with
  | nil => intro σ n D _ _ c; rfl
  | cons y L ih =>
    intro σ n D h hj c
    obtain ⟨h1, h2, h3, h4⟩ := hj
    have hloc : (fun c' : W → C =>
        ∑ a : C, wt σ (Function.update (Function.update c' y.1 a) y.2 a)) =
        fun c' => (if σ y.1 = y.2 then Fintype.card C else 1) * wt (splice σ y.1 y.2) c' :=
      funext fun c' => sum_wt_update h h1 h2 h3 c'
    have key := ih (splice σ y.1 y.2) (if σ y.1 = y.2 then n + 1 else n) _
      (isPairing_splice h h1 h2 h3) h4 c
    have e : List.foldl joinStep (σ, n) (y :: L) =
        List.foldl joinStep (splice σ y.1 y.2, if σ y.1 = y.2 then n + 1 else n) L := rfl
    rw [e, ← key]
    simp only [sumOver]
    rw [hloc, sumOver_mul_left]
    by_cases hl : σ y.1 = y.2
    · simp only [hl, if_true, pow_succ]; ring
    · simp only [hl, if_false, one_mul]

/-- Give the colour `β j` to the two points of the `j`-th pair, for every `j`. -/
def paint [DecidableEq W] : (m : ℕ) → (Fin m → W × W) → (Fin m → C) → (W → C) → W → C
  | 0, _, _, c => c
  | m + 1, g, β, c =>
    Function.update (Function.update (paint m (fun j => g j.succ) (fun j => β j.succ) c)
      (g 0).1 (β 0)) (g 0).2 (β 0)

/-- `sumOver` along a family of pairs indexed by `Fin m` is a sum over colourings of `Fin m`. -/
theorem sumOver_map_finRange [DecidableEq W] [Fintype C] :
    ∀ (m : ℕ) (g : Fin m → W × W) (f : (W → C) → ℕ) (c : W → C),
      sumOver ((List.finRange m).map g) f c = ∑ β : Fin m → C, f (paint m g β c) := by
  intro m
  induction m with
  | zero =>
    intro g f c
    simp [sumOver, paint]
  | succ m ih =>
    intro g f c
    rw [List.finRange_succ, List.map_cons, List.map_map]
    simp only [sumOver]
    have := ih (fun j => g j.succ)
      (fun c' => ∑ a : C, f (Function.update (Function.update c' (g 0).1 a) (g 0).2 a)) c
    rw [show (g ∘ Fin.succ) = fun j => g j.succ from rfl, this]
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => C)
      (fun p : C × (Fin m → C) => f (paint (m + 1) g (Fin.cons p.1 p.2) c))
      (fun β => f (paint (m + 1) g β c)) (fun p => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun a _ => ?_
    simp [paint]

/-- Painting does not touch the points outside the pairs. -/
theorem paint_of_not_mem [DecidableEq W] :
    ∀ (m : ℕ) (g : Fin m → W × W) (β : Fin m → C) (c : W → C) (w : W),
      (∀ j, w ≠ (g j).1 ∧ w ≠ (g j).2) → paint m g β c w = c w := by
  intro m
  induction m with
  | zero => intro g β c w _; rfl
  | succ m ih =>
    intro g β c w hw
    simp only [paint]
    rw [Function.update_of_ne (hw 0).2, Function.update_of_ne (hw 0).1]
    exact ih _ _ c w fun j => hw j.succ

/-- Painting gives the `j`-th colour to both points of the `j`-th pair, when all the points
are distinct. -/
theorem paint_of_mem [DecidableEq W] :
    ∀ (m : ℕ) (g : Fin m → W × W) (β : Fin m → C) (c : W → C),
      (∀ i j, (g i).1 ≠ (g j).2) → (∀ i j, (g i).1 = (g j).1 → i = j) →
      (∀ i j, (g i).2 = (g j).2 → i = j) →
      ∀ j, paint m g β c (g j).1 = β j ∧ paint m g β c (g j).2 = β j := by
  intro m
  induction m with
  | zero => intro g β c _ _ _ j; exact j.elim0
  | succ m ih =>
    intro g β c h12 h1 h2 j
    simp only [paint]
    refine Fin.cases ?_ (fun j => ?_) j
    · constructor
      · rw [Function.update_of_ne (h12 0 0), Function.update_self]
      · rw [Function.update_self]
    · have hj := ih (fun j => g j.succ) (fun j => β j.succ) c (fun i j => h12 i.succ j.succ)
        (fun i j e => Fin.succ_injective _ (h1 _ _ e))
        (fun i j e => Fin.succ_injective _ (h2 _ _ e)) j
      constructor
      · rw [Function.update_of_ne (h12 j.succ 0), Function.update_of_ne
          (fun e => Fin.succ_ne_zero j (h1 _ _ e))]
        exact hj.1
      · rw [Function.update_of_ne (fun e => Fin.succ_ne_zero j (h2 _ _ e)),
          Function.update_of_ne (fun e => h12 0 j.succ e.symm)]
        exact hj.2

/-- A colouring of two strips is compatible with the two pairings side by side exactly when
each part is compatible with its pairing. -/
theorem compat_sumMap {X Y : Type*} (σ : X → X) (τ : Y → Y) (c : X → C) (c' : Y → C) :
    Compat (Sum.map σ τ) (Sum.elim c c') ↔ Compat σ c ∧ Compat τ c' := by
  unfold Compat
  constructor
  · intro h
    exact ⟨fun x => h (Sum.inl x), fun y => h (Sum.inr y)⟩
  · rintro ⟨h1, h2⟩ (x | y)
    · exact h1 x
    · exact h2 y

/-- The weight of two pairings side by side is the product of the weights. -/
theorem wt_sumMap {X Y : Type*} (σ : X → X) (τ : Y → Y) (c : X → C) (c' : Y → C) :
    wt (Sum.map σ τ) (Sum.elim c c') = wt σ c * wt τ c' := by
  classical
  unfold wt
  rw [show Compat (Sum.map σ τ) (Sum.elim c c') = (Compat σ c ∧ Compat τ c') from
    propext (compat_sumMap σ τ c c')]
  by_cases h1 : Compat σ c <;> by_cases h2 : Compat τ c' <;> simp [h1, h2]

/-- Two pairings side by side form a pairing. -/
theorem isPairing_sumMap {X Y : Type*} {σ : X → X} {τ : Y → Y} (hσ : IsPairing σ ∅)
    (hτ : IsPairing τ ∅) : IsPairing (Sum.map σ τ) ∅ := by
  refine ⟨?_, ?_⟩
  · rintro (x | y)
    · simp [hσ.1 x]
    · simp [hτ.1 y]
  · rintro (x | y)
    · simpa using (hσ.2 x)
    · simpa using (hτ.2 y)

end Colouring

/-! ### Stacking multiplies the colouring matrices -/

section Matrix

open Sum

variable {C : Type*} {l m p : ℕ}

/-- The 0/1 matrix of a pairing `f` of `m` bottom and `n` top points: the entry at a colouring
of the bottom points and a colouring of the top points is `1` when together they are constant on
the arcs of `f`, and `0` otherwise. -/
noncomputable def colMatrix (C : Type*) {m n : ℕ} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) :
    Matrix (Fin m → C) (Fin n → C) ℕ :=
  fun c c' => wt f (Sum.elim c c')

/-- The middle pairs of two stacked strips. -/
def midPair (l m p : ℕ) (j : Fin m) :
    ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) × ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) :=
  (inl (inr j), inr (inl j))

/-- The pairing of all points of two stacked strips after the middle points have been joined,
and the number of closed loops. -/
def stackAll (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m) (τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p) :
    (((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) → ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p))) × ℕ :=
  ((List.finRange m).map (midPair l m p)).foldl joinStep (Sum.map σ τ, 0)

/-- After all middle points are joined, the pairing of the stacked strips is an involution whose
fixed points are exactly the middle points. -/
theorem isPairing_stackAll {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅) :
    IsPairing (stackAll σ τ).1 {w | ∃ j : Fin m, w = inl (inr j) ∨ w = inr (inl j)} := by
  have hj : Joinable (∅ : Set ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)))
      ((List.finRange m).map (midPair l m p)) :=
    joinable_map_finRange m _ _ (fun j => by simp) (fun i j => by simp [midPair])
      (fun i j e => by simpa [midPair] using e) (fun i j e => by simpa [midPair] using e)
  have := isPairing_foldl_joinStep _ _ 0 _ (isPairing_sumMap hσ hτ) hj
  have e : (∅ : Set ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p))) ∪
      pairPoints ((List.finRange m).map (midPair l m p)) =
      {w | ∃ j : Fin m, w = inl (inr j) ∨ w = inr (inl j)} := by
    ext w
    simp [pairPoints, midPair]
  rw [e] at this
  exact this

/-- Once all middle points are joined, an outer point is paired with an outer point: the
pairing of all points of the two strips restricts to the outer points, and the restriction is
the function `f` that reads it off there. -/
theorem stackAll_outer {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅) (f : Fin l ⊕ Fin p → Fin l ⊕ Fin p)
    (hf : ∀ x, f x = Sum.elim (Sum.elim inl fun _ => x) (Sum.elim (fun _ => x) inr)
      ((stackAll σ τ).1 (Sum.map inl inr x))) (x : Fin l ⊕ Fin p) :
    (stackAll σ τ).1 (Sum.map inl inr x) = Sum.map inl inr (f x) := by
  obtain ⟨hinv, hfix⟩ := isPairing_stackAll hσ hτ
  rw [hf]
  generalize hw : (stackAll σ τ).1 (Sum.map inl inr x) = w
  have hx : (stackAll σ τ).1 w = Sum.map inl inr x := by rw [← hw, hinv]
  rcases w with (a | j) | (j | c)
  · rfl
  · exfalso
    have h1 : (stackAll σ τ).1 (inl (inr j)) = inl (inr j) := (hfix _).2 ⟨j, Or.inl rfl⟩
    rw [h1] at hx
    rcases x with x | x <;> simp at hx
  · exfalso
    have h1 : (stackAll σ τ).1 (inr (inl j)) = inr (inl j) := (hfix _).2 ⟨j, Or.inr rfl⟩
    rw [h1] at hx
    rcases x with x | x <;> simp at hx
  · rfl

/-- Stacking two pairings without fixed points gives a pairing without fixed points. -/
theorem isPairing_stack {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅) : IsPairing (stack σ τ).1 ∅ := by
  obtain ⟨hinv, hfix⟩ := isPairing_stackAll hσ hτ
  have hout := stackAll_outer hσ hτ (stack σ τ).1 fun _ => rfl
  have inj : Function.Injective
      (Sum.map (inl : Fin l → Fin l ⊕ Fin m) (inr : Fin p → Fin m ⊕ Fin p)) :=
    Sum.map_injective.2 ⟨inl_injective, inr_injective⟩
  refine ⟨fun x => inj ?_, fun x => ?_⟩
  · rw [← hout, ← hout, hinv]
  · simp only [Set.mem_empty_iff_false, iff_false]
    intro e
    have h1 : (stackAll σ τ).1 (Sum.map inl inr x) = Sum.map inl inr x := by
      rw [hout, e]
    obtain ⟨j, hj⟩ := (hfix _).1 h1
    rcases x with x | x <;> simp at hj

/-- **Stacking multiplies the colouring matrices**, up to the factor
(number of colours) ^ (number of closed loops): colour the bottom points of the lower strip and
the top points of the upper strip; the number of colourings of the middle points that make both
strips constant on arcs is `0` unless the outer colouring is constant on the arcs of the
stacked pairing, and then it is one free colour for each closed loop. -/
theorem colMatrix_mul [Fintype C] [Nonempty C] {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m}
    {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p} (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅) :
    colMatrix C σ * colMatrix C τ = Fintype.card C ^ (stack σ τ).2 • colMatrix C (stack σ τ).1 := by
  classical
  ext cA cC
  obtain ⟨hinv, hfix⟩ := isPairing_stackAll hσ hτ
  have hout := stackAll_outer hσ hτ (stack σ τ).1 fun _ => rfl
  let d : Fin m → C := fun _ => Classical.arbitrary C
  let c0 : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → C := Sum.elim (Sum.elim cA d) (Sum.elim d cC)
  have hpaint : ∀ β : Fin m → C,
      paint m (midPair l m p) β c0 = Sum.elim (Sum.elim cA β) (Sum.elim β cC) := by
    intro β
    have hm := paint_of_mem m (midPair l m p) β c0 (fun i j => by simp [midPair])
      (fun i j e => by simpa [midPair] using e) (fun i j e => by simpa [midPair] using e)
    funext w
    rcases w with (a | j) | (j | c)
    · exact paint_of_not_mem m _ β c0 _ (fun j => by simp [midPair])
    · exact (hm j).1
    · exact (hm j).2
    · exact paint_of_not_mem m _ β c0 _ (fun j => by simp [midPair])
  have hj : Joinable (∅ : Set ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)))
      ((List.finRange m).map (midPair l m p)) :=
    joinable_map_finRange m _ _ (fun j => by simp) (fun i j => by simp [midPair])
      (fun i j e => by simpa [midPair] using e) (fun i j e => by simpa [midPair] using e)
  have key := sumOver_wt ((List.finRange m).map (midPair l m p)) (Sum.map σ τ) 0 ∅
    (isPairing_sumMap hσ hτ) hj c0
  rw [sumOver_map_finRange] at key
  simp only [pow_zero, one_mul, hpaint, wt_sumMap] at key
  rw [Matrix.mul_apply, Matrix.smul_apply]
  simp only [colMatrix]
  rw [key, show (stack σ τ).2 = (stackAll σ τ).2 from rfl]
  simp only [stackAll, smul_eq_mul]
  congr 1
  -- the weight of the full pairing is the weight of its restriction to the outer points
  unfold wt
  have hiff : Compat (stackAll σ τ).1 c0 ↔ Compat (stack σ τ).1 (Sum.elim cA cC) := by
    unfold Compat
    constructor
    · intro H x
      have h1 := H (Sum.map inl inr x)
      rw [hout] at h1
      rcases x with x | x <;> rcases hx : (stack σ τ).1 _ with y | y <;> simp_all [c0]
    · intro H w
      rcases w with (a | j) | (j | c)
      · have h1 := H (inl a)
        have h2 := hout (inl a)
        simp only [Sum.map_inl] at h2
        rw [h2]
        rcases hx : (stack σ τ).1 (inl a) with y | y <;> simp_all [c0]
      · rw [(hfix _).2 ⟨j, Or.inl rfl⟩]
      · rw [(hfix _).2 ⟨j, Or.inr rfl⟩]
      · have h1 := H (inr c)
        have h2 := hout (inr c)
        simp only [Sum.map_inr] at h2
        rw [h2]
        rcases hx : (stack σ τ).1 (inr c) with y | y <;> simp_all [c0]
  simp only [stackAll] at hiff
  rw [show Compat (List.foldl joinStep (Sum.map σ τ, 0)
      (List.map (midPair l m p) (List.finRange m))).1 c0 =
      Compat (stack σ τ).1 (Sum.elim cA cC) from propext hiff]

/-- The colouring matrix at two constant colourings of one colour is `1`. -/
theorem colMatrix_const {m n : ℕ} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) (a : C) :
    colMatrix C f (fun _ => a) (fun _ => a) = 1 := by
  classical
  unfold colMatrix wt
  rw [if_pos]
  intro w
  rcases w with w | w <;> rcases f _ with v | v <;> rfl

/-- A pairing without fixed points is determined by its colouring matrix with two colours. -/
theorem colMatrix_injective {m n : ℕ} {f g : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsPairing f ∅)
    (hg : IsPairing g ∅) (h : colMatrix Bool f = colMatrix Bool g) : f = g := by
  classical
  funext x
  let c : Fin m ⊕ Fin n → Bool := fun w => decide (w = x ∨ w = f x)
  have hc : Compat f c := by
    intro w
    simp only [c, decide_eq_decide]
    constructor
    · rintro (e | e)
      · right; rw [← e, hf.1]
      · left; rw [← hf.1 w, e, hf.1]
    · rintro (e | e)
      · right; rw [e]
      · left; rw [e, hf.1]
  have h1 : colMatrix Bool f (c ∘ inl) (c ∘ inr) = 1 := by
    unfold colMatrix wt
    rw [Sum.elim_comp_inl_inr, if_pos hc]
  rw [h] at h1
  have hc' : Compat g c := by
    unfold colMatrix wt at h1
    rw [Sum.elim_comp_inl_inr] at h1
    by_contra hn
    rw [if_neg hn] at h1
    exact absurd h1 (by decide)
  have h2 := hc' x
  simp only [c, decide_eq_decide, true_or, iff_true] at h2
  rcases h2 with e | e
  · exact absurd ((hg.2 x).1 e) (Set.notMem_empty x)
  · exact e.symm

/-- Two multiples of 0/1 colouring matrices by powers of two agree only if the powers and the
pairings agree. -/
theorem eq_of_pow_smul_colMatrix_eq {m n : ℕ} {f g : Fin m ⊕ Fin n → Fin m ⊕ Fin n}
    (hf : IsPairing f ∅) (hg : IsPairing g ∅) {i j : ℕ}
    (h : (2 : ℕ) ^ i • colMatrix Bool f = 2 ^ j • colMatrix Bool g) : i = j ∧ f = g := by
  have h1 := congrFun (congrFun h (fun _ => true)) (fun _ => true)
  simp only [Matrix.smul_apply, colMatrix_const, smul_eq_mul, mul_one] at h1
  have hij : i = j := Nat.pow_right_injective (le_refl 2) h1
  refine ⟨hij, colMatrix_injective hf hg ?_⟩
  subst hij
  ext c c'
  have h2 := congrFun (congrFun h c) c'
  simp only [Matrix.smul_apply, smul_eq_mul] at h2
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h2

/-- The colouring matrix of the identity pairing is the identity matrix. -/
theorem colMatrix_idPartner (C : Type*) [DecidableEq C] (n : ℕ) :
    colMatrix C (idPartner n) = 1 := by
  ext c c'
  unfold colMatrix wt
  rw [Matrix.one_apply]
  have : Compat (idPartner n) (Sum.elim c c') ↔ c = c' := by
    constructor
    · intro h
      funext i
      exact (h (inl i)).symm
    · rintro rfl w
      rcases w with w | w <;> rfl
  by_cases hc : c = c'
  · rw [if_pos (this.2 hc), if_pos hc]
  · rw [if_neg (fun h => hc (this.1 h)), if_neg hc]

/-- The colouring matrix of the reflected pairing is the transpose. -/
theorem colMatrix_flipPartner (C : Type*) (a : Fin l ⊕ Fin m → Fin l ⊕ Fin m) :
    colMatrix C (flipPartner a) = (colMatrix C a).transpose := by
  classical
  ext c c'
  rw [Matrix.transpose_apply]
  unfold colMatrix wt
  have hswap : (Sum.elim c c' : Fin m ⊕ Fin l → C) ∘ Sum.swap = Sum.elim c' c := by
    funext w
    rcases w with w | w <;> rfl
  have : Compat (flipPartner a) (Sum.elim c c') ↔ Compat a (Sum.elim c' c) := by
    rw [← hswap]
    unfold Compat flipPartner
    constructor
    · intro h w
      have := h w.swap
      simpa using this
    · intro h w
      have := h w.swap
      simpa using this
  rw [show Compat (flipPartner a) (Sum.elim c c') = Compat a (Sum.elim c' c) from propext this]

/-- The identity pairing is a pairing without fixed points. -/
theorem isPairing_idPartner (n : ℕ) : IsPairing (idPartner n) ∅ := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · rcases w with w | w <;> rfl
  · rcases w with w | w <;> simp [idPartner]

/-- The reflection of a pairing without fixed points is one. -/
theorem isPairing_flipPartner {a : Fin l ⊕ Fin m → Fin l ⊕ Fin m} (ha : IsPairing a ∅) :
    IsPairing (flipPartner a) ∅ := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · simp [flipPartner, ha.1]
  · simp only [flipPartner, Set.mem_empty_iff_false, iff_false]
    intro e
    have : a w.swap = w.swap := by
      have := congrArg Sum.swap e
      simpa using this
    exact Set.notMem_empty _ ((ha.2 _).1 this)

/-- The pairing of a diagram is a pairing without fixed points. -/
theorem isPairing_of_diagram (a : Diagram l m) : IsPairing a.1 ∅ :=
  ⟨a.2.1, fun w => by simpa using a.2.2.1 w⟩

end Matrix

/-! ### Stacking creates no crossing -/

section Crossingless

variable {W : Type*}

/-- No two pairs of the pairing `s` interlace along the positions `pos`: the pattern
`x < z < s x < s z` does not occur. Fixed points never take part in such a pattern. -/
def NonInterlacing (pos : W → ℕ) (s : W → W) : Prop :=
  ∀ x z, pos x < pos z → pos z < pos (s x) → pos (s x) < pos (s z) → False

variable {pos : W → ℕ} {s : W → W}

/-- A pair of a non-interlacing involution encloses a set of points that is stable under the
involution. -/
theorem NonInterlacing.stable (h : NonInterlacing pos s) (hpos : Function.Injective pos)
    (hs : ∀ w, s (s w) = w) {u v : W} (h1 : pos u < pos v) (h2 : pos v < pos (s u)) :
    pos u < pos (s v) ∧ pos (s v) < pos (s u) := by
  have hne1 : pos (s v) ≠ pos (s u) := fun hc => by
    have : v = u := by rw [← hs v, ← hs u, hpos hc]
    rw [this] at h1; exact lt_irrefl _ h1
  have hne2 : pos (s v) ≠ pos u := fun hc => by
    have : v = s u := by rw [← hs v, hpos hc]
    rw [this] at h2; exact lt_irrefl _ h2
  have h3 : ¬ pos (s u) < pos (s v) := fun hc => h u v h1 h2 hc
  have h4 : ¬ pos (s v) < pos u := fun hc => by
    refine h (s v) u hc ?_ ?_
    · rw [hs]; exact h1
    · rw [hs]; exact h2
  omega

/-- The arithmetic behind `NonInterlacing.splice`: six positions, where `Y < Y'` are neighbours,
`Q`, `Q'` are the partners of `Y`, `Y'`, and `E`, `E'` is a further pair lying outside
`[Y, Y']` that interlaces with neither old pair; then `E`, `E'` does not interlace with the new
pair `Q`, `Q'`. -/
theorem interlace_core (Y Y' Q Q' E E' : ℕ) (hYY' : Y < Y')
    (hE : E < Y ∨ Y' < E) (hE' : E' < Y ∨ Y' < E')
    (s1 : Q < E → E < Y → Q < E' ∧ E' < Y) (s2 : Y < E → E < Q → Y < E' ∧ E' < Q)
    (s3 : Q < E' → E' < Y → Q < E ∧ E < Y) (s4 : Y < E' → E' < Q → Y < E ∧ E < Q)
    (s5 : Q' < E → E < Y' → Q' < E' ∧ E' < Y') (s6 : Y' < E → E < Q' → Y' < E' ∧ E' < Q')
    (s7 : Q' < E' → E' < Y' → Q' < E ∧ E < Y') (s8 : Y' < E' → E' < Q' → Y' < E ∧ E < Q') :
    ¬(Q < E ∧ E < Q' ∧ Q' < E') ∧ ¬(Q' < E ∧ E < Q ∧ Q < E') ∧
      ¬(E < Q ∧ Q < E' ∧ E' < Q') ∧ ¬(E < Q' ∧ Q' < E' ∧ E' < Q) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

variable {y y' : W}

/-- The new pair created by splicing at two neighbouring points does not interlace with an old
pair. -/
theorem NonInterlacing.splice_aux (h : NonInterlacing pos s) (hpos : Function.Injective pos)
    (hs : ∀ w, s (s w) = w) (hlt : pos y < pos y')
    (hadj : ∀ w, pos y < pos w → pos w < pos y' → s w = w) {e : W} (he1 : e ≠ y) (he2 : e ≠ y')
    (he3 : s e ≠ y) (he4 : s e ≠ y') (he5 : s e ≠ e) :
    ¬(pos (s y) < pos e ∧ pos e < pos (s y') ∧ pos (s y') < pos (s e)) ∧
    ¬(pos (s y') < pos e ∧ pos e < pos (s y) ∧ pos (s y) < pos (s e)) ∧
    ¬(pos e < pos (s y) ∧ pos (s y) < pos (s e) ∧ pos (s e) < pos (s y')) ∧
    ¬(pos e < pos (s y') ∧ pos (s y') < pos (s e) ∧ pos (s e) < pos (s y)) := by
  have hE : pos e < pos y ∨ pos y' < pos e := by
    have h1 : pos e ≠ pos y := fun hc => he1 (hpos hc)
    have h2 : pos e ≠ pos y' := fun hc => he2 (hpos hc)
    have h3 : ¬(pos y < pos e ∧ pos e < pos y') := fun hc => he5 (hadj e hc.1 hc.2)
    omega
  have hE' : pos (s e) < pos y ∨ pos y' < pos (s e) := by
    have h1 : pos (s e) ≠ pos y := fun hc => he3 (hpos hc)
    have h2 : pos (s e) ≠ pos y' := fun hc => he4 (hpos hc)
    have h3 : ¬(pos y < pos (s e) ∧ pos (s e) < pos y') := fun hc => by
      have := hadj (s e) hc.1 hc.2
      rw [hs] at this; exact he5 this.symm
    omega
  have s1 := fun h1 h2 => h.stable hpos hs (u := s y) (v := e) h1 (by rw [hs]; exact h2)
  have s2 := fun h1 h2 => h.stable hpos hs (u := y) (v := e) h1 h2
  have s3 := fun h1 h2 => h.stable hpos hs (u := s y) (v := s e) h1 (by rw [hs]; exact h2)
  have s4 := fun h1 h2 => h.stable hpos hs (u := y) (v := s e) h1 h2
  have s5 := fun h1 h2 => h.stable hpos hs (u := s y') (v := e) h1 (by rw [hs]; exact h2)
  have s6 := fun h1 h2 => h.stable hpos hs (u := y') (v := e) h1 h2
  have s7 := fun h1 h2 => h.stable hpos hs (u := s y') (v := s e) h1 (by rw [hs]; exact h2)
  have s8 := fun h1 h2 => h.stable hpos hs (u := y') (v := s e) h1 h2
  simp only [hs] at s1 s2 s3 s4 s5 s6 s7 s8
  exact interlace_core (pos y) (pos y') (pos (s y)) (pos (s y')) (pos e) (pos (s e)) hlt hE hE'
    s1 s2 s3 s4 s5 s6 s7 s8

variable [DecidableEq W]

/-- Splicing a non-interlacing involution at two moved points with only fixed points between
them gives a non-interlacing function. -/
theorem NonInterlacing.splice (h : NonInterlacing pos s) (hpos : Function.Injective pos)
    (hs : ∀ w, s (s w) = w) (hy : s y ≠ y) (hy' : s y' ≠ y') (hlt : pos y < pos y')
    (hadj : ∀ w, pos y < pos w → pos w < pos y' → s w = w) :
    NonInterlacing pos (splice s y y') := by
  have hne : y ≠ y' := fun hc => by rw [hc] at hlt; exact lt_irrefl _ hlt
  have hl := (splice_left_right s y y').1
  have hr := (splice_left_right s y y').2
  intro x z hxz hzx hxz'
  have hx1 : x ≠ y := fun hc => by
    subst hc; rw [hl] at hzx; exact lt_asymm hxz hzx
  have hx2 : x ≠ y' := fun hc => by
    subst hc; rw [hr] at hzx; exact lt_asymm hxz hzx
  have hz1 : z ≠ y := fun hc => by
    subst hc; rw [hl] at hxz'; exact lt_asymm hzx hxz'
  have hz2 : z ≠ y' := fun hc => by
    subst hc; rw [hr] at hxz'; exact lt_asymm hzx hxz'
  by_cases hx3 : s x = y
  · have hxe : x = s y := by rw [← hx3, hs]
    have hyy' : s y ≠ y' := fun hc => hx2 (by rw [hxe, hc])
    have hyy'2 : s y' ≠ y := fun hc => hyy' (by rw [← hc, hs])
    subst hxe
    rw [splice_apply_left hs hy hyy'] at hzx hxz'
    by_cases hz3 : s z = y
    · have : z = s y := by rw [← hz3, hs]
      subst this; exact lt_irrefl _ hxz
    by_cases hz4 : s z = y'
    · have : z = s y' := by rw [← hz4, hs]
      subst this; exact lt_irrefl _ hzx
    rw [splice_of_ne hz1 hz2 hz3 hz4] at hxz'
    have hz5 : s z ≠ z := fun hc => by rw [hc] at hxz'; exact lt_asymm hzx hxz'
    exact (h.splice_aux hpos hs hlt hadj hz1 hz2 hz3 hz4 hz5).1 ⟨hxz, hzx, hxz'⟩
  by_cases hx4 : s x = y'
  · have hxe : x = s y' := by rw [← hx4, hs]
    have hyy'2 : s y' ≠ y := fun hc => hx1 (by rw [hxe, hc])
    have hyy' : s y ≠ y' := fun hc => hyy'2 (by rw [← hc, hs])
    subst hxe
    rw [splice_apply_right hs hy' hyy'2 hne] at hzx hxz'
    by_cases hz3 : s z = y
    · have : z = s y := by rw [← hz3, hs]
      subst this; exact lt_irrefl _ hzx
    by_cases hz4 : s z = y'
    · have : z = s y' := by rw [← hz4, hs]
      subst this; exact lt_irrefl _ hxz
    rw [splice_of_ne hz1 hz2 hz3 hz4] at hxz'
    have hz5 : s z ≠ z := fun hc => by rw [hc] at hxz'; exact lt_asymm hzx hxz'
    exact (h.splice_aux hpos hs hlt hadj hz1 hz2 hz3 hz4 hz5).2.1 ⟨hxz, hzx, hxz'⟩
  rw [splice_of_ne hx1 hx2 hx3 hx4] at hzx hxz'
  have hx5 : s x ≠ x := fun hc => by rw [hc] at hzx; exact lt_asymm hxz hzx
  by_cases hz3 : s z = y
  · have hze : z = s y := by rw [← hz3, hs]
    have hyy' : s y ≠ y' := fun hc => hz2 (by rw [hze, hc])
    subst hze
    rw [splice_apply_left hs hy hyy'] at hxz'
    exact (h.splice_aux hpos hs hlt hadj hx1 hx2 hx3 hx4 hx5).2.2.1 ⟨hxz, hzx, hxz'⟩
  by_cases hz4 : s z = y'
  · have hze : z = s y' := by rw [← hz4, hs]
    have hyy'2 : s y' ≠ y := fun hc => hz1 (by rw [hze, hc])
    subst hze
    rw [splice_apply_right hs hy' hyy'2 hne] at hxz'
    exact (h.splice_aux hpos hs hlt hadj hx1 hx2 hx3 hx4 hx5).2.2.2 ⟨hxz, hzx, hxz'⟩
  rw [splice_of_ne hz1 hz2 hz3 hz4] at hxz'
  exact h x z hxz hzx hxz'

variable {l m p : ℕ}

/-- Boundary positions are smaller than the number of boundary points, and distinct boundary
points have distinct positions. -/
theorem boundaryPos_lt_injective :
    (∀ x : Fin l ⊕ Fin m, boundaryPos x < l + m) ∧
      Function.Injective (boundaryPos : Fin l ⊕ Fin m → ℕ) := by
  refine ⟨?_, ?_⟩
  · rintro (i | j) <;> simp only [boundaryPos] <;> omega
  · rintro (i | j) (i' | j') h <;> simp only [boundaryPos] at h
    · exact congrArg _ (Fin.ext h)
    · omega
    · omega
    · exact congrArg _ (Fin.ext (by omega))

/-- Position of a boundary point of two strips about to be stacked: the boundary of the lower
strip is read first, then the boundary of the upper strip, so that the two copies of the `j`-th
middle point sit at `l + m - 1 - j` and at `l + m + j`. -/
def stackPos (l m p : ℕ) : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → ℕ
  | Sum.inl x => boundaryPos x
  | Sum.inr x => l + m + boundaryPos x

/-- Distinct points of the doubled boundary have distinct positions. -/
theorem stackPos_injective : Function.Injective (stackPos l m p) := by
  rintro (x | x) (x' | x') h <;> simp only [stackPos] at h
  · exact congrArg Sum.inl (boundaryPos_lt_injective.2 h)
  · have := boundaryPos_lt_injective.1 x; omega
  · have := boundaryPos_lt_injective.1 x'; omega
  · exact congrArg Sum.inr (boundaryPos_lt_injective.2 (by omega))

/-- The state of the stacking procedure when the middle points with index in `D` have been
joined: an involution whose fixed points are exactly the joined points, without interlacing
pairs. -/
def StackInv (D : Fin m → Prop)
    (s : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) : Prop :=
  (∀ w, s (s w) = w) ∧
    (∀ w, s w = w ↔ ∃ j, D j ∧ (w = Sum.inl (Sum.inr j) ∨ w = Sum.inr (Sum.inl j))) ∧
    NonInterlacing (stackPos l m p) s

/-- Two diagrams side by side, before any middle point is joined. -/
theorem stackInv_map {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    (hσ : IsDiagram σ) (hτ : IsDiagram τ) : StackInv (fun _ => False) (Sum.map σ τ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (x | x)
    · simp [hσ.1 x]
    · simp [hτ.1 x]
  · rintro (x | x)
    · simpa using hσ.2.1 x
    · simpa using hτ.2.1 x
  · rintro (x | x) (z | z) h1 h2 h3 <;> simp only [stackPos, Sum.map_inl, Sum.map_inr] at h1 h2 h3
    · exact hσ.2.2 x z h1 h2 h3
    · have := boundaryPos_lt_injective.1 (σ x); omega
    · have := boundaryPos_lt_injective.1 z; omega
    · exact hτ.2.2 x z (by omega) (by omega) (by omega)

/-- Joining the next middle point keeps the invariant. -/
theorem StackInv.splice {D : Fin m → Prop}
    {s : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)}
    (h : StackInv D s) {j : Fin m} (hj : ¬ D j) (hlt : ∀ j', j' < j → D j') :
    StackInv (fun j' => D j' ∨ j' = j) (splice s (Sum.inl (Sum.inr j)) (Sum.inr (Sum.inl j))) := by
  obtain ⟨hs, hfix, hni⟩ := h
  have hy : s (Sum.inl (Sum.inr j)) ≠ Sum.inl (Sum.inr j) := fun hc => by
    obtain ⟨j', hj', h' | h'⟩ := (hfix _).mp hc
    · simp only [Sum.inl.injEq, Sum.inr.injEq] at h'; exact hj (h' ▸ hj')
    · simp at h'
  have hy' : s (Sum.inr (Sum.inl j)) ≠ Sum.inr (Sum.inl j) := fun hc => by
    obtain ⟨j', hj', h' | h'⟩ := (hfix _).mp hc
    · simp at h'
    · simp only [Sum.inr.injEq, Sum.inl.injEq] at h'; exact hj (h' ▸ hj')
  have hne : (Sum.inl (Sum.inr j) : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) ≠ Sum.inr (Sum.inl j) := by
    simp
  have hpos : stackPos l m p (Sum.inl (Sum.inr j)) < stackPos l m p (Sum.inr (Sum.inl j)) := by
    simp only [stackPos, boundaryPos]; have := j.isLt; omega
  have hP := isPairing_splice (σ := s)
    (D := {w | ∃ j, D j ∧ (w = Sum.inl (Sum.inr j) ∨ w = Sum.inr (Sum.inl j))}) ⟨hs, hfix⟩
    (fun hc => hy ((hfix _).mpr hc)) (fun hc => hy' ((hfix _).mpr hc)) hne
  refine ⟨hP.1, fun w => ?_, ?_⟩
  · rw [hP.2]
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl | ⟨j', hj', h'⟩)
      · exact ⟨j, Or.inr rfl, Or.inl rfl⟩
      · exact ⟨j, Or.inr rfl, Or.inr rfl⟩
      · exact ⟨j', Or.inl hj', h'⟩
    · rintro ⟨j', hj' | rfl, h'⟩
      · exact Or.inr (Or.inr ⟨j', hj', h'⟩)
      · rcases h' with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
  · refine hni.splice stackPos_injective hs hy hy' hpos fun w h1 h2 => ?_
    rw [hfix]
    rcases w with (i | j') | (j' | k) <;> simp only [stackPos, boundaryPos] at h1 h2
    · have := i.isLt; have := j.isLt; omega
    · exact ⟨j', hlt j' (by rw [Fin.lt_def]; have := j.isLt; have := j'.isLt; omega), Or.inl rfl⟩
    · exact ⟨j', hlt j' (by rw [Fin.lt_def]; omega), Or.inr rfl⟩
    · have := k.isLt; have := j.isLt; omega

/-- Joining the middle points of a list in increasing order, when all other middle points have
been joined before, joins all of them and keeps the invariant. -/
theorem StackInv.foldl (L : List (Fin m)) :
    ∀ (D : Fin m → Prop)
      (s : ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) × ℕ),
      StackInv D s.1 → L.Pairwise (· < ·) → (∀ j ∈ L, ¬ D j) → (∀ j, D j ∨ j ∈ L) →
      StackInv (fun _ => True) ((L.map (midPair l m p)).foldl joinStep s).1 := by
  induction L with
  | nil =>
    intro D s h _ _ hall
    have : D = fun _ => True :=
      funext fun j => propext ⟨fun _ => trivial, fun _ => by simpa using hall j⟩
    simpa [this] using h
  | cons j L ih =>
    intro D s h hpw hnot hall
    rw [List.map_cons, List.foldl_cons]
    rw [List.pairwise_cons] at hpw
    refine ih (fun j' => D j' ∨ j' = j) _ ?_ hpw.2 ?_ ?_
    · refine StackInv.splice h (hnot j (List.mem_cons_self)) fun j' hj' => ?_
      rcases hall j' with h' | h'
      · exact h'
      · rcases List.mem_cons.mp h' with rfl | h''
        · exact absurd hj' (lt_irrefl _)
        · exact absurd (hpw.1 j' h'') (lt_asymm hj')
    · rintro j' hj' (h' | rfl)
      · exact hnot j' (List.mem_cons_of_mem _ hj') h'
      · exact lt_irrefl _ (hpw.1 _ hj')
    · intro j'
      rcases hall j' with h' | h'
      · exact Or.inl (Or.inl h')
      · rcases List.mem_cons.mp h' with rfl | h''
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h''

/-- When all middle points of two stacked diagrams have been joined, no two pairs interlace
along the doubled boundary. -/
theorem nonInterlacing_stackAll {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m}
    {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p} (hσ : IsDiagram σ) (hτ : IsDiagram τ) :
    NonInterlacing (stackPos l m p) (stackAll σ τ).1 :=
  (StackInv.foldl (List.finRange m) (fun _ => False) (Sum.map σ τ, 0) (stackInv_map hσ hτ)
    (List.pairwise_lt_finRange m) (fun _ _ h => h) fun j => Or.inr (List.mem_finRange j)).2.2

/-- The outer points lie along the doubled boundary in the order of the boundary of the stacked
strip. -/
theorem stackPos_outer_lt_iff (x z : Fin l ⊕ Fin p) :
    stackPos l m p (Sum.map Sum.inl Sum.inr x) < stackPos l m p (Sum.map Sum.inl Sum.inr z) ↔
      boundaryPos x < boundaryPos z := by
  rcases x with i | k <;> rcases z with i' | k' <;>
    simp only [stackPos, boundaryPos, Sum.map_inl, Sum.map_inr]
  · have := i.isLt; omega
  · have := i'.isLt; omega
  · omega

end Crossingless

/-! ### The laws of stacking, for all numbers of points -/

section Laws

variable {l m p q : ℕ}

/-- **Stacking two diagrams gives a diagram**, whatever the numbers of points on the three
edges: the pairing of `stack` is again an involution without fixed points and without
interlacing pairs. -/
theorem isDiagram_stack (a : Diagram l m) (b : Diagram m p) : IsDiagram (stack a.1 b.1).1 := by
  have ha := isPairing_of_diagram a
  have hb := isPairing_of_diagram b
  have hP := isPairing_stack ha hb
  have hni := nonInterlacing_stackAll a.2 b.2
  have hout := stackAll_outer ha hb (stack a.1 b.1).1 fun _ => rfl
  refine ⟨hP.1, fun x hx => Set.notMem_empty x ((hP.2 x).1 hx), fun x z h1 h2 h3 => ?_⟩
  refine hni (Sum.map Sum.inl Sum.inr x) (Sum.map Sum.inl Sum.inr z) ?_ ?_ ?_
  · exact (stackPos_outer_lt_iff x z).mpr h1
  · rw [hout]; exact (stackPos_outer_lt_iff _ _).mpr h2
  · rw [hout, hout]; exact (stackPos_outer_lt_iff _ _).mpr h3

/-- Stacking is associative on all pairings without fixed points, crossingless or not, and the
loop counts of the two ways of stacking three of them agree. -/
theorem stack_assoc_of_isPairing {a : Fin l ⊕ Fin m → Fin l ⊕ Fin m}
    {b : Fin m ⊕ Fin p → Fin m ⊕ Fin p} {c : Fin p ⊕ Fin q → Fin p ⊕ Fin q} (ha : IsPairing a ∅)
    (hb : IsPairing b ∅) (hc : IsPairing c ∅) :
    (stack (stack a b).1 c).1 = (stack a (stack b c).1).1 ∧
      (stack a b).2 + (stack (stack a b).1 c).2 = (stack b c).2 + (stack a (stack b c).1).2 := by
  have hab := isPairing_stack ha hb
  have hbc := isPairing_stack hb hc
  have e1 : colMatrix Bool a * colMatrix Bool b * colMatrix Bool c =
      2 ^ ((stack a b).2 + (stack (stack a b).1 c).2) •
        colMatrix Bool (stack (stack a b).1 c).1 := by
    rw [colMatrix_mul ha hb, Matrix.smul_mul, colMatrix_mul hab hc, smul_smul, ← pow_add,
      Fintype.card_bool]
  have e2 : colMatrix Bool a * (colMatrix Bool b * colMatrix Bool c) =
      2 ^ ((stack b c).2 + (stack a (stack b c).1).2) •
        colMatrix Bool (stack a (stack b c).1).1 := by
    rw [colMatrix_mul hb hc, Matrix.mul_smul, colMatrix_mul ha hbc, smul_smul, ← pow_add,
      Fintype.card_bool]
  rw [Matrix.mul_assoc, e2] at e1
  have h := eq_of_pow_smul_colMatrix_eq (isPairing_stack ha hbc) (isPairing_stack hab hc) e1
  exact ⟨h.2.symm, h.1.symm⟩

/-- **Stacking is associative**: the two ways of stacking three diagrams give the same pairing
and the same total number of closed loops. -/
theorem stack_assoc (a : Diagram l m) (b : Diagram m p) (c : Diagram p q) :
    (stack (stack a.1 b.1).1 c.1).1 = (stack a.1 (stack b.1 c.1).1).1 ∧
      (stack a.1 b.1).2 + (stack (stack a.1 b.1).1 c.1).2 =
        (stack b.1 c.1).2 + (stack a.1 (stack b.1 c.1).1).2 :=
  stack_assoc_of_isPairing (isPairing_of_diagram a) (isPairing_of_diagram b)
    (isPairing_of_diagram c)

/-- The identity pairing is a unit for stacking on both sides, on all pairings without fixed
points: nothing changes and no loop is closed. -/
theorem stack_idPartner_of_isPairing {a : Fin l ⊕ Fin m → Fin l ⊕ Fin m} (ha : IsPairing a ∅) :
    stack (idPartner l) a = (a, 0) ∧ stack a (idPartner m) = (a, 0) := by
  have e := colMatrix_mul (C := Bool) (isPairing_idPartner l) ha
  rw [colMatrix_idPartner, Matrix.one_mul, Fintype.card_bool] at e
  have e' : (2 : ℕ) ^ 0 • colMatrix Bool a =
      2 ^ (stack (idPartner l) a).2 • colMatrix Bool (stack (idPartner l) a).1 := by
    rw [pow_zero, one_smul]; exact e
  have h := eq_of_pow_smul_colMatrix_eq ha (isPairing_stack (isPairing_idPartner l) ha) e'
  have f := colMatrix_mul (C := Bool) ha (isPairing_idPartner m)
  rw [colMatrix_idPartner, Matrix.mul_one, Fintype.card_bool] at f
  have f' : (2 : ℕ) ^ 0 • colMatrix Bool a =
      2 ^ (stack a (idPartner m)).2 • colMatrix Bool (stack a (idPartner m)).1 := by
    rw [pow_zero, one_smul]; exact f
  have k := eq_of_pow_smul_colMatrix_eq ha (isPairing_stack ha (isPairing_idPartner m)) f'
  exact ⟨Prod.ext h.2.symm h.1.symm, Prod.ext k.2.symm k.1.symm⟩

/-- **The identity diagram below any diagram changes nothing** and closes no loop. -/
theorem stack_idPartner_left (a : Diagram l m) : stack (idPartner l) a.1 = (a.1, 0) :=
  (stack_idPartner_of_isPairing (isPairing_of_diagram a)).1

/-- **The identity diagram above any diagram changes nothing** and closes no loop. -/
theorem stack_idPartner_right (a : Diagram l m) : stack a.1 (idPartner m) = (a.1, 0) :=
  (stack_idPartner_of_isPairing (isPairing_of_diagram a)).2

/-- Reflection in a horizontal line reverses stacking and keeps the number of loops, on all
pairings without fixed points. -/
theorem stack_flipPartner_of_isPairing {a : Fin l ⊕ Fin m → Fin l ⊕ Fin m}
    {b : Fin m ⊕ Fin p → Fin m ⊕ Fin p} (ha : IsPairing a ∅) (hb : IsPairing b ∅) :
    stack (flipPartner b) (flipPartner a) = (flipPartner (stack a b).1, (stack a b).2) := by
  have e := colMatrix_mul (C := Bool) (isPairing_flipPartner hb) (isPairing_flipPartner ha)
  rw [colMatrix_flipPartner, colMatrix_flipPartner, ← Matrix.transpose_mul, colMatrix_mul ha hb,
    Matrix.transpose_smul, ← colMatrix_flipPartner] at e
  have h := eq_of_pow_smul_colMatrix_eq (isPairing_flipPartner (isPairing_stack ha hb))
    (isPairing_stack (isPairing_flipPartner hb) (isPairing_flipPartner ha)) e
  exact Prod.ext h.2.symm h.1.symm

/-- **Reflection reverses stacking**: the reflection of `b` above `a` is the reflection of `a`
above the reflection of `b`, with the same number of closed loops. -/
theorem stack_flipPartner (a : Diagram l m) (b : Diagram m p) :
    stack (flipPartner b.1) (flipPartner a.1) =
      (flipPartner (stack a.1 b.1).1, (stack a.1 b.1).2) :=
  stack_flipPartner_of_isPairing (isPairing_of_diagram a) (isPairing_of_diagram b)

open Classical in
/-- **The second component of `stack` counts the closed loops.**  Colour the bottom points of
the lower diagram by `cA` and the top points of the upper diagram by `cC`, and count the
colourings `β` of the middle points for which each of the two diagrams joins only points of one
colour.  There is none unless the stacked diagram joins only points of one colour, and then
there are `(number of colours) ^ (stack a b).2` of them: one free colour for each closed loop. -/
theorem card_colourings_stack {C : Type*} [Fintype C] [Nonempty C] (a : Diagram l m)
    (b : Diagram m p) (cA : Fin l → C) (cC : Fin p → C) :
    Fintype.card {β : Fin m → C // Compat a.1 (Sum.elim cA β) ∧ Compat b.1 (Sum.elim β cC)} =
      if Compat (stack a.1 b.1).1 (Sum.elim cA cC) then Fintype.card C ^ (stack a.1 b.1).2
      else 0 := by
  have h := congrFun (congrFun
    (colMatrix_mul (C := C) (isPairing_of_diagram a) (isPairing_of_diagram b)) cA) cC
  rw [Matrix.mul_apply, Matrix.smul_apply] at h
  simp only [colMatrix, wt, smul_eq_mul] at h
  have key : ∀ β : Fin m → C,
      (if Compat a.1 (Sum.elim cA β) ∧ Compat b.1 (Sum.elim β cC) then 1 else 0 : ℕ) =
        (if Compat a.1 (Sum.elim cA β) then 1 else 0) *
          (if Compat b.1 (Sum.elim β cC) then 1 else 0) := fun β => by
    by_cases h1 : Compat a.1 (Sum.elim cA β) <;> by_cases h2 : Compat b.1 (Sum.elim β cC) <;>
      simp [h1, h2]
  rw [Fintype.card_subtype, Finset.card_filter]
  simp only [key]
  rw [h]
  split_ifs <;> simp

open Classical in
/-- When the stack has no boundary point left, the number of colourings of the middle points
that are constant on every arc of the two diagrams is `(number of colours) ^ (stack a b).2`:
the second component of `stack` is the number of closed curves formed by the arcs. -/
theorem card_colourings_closed {C : Type*} [Fintype C] [Nonempty C] (a : Diagram 0 m)
    (b : Diagram m 0) :
    Fintype.card {β : Fin m → C //
        Compat a.1 (Sum.elim Fin.elim0 β) ∧ Compat b.1 (Sum.elim β Fin.elim0)} =
      Fintype.card C ^ (stack a.1 b.1).2 := by
  rw [card_colourings_stack, if_pos]
  intro w
  rcases w with w | w <;> exact w.elim0

end Laws

/-! ### The generators on any number of strands -/

section Generators

open Sum

variable {C : Type*} {l n : ℕ}

/-- The generator pairing joins the bottom points `i` and `i + 1`. -/
theorem cupCapPartner_inl_left (i : ℕ) (h : i + 1 < n) :
    cupCapPartner i h (inl ⟨i, Nat.lt_of_succ_lt h⟩) = inl ⟨i + 1, h⟩ := by
  simp [cupCapPartner]

/-- The generator pairing joins the bottom points `i + 1` and `i`. -/
theorem cupCapPartner_inl_right (i : ℕ) (h : i + 1 < n) :
    cupCapPartner i h (inl ⟨i + 1, h⟩) = inl ⟨i, Nat.lt_of_succ_lt h⟩ := by
  simp [cupCapPartner]

/-- The generator pairing joins the top points `i` and `i + 1`. -/
theorem cupCapPartner_inr_left (i : ℕ) (h : i + 1 < n) :
    cupCapPartner i h (inr ⟨i, Nat.lt_of_succ_lt h⟩) = inr ⟨i + 1, h⟩ := by
  simp [cupCapPartner]

/-- The generator pairing joins the top points `i + 1` and `i`. -/
theorem cupCapPartner_inr_right (i : ℕ) (h : i + 1 < n) :
    cupCapPartner i h (inr ⟨i + 1, h⟩) = inr ⟨i, Nat.lt_of_succ_lt h⟩ := by
  simp [cupCapPartner]

/-- Away from `i` and `i + 1` the generator pairing joins each bottom point to the top point
above it. -/
theorem cupCapPartner_inl_of_ne (i : ℕ) (h : i + 1 < n) (j : Fin n) (h1 : (j : ℕ) ≠ i)
    (h2 : (j : ℕ) ≠ i + 1) : cupCapPartner i h (inl j) = inr j := by
  simp [cupCapPartner, h1, h2]

/-- Away from `i` and `i + 1` the generator pairing joins each top point to the bottom point
below it. -/
theorem cupCapPartner_inr_of_ne (i : ℕ) (h : i + 1 < n) (j : Fin n) (h1 : (j : ℕ) ≠ i)
    (h2 : (j : ℕ) ≠ i + 1) : cupCapPartner i h (inr j) = inl j := by
  simp [cupCapPartner, h1, h2]

/-- The generator pairing is an involution. -/
theorem cupCapPartner_involutive (i : ℕ) (h : i + 1 < n) (x : Fin n ⊕ Fin n) :
    cupCapPartner i h (cupCapPartner i h x) = x := by
  rcases x with j | j
  · by_cases h1 : (j : ℕ) = i
    · have : j = ⟨i, Nat.lt_of_succ_lt h⟩ := Fin.ext h1
      subst this
      rw [cupCapPartner_inl_left, cupCapPartner_inl_right]
    · by_cases h2 : (j : ℕ) = i + 1
      · have : j = ⟨i + 1, h⟩ := Fin.ext h2
        subst this
        rw [cupCapPartner_inl_right, cupCapPartner_inl_left]
      · rw [cupCapPartner_inl_of_ne i h j h1 h2, cupCapPartner_inr_of_ne i h j h1 h2]
  · by_cases h1 : (j : ℕ) = i
    · have : j = ⟨i, Nat.lt_of_succ_lt h⟩ := Fin.ext h1
      subst this
      rw [cupCapPartner_inr_left, cupCapPartner_inr_right]
    · by_cases h2 : (j : ℕ) = i + 1
      · have : j = ⟨i + 1, h⟩ := Fin.ext h2
        subst this
        rw [cupCapPartner_inr_right, cupCapPartner_inr_left]
      · rw [cupCapPartner_inr_of_ne i h j h1 h2, cupCapPartner_inl_of_ne i h j h1 h2]

/-- The position of the partner of a boundary point under the generator pairing. -/
theorem boundaryPos_cupCapPartner (i : ℕ) (h : i + 1 < n) (x : Fin n ⊕ Fin n) :
    boundaryPos (cupCapPartner i h x) =
      if boundaryPos x = i then i + 1
      else if boundaryPos x = i + 1 then i
      else if boundaryPos x + i + 2 = 2 * n then boundaryPos x + 1
      else if boundaryPos x + i + 1 = 2 * n then boundaryPos x - 1
      else 2 * n - 1 - boundaryPos x := by
  have hl : ∀ k : Fin n, boundaryPos (inl k : Fin n ⊕ Fin n) = k := fun k => rfl
  have hr : ∀ k : Fin n, boundaryPos (inr k : Fin n ⊕ Fin n) = n + (n - 1 - k) := fun k => rfl
  rcases x with j | j
  · have hj := j.isLt
    by_cases h1 : (j : ℕ) = i
    · rw [cupCapPartner, if_pos h1, hl, hl, if_pos h1]
    · by_cases h2 : (j : ℕ) = i + 1
      · rw [cupCapPartner, if_neg h1, if_pos h2, hl, hl, if_neg h1, if_pos h2]
      · rw [cupCapPartner, if_neg h1, if_neg h2, hl, hr, if_neg h1, if_neg h2]
        split_ifs <;> omega
  · have hj := j.isLt
    by_cases h1 : (j : ℕ) = i
    · rw [cupCapPartner, if_pos h1, hr, hr]
      dsimp only
      split_ifs <;> omega
    · by_cases h2 : (j : ℕ) = i + 1
      · rw [cupCapPartner, if_neg h1, if_pos h2, hr, hr]
        dsimp only
        split_ifs <;> omega
      · rw [cupCapPartner, if_neg h1, if_neg h2, hl, hr]
        split_ifs <;> omega

/-- **On any number of strands the generators are diagrams**: for `i + 1 < n` there is a diagram
on `n` strands whose pairing is that of the generator `u_i`. -/
theorem exists_diagram_cupCapPartner_eq (n i : ℕ) (h : i + 1 < n) :
    ∃ d : Diagram n n, d.1 = cupCapPartner i h := by
  refine ⟨⟨cupCapPartner i h, cupCapPartner_involutive i h, fun x hx => ?_,
    fun x y hxy hyx hxx => ?_⟩, rfl⟩
  · have := congrArg boundaryPos hx
    rw [boundaryPos_cupCapPartner] at this
    have hlt := boundaryPos_lt_injective.1 x
    split_ifs at this <;> omega
  · rw [boundaryPos_cupCapPartner] at hyx hxx
    rw [boundaryPos_cupCapPartner] at hxx
    have hx := boundaryPos_lt_injective.1 x
    have hy := boundaryPos_lt_injective.1 y
    split_ifs at hyx hxx <;> omega

/-- The pairing of a generator is an involution without fixed points. -/
theorem isPairing_cupCapPartner (i : ℕ) (h : i + 1 < n) : IsPairing (cupCapPartner i h) ∅ := by
  obtain ⟨d, hd⟩ := exists_diagram_cupCapPartner_eq n i h
  rw [← hd]
  exact isPairing_of_diagram d

/-- If two colourings agree away from the two ends of one arc, the second gives one colour to
these two ends and the first is compatible with the pairing, then so is the second. -/
theorem compat_congr_of_arc {W : Type*} {σ : W → W} (hinv : ∀ w, σ (σ w) = w) {y y' : W}
    (hy : σ y = y') {c c' : W → C} (hc' : c' y = c' y')
    (h : ∀ w, w ≠ y → w ≠ y' → c w = c' w) (H : Compat σ c) : Compat σ c' := by
  have hy' : σ y' = y := by rw [← hy, hinv]
  intro v
  by_cases h1 : v = y
  · rw [h1, hy, hc']
  · by_cases h2 : v = y'
    · rw [h2, hy', hc']
    · have h3 : σ v ≠ y := fun e => h2 (by rw [← hinv v, e, hy])
      have h4 : σ v ≠ y' := fun e => h1 (by rw [← hinv v, e, hy'])
      rw [← h _ h3 h4, ← h _ h1 h2]
      exact H v

/-- A colouring of the bottom and top points is constant on the arcs of the generator `u_i`
exactly when the bottom points `i`, `i + 1` have one colour, the top points `i`, `i + 1` have
one colour, and every other bottom point has the colour of the top point above it. -/
theorem compat_cupCapPartner_iff (i : ℕ) (hi : i + 1 < n) (a z : Fin n → C) :
    Compat (cupCapPartner i hi) (Sum.elim a z) ↔
      a ⟨i, Nat.lt_of_succ_lt hi⟩ = a ⟨i + 1, hi⟩ ∧ z ⟨i, Nat.lt_of_succ_lt hi⟩ = z ⟨i + 1, hi⟩ ∧
        ∀ k : Fin n, (k : ℕ) ≠ i → (k : ℕ) ≠ i + 1 → a k = z k := by
  constructor
  · intro hc
    refine ⟨?_, ?_, fun k hk hk' => ?_⟩
    · have := hc (inl ⟨i, Nat.lt_of_succ_lt hi⟩)
      rw [cupCapPartner_inl_left] at this
      exact this.symm
    · have := hc (inr ⟨i, Nat.lt_of_succ_lt hi⟩)
      rw [cupCapPartner_inr_left] at this
      exact this.symm
    · have := hc (inl k)
      rw [cupCapPartner_inl_of_ne i hi k hk hk'] at this
      exact this.symm
  · rintro ⟨e1, e2, e3⟩ w
    rcases w with k | k
    · by_cases hk : (k : ℕ) = i
      · have : k = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext hk
        rw [this, cupCapPartner_inl_left]; exact e1.symm
      · by_cases hk' : (k : ℕ) = i + 1
        · have : k = ⟨i + 1, hi⟩ := Fin.ext hk'
          rw [this, cupCapPartner_inl_right]; exact e1
        · rw [cupCapPartner_inl_of_ne i hi k hk hk']; exact (e3 k hk hk').symm
    · by_cases hk : (k : ℕ) = i
      · have : k = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext hk
        rw [this, cupCapPartner_inr_left]; exact e2.symm
      · by_cases hk' : (k : ℕ) = i + 1
        · have : k = ⟨i + 1, hi⟩ := Fin.ext hk'
          rw [this, cupCapPartner_inr_right]; exact e2
        · rw [cupCapPartner_inr_of_ne i hi k hk hk']; exact e3 k hk hk'

/-- The colouring matrix of a pairing with an arc joining the top points `i`, `i + 1` absorbs
that of the generator `u_i` placed above it, at the price of the number of colours. -/
theorem colMatrix_mul_cupCapPartner [Fintype C] {w : Fin l ⊕ Fin n → Fin l ⊕ Fin n}
    (hw : IsPairing w ∅) (i : ℕ) (hi : i + 1 < n)
    (hwi : w (inr ⟨i, Nat.lt_of_succ_lt hi⟩) = inr ⟨i + 1, hi⟩) :
    colMatrix C w * colMatrix C (cupCapPartner i hi) = Fintype.card C • colMatrix C w := by
  classical
  ext x z
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [colMatrix]
  set I : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩ with hI
  set J : Fin n := ⟨i + 1, hi⟩ with hJ
  have hIJ : I ≠ J := by
    intro e
    have := congrArg Fin.val e
    simp [hI, hJ] at this
  by_cases hz : z I = z J
  · -- the middle colourings that contribute are `z` recoloured at `i`, `i + 1`
    let g : C → Fin n → C := fun c => Function.update (Function.update z I c) J c
    have hgI : ∀ c, g c I = c := fun c => by simp [g, hIJ]
    have hgJ : ∀ c, g c J = c := fun c => by simp [g]
    have hgk : ∀ c (k : Fin n), k ≠ I → k ≠ J → g c k = z k := fun c k h1 h2 => by
      simp [g, h1, h2]
    have hginj : Function.Injective g := fun c c' e => by
      have := congrFun e I
      rwa [hgI, hgI] at this
    have hu_g : ∀ c, wt (cupCapPartner i hi) (Sum.elim (g c) z) = 1 := by
      intro c
      unfold wt
      rw [if_pos]
      rw [compat_cupCapPartner_iff]
      refine ⟨?_, hz, fun k hk hk' => ?_⟩
      · exact (hgI c).trans (hgJ c).symm
      · exact hgk c k (fun e => hk (by rw [e])) (fun e => hk' (by rw [e]))
    have hw_g : ∀ c, wt w (Sum.elim x (g c)) = wt w (Sum.elim x z) := by
      intro c
      unfold wt
      have hiff : Compat w (Sum.elim x (g c)) ↔ Compat w (Sum.elim x z) := by
        constructor
        · refine compat_congr_of_arc hw.1 hwi ?_ ?_
          · simpa using hz
          · rintro (k | k) h1 h2
            · rfl
            · simp only [Sum.elim_inr]
              exact hgk c k (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))
        · refine compat_congr_of_arc hw.1 hwi ?_ ?_
          · simp [hgI, hgJ]
          · rintro (k | k) h1 h2
            · rfl
            · simp only [Sum.elim_inr]
              exact (hgk c k (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))).symm
      rw [show Compat w (Sum.elim x (g c)) = Compat w (Sum.elim x z) from propext hiff]
    have hzero : ∀ a : Fin n → C, a ∉ Finset.image g Finset.univ →
        wt w (Sum.elim x a) * wt (cupCapPartner i hi) (Sum.elim a z) = 0 := by
      intro a ha
      have : ¬ Compat (cupCapPartner i hi) (Sum.elim a z) := by
        intro hc
        obtain ⟨e1, e2, e3⟩ := (compat_cupCapPartner_iff i hi a z).1 hc
        apply ha
        rw [Finset.mem_image]
        refine ⟨a I, Finset.mem_univ _, ?_⟩
        funext k
        by_cases h1 : k = I
        · rw [h1, hgI]
        · by_cases h2 : k = J
          · rw [h2, hgJ]; exact e1
          · rw [hgk _ k h1 h2]
            refine (e3 k (fun e => h1 (Fin.ext e)) (fun e => h2 (Fin.ext e))).symm
      unfold wt
      rw [if_neg this, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image g Finset.univ))
      (fun a _ ha => hzero a ha), Finset.sum_image (fun c _ c' _ e => hginj e)]
    simp only [hu_g, hw_g, mul_one, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · have h0 : wt w (Sum.elim x z) = 0 := by
      unfold wt
      rw [if_neg]
      intro hc
      have := hc (inr I)
      rw [hwi] at this
      exact hz this.symm
    rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    have : ¬ Compat (cupCapPartner i hi) (Sum.elim a z) := by
      intro hc
      obtain ⟨e1, e2, e3⟩ := (compat_cupCapPartner_iff i hi a z).1 hc
      exact hz e2
    unfold wt
    rw [if_neg this, mul_zero]

/-- A pairing with an arc joining the top points `i`, `i + 1` absorbs the generator `u_i` stacked
on it. -/
theorem stack_cupCapPartner_of_isPairing {w : Fin l ⊕ Fin n → Fin l ⊕ Fin n}
    (hw : IsPairing w ∅) (i : ℕ) (hi : i + 1 < n)
    (hwi : w (inr ⟨i, Nat.lt_of_succ_lt hi⟩) = inr ⟨i + 1, hi⟩) :
    stack w (cupCapPartner i hi) = (w, 1) := by
  have hu := isPairing_cupCapPartner i hi
  have h1 := colMatrix_mul (C := Bool) hw hu
  rw [colMatrix_mul_cupCapPartner hw i hi hwi] at h1
  have h2 : (2 : ℕ) ^ 1 • colMatrix Bool w =
      2 ^ (stack w (cupCapPartner i hi)).2 • colMatrix Bool (stack w (cupCapPartner i hi)).1 := by
    rw [pow_one]
    simpa using h1
  have := eq_of_pow_smul_colMatrix_eq hw (isPairing_stack hw hu) h2
  exact Prod.ext this.2.symm this.1.symm

/-- **A diagram with an arc joining its top points `i` and `i + 1` absorbs the generator `u_i`
stacked on it**: the arc and the cap of the generator close one loop, and the diagram is left as
it was.  The width `l` of the bottom edge is arbitrary. -/
theorem stack_cupCapPartner_of_arc (w : Diagram l n) (i : ℕ) (hi : i + 1 < n)
    (hwi : w.1 (Sum.inr ⟨i, Nat.lt_of_succ_lt hi⟩) = Sum.inr ⟨i + 1, hi⟩) :
    stack w.1 (cupCapPartner i hi) = (w.1, 1) :=
  stack_cupCapPartner_of_isPairing (isPairing_of_diagram w) i hi hwi

/-- **The relation `u_i u_i = β u_i` on any number of strands**: stacking a generator on itself
gives the generator back and closes exactly one loop. -/
theorem stack_cupCapPartner_self (n i : ℕ) (hi : i + 1 < n) :
    stack (cupCapPartner i hi) (cupCapPartner i hi) = (cupCapPartner i hi, 1) :=
  stack_cupCapPartner_of_isPairing (isPairing_cupCapPartner i hi) i hi
    (cupCapPartner_inr_left i hi)

end Generators

end TemperleyLiebB.Sanity
