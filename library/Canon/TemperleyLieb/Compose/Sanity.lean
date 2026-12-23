import Canon.TemperleyLieb.Compose
import Canon.Lemmas.TemperleyLieb.StackLaws
import Canon.Lemmas.TemperleyLieb.Interchange
import Canon.Lemmas.TemperleyLieb.Presentation
import Canon.Lemmas.TemperleyLieb.Rainbow
import Canon.Lemmas.TemperleyLieb.Symmetries
import Canon.Lemmas.TemperleyLieb.Count
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tests for composition and juxtaposition of combinations of Temperley–Lieb diagrams

Examples: a cap composed with a cup is a closed loop and gives the loop value; the generator on
two strands squares to the loop value times itself; `u₁ u₂ u₁ = u₁` and `u₂ u₁ u₂ = u₂` on three
strands; the first and the third generator on four strands commute; the two zigzags of a cup and
a cap are a single strand.
Properties: composition is associative and unital, it is not commutative, and it satisfies the
interchange law with juxtaposition. Juxtaposition puts its second argument to the right, is
associative and has the empty diagram as a unit on both sides (`tensorLin_assoc_heq`,
`tensorLin_id_zero_right`, `tensorLin_id_zero_left_heq`). Every diagram on `n` strands is a product
of generators, with no power of the loop value (`diagram_induction_cupCap`,
`exists_foldl_compose_cupCap_eq_single`), and on any number of strands the generators satisfy
`uᵢ uᵢ = δ uᵢ`, `uᵢ uⱼ uᵢ = uᵢ` for neighbours and `uᵢ uⱼ = uⱼ uᵢ` otherwise; these relations
are complete: the combinations of diagrams on `n` strands form the algebra presented by the
generators and the relations (`existsUnique_linearMap_of_relations`). A composite between
different numbers of points, from `4` to `6` to `2`, without and with closed loops
(`compose_four_six_two`). With loop value
`-A² - A⁻²` the crossing `A · 1 + A⁻¹ · e`, extended to three strands by juxtaposition with a
strand, is invertible and satisfies the braid relation, and its twist is `-A³`.
The sources' cases: the complex numbers with any loop value `β`; the Laurent polynomials in `q`
with the loop value `q + q⁻¹`; the Laurent polynomials in `A` with the loop value `-A² - A⁻²`.
The linearisation functor, which sends a diagram with `i` circles to `δ ^ i` times the diagram,
preserves composition (`compose_lin`).
Duals: a combination of diagrams slides through the rainbow cap and comes out rotated by a half
turn, from either side, and rotating twice gives it back (`compose_tensorLin_rotLin`); the
rainbow cup and the rainbow cap on two strands are nested arcs and satisfy the zigzag identities;
closing on the left and closing on the right agree.
Three strands: there are five diagrams (`diagram_three_cases`), and all their products are
computed (`compose_three_u₁`, `compose_three_u₂`, `compose_three_d₂₀`, `compose_three_d₀₂`); each
product that closes a loop has exactly one factor `δ`. The identity and the generators are written
out as pairings of the boundary points, on three strands (`compose_three_pairings`) and on any
number of strands (`compose_cupCap_pairing`).
A closed loop that meets the middle line in four points counts once (`compose_one_long_loop`).
Symmetries stated by Ridout and Saint-Aubin after the definition: turning the diagrams upside
down is an antiautomorphism (`flipLin_compose_antiautomorphism`); the reflection in a vertical
line is an automorphism, which sends `uᵢ` to `u_{n - i}` (`mirrorLin_compose_automorphism`,
`mirrorLin_compose_cupCap`); and `uᵢ ↦ -uᵢ` is an isomorphism between the algebras with loop values
`δ` and `-δ` (`exists_linearEquiv_compose_neg`).
-/

namespace TemperleyLiebB.ComposeSanity

open Finsupp

/-! ### Diagrams used in the tests -/

/-- The cup: two points on the top edge joined by an arc, no bottom points. -/
def cup : Diagram 0 2 :=
  ⟨Sum.elim (fun x => Sum.inl x) (fun x => Sum.inr x.rev), by decide⟩

/-- The cap: two points on the bottom edge joined by an arc, no top points. -/
def cap : Diagram 2 0 :=
  ⟨Sum.elim (fun x => Sum.inl x.rev) (fun x => Sum.inr x), by decide⟩

/-- The generator on two strands. -/
def e : Diagram 2 2 :=
  Diagram.cupCap 0 (by decide)

/-- The first generator on three strands. -/
def u₁ : Diagram 3 3 :=
  Diagram.cupCap 0 (by decide)

/-- The second generator on three strands. -/
def u₂ : Diagram 3 3 :=
  Diagram.cupCap 1 (by decide)

/-- The first generator on four strands. -/
def v₁ : Diagram 4 4 :=
  Diagram.cupCap 0 (by decide)

/-- The third generator on four strands. -/
def v₃ : Diagram 4 4 :=
  Diagram.cupCap 2 (by decide)

/-! ### Stacking of diagrams -/

/-- A cap stacked on a cup leaves the empty diagram. -/
theorem comp_cup_cap : cup.comp cap = Diagram.id 0 := by decide

/-- A cap stacked on a cup closes one loop. -/
theorem loops_cup_cap : cup.loops cap = 1 := by decide

/-- A cup stacked on a cap is the generator on two strands. -/
theorem comp_cap_cup : cap.comp cup = e := by decide

/-- A cup stacked on a cap closes no loop. -/
theorem loops_cap_cup : cap.loops cup = 0 := by decide

/-- The generator stacked on itself is the generator. -/
theorem comp_e_e : e.comp e = e := by decide

/-- The generator stacked on itself closes one loop. -/
theorem loops_e_e : e.loops e = 1 := by decide

/-- `u₁ u₂ u₁ = u₁` as diagrams. -/
theorem comp_u₁_u₂_u₁ : (u₁.comp u₂).comp u₁ = u₁ := by decide

/-- No loop is closed in `u₁ u₂` or in `(u₁ u₂) u₁`. -/
theorem loops_u₁_u₂_u₁ : u₁.loops u₂ = 0 ∧ (u₁.comp u₂).loops u₁ = 0 := by decide

/-- `u₂ u₁ u₂ = u₂` as diagrams. -/
theorem comp_u₂_u₁_u₂ : (u₂.comp u₁).comp u₂ = u₂ := by decide

/-- No loop is closed in `u₂ u₁` or in `(u₂ u₁) u₂`. -/
theorem loops_u₂_u₁_u₂ : u₂.loops u₁ = 0 ∧ (u₂.comp u₁).loops u₂ = 0 := by decide

/-- Stacking is not commutative. -/
theorem comp_u₁_u₂_ne : u₁.comp u₂ ≠ u₂.comp u₁ := by decide

/-- The first and the third generator on four strands commute as diagrams. -/
theorem comp_v₁_v₃ : v₁.comp v₃ = v₃.comp v₁ := by decide

/-- No loop is closed in `v₁ v₃` or in `v₃ v₁`. -/
theorem loops_v₁_v₃ : v₁.loops v₃ = 0 ∧ v₃.loops v₁ = 0 := by decide

/-- In `u₁.comp u₂` the diagram `u₂` is on top: the arc on the top edge is that of `u₂`. -/
theorem comp_u₁_u₂_top : (u₁.comp u₂).1 (Sum.inr 1) = Sum.inr 2 := by decide

/-- The pairing of a diagram is an involution without fixed points. -/
theorem isPairing {m n : ℕ} (a : Diagram m n) : IsPairing a.1 ∅ :=
  ⟨a.2.1, fun w => by simpa using a.2.2.1 w⟩

/-! ### Composition -/

variable {k : Type*} [CommRing k] {l m n p q : ℕ}

/-- On two diagrams with coefficients, composition stacks the second on the first and
multiplies the coefficients and one factor `δ` for each closed loop. -/
theorem compose_single_single (δ : k) (a : Diagram l m) (b : Diagram m p) (r s : k) :
    compose δ (single a r) (single b s) = single (a.comp b) (r * s * δ ^ a.loops b) := by
  simp [compose, mul_assoc]

/-- A closed loop has the value `δ`: a cap composed with a cup is `δ` times the empty diagram. -/
theorem compose_cup_cap (δ : k) :
    compose δ (single cup 1) (single cap 1) = single (Diagram.id 0) δ := by
  rw [compose_single_single, comp_cup_cap, loops_cup_cap]
  simp

/-- A cup composed with a cap is the generator on two strands, without any factor. -/
theorem compose_cap_cup (δ : k) : compose δ (single cap 1) (single cup 1) = single e 1 := by
  rw [compose_single_single, comp_cap_cup, loops_cap_cup]
  simp

/-- The generator on two strands squares to `δ` times itself. -/
theorem compose_e_e (δ : k) : compose δ (single e 1) (single e 1) = single e δ := by
  rw [compose_single_single, comp_e_e, loops_e_e]
  simp

/-- With loop value `2` over the integers, `(3 e) (5 e) = 30 e`. -/
theorem compose_e_e_int :
    compose (2 : ℤ) (single e 3) (single e 5) = single e 30 := by
  rw [compose_single_single, comp_e_e, loops_e_e]
  norm_num

/-- `u₁ u₂ u₁ = u₁`, with no factor `δ`. -/
theorem compose_u₁_u₂_u₁ (δ : k) :
    compose δ (compose δ (single u₁ 1) (single u₂ 1)) (single u₁ 1) = single u₁ 1 := by
  rw [compose_single_single, compose_single_single, comp_u₁_u₂_u₁, loops_u₁_u₂_u₁.1,
    loops_u₁_u₂_u₁.2]
  simp

/-- `u₂ u₁ u₂ = u₂`, with no factor `δ`. -/
theorem compose_u₂_u₁_u₂ (δ : k) :
    compose δ (compose δ (single u₂ 1) (single u₁ 1)) (single u₂ 1) = single u₂ 1 := by
  rw [compose_single_single, compose_single_single, comp_u₂_u₁_u₂, loops_u₂_u₁_u₂.1,
    loops_u₂_u₁_u₂.2]
  simp

/-- Generators that are not neighbours commute: `u₁ u₃ = u₃ u₁` on four strands. -/
theorem compose_v₁_v₃ (δ : k) :
    compose δ (single v₁ 1) (single v₃ 1) = compose δ (single v₃ 1) (single v₁ 1) := by
  rw [compose_single_single, compose_single_single, comp_v₁_v₃, loops_v₁_v₃.1, loops_v₁_v₃.2]

/-- Composition is not commutative, even over the integers with loop value `1`. -/
theorem compose_u₁_u₂_ne :
    compose (1 : ℤ) (single u₁ 1) (single u₂ 1) ≠ compose (1 : ℤ) (single u₂ 1) (single u₁ 1) := by
  rw [compose_single_single, compose_single_single]
  intro h
  have h1 := (Finsupp.single_eq_single_iff _ _ _ _).1 h
  rcases h1 with ⟨h2, -⟩ | ⟨h2, -⟩
  · exact comp_u₁_u₂_ne h2
  · simp at h2

/-- Composition is associative. -/
theorem compose_assoc (δ : k) (x : Diagram l m →₀ k) (y : Diagram m p →₀ k)
    (z : Diagram p q →₀ k) : compose δ (compose δ x y) z = compose δ x (compose δ y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
    | single b s =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
      | single c t =>
        have h := stack_assoc (isPairing a) (isPairing b) (isPairing c)
        have h1 : (a.comp b).comp c = a.comp (b.comp c) := Subtype.ext h.2
        have h2 : a.loops b + (a.comp b).loops c = b.loops c + a.loops (b.comp c) := h.1
        rw [compose_single_single, compose_single_single, compose_single_single,
          compose_single_single, h1]
        congr 1
        calc r * s * δ ^ a.loops b * t * δ ^ (a.comp b).loops c
            = r * s * t * δ ^ (a.loops b + (a.comp b).loops c) := by rw [pow_add]; ring
          _ = r * s * t * δ ^ (b.loops c + a.loops (b.comp c)) := by rw [h2]
          _ = r * (s * t * δ ^ b.loops c) * δ ^ a.loops (b.comp c) := by rw [pow_add]; ring

/-- The identity diagram is a left unit for composition. -/
theorem compose_id_left (δ : k) (x : Diagram l m →₀ k) :
    compose δ (single (Diagram.id l) 1) x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    have h := stack_idPartner_left (isPairing a)
    have h1 : (Diagram.id l).comp a = a := Subtype.ext h.2
    have h2 : (Diagram.id l).loops a = 0 := h.1
    rw [compose_single_single, h1, h2]
    simp

/-- The identity diagram is a right unit for composition. -/
theorem compose_id_right (δ : k) (x : Diagram l m →₀ k) :
    compose δ x (single (Diagram.id m) 1) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    have h := stack_idPartner_right (isPairing a)
    have h1 : a.comp (Diagram.id m) = a := Subtype.ext h.2
    have h2 : a.loops (Diagram.id m) = 0 := h.1
    rw [compose_single_single, h1, h2]
    simp

/-! ### Juxtaposition -/

/-- One strand to the left of the generator on two strands is the second generator on three
strands: the second argument of `Diagram.tensor` is on the right. -/
theorem tensor_id_e : (Diagram.id 1).tensor e = u₂ := by decide

/-- One strand to the right of the generator on two strands is the first generator on three
strands. -/
theorem tensor_e_id : e.tensor (Diagram.id 1) = u₁ := by decide

/-- Two cups side by side are not nested: the first top point is joined to the second. -/
theorem tensor_cup_cup : (cup.tensor cup).1 (Sum.inr 0) = Sum.inr 1 := by decide

/-- Juxtaposition of diagrams is associative, here on four strands. -/
theorem tensor_assoc_example :
    ((Diagram.id 1).tensor e).tensor (Diagram.id 1) =
      (Diagram.id 1).tensor (e.tensor (Diagram.id 1)) := by
  decide

/-- Zigzag: a cup to the left of a strand, with a cap to the right of a strand stacked on it,
is a single strand. -/
theorem comp_zigzag_left :
    (cup.tensor (Diagram.id 1)).comp ((Diagram.id 1).tensor cap) = Diagram.id 1 := by decide

/-- The zigzag closes no loop. -/
theorem loops_zigzag_left :
    (cup.tensor (Diagram.id 1)).loops ((Diagram.id 1).tensor cap) = 0 := by decide

/-- The mirror zigzag: a cup to the right of a strand, with a cap to the left of a strand
stacked on it, is a single strand. -/
theorem comp_zigzag_right :
    ((Diagram.id 1).tensor cup).comp (cap.tensor (Diagram.id 1)) = Diagram.id 1 := by decide

/-- The mirror zigzag closes no loop. -/
theorem loops_zigzag_right :
    ((Diagram.id 1).tensor cup).loops (cap.tensor (Diagram.id 1)) = 0 := by decide

variable {l' m' n' p' m'' n'' : ℕ}

/-- Juxtaposition of diagrams is associative: the identification of `m + m' + m''` with
`m + (m' + m'')` carries the pairing of `(a ⊗ b) ⊗ c` to that of `a ⊗ (b ⊗ c)`. -/
theorem tensor_assoc (a : Diagram m n) (b : Diagram m' n') (c : Diagram m'' n'')
    (w : Fin (m + m' + m'') ⊕ Fin (n + n' + n'')) :
    Sum.map (Fin.cast (Nat.add_assoc m m' m'')) (Fin.cast (Nat.add_assoc n n' n''))
        (((a.tensor b).tensor c).1 w) =
      (a.tensor (b.tensor c)).1
        (Sum.map (Fin.cast (Nat.add_assoc m m' m'')) (Fin.cast (Nat.add_assoc n n' n'')) w) :=
  assocCast_tensorPartner a.1 b.1 c.1 w

/-- On two diagrams with coefficients, juxtaposition places the second to the right of the
first and multiplies the coefficients. -/
theorem tensorLin_single_single (a : Diagram m n) (b : Diagram m' n') (r s : k) :
    tensorLin (single a r) (single b s) = single (a.tensor b) (r * s) := by
  simp [tensorLin]

/-- One strand to the left of the generator is the second generator on three strands. -/
theorem tensorLin_id_e :
    tensorLin (single (Diagram.id 1) (1 : k)) (single e 1) = single u₂ 1 := by
  rw [tensorLin_single_single, tensor_id_e, mul_one]

/-- One strand to the right of the generator is the first generator on three strands. -/
theorem tensorLin_e_id :
    tensorLin (single e (1 : k)) (single (Diagram.id 1) 1) = single u₁ 1 := by
  rw [tensorLin_single_single, tensor_e_id, mul_one]

/-- Juxtaposition multiplies coefficients: `(2 e) ⊗ (3 · 1) = 6 u₁` over the integers. -/
theorem tensorLin_int :
    tensorLin (single e (2 : ℤ)) (single (Diagram.id 1) 3) = single u₁ 6 := by
  rw [tensorLin_single_single, tensor_e_id]
  norm_num

/-- Identity morphisms side by side form an identity morphism. -/
theorem tensorLin_id_id (a b : ℕ) :
    tensorLin (single (Diagram.id a) (1 : k)) (single (Diagram.id b) 1) =
      single (Diagram.id (a + b)) 1 := by
  have h : (Diagram.id a).tensor (Diagram.id b) = Diagram.id (a + b) :=
    Subtype.ext (tensorPartner_idPartner a b)
  rw [tensorLin_single_single, h, mul_one]

/-- Interchange law: composing two juxtapositions gives the juxtaposition of the two
composites, so the closed loops of the two halves are counted together. -/
theorem compose_tensorLin (δ : k) (x : Diagram l m →₀ k) (y : Diagram m p →₀ k)
    (x' : Diagram l' m' →₀ k) (y' : Diagram m' p' →₀ k) :
    compose δ (tensorLin x x') (tensorLin y y') =
      tensorLin (compose δ x y) (compose δ x' y') := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
    | single b s =>
      induction x' using Finsupp.induction_linear with
      | zero => simp
      | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
      | single a' r' =>
        induction y' using Finsupp.induction_linear with
        | zero => simp
        | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
        | single b' s' =>
          have h := stack_tensorPartner (isPairing a) (isPairing b) (isPairing a') (isPairing b')
          have h1 : (a.tensor a').comp (b.tensor b') = (a.comp b).tensor (a'.comp b') :=
            Subtype.ext h.2
          have h2 : (a.tensor a').loops (b.tensor b') = a.loops b + a'.loops b' := h.1
          rw [tensorLin_single_single, tensorLin_single_single, compose_single_single,
            compose_single_single, compose_single_single, tensorLin_single_single, h1, h2,
            pow_add]
          congr 1
          ring

/-- Two closed loops side by side have the value `δ ^ 2`. -/
theorem compose_two_loops (δ : k) :
    compose δ (tensorLin (single cup 1) (single cup 1))
        (tensorLin (single cap 1) (single cap 1)) =
      single (Diagram.id 0) (δ ^ 2) := by
  rw [compose_tensorLin, compose_cup_cap, tensorLin_single_single]
  have h : (Diagram.id 0).tensor (Diagram.id 0) = Diagram.id 0 := by decide
  rw [h]
  congr 1
  ring

/-- Zigzag identity: a cup to the left of a strand composed with a cap to the right of a strand
is the identity on one strand, with no factor `δ`. -/
theorem compose_zigzag_left (δ : k) :
    compose δ (tensorLin (single cup 1) (single (Diagram.id 1) 1))
        (tensorLin (single (Diagram.id 1) 1) (single cap 1)) =
      single (Diagram.id 1) 1 := by
  rw [tensorLin_single_single, tensorLin_single_single]
  refine (compose_single_single δ (cup.tensor (Diagram.id 1)) ((Diagram.id 1).tensor cap)
    _ _).trans ?_
  rw [comp_zigzag_left, loops_zigzag_left]
  simp

/-- The mirror zigzag identity: a cup to the right of a strand composed with a cap to the left
of a strand is the identity on one strand, with no factor `δ`. -/
theorem compose_zigzag_right (δ : k) :
    compose δ (tensorLin (single (Diagram.id 1) 1) (single cup 1))
        (tensorLin (single cap 1) (single (Diagram.id 1) 1)) =
      single (Diagram.id 1) 1 := by
  rw [tensorLin_single_single, tensorLin_single_single]
  refine (compose_single_single δ ((Diagram.id 1).tensor cup) (cap.tensor (Diagram.id 1))
    _ _).trans ?_
  rw [comp_zigzag_right, loops_zigzag_right]
  simp

/-! ### Every diagram is a product of generators -/

/-- **Every diagram on `n` strands is a product of generators** (Ridout–Saint-Aubin,
Lemma 2.1), as an induction principle: a property of diagrams on `n` strands that holds for the
identity diagram, and passes from `d` to `d` with a generator composed on top whenever no loop is
closed, holds for every diagram. -/
theorem diagram_induction_cupCap {n : ℕ} {P : Diagram n n → Prop} (hid : P (Diagram.id n))
    (hstep : ∀ (d : Diagram n n) (i : ℕ) (hi : i + 1 < n), P d →
      d.loops (Diagram.cupCap i hi) = 0 → P (d.comp (Diagram.cupCap i hi)))
    (d : Diagram n n) : P d := by
  have key : ∀ hf : IsDiagram d.1, P ⟨d.1, hf⟩ := by
    refine induction_cupCapPartner (P := fun f => ∀ hf : IsDiagram f, P ⟨f, hf⟩) ?_ ?_ d.2
    · intro _
      exact hid
    · intro f i hi hf ih hloop _
      exact hstep ⟨f, hf⟩ i hi (ih hf) hloop
  exact key d.2

/-- **Every diagram is a word in the generators**, with no power of the loop value: for each
diagram `d` on `n` strands there is a list of indices `j₁, …, jᵣ` of generators such that
composing the identity diagram with the generators `u_{j₁}, …, u_{jᵣ}` in turn gives `d`. -/
theorem exists_foldl_compose_cupCap_eq_single (δ : k) {n : ℕ} (d : Diagram n n) :
    ∃ L : List (Fin (n - 1)),
      L.foldl (fun x (j : Fin (n - 1)) => compose δ x
          (single (Diagram.cupCap (j : ℕ) (Nat.add_lt_of_lt_sub j.isLt)) 1))
        (single (Diagram.id n) 1) = single d 1 := by
  induction d using diagram_induction_cupCap with
  | hid => exact ⟨[], rfl⟩
  | hstep d i hi ih hloop =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨L ++ [⟨i, Nat.lt_sub_of_add_lt hi⟩], ?_⟩
    rw [List.foldl_append, hL, List.foldl_cons, List.foldl_nil, compose_single_single, hloop]
    simp

/-- On three strands the word `u₁ u₂` gives the diagram `u₁.comp u₂`, and on two strands the
empty word and the word `e` give the two diagrams. -/
theorem foldl_compose_cupCap_examples (δ : k) :
    compose δ (compose δ (single (Diagram.id 3) 1) (single u₁ 1)) (single u₂ 1) =
        single (u₁.comp u₂) 1 ∧
      ∀ d : Diagram 2 2, d = Diagram.id 2 ∨ single d (1 : k) =
        compose δ (single (Diagram.id 2) 1) (single e 1) := by
  refine ⟨?_, ?_⟩
  · rw [compose_id_left, compose_single_single, (loops_u₁_u₂_u₁).1]
    simp
  · intro d
    have h : d = Diagram.id 2 ∨ d = e := by
      revert d
      decide
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by rw [compose_id_left])

/-! ### The relations of the generators on any number of strands -/

/-- Relation (2.4a) for every generator on any number of strands: a generator composed with
itself closes one loop, `uᵢ uᵢ = δ uᵢ`. -/
theorem compose_cupCap_self (δ : k) {n : ℕ} (i : ℕ) (h : i + 1 < n) :
    compose δ (single (Diagram.cupCap i h) 1) (single (Diagram.cupCap i h) 1) =
      single (Diagram.cupCap i h) δ := by
  have hs : stack (cupCapPartner i h) (cupCapPartner i h) = (cupCapPartner i h, 1) :=
    (isCupCapAt_cupCapPartner i h).stack_self (isPairing_cupCapPartner i h)
  have h1 : (Diagram.cupCap i h).comp (Diagram.cupCap i h) = Diagram.cupCap i h :=
    Subtype.ext (congrArg Prod.fst hs)
  have h2 : (Diagram.cupCap i h).loops (Diagram.cupCap i h) = 1 := congrArg Prod.snd hs
  rw [compose_single_single, h1, h2]
  simp

/-- The generator `uᵢ` on `n` strands is the diagram with an arc joining the bottom points `i`
and `i + 1`, an arc joining the top points `i` and `i + 1`, and a vertical strand at every other
place; the identity diagram has vertical strands only; and on this pairing `uᵢ uᵢ = δ uᵢ`. -/
theorem compose_cupCap_pairing (δ : k) {n : ℕ} (i : ℕ) (h : i + 1 < n) :
    (∀ j : Fin n, (Diagram.id n).1 (Sum.inl j) = Sum.inr j) ∧
      (Diagram.cupCap i h).1 (Sum.inl ⟨i, Nat.lt_of_succ_lt h⟩) = Sum.inl ⟨i + 1, h⟩ ∧
      (Diagram.cupCap i h).1 (Sum.inr ⟨i, Nat.lt_of_succ_lt h⟩) = Sum.inr ⟨i + 1, h⟩ ∧
      (∀ j : Fin n, (j : ℕ) ≠ i → (j : ℕ) ≠ i + 1 →
        (Diagram.cupCap i h).1 (Sum.inl j) = Sum.inr j) ∧
      compose δ (single (Diagram.cupCap i h) 1) (single (Diagram.cupCap i h) 1) =
        single (Diagram.cupCap i h) δ :=
  ⟨fun _ => rfl, cupCapPartner_inl_left i h, cupCapPartner_inr_left i h,
    cupCapPartner_inl_of_ne i h, compose_cupCap_self δ i h⟩

/-- The product of the source's example of one closed loop: on three strands, `u₁ u₁ = δ u₁`. -/
theorem compose_u₁_u₁ (δ : k) : compose δ (single u₁ 1) (single u₁ 1) = single u₁ δ :=
  compose_cupCap_self δ 0 (by decide)

/-- Relation (2.4b) for neighbouring generators on any number of strands: `uᵢ uⱼ uᵢ = uᵢ` when
`j = i ± 1`, with no factor `δ`. -/
theorem compose_cupCap_braid (δ : k) {n : ℕ} (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n)
    (hij : j = i + 1 ∨ i = j + 1) :
    compose δ (compose δ (single (Diagram.cupCap i hi) 1) (single (Diagram.cupCap j hj) 1))
        (single (Diagram.cupCap i hi) 1) = single (Diagram.cupCap i hi) 1 := by
  have hu := isPairing_cupCapPartner i hi
  have hv := isPairing_cupCapPartner j hj
  have cu := isCupCapAt_cupCapPartner i hi
  have cv := isCupCapAt_cupCapPartner j hj
  have B : (stack (cupCapPartner i hi) (cupCapPartner j hj)).2 = 0 ∧
      stack (stack (cupCapPartner i hi) (cupCapPartner j hj)).1 (cupCapPartner i hi) =
        (cupCapPartner i hi, 0) := by
    rcases hij with rfl | rfl
    · exact (stack_cupCap_braid_general hv hu cv cu).2
    · exact (stack_cupCap_braid_general hu hv cu cv).1
  obtain ⟨b1, b2⟩ := B
  have e1 : (Diagram.cupCap i hi).loops (Diagram.cupCap j hj) = 0 := b1
  have e2 : ((Diagram.cupCap i hi).comp (Diagram.cupCap j hj)).comp (Diagram.cupCap i hi) =
      Diagram.cupCap i hi := Subtype.ext (congrArg Prod.fst b2)
  have e3 : ((Diagram.cupCap i hi).comp (Diagram.cupCap j hj)).loops (Diagram.cupCap i hi) = 0 :=
    congrArg Prod.snd b2
  rw [compose_single_single, compose_single_single, e1, e2, e3]
  simp

/-- Two generators that are not neighbours commute as diagrams, on any number of strands, and
stacking them closes no loop. -/
theorem stack_cupCapPartner_comm : ∀ {n : ℕ} (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n),
    i + 1 < j →
      stack (cupCapPartner i hi) (cupCapPartner j hj) =
          stack (cupCapPartner j hj) (cupCapPartner i hi) ∧
        (stack (cupCapPartner i hi) (cupCapPartner j hj)).2 = 0 := by
  intro n
  induction n with
  | zero => intro i j hi; omega
  | succ m ih =>
    intro i j hi hj hij
    by_cases h : j + 1 < m
    · obtain ⟨e1, e2⟩ := ih i j (by omega) h hij
      have hI := isPairing_idPartner 1
      have hui := isPairing_cupCapPartner (n := m) i (by omega)
      have huj := isPairing_cupCapPartner (n := m) j h
      have ei : cupCapPartner (n := m + 1) i hi =
          tensorPartner (cupCapPartner (n := m) i (by omega)) (idPartner 1) :=
        IsCupCapAt.eq (isPairing_cupCapPartner i hi) (isPairing_tensorPartner hui hI)
          (isCupCapAt_cupCapPartner i hi)
          ((isCupCapAt_cupCapPartner (n := m) i (by omega)).tensorPartner_idPartner 1)
      have ej : cupCapPartner (n := m + 1) j hj =
          tensorPartner (cupCapPartner (n := m) j h) (idPartner 1) :=
        IsCupCapAt.eq (isPairing_cupCapPartner j hj) (isPairing_tensorPartner huj hI)
          (isCupCapAt_cupCapPartner j hj)
          ((isCupCapAt_cupCapPartner (n := m) j h).tensorPartner_idPartner 1)
      obtain ⟨a1, a2⟩ := stack_tensorPartner hui huj hI hI
      obtain ⟨b1, b2⟩ := stack_tensorPartner huj hui hI hI
      rw [ei, ej]
      refine ⟨Prod.ext ?_ ?_, ?_⟩
      · rw [a2, b2, e1]
      · rw [a1, b1, e1]
      · rw [a1, e2, (stack_idPartner_left hI).1]
    · obtain rfl : m = j + 1 := by omega
      have hI := isPairing_idPartner 1
      have hf := isPairing_cupCapPartner (n := j) i hij
      have hc := (isCupCapAt_cupCapPartner (n := j) i hij).tensorPartner_idPartner 1
      have ei : cupCapPartner (n := j + 1 + 1) i hi =
          tensorPartner (tensorPartner (cupCapPartner (n := j) i hij) (idPartner 1))
            (idPartner 1) :=
        IsCupCapAt.eq (isPairing_cupCapPartner i hi)
          (isPairing_tensorPartner (isPairing_tensorPartner hf hI) hI)
          (isCupCapAt_cupCapPartner i hi)
          (hc.tensorPartner_idPartner 1)
      obtain ⟨c1, c2⟩ := stack_cupCap_comm hf (isPairing_cupCapPartner j hj)
        (isCupCapAt_cupCapPartner j hj)
      rw [ei, c1, c2]
      exact ⟨rfl, rfl⟩

/-- Relation (2.4c) on any number of strands: generators that are not neighbours commute. -/
theorem compose_cupCap_comm (δ : k) {n : ℕ} (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n)
    (hij : i + 1 < j) :
    compose δ (single (Diagram.cupCap i hi) 1) (single (Diagram.cupCap j hj) 1) =
      compose δ (single (Diagram.cupCap j hj) 1) (single (Diagram.cupCap i hi) 1) := by
  obtain ⟨e1, e2⟩ := stack_cupCapPartner_comm i j hi hj hij
  have h1 : (Diagram.cupCap i hi).comp (Diagram.cupCap j hj) =
      (Diagram.cupCap j hj).comp (Diagram.cupCap i hi) := Subtype.ext (congrArg Prod.fst e1)
  have h2 : (Diagram.cupCap i hi).loops (Diagram.cupCap j hj) =
      (Diagram.cupCap j hj).loops (Diagram.cupCap i hi) := congrArg Prod.snd e1
  rw [compose_single_single, compose_single_single, h1, h2]

/-! ### Unit and associativity of juxtaposition -/

/-- The empty diagram is a right unit of juxtaposition. -/
theorem tensorLin_id_zero_right (x : Diagram m n →₀ k) :
    tensorLin x (single (Diagram.id 0) 1) = x := by
  have key : ∀ a : Diagram m n, a.tensor (Diagram.id 0) = a := by
    intro a
    refine Subtype.ext (funext fun w => ?_)
    obtain ⟨w, rfl⟩ := (tensorEquiv m n 0 0).surjective w
    rcases w with u | v
    · show tensorPartner a.1 (idPartner 0) _ = _
      rw [tensorPartner_apply, Sum.map_inl]
      have h : ∀ u : Fin m ⊕ Fin n, tensorEquiv m n 0 0 (Sum.inl u) = u := by
        rintro (i | j)
        · rfl
        · rfl
      rw [h, h]
    · rcases v with i | i <;> exact i.elim0
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy]
  | single a r => rw [tensorLin_single_single, key, mul_one]

/-- Juxtaposition is associative: with a third factor on one strand the two bracketings have the
same type (`m + m' + 1` is `m + (m' + 1)`), and they are equal. -/
theorem tensorLin_assoc_one {m' n' : ℕ} (x : Diagram m n →₀ k) (y : Diagram m' n' →₀ k)
    (z : Diagram 1 1 →₀ k) : tensorLin (tensorLin x y) z = tensorLin x (tensorLin y z) := by
  have key : ∀ (a : Diagram m n) (b : Diagram m' n') (c : Diagram 1 1),
      (a.tensor b).tensor c = a.tensor (b.tensor c) := by
    intro a b c
    refine Subtype.ext (funext fun w => ?_)
    have hc : ∀ w : Fin (m + m' + 1) ⊕ Fin (n + n' + 1), assocCast m n m' n' 1 1 w = w := by
      rintro (i | j)
      · rfl
      · rfl
    have := assocCast_tensorPartner a.1 b.1 c.1 w
    rwa [hc, hc] at this
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | single b r' =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | single c r'' =>
        rw [tensorLin_single_single, tensorLin_single_single, tensorLin_single_single,
          tensorLin_single_single, key, mul_assoc]

/-! ### The braiding -/

/-- The crossing of two strands: `A` times the identity plus `A'` times the generator, where
`A'` stands for the inverse of `A`. -/
noncomputable def crossing (A A' : k) : Diagram 2 2 →₀ k :=
  single (Diagram.id 2) A + single e A'

/-- The crossing of the first two of three strands: a crossing with one strand to its right
(`σ ⊗ 1`). -/
noncomputable abbrev crossing₁ (A A' : k) : Diagram 3 3 →₀ k :=
  tensorLin (crossing A A') (single (Diagram.id 1) 1)

/-- The crossing of the last two of three strands: a crossing with one strand to its left
(`1 ⊗ σ`). -/
noncomputable abbrev crossing₂ (A A' : k) : Diagram 3 3 →₀ k :=
  tensorLin (single (Diagram.id 1) 1) (crossing A A')

/-- A crossing with one strand to its right, and with one strand to its left, on three
strands. -/
theorem tensorLin_crossing (A A' : k) :
    tensorLin (crossing A A') (single (Diagram.id 1) 1) =
        A • single (Diagram.id 3) 1 + A' • single u₁ 1 ∧
      tensorLin (single (Diagram.id 1) 1) (crossing A A') =
        A • single (Diagram.id 3) 1 + A' • single u₂ 1 := by
  have h1 : (Diagram.id 2).tensor (Diagram.id 1) = Diagram.id 3 := by decide
  have h2 : (Diagram.id 1).tensor (Diagram.id 2) = Diagram.id 3 := by decide
  refine ⟨?_, ?_⟩
  · rw [crossing, map_add, LinearMap.add_apply, tensorLin_single_single,
      tensorLin_single_single, h1, tensor_e_id, mul_one, mul_one, smul_single_one,
      smul_single_one]
  · rw [crossing, map_add, tensorLin_single_single, tensorLin_single_single, h2, tensor_id_e,
      one_mul, one_mul, smul_single_one, smul_single_one]

/-- With loop value `-A² - A⁻²`, the crossing with `A` and `A⁻¹` exchanged is inverse to the
crossing. -/
theorem compose_crossing_crossing (A A' : k) (h : A * A' = 1) :
    compose (-A ^ 2 - A' ^ 2) (crossing A A') (crossing A' A) = single (Diagram.id 2) 1 := by
  have r : ∀ δ : k, compose δ (single e 1) (single e 1) = δ • single e 1 := fun δ => by
    rw [compose_e_e, smul_single_one]
  have hs : ∀ a b : k, crossing a b = a • single (Diagram.id 2) 1 + b • single e 1 := fun a b => by
    rw [crossing, smul_single_one, smul_single_one]
  have key : ∀ δ : k, compose δ (crossing A A') (crossing A' A) =
      (A * A') • single (Diagram.id 2) 1 + (A ^ 2 + A' ^ 2 + A * A' * δ) • single e 1 := by
    intro δ
    simp only [hs, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, compose_id_left,
      compose_id_right, r]
    module
  have c : A ^ 2 + A' ^ 2 + A * A' * (-A ^ 2 - A' ^ 2) = 0 := by
    linear_combination (-(A ^ 2 + A' ^ 2)) * h
  rw [key, c, h, zero_smul, add_zero, one_smul]

/-- **The braid relation** for the crossing on three strands, with loop value `-A² - A⁻²`:
`(σ ⊗ 1)(1 ⊗ σ)(σ ⊗ 1) = (1 ⊗ σ)(σ ⊗ 1)(1 ⊗ σ)`. -/
theorem compose_crossing_braid (A A' : k) (h : A * A' = 1) :
    compose (-A ^ 2 - A' ^ 2)
        (compose (-A ^ 2 - A' ^ 2) (crossing₁ A A') (crossing₂ A A')) (crossing₁ A A') =
      compose (-A ^ 2 - A' ^ 2)
        (compose (-A ^ 2 - A' ^ 2) (crossing₂ A A') (crossing₁ A A')) (crossing₂ A A') := by
  have r1 : ∀ δ : k, compose δ (single u₁ 1) (single u₁ 1) = δ • single u₁ 1 := fun δ => by
    rw [compose_u₁_u₁, smul_single_one]
  have r2 : ∀ δ : k, compose δ (single u₂ 1) (single u₂ 1) = δ • single u₂ 1 := fun δ => by
    rw [smul_single_one]
    exact compose_cupCap_self δ 1 (by decide : 1 + 1 < 3)
  have hc : A ^ 2 * A' + A * A' ^ 2 * (-A ^ 2 - A' ^ 2) + A' ^ 3 = 0 := by
    linear_combination (-(A ^ 2 * A' + A' ^ 3)) * h
  rw [show crossing₁ A A' = _ from (tensorLin_crossing A A').1,
    show crossing₂ A A' = _ from (tensorLin_crossing A A').2]
  have key : ∀ δ : k,
      compose δ (compose δ (A • single (Diagram.id 3) 1 + A' • single u₁ 1)
          (A • single (Diagram.id 3) 1 + A' • single u₂ 1))
        (A • single (Diagram.id 3) 1 + A' • single u₁ 1) =
      compose δ (compose δ (A • single (Diagram.id 3) 1 + A' • single u₂ 1)
          (A • single (Diagram.id 3) 1 + A' • single u₁ 1))
        (A • single (Diagram.id 3) 1 + A' • single u₂ 1) +
        (A ^ 2 * A' + A * A' ^ 2 * δ + A' ^ 3) • (single u₁ 1 - single u₂ 1) := by
    intro δ
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, compose_id_left,
      compose_id_right, r1, r2, compose_u₁_u₂_u₁, compose_u₂_u₁_u₂]
    module
  rw [key, hc, zero_smul, add_zero]

/-- **The twist**: with loop value `-A² - A⁻²`, closing the right strand of the crossing by a
cup below and a cap above gives `-A³` times one strand. -/
theorem compose_crossing_twist (A A' : k) (h : A * A' = 1) :
    compose (-A ^ 2 - A' ^ 2)
        (compose (-A ^ 2 - A' ^ 2) (tensorLin (single (Diagram.id 1) 1) (single cup 1))
          (tensorLin (crossing A A') (single (Diagram.id 1) 1)))
        (tensorLin (single (Diagram.id 1) 1) (single cap 1)) =
      single (Diagram.id 1) (-A ^ 3) := by
  have h1 : (((Diagram.id 1).tensor cup).comp (Diagram.id 3)).comp ((Diagram.id 1).tensor cap) =
      Diagram.id 1 := by decide
  have h2 : ((Diagram.id 1).tensor cup).loops (Diagram.id 3) = 0 := by decide
  have h3 : (((Diagram.id 1).tensor cup).comp (Diagram.id 3)).loops
      ((Diagram.id 1).tensor cap) = 1 := by decide
  have h4 : (((Diagram.id 1).tensor cup).comp u₁).comp ((Diagram.id 1).tensor cap) =
      Diagram.id 1 := by decide
  have h5 : ((Diagram.id 1).tensor cup).loops u₁ = 0 := by decide
  have h6 : (((Diagram.id 1).tensor cup).comp u₁).loops ((Diagram.id 1).tensor cap) = 0 := by
    decide
  have c : A * (-A ^ 2 - A' ^ 2) + A' = -A ^ 3 := by
    linear_combination (-A') * h
  rw [(tensorLin_crossing A A').1, tensorLin_single_single, tensorLin_single_single]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    compose_single_single, h1, h2, h3, h4, h5, h6, pow_zero, pow_one, mul_one, one_mul]
  rw [smul_single, smul_single, ← single_add, smul_eq_mul, smul_eq_mul, mul_one, c]

/-- For the inverse crossing the same closure gives `-A⁻³` times one strand. -/
theorem compose_crossing_inv_twist (A A' : k) (h : A * A' = 1) :
    compose (-A ^ 2 - A' ^ 2)
        (compose (-A ^ 2 - A' ^ 2) (tensorLin (single (Diagram.id 1) 1) (single cup 1))
          (tensorLin (crossing A' A) (single (Diagram.id 1) 1)))
        (tensorLin (single (Diagram.id 1) 1) (single cap 1)) =
      single (Diagram.id 1) (-A' ^ 3) := by
  have h' : A' * A = 1 := by rw [mul_comm, h]
  have hδ : -A ^ 2 - A' ^ 2 = -A' ^ 2 - A ^ 2 := by ring
  rw [hδ]
  exact compose_crossing_twist A' A h'

/-! ### The monoidal laws of juxtaposition up to the identification of the boundary points -/

/-- Two diagrams whose numbers of boundary points are equal, and whose pairings correspond
under the identification of the boundary points, are equal up to this identification. -/
theorem diagram_heq_of_cast {m₁ n₁ : ℕ} (hm : m₁ = m) (hn : n₁ = n) (D₁ : Diagram m₁ n₁)
    (D : Diagram m n)
    (h : ∀ v, D₁.1 (Sum.map (Fin.cast hm.symm) (Fin.cast hn.symm) v) =
      Sum.map (Fin.cast hm.symm) (Fin.cast hn.symm) (D.1 v)) : HEq D₁ D := by
  subst hm hn
  have h' : D₁ = D := Subtype.ext (funext fun v => by simpa using h v)
  rw [h']

/-- A combination of diagrams transported along a map of diagrams that is the identity up to an
identification of the numbers of boundary points is the same combination, up to this
identification. -/
theorem mapDomain_heq {m₁ n₁ : ℕ} (hm : m₁ = m) (hn : n₁ = n)
    (φ : Diagram m n → Diagram m₁ n₁) (hφ : ∀ D, HEq (φ D) D) (x : Diagram m n →₀ k) :
    HEq (Finsupp.mapDomain φ x) x := by
  subst hm hn
  have h : φ = id := funext fun D => eq_of_heq (hφ D)
  rw [h, Finsupp.mapDomain_id]

/-- Juxtaposition of combinations of diagrams is associative, up to the identification of
`m + m' + m''` with `m + (m' + m'')`. -/
theorem tensorLin_assoc_heq {m' n' m'' n'' : ℕ} (x : Diagram m n →₀ k) (y : Diagram m' n' →₀ k)
    (z : Diagram m'' n'' →₀ k) :
    HEq (tensorLin (tensorLin x y) z) (tensorLin x (tensorLin y z)) := by
  have key : ∀ (D : Diagram m n) (E : Diagram m' n') (F : Diagram m'' n''),
      HEq ((D.tensor E).tensor F) (D.tensor (E.tensor F)) := by
    intro D E F
    refine diagram_heq_of_cast (Nat.add_assoc m m' m'') (Nat.add_assoc n n' n'') _ _ fun v => ?_
    have key := tensor_assoc D E F
      (Sum.map (Fin.cast (Nat.add_assoc m m' m'').symm) (Fin.cast (Nat.add_assoc n n' n'').symm)
        v)
    have hc : ∀ w : Fin (m + (m' + m'')) ⊕ Fin (n + (n' + n'')),
        Sum.map (Fin.cast (Nat.add_assoc m m' m'')) (Fin.cast (Nat.add_assoc n n' n''))
          (Sum.map (Fin.cast (Nat.add_assoc m m' m'').symm)
            (Fin.cast (Nat.add_assoc n n' n'').symm) w) = w := by
      rintro (i | j) <;> rfl
    have hc' : ∀ w : Fin (m + m' + m'') ⊕ Fin (n + n' + n''),
        Sum.map (Fin.cast (Nat.add_assoc m m' m'').symm) (Fin.cast (Nat.add_assoc n n' n'').symm)
          (Sum.map (Fin.cast (Nat.add_assoc m m' m'')) (Fin.cast (Nat.add_assoc n n' n'')) w) =
            w := by
      rintro (i | j) <;> rfl
    rw [hc] at key
    exact (hc' _).symm.trans (congrArg _ key)
  let φ : Diagram (m + (m' + m'')) (n + (n' + n'')) → Diagram (m + m' + m'') (n + n' + n'') :=
    fun D => cast (by rw [Nat.add_assoc m m' m'', Nat.add_assoc n n' n'']) D
  have hφ : ∀ D, HEq (φ D) D := fun D => cast_heq _ D
  have h : tensorLin (tensorLin x y) z = Finsupp.mapDomain φ (tensorLin x (tensorLin y z)) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, Finsupp.mapDomain_add]
    | single D r =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y₁ y₂ h₁ h₂ =>
        simp only [map_add, LinearMap.add_apply, h₁, h₂, Finsupp.mapDomain_add]
      | single E r' =>
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂, Finsupp.mapDomain_add]
        | single F r'' =>
          rw [tensorLin_single_single, tensorLin_single_single, tensorLin_single_single,
            tensorLin_single_single, Finsupp.mapDomain_single, mul_assoc]
          congr 1
          exact (eq_of_heq ((hφ _).trans (key D E F).symm)).symm
  rw [h]
  exact mapDomain_heq (Nat.add_assoc m m' m'') (Nat.add_assoc n n' n'') φ hφ _

/-- The empty diagram is a left unit of juxtaposition, up to the identification of `0 + m`
with `m`. -/
theorem tensorLin_id_zero_left_heq (x : Diagram m n →₀ k) :
    HEq (tensorLin (single (Diagram.id 0) (1 : k)) x) x := by
  have key : ∀ D : Diagram m n, HEq ((Diagram.id 0).tensor D) D := by
    intro D
    refine diagram_heq_of_cast (Nat.zero_add m) (Nat.zero_add n) _ D fun v => ?_
    have h : ∀ v : Fin m ⊕ Fin n,
        Sum.map (Fin.cast (Nat.zero_add m).symm) (Fin.cast (Nat.zero_add n).symm) v =
          tensorEquiv 0 0 m n (Sum.inr v) := by
      rintro (i | j)
      · rw [tensorEquiv_inr_inl]
        simp only [Sum.map_inl]
        congr 1
        ext
        simp
      · rw [tensorEquiv_inr_inr]
        simp only [Sum.map_inr]
        congr 1
        ext
        simp
    show tensorPartner (idPartner 0) D.1 _ = _
    rw [h, h, tensorPartner_apply, Sum.map_inr]
  have h : tensorLin (single (Diagram.id 0) (1 : k)) x =
      Finsupp.mapDomain (fun D : Diagram m n => (Diagram.id 0).tensor D) x := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => rw [map_add, Finsupp.mapDomain_add, h₁, h₂]
    | single D r => rw [tensorLin_single_single, Finsupp.mapDomain_single, one_mul]
  rw [h]
  exact mapDomain_heq (Nat.zero_add m) (Nat.zero_add n) _ key x

/-! ### Composition between different numbers of points -/

/-- A diagram from four to six points: the first two bottom points are joined to the first two
top points, the last two bottom points are joined by an arc, and the top points `2`, `3` and
`4`, `5` are joined by arcs. -/
def a₄₆ : Diagram 4 6 :=
  ⟨Sum.elim ![Sum.inr 0, Sum.inr 1, Sum.inl 3, Sum.inl 2]
    ![Sum.inl 0, Sum.inl 1, Sum.inr 3, Sum.inr 2, Sum.inr 5, Sum.inr 4], by decide⟩

/-- A diagram from six to two points: the first bottom point is joined to the first top point,
the last bottom point to the last top point, and the bottom points `1`, `2` and `3`, `4` are
joined by arcs. -/
def b₆₂ : Diagram 6 2 :=
  ⟨Sum.elim ![Sum.inr 0, Sum.inl 2, Sum.inl 1, Sum.inl 4, Sum.inl 3, Sum.inr 1]
    ![Sum.inl 0, Sum.inl 5], by decide⟩

/-- A diagram from six to two points: the first two bottom points are joined to the two top
points, and the bottom points `2`, `3` and `4`, `5` are joined by arcs. -/
def b₆₂' : Diagram 6 2 :=
  ⟨Sum.elim ![Sum.inr 0, Sum.inr 1, Sum.inl 3, Sum.inl 2, Sum.inl 5, Sum.inl 4]
    ![Sum.inl 0, Sum.inl 1], by decide⟩

/-- A diagram from four to two points: the first two bottom points are joined to the two top
points, and the last two bottom points are joined by an arc. -/
def c₄₂ : Diagram 4 2 :=
  ⟨Sum.elim ![Sum.inr 0, Sum.inr 1, Sum.inl 3, Sum.inl 2] ![Sum.inl 0, Sum.inl 1], by decide⟩

/-- The composite of a diagram from `4` to `6` points and a diagram from `6` to `2` points is a
diagram from `4` to `2` points. A strand that runs through two arcs of the first diagram and two
arcs of the second is pulled straight, with no factor; when the arcs of the second diagram close
the two arcs of the first, the same diagram comes with the factor `δ ^ 2` of two closed loops. -/
theorem compose_four_six_two (δ : k) :
    compose δ (single a₄₆ 1) (single b₆₂ 1) = single c₄₂ 1 ∧
      compose δ (single a₄₆ 1) (single b₆₂' 1) = single c₄₂ (δ ^ 2) := by
  have h : a₄₆.comp b₆₂ = c₄₂ ∧ a₄₆.loops b₆₂ = 0 ∧ a₄₆.comp b₆₂' = c₄₂ ∧ a₄₆.loops b₆₂' = 2 := by
    decide
  rw [compose_single_single, compose_single_single, h.1, h.2.1, h.2.2.1, h.2.2.2]
  simp

/-! ### The diagram algebra is the algebra presented by the generators and their relations -/

/-- **The `n`-diagram algebra is the abstract Temperley–Lieb algebra** (Ridout and Saint-Aubin:
the algebra generated by a unit and elements `uᵢ` with `uᵢ² = β uᵢ`, `uᵢ uᵢ±₁ uᵢ = uᵢ`,
`uᵢ uⱼ = uⱼ uᵢ` for `|i - j| > 1`). For elements `b 0, …, b (n - 2)` of any algebra `B` that
satisfy these relations there is exactly one linear map from the combinations of diagrams on `n`
strands to `B` that sends the identity diagram to `1`, the composite of `x` followed by `y`
(the diagrams of `y` on top) to the product of the image of `y` by the image of `x`, and the
`i`-th generator diagram to `b i`. -/
theorem existsUnique_linearMap_of_relations (δ : k) {n : ℕ} {B : Type*} [Semiring B]
    [Algebra k B] (b : ℕ → B)
    (hsq : ∀ i, i + 1 < n → b i * b i = δ • b i)
    (hbraid : ∀ i j, i + 1 < n → j + 1 < n → (i = j + 1 ∨ j = i + 1) → b i * b j * b i = b i)
    (hcomm : ∀ i j, i + 1 < n → j + 1 < n → i + 1 < j → b i * b j = b j * b i) :
    ∃! f : (Diagram n n →₀ k) →ₗ[k] B, f (single (Diagram.id n) 1) = 1 ∧
      (∀ x y, f (compose δ x y) = f y * f x) ∧
      ∀ (i : ℕ) (hi : i + 1 < n), f (single (Diagram.cupCap i hi) 1) = b i := by
  obtain ⟨φ, hφ⟩ := TL.exists_algHom_of_relations (k := k) (δ := δ) (n := n) b hsq hbraid hcomm
  have hgen : ∀ (i : ℕ) (hi : i + 1 < n),
      TL.gen k δ i hi = (single (Diagram.cupCap i hi) 1 : Diagram n n →₀ k) := fun i hi =>
    congrFun Finsupp.coe_basisSingleOne (Diagram.cupCap i hi)
  have hmul : ∀ x y : TL k δ n, φ (x * y) = φ x * φ y := map_mul φ
  refine ⟨φ.toLinearMap, ⟨map_one φ, fun x y => hmul y x, fun i hi => ?_⟩, ?_⟩
  · exact (congrArg φ (hgen i hi)).symm.trans (hφ i hi)
  · rintro g ⟨g1, gmul, ggen⟩
    have key : ∀ d : Diagram n n, g (single d 1) = φ (single d 1 : Diagram n n →₀ k) := by
      intro d
      induction d using diagram_induction_cupCap with
      | hid => exact g1.trans (map_one φ).symm
      | hstep d i hi ih hloop =>
        have e : (single (d.comp (Diagram.cupCap i hi)) 1 : Diagram n n →₀ k) =
            compose δ (single d 1) (single (Diagram.cupCap i hi) 1) := by
          rw [compose_single_single, hloop]
          simp
        rw [e, gmul, ih, ggen i hi]
        refine Eq.trans ?_ (hmul (single (Diagram.cupCap i hi) 1 : Diagram n n →₀ k)
          (single d 1 : Diagram n n →₀ k)).symm
        rw [← hφ i hi, hgen i hi]
    refine Finsupp.lhom_ext fun d r => ?_
    have e : (single d r : Diagram n n →₀ k) = r • single d 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, key d]
    exact (map_smul φ.toLinearMap r (single d 1 : Diagram n n →₀ k)).symm

/-! ### The rings of the sources, and the linearisation functor -/

/-- The case of Ridout and Saint-Aubin: over the complex numbers with any loop value `β`, the
generator on two strands squares to `β` times itself. -/
theorem compose_e_e_complex (β : ℂ) : compose β (single e 1) (single e 1) = single e β :=
  compose_e_e β

/-- The case of Khovanov: over the Laurent polynomials in `q` with integer coefficients and
with the loop value `q + q⁻¹`, a cap composed with a cup is `q + q⁻¹` times the empty
diagram. -/
theorem compose_cup_cap_laurent :
    compose (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)
        (single cup 1) (single cap 1) =
      single (Diagram.id 0) (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) :=
  compose_cup_cap _

/-- The case of the braided Temperley–Lieb category: over the Laurent polynomials in `A` with
integer coefficients and with the loop value `-A² - A⁻²`, the twist of the crossing
`A · 1 + A⁻¹ · e` is `-A³` times one strand. -/
theorem compose_crossing_twist_laurent :
    compose (-LaurentPolynomial.T 2 - LaurentPolynomial.T (-2) : LaurentPolynomial ℤ)
        (compose (-LaurentPolynomial.T 2 - LaurentPolynomial.T (-2))
          (tensorLin (single (Diagram.id 1) 1) (single cup 1))
          (tensorLin (crossing (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1)))
            (single (Diagram.id 1) 1)))
        (tensorLin (single (Diagram.id 1) 1) (single cap 1)) =
      single (Diagram.id 1) (-LaurentPolynomial.T 3) := by
  have h := compose_crossing_twist (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
    (LaurentPolynomial.T (-1)) (by rw [← LaurentPolynomial.T_add]; rfl)
  have e2 : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ 2 = LaurentPolynomial.T 2 := by
    rw [LaurentPolynomial.T_pow]; rfl
  have e2' : (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^ 2 = LaurentPolynomial.T (-2) := by
    rw [LaurentPolynomial.T_pow]; rfl
  have e3 : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ 3 = LaurentPolynomial.T 3 := by
    rw [LaurentPolynomial.T_pow]; rfl
  rw [e2, e2', e3] at h
  exact h

/-- Khovanov's linearisation functor sends a diagram together with `i` circles to `δ ^ i` times
the diagram. It preserves composition: a diagram with `i` circles composed with a diagram with
`j` circles is the stacked diagram with `i + j` circles and the circles closed by the
stacking. -/
theorem compose_lin (δ : k) (a : Diagram l m) (b : Diagram m p) (i j : ℕ) :
    compose δ (single a (δ ^ i)) (single b (δ ^ j)) =
      single (a.comp b) (δ ^ (i + j + a.loops b)) := by
  rw [compose_single_single, ← pow_add, ← pow_add]

/-! ### Duals: the rotation by a half turn -/

/-- The nested cups: four points on the top edge, the outer two joined by an arc and the inner
two joined by an arc, no bottom points. -/
def cup₂ : Diagram 0 4 :=
  ⟨Sum.elim (fun x => Sum.inl x) ![Sum.inr 3, Sum.inr 2, Sum.inr 1, Sum.inr 0], by decide⟩

/-- The nested caps: four points on the bottom edge, the outer two joined by an arc and the
inner two joined by an arc, no top points. -/
def cap₂ : Diagram 4 0 :=
  ⟨Sum.elim ![Sum.inl 3, Sum.inl 2, Sum.inl 1, Sum.inl 0] (fun x => Sum.inr x), by decide⟩

/-- The dual of a combination of diagrams is its rotation by a half turn: a combination slides
through the rainbow cap, which joins the `i`-th of `n + n` points to the `i`-th from the right,
and comes out rotated, from either side; and the double dual is trivial, since rotating twice
gives the combination back. -/
theorem compose_tensorLin_rotLin (δ : k) (f : Diagram m n →₀ k) :
    compose δ (tensorLin (rotLin f) (single (Diagram.id m) 1))
          (single (Diagram.rainbowCap m) 1) =
        compose δ (tensorLin (single (Diagram.id n) 1) f) (single (Diagram.rainbowCap n) 1) ∧
      compose δ (tensorLin f (single (Diagram.id n) 1)) (single (Diagram.rainbowCap n) 1) =
        compose δ (tensorLin (single (Diagram.id m) 1) (rotLin f))
          (single (Diagram.rainbowCap m) 1) ∧
      rotLin (rotLin f) = f :=
  ⟨rotLin_slide δ f, slide_rotLin δ f, rotLin_rotLin f⟩

/-- The half turn of the cup is the cap, and the half turn exchanges the two generators on three
strands: the first generator slides through the rainbow cap on three strands and comes out as
the second. -/
theorem compose_tensorLin_u₁_rainbowCap (δ : k) :
    cup.rot = cap ∧ u₁.rot = u₂ ∧
      compose δ (tensorLin (single u₂ 1) (single (Diagram.id 3) 1))
          (single (Diagram.rainbowCap 3) 1) =
        compose δ (tensorLin (single (Diagram.id 3) 1) (single u₁ 1))
          (single (Diagram.rainbowCap 3) 1) := by
  have h : cup.rot = cap ∧ u₁.rot = u₂ := by decide
  refine ⟨h.1, h.2, ?_⟩
  have h' := (compose_tensorLin_rotLin δ (single u₁ (1 : k))).1
  rwa [rotLin_single, h.2] at h'

/-- The rainbow cup and the rainbow cap on two strands are the nested cups and the nested caps,
and they satisfy the two zigzag identities: they make two points their own dual. -/
theorem compose_rainbow_zigzag (δ : k) :
    Diagram.rainbowCup 2 = cup₂ ∧ Diagram.rainbowCap 2 = cap₂ ∧
      compose δ (tensorLin (single cup₂ 1) (single (Diagram.id 2) 1))
          (tensorLin (single (Diagram.id 2) 1) (single cap₂ 1)) =
        single (Diagram.id 2) 1 ∧
      compose δ (tensorLin (single (Diagram.id 2) 1) (single cup₂ 1))
          (tensorLin (single cap₂ 1) (single (Diagram.id 2) 1)) =
        single (Diagram.id 2) 1 := by
  have h : Diagram.rainbowCup 2 = cup₂ ∧ Diagram.rainbowCap 2 = cap₂ ∧
      (cup₂.tensor (Diagram.id 2)).comp ((Diagram.id 2).tensor cap₂) = Diagram.id 2 ∧
      (cup₂.tensor (Diagram.id 2)).loops ((Diagram.id 2).tensor cap₂) = 0 ∧
      ((Diagram.id 2).tensor cup₂).comp (cap₂.tensor (Diagram.id 2)) = Diagram.id 2 ∧
      ((Diagram.id 2).tensor cup₂).loops (cap₂.tensor (Diagram.id 2)) = 0 := by decide
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · rw [tensorLin_single_single, tensorLin_single_single]
    refine (compose_single_single δ (cup₂.tensor (Diagram.id 2)) ((Diagram.id 2).tensor cap₂)
      _ _).trans ?_
    rw [h.2.2.1, h.2.2.2.1]
    simp
  · rw [tensorLin_single_single, tensorLin_single_single]
    refine (compose_single_single δ ((Diagram.id 2).tensor cup₂) (cap₂.tensor (Diagram.id 2))
      _ _).trans ?_
    rw [h.2.2.2.2.1, h.2.2.2.2.2]
    simp

/-- Closing a combination of diagrams on `n` strands by the rainbow cup and the rainbow cap on
its left or on its right gives the same multiple of the empty diagram; the closure of two
strands is two nested loops, with the value `δ ^ 2`. -/
theorem compose_rainbow_closure (δ : k) (f : Diagram n n →₀ k) :
    compose δ (single (Diagram.rainbowCup n) 1)
          (compose δ (tensorLin (single (Diagram.id n) 1) f) (single (Diagram.rainbowCap n) 1)) =
        compose δ (single (Diagram.rainbowCup n) 1)
          (compose δ (tensorLin f (single (Diagram.id n) 1)) (single (Diagram.rainbowCap n) 1)) ∧
      compose δ (single cup₂ 1) (single cap₂ 1) = single (Diagram.id 0) (δ ^ 2) := by
  refine ⟨rainbow_closure_left_eq_right δ f, ?_⟩
  have h : cup₂.comp cap₂ = Diagram.id 0 ∧ cup₂.loops cap₂ = 2 := by decide
  rw [compose_single_single, h.1, h.2]
  simp

/-! ### The algebra of diagrams on three strands -/

/-- The diagram on three strands with an arc joining the bottom points `0`, `1`, an arc joining
the top points `1`, `2`, and a strand from the bottom point `2` to the top point `0`. -/
def d₂₀ : Diagram 3 3 :=
  ⟨Sum.elim ![Sum.inl 1, Sum.inl 0, Sum.inr 0] ![Sum.inl 2, Sum.inr 2, Sum.inr 1], by decide⟩

/-- The diagram on three strands with an arc joining the bottom points `1`, `2`, an arc joining
the top points `0`, `1`, and a strand from the bottom point `0` to the top point `2`. -/
def d₀₂ : Diagram 3 3 :=
  ⟨Sum.elim ![Sum.inr 2, Sum.inl 2, Sum.inl 1] ![Sum.inr 1, Sum.inr 0, Sum.inl 0], by decide⟩

/-- There are exactly five diagrams on three strands: the identity, the two generators, and the
two diagrams with a strand across. -/
theorem diagram_three_cases (d : Diagram 3 3) :
    d = Diagram.id 3 ∨ d = u₁ ∨ d = u₂ ∨ d = d₂₀ ∨ d = d₀₂ := by
  have h : ({Diagram.id 3, u₁, u₂, d₂₀, d₀₂} : Finset (Diagram 3 3)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [card_diagram_self, catalan_three]
    decide
  have hd := Finset.mem_univ d
  rw [← h] at hd
  simpa using hd

/-- The diagrams on three strands are the identity, `u₁`, `u₂` and the two diagrams with a
strand across; the products of `u₁` with the four diagrams other than the identity are the row
of `u₁` in the multiplication table. -/
theorem compose_three_u₁ (δ : k) :
    (∀ d : Diagram 3 3, d = Diagram.id 3 ∨ d = u₁ ∨ d = u₂ ∨ d = d₂₀ ∨ d = d₀₂) ∧
      compose δ (single u₁ 1) (single u₁ 1) = single u₁ δ ∧
      compose δ (single u₁ 1) (single u₂ 1) = single d₂₀ 1 ∧
      compose δ (single u₁ 1) (single d₂₀ 1) = single d₂₀ δ ∧
      compose δ (single u₁ 1) (single d₀₂ 1) = single u₁ 1 := by
  have h : u₁.comp u₁ = u₁ ∧ u₁.loops u₁ = 1 ∧ u₁.comp u₂ = d₂₀ ∧ u₁.loops u₂ = 0 ∧
      u₁.comp d₂₀ = d₂₀ ∧ u₁.loops d₂₀ = 1 ∧ u₁.comp d₀₂ = u₁ ∧ u₁.loops d₀₂ = 0 := by decide
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨diagram_three_cases, ?_⟩
  simp [compose_single_single, h1, h2, h3, h4, h5, h6, h7, h8]

/-- The row of `u₂` in the multiplication table of the diagrams on three strands. -/
theorem compose_three_u₂ (δ : k) :
    compose δ (single u₂ 1) (single u₁ 1) = single d₀₂ 1 ∧
      compose δ (single u₂ 1) (single u₂ 1) = single u₂ δ ∧
      compose δ (single u₂ 1) (single d₂₀ 1) = single u₂ 1 ∧
      compose δ (single u₂ 1) (single d₀₂ 1) = single d₀₂ δ := by
  have h : u₂.comp u₁ = d₀₂ ∧ u₂.loops u₁ = 0 ∧ u₂.comp u₂ = u₂ ∧ u₂.loops u₂ = 1 ∧
      u₂.comp d₂₀ = u₂ ∧ u₂.loops d₂₀ = 0 ∧ u₂.comp d₀₂ = d₀₂ ∧ u₂.loops d₀₂ = 1 := by decide
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp [compose_single_single, h1, h2, h3, h4, h5, h6, h7, h8]

/-- The row of the diagram with the strand from the bottom right to the top left. -/
theorem compose_three_d₂₀ (δ : k) :
    compose δ (single d₂₀ 1) (single u₁ 1) = single u₁ 1 ∧
      compose δ (single d₂₀ 1) (single u₂ 1) = single d₂₀ δ ∧
      compose δ (single d₂₀ 1) (single d₂₀ 1) = single d₂₀ 1 ∧
      compose δ (single d₂₀ 1) (single d₀₂ 1) = single u₁ δ := by
  have h : d₂₀.comp u₁ = u₁ ∧ d₂₀.loops u₁ = 0 ∧ d₂₀.comp u₂ = d₂₀ ∧ d₂₀.loops u₂ = 1 ∧
      d₂₀.comp d₂₀ = d₂₀ ∧ d₂₀.loops d₂₀ = 0 ∧ d₂₀.comp d₀₂ = u₁ ∧ d₂₀.loops d₀₂ = 1 := by decide
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp [compose_single_single, h1, h2, h3, h4, h5, h6, h7, h8]

/-- The row of the diagram with the strand from the bottom left to the top right. -/
theorem compose_three_d₀₂ (δ : k) :
    compose δ (single d₀₂ 1) (single u₁ 1) = single d₀₂ δ ∧
      compose δ (single d₀₂ 1) (single u₂ 1) = single u₂ 1 ∧
      compose δ (single d₀₂ 1) (single d₂₀ 1) = single u₂ δ ∧
      compose δ (single d₀₂ 1) (single d₀₂ 1) = single d₀₂ 1 := by
  have h : d₀₂.comp u₁ = d₀₂ ∧ d₀₂.loops u₁ = 1 ∧ d₀₂.comp u₂ = u₂ ∧ d₀₂.loops u₂ = 0 ∧
      d₀₂.comp d₂₀ = u₂ ∧ d₀₂.loops d₂₀ = 1 ∧ d₀₂.comp d₀₂ = d₀₂ ∧ d₀₂.loops d₀₂ = 0 := by decide
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp [compose_single_single, h1, h2, h3, h4, h5, h6, h7, h8]

/-- The identity and the two generators on three strands written out as pairings of the bottom
points `inl 0`, `inl 1`, `inl 2` and the top points `inr 0`, `inr 1`, `inr 2`; on these pairings
the products `u₁ u₂` and `u₂ u₁` are the two diagrams with a strand across. -/
theorem compose_three_pairings (δ : k) :
    (Diagram.id 3).1 =
        Sum.elim ![Sum.inr 0, Sum.inr 1, Sum.inr 2] ![Sum.inl 0, Sum.inl 1, Sum.inl 2] ∧
      u₁.1 = Sum.elim ![Sum.inl 1, Sum.inl 0, Sum.inr 2] ![Sum.inr 1, Sum.inr 0, Sum.inl 2] ∧
      u₂.1 = Sum.elim ![Sum.inr 0, Sum.inl 2, Sum.inl 1] ![Sum.inl 0, Sum.inr 2, Sum.inr 1] ∧
      compose δ (single u₁ 1) (single u₂ 1) = single d₂₀ 1 ∧
      compose δ (single u₂ 1) (single u₁ 1) = single d₀₂ 1 :=
  ⟨by decide, by decide, by decide, (compose_three_u₁ δ).2.2.1, (compose_three_u₂ δ).1⟩

/-! ### Closed loops that meet the middle line more than twice -/

/-- Two cups side by side closed by the nested caps, and the nested cups closed by two caps
side by side, form a single closed loop, which meets the middle line in four points: the value is
`δ`, not `δ ^ 2`. -/
theorem compose_one_long_loop (δ : k) :
    compose δ (tensorLin (single cup 1) (single cup 1)) (single cap₂ 1) =
        single (Diagram.id 0) δ ∧
      compose δ (single cup₂ 1) (tensorLin (single cap 1) (single cap 1)) =
        single (Diagram.id 0) δ := by
  have h : (cup.tensor cup).comp cap₂ = Diagram.id 0 ∧ (cup.tensor cup).loops cap₂ = 1 ∧
      cup₂.comp (cap.tensor cap) = Diagram.id 0 ∧ cup₂.loops (cap.tensor cap) = 1 := by decide
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [tensorLin_single_single, tensorLin_single_single]
  refine ⟨(compose_single_single δ (cup.tensor cup) cap₂ _ _).trans ?_,
    (compose_single_single δ cup₂ (cap.tensor cap) _ _).trans ?_⟩
  · rw [h1, h2]
    simp
  · rw [h3, h4]
    simp

/-! ### The symmetries of the source -/

/-- **Turning the diagrams upside down reverses composition** and is an involution: an
antiautomorphism of the algebra of diagrams on `n` strands. On a diagram it exchanges the bottom
and the top points of the pairing. -/
theorem flipLin_compose_antiautomorphism (δ : k) (x : Diagram l m →₀ k) (y : Diagram m p →₀ k) :
    flipLin (compose δ x y) = compose δ (flipLin y) (flipLin x) ∧ flipLin (flipLin x) = x ∧
      ∀ a : Diagram l m, ∃ b : Diagram m l, flipLin (single a (1 : k)) = single b 1 ∧
        ∀ w, b.1 w = Sum.swap (a.1 (Sum.swap w)) :=
  ⟨TemperleyLiebB.flipLin_compose δ x y, TemperleyLiebB.flipLin_flipLin x,
    fun a => ⟨a.flip, flipLin_single a 1, fun _ => rfl⟩⟩

/-- Turning upside down fixes the identity diagram and every generator, so it reverses the
product of two generators. -/
theorem flipLin_compose_cupCap (δ : k) {n : ℕ} (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) :
    flipLin (single (Diagram.id n) (1 : k)) = single (Diagram.id n) 1 ∧
      flipLin (single (Diagram.cupCap i hi) (1 : k)) = single (Diagram.cupCap i hi) 1 ∧
      flipLin (compose δ (single (Diagram.cupCap i hi) 1) (single (Diagram.cupCap j hj) 1)) =
        compose δ (single (Diagram.cupCap j hj) 1) (single (Diagram.cupCap i hi) 1) := by
  obtain ⟨-, hc, h1, hg⟩ := compose_flipLin_antiautomorphism (n := n) δ
  exact ⟨h1, hg i hi, by rw [hc, hg i hi, hg j hj]⟩

/-- **The reflection in a vertical line is an automorphism** of the algebra of diagrams on `n`
strands with any loop value: it commutes with composition and is an involution. On a diagram it
replaces each point by the point at the same place counted from the other end of its edge. (The
source draws the strip turned by a quarter turn, so that this line is horizontal there.) -/
theorem mirrorLin_compose_automorphism (δ : k) {n : ℕ} (x y : Diagram n n →₀ k) :
    mirrorLin rfl rfl (compose δ x y) =
        compose δ (mirrorLin rfl rfl x) (mirrorLin rfl rfl y) ∧
      mirrorLin rfl rfl (mirrorLin rfl rfl x) = x ∧
      ∀ a : Diagram n n, ∃ b : Diagram n n, mirrorLin rfl rfl (single a (1 : k)) = single b 1 ∧
        ∀ w, b.1 w = Sum.map Fin.rev Fin.rev (a.1 (Sum.map Fin.rev Fin.rev w)) := by
  refine ⟨mirrorLin_compose δ rfl rfl rfl x y, mirrorLin_mirrorLin rfl rfl x, fun a =>
    ⟨a.mirrorCast rfl rfl, mirrorLin_single rfl rfl a 1, fun w => ?_⟩⟩
  have hs : ∀ v : Fin n ⊕ Fin n, (mirrorEquiv (rfl : n = n) (rfl : n = n)).symm v =
      Sum.map Fin.rev Fin.rev v := fun v => by
    rw [mirrorEquiv_symm]
    rcases v with i | i <;> rfl
  have hm : ∀ v : Fin n ⊕ Fin n, mirrorEquiv (rfl : n = n) (rfl : n = n) v =
      Sum.map Fin.rev Fin.rev v := fun v => by
    rcases v with i | i <;> rfl
  show mirrorEquiv rfl rfl (a.1 ((mirrorEquiv rfl rfl).symm w)) = _
  rw [hs, hm]

/-- The reflection fixes the identity diagram and sends the generator with arcs at the places
`i`, `i + 1` to the generator with arcs at the places `i'`, `i' + 1`, where `i + i' + 2 = n`:
with the generators numbered from `1` as in the source, `1 ↦ 1` and `uᵢ ↦ u_{n - i}`; and so it
sends a product of two generators to the product of their images. -/
theorem mirrorLin_compose_cupCap (δ : k) {n : ℕ} (i i' j j' : ℕ) (hi : i + 1 < n)
    (hi' : i' + 1 < n) (hj : j + 1 < n) (hj' : j' + 1 < n) (h : i + i' + 2 = n)
    (h' : j + j' + 2 = n) :
    mirrorLin rfl rfl (single (Diagram.id n) (1 : k)) = single (Diagram.id n) 1 ∧
      mirrorLin rfl rfl (single (Diagram.cupCap i hi) (1 : k)) =
        single (Diagram.cupCap i' hi') 1 ∧
      mirrorLin rfl rfl
          (compose δ (single (Diagram.cupCap i hi) 1) (single (Diagram.cupCap j hj) 1)) =
        compose δ (single (Diagram.cupCap i' hi') 1) (single (Diagram.cupCap j' hj') 1) := by
  obtain rfl : i' = n - 2 - i := by omega
  obtain rfl : j' = n - 2 - j := by omega
  obtain ⟨-, hc, h1, hg⟩ := compose_mirrorLin_automorphism (n := n) δ
  exact ⟨h1, hg i hi, by rw [hc, hg i hi, hg j hj]⟩

/-- On three strands the reflection exchanges the two generators, and so their two products. -/
theorem mirrorLin_compose_u₁_u₂ (δ : k) :
    mirrorLin rfl rfl (single u₁ (1 : k)) = single u₂ 1 ∧
      mirrorLin rfl rfl (compose δ (single u₁ 1) (single u₂ 1)) =
        compose δ (single u₂ 1) (single u₁ (1 : k)) :=
  (mirrorLin_compose_cupCap δ 0 1 1 0 (by decide) (by decide) (by decide) (by decide) rfl rfl).2

/-- **The loop values `δ` and `-δ` give isomorphic algebras**: on the combinations of diagrams
on `n` strands there is a linear bijection that fixes the identity diagram, carries composition
with loop value `δ` to composition with loop value `-δ`, sends each generator `uᵢ` to `-uᵢ`,
and sends each diagram to itself or to its negative. -/
theorem exists_linearEquiv_compose_neg (δ : k) (n : ℕ) :
    ∃ φ : (Diagram n n →₀ k) ≃ₗ[k] (Diagram n n →₀ k),
      φ (single (Diagram.id n) 1) = single (Diagram.id n) 1 ∧
      (∀ x y, φ (compose δ x y) = compose (-δ) (φ x) (φ y)) ∧
      (∀ (i : ℕ) (hi : i + 1 < n),
        φ (single (Diagram.cupCap i hi) 1) = -single (Diagram.cupCap i hi) 1) ∧
      ∀ D : Diagram n n, φ (single D 1) = single D 1 ∨ φ (single D 1) = -single D 1 :=
  TemperleyLiebB.exists_linearEquiv_compose_neg δ n

end TemperleyLiebB.ComposeSanity
