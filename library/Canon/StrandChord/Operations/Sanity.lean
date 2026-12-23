import Mathlib.Data.Fin.VecNotation
import Canon.Lemmas.StrandChord.Lifts
import Canon.StrandChord.Operations

/-!
# Tests for stacking and liftings

Computed products, liftings along the maps of strands that double, delete, permute and add
strands, and the first laws: stacking is a monoid law that adds up end points and chords and
lets diagrams on different strands commute; liftings keep the number of chords.
-/

namespace StrandChord

namespace Diagram

section Computed

/-- A chord that joins two different strands has its end points at the bottom of both. -/
theorem chords_chord_of_ne :
    ∀ i j : Fin 3, i ≠ j → (chord i j).chords = {s((i, 0), (j, 0))} := by
  decide

/-- A chord with both end points on one strand has them at the two lowest heights. -/
theorem chords_chord_self : ∀ i : Fin 3, (chord i i).chords = {s((i, 0), (i, 1))} := by
  decide

/-- The chord joining two strands does not depend on the order in which they are named. -/
theorem chord_comm_fin_three : ∀ i j : Fin 3, chord i j = chord j i := by
  decide

/-- A raw chord set that is not valid gives the diagram without chords. -/
theorem ofRaw_loop : ofRaw {s(((0 : Fin 1), 0), (0, 0))} = 1 := by
  decide

/-- Heights are renumbered from the bottom: a chord drawn high up is the same chord. -/
theorem ofRaw_high : ofRaw {s(((0 : Fin 2), 5), (1, 7))} = chord 0 1 := by
  decide

/-- The first diagram is stacked on top of the second: the chord of the second keeps its
heights, and the chord of the first is raised on the strand that they share. -/
theorem chords_stack_chord_chord :
    (stack (chord (0 : Fin 3) 1) (chord 1 2)).chords =
      {s((1, 0), (2, 0)), s((0, 0), (1, 1))} := by
  decide

/-- The order in which two chords with a common strand are stacked matters. -/
theorem stack_chord_chord_ne :
    stack (chord (0 : Fin 3) 1) (chord 1 2) ≠ stack (chord 1 2) (chord 0 1) := by
  decide

/-- Two chords on disjoint pairs of strands may be stacked in either order. -/
theorem stack_chord_chord_comm :
    stack (chord (0 : Fin 4) 1) (chord 2 3) = stack (chord 2 3) (chord 0 1) := by
  decide

/-- On one strand, the chord stacked on itself is the diagram of two chords one above the
other. -/
theorem chords_stack_chord_self :
    (stack (chord (0 : Fin 1) 0) (chord 0 0)).chords =
      {s((0, 0), (0, 1)), s((0, 2), (0, 3))} := by
  decide

/-- The numbers of end points of two stacked chords on three strands. -/
theorem count_stack_chord_chord :
    (stack (chord (0 : Fin 3) 1) (chord 1 2)).count 0 = 1 ∧
      (stack (chord (0 : Fin 3) 1) (chord 1 2)).count 1 = 2 ∧
      (stack (chord (0 : Fin 3) 1) (chord 1 2)).count 2 = 1 := by
  decide

/-- Doubling the first strand of the chord joining two strands: the end point on it goes to
either copy. -/
theorem lifts_double_chord :
    lifts ![some 0, some 0, some 1] (chord (0 : Fin 2) 1) = {chord (0 : Fin 3) 2, chord 1 2} := by
  decide

/-- Doubling the strand of a chord with both end points on it: each end point goes to either
copy, and the chord joining the two copies arises twice. -/
theorem lifts_double_chord_self :
    lifts ![some 0, some 0] (chord (0 : Fin 1) 0) =
      {chord (0 : Fin 2) 0, chord 0 1, chord 0 1, chord 1 1} := by
  decide

/-- Doubling a strand with two end points: the order of the end points that come to one copy is
kept, and all four distributions arise. -/
theorem lifts_double_chord_mul_chord :
    lifts ![some 0, some 0, some 1] (chord (0 : Fin 2) 1 * chord 0 1) =
      {chord (0 : Fin 3) 2 * chord 0 2, chord 0 2 * chord 1 2, chord 1 2 * chord 0 2,
        chord 1 2 * chord 1 2} := by
  decide

/-- Deleting a strand that carries an end point leaves no lifting. -/
theorem lifts_delete_chord :
    lifts ![some 0] (chord (0 : Fin 2) 1) = (0 : Multiset (Diagram (Fin 1))) := by
  decide

/-- Deleting a strand without end points keeps the diagram. -/
theorem lifts_delete_chord_self :
    lifts ![some 0] (chord (0 : Fin 2) 0) = {chord (0 : Fin 1) 0} := by
  decide

/-- Adding a strand in the middle: it gets no end point. -/
theorem lifts_add_strand :
    lifts ![some 0, none, some 1] (chord (0 : Fin 2) 1) = {chord (0 : Fin 3) 2} := by
  decide

/-- Exchanging two strands moves the end points along. -/
theorem lifts_swap :
    lifts ![some 1, some 0, some 2] (chord (0 : Fin 3) 0 * chord 1 2) =
      {chord (1 : Fin 3) 1 * chord 0 2} := by
  decide

end Computed

section Laws

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The product of diagrams is stacking, the first factor on top. -/
theorem mul_eq_stack (D E : Diagram ι) : D * E = stack D E :=
  rfl

/-- Stacking is associative. -/
theorem stack_assoc (A B C : Diagram ι) : stack (stack A B) C = stack A (stack B C) :=
  Diagram.mul_assoc A B C

/-- The diagram without chords is a unit for stacking on both sides. -/
theorem one_stack_and_stack_one (D : Diagram ι) : stack 1 D = D ∧ stack D 1 = D :=
  ⟨Diagram.one_mul D, Diagram.mul_one D⟩

/-- The lower diagram of a stack keeps its chords where they are. -/
theorem chords_subset_stack (D E : Diagram ι) : E.chords ⊆ (stack D E).chords := by
  show E.chords ⊆ (D * E).chords
  rw [chords_mul]
  exact Finset.subset_union_left

/-- The upper diagram of a stack lies above the lower one: a chord of the stack that is not a
chord of the lower diagram has both end points above all end points of the lower diagram. -/
theorem le_height_of_mem_stack (D E : Diagram ι) {c : Sym2 (ι × ℕ)}
    (hc : c ∈ (stack D E).chords) (hE : c ∉ E.chords) {x : ι × ℕ} (hx : x ∈ c) :
    E.count x.1 ≤ x.2 := by
  change c ∈ (D * E).chords at hc
  rw [chords_mul, Finset.mem_union] at hc
  rcases hc with hc | hc
  · exact absurd hc hE
  · obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨y, -, rfl⟩ := Sym2.mem_map.mp hx
    exact Nat.le_add_left _ _

/-- The numbers of end points on each strand add up under stacking. -/
theorem count_stack (D E : Diagram ι) (i : ι) : (stack D E).count i = D.count i + E.count i :=
  count_mul D E i

/-- The degrees add up under stacking. -/
theorem degree_stack (D E : Diagram ι) : (stack D E).degree = D.degree + E.degree := by
  show (D * E).degree = D.degree + E.degree
  have hinj : Function.Injective (fun x : ι × ℕ => (x.1, x.2 + E.count x.1)) := by
    intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    rw [h1] at h2
    exact Prod.ext h1 (Nat.add_right_cancel h2)
  unfold degree
  rw [chords_mul, Finset.card_union_of_disjoint, Finset.card_image_of_injective _
    (Sym2.map.injective hinj), Nat.add_comm]
  rw [Finset.disjoint_left]
  intro c hc hc'
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc'
  induction d using Sym2.ind with
  | _ x y =>
    have hx : (x.1, x.2 + E.count x.1) ∈ Raw.points E.chords :=
      Raw.mem_points.mpr ⟨_, hc, by rw [Sym2.map_mk]; exact Sym2.mem_mk_left _ _⟩
    have := (E.mem_points_iff _ _).mp hx
    omega

/-- Diagrams that have no strand in common may be stacked in either order. -/
theorem stack_comm_of_count (D E : Diagram ι) (h : ∀ i, D.count i = 0 ∨ E.count i = 0) :
    stack D E = stack E D := by
  show D * E = E * D
  have key : ∀ A B : Diagram ι, (∀ i, A.count i = 0 ∨ B.count i = 0) →
      A.chords.image (Sym2.map (fun x : ι × ℕ => (x.1, x.2 + B.count x.1))) = A.chords := by
    intro A B hAB
    conv_rhs => rw [← Finset.image_id (s := A.chords)]
    refine Finset.image_congr fun c hc => ?_
    induction c using Sym2.ind with
    | _ x y =>
      have hB : ∀ z ∈ s(x, y), B.count z.1 = 0 := by
        intro z hz
        have hz' : (z.1, z.2) ∈ Raw.points A.chords := Raw.mem_points.mpr ⟨_, hc, hz⟩
        have := (A.mem_points_iff _ _).mp hz'
        rcases hAB z.1 with h0 | h0
        · omega
        · exact h0
      simp [Sym2.map_mk, hB x (Sym2.mem_mk_left x y), hB y (Sym2.mem_mk_right x y)]
  apply ext_chords
  rw [chords_mul, chords_mul, key D E h, key E D fun i => (h i).symm, Finset.union_comm]

/-- The diagram of a valid raw chord set does not change when the points are moved by a map that
keeps strands and the order of heights along each strand. -/
theorem ofRaw_image_of_strictMono {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T)
    {φ : ι × ℕ → ι × ℕ} (h1 : ∀ x ∈ Raw.points T, (φ x).1 = x.1)
    (h2 : ∀ x ∈ Raw.points T, ∀ y ∈ Raw.points T, x.1 = y.1 → x.2 < y.2 → (φ x).2 < (φ y).2) :
    ofRaw (T.image (Sym2.map φ)) = ofRaw T :=
  ofRaw_image hT h1 h2

/-- A diagram is the diagram of its own chords. -/
theorem ofRaw_chords_self (D : Diagram ι) : ofRaw D.chords = D :=
  ofRaw_chords D

variable [Fintype κ]

/-- The diagram without chords has exactly one lifting, along every map of strands. -/
theorem lifts_one (f : κ → Option ι) : lifts f (1 : Diagram ι) = {1} := by
  have h : rawLifts f (∅ : Finset (Sym2 (ι × ℕ))) = {∅} := by
    ext S
    rw [mem_rawLifts, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, -⟩
      exact Finset.card_eq_zero.mp (h1.trans Finset.card_empty)
    · rintro rfl
      exact ⟨rfl, rfl⟩
  unfold lifts
  rw [chords_one, h]
  rfl

/-- Along the identity map of strands a diagram has exactly one lifting, itself. -/
theorem lifts_some [Fintype ι] (D : Diagram ι) : lifts (some : ι → Option ι) D = {D} := by
  have h : rawLifts (some : ι → Option ι) D.chords = {D.chords} := by
    ext S
    rw [mem_rawLifts, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h2⟩
      exact Finset.image_injective map_some_id_injective h2
    · rintro rfl
      exact ⟨rfl, rfl⟩
  unfold lifts
  rw [h]
  show ({ofRaw D.chords} : Multiset (Diagram ι)) = {D}
  rw [ofRaw_chords]

/-- Every lifting of a diagram has as many chords as the diagram. -/
theorem degree_eq_of_mem_lifts (f : κ → Option ι) (D : Diagram ι) {E : Diagram κ}
    (hE : E ∈ lifts f D) : E.degree = D.degree := by
  unfold lifts at hE
  obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.mp hE
  have hS' : S ∈ rawLifts f D.chords := hS
  have hv : Raw.IsValid S := isValid_of_mem_rawLifts f D.isValid_chords hS'
  unfold degree
  rw [chords_ofRaw_of_isValid hv, Raw.normalize,
    Finset.card_image_of_injOn (Raw.map_injOn (Raw.rank_injOn _))]
  exact ((mem_rawLifts f).mp hS').1

/-- The liftings of a stack are the stacks of the liftings of the two diagrams. -/
theorem lifts_stack (f : κ → Option ι) (D E : Diagram ι) :
    lifts f (stack D E) = (lifts f D ×ˢ lifts f E).map fun p => stack p.1 p.2 := by
  have hs {α : Type _} (s : Finset α) (g : α → Diagram κ) :
      ∑ x ∈ s, ({g x} : Multiset (Diagram κ)) = s.val.map g :=
    (congrArg Multiset.sum (Multiset.map_map _ g s.val).symm).trans
      (Multiset.sum_map_singleton (s.val.map g))
  have h := sum_rawLifts_mul f D E fun F => ({F} : Multiset (Diagram κ))
  rw [hs] at h
  refine h.trans ?_
  simp only [hs, lifts]
  change ((rawLifts f D.chords).val.map fun A => (rawLifts f E.chords).val.map fun B =>
    ofRaw A * ofRaw B).sum = ((((rawLifts f D.chords).val.map ofRaw).bind fun a =>
      ((rawLifts f E.chords).val.map ofRaw).map (Prod.mk a))).map fun p => stack p.1 p.2
  simp only [Multiset.map_bind, Multiset.map_map, Multiset.bind_map]
  rfl

end Laws

end Diagram

end StrandChord
