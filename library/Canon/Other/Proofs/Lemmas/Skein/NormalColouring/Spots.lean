import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.BoundaryHug
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.CornerData
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Real.Basic

/-!
# The strands and spots of a colouring

A colouring gives at each corner strands from one side to the next, and so on each side a row of
spots, where the strands of the corner before come first and those of the corner after last, the
innermost nearest to their corner. The two sides of an interior edge share their spots in opposite
order.

## Main definitions

* `Canon.TriangleGluing.strandEnd`: the spot at an end of a strand.
* `Canon.TriangleGluing.glueSide`: the side glued to a side, itself on the boundary.
* `Canon.TriangleGluing.glueSpot`: the spot glued to a spot.
-/

noncomputable section

namespace Canon.TriangleGluing

variable {E F : Type*} (c : F × Fin 3 → ℕ)

/-- The strands of a colouring: at each corner as many as its colour. -/
abbrev Strand : Type _ := Σ k : F × Fin 3, Fin (c k)

/-- The spots of a colouring: on each side as many as the two colours at its ends. -/
abbrev Spot : Type _ := Σ h : F × Fin 3, Fin (c h + c (prevSide h))

variable {c}

/-- Spots are determined by their side and their place. -/
theorem Spot.ext {q q' : Spot c} (h : q.1 = q'.1) (h' : (q.2 : ℕ) = q'.2) : q = q' := by
  obtain ⟨h₁, i⟩ := q
  obtain ⟨h₂, j⟩ := q'
  obtain rfl : h₁ = h₂ := h
  obtain rfl : i = j := Fin.ext h'
  rfl

variable (c)

/-- The spot at an end of a strand: on the side of the corner from the far end of the row, on the
next side from the near one. -/
def strandEnd (p : Strand c × Bool) : Spot c :=
  cond p.2 ⟨nextSide p.1.1, ⟨p.1.2, by rw [prevSide_nextSide]; omega⟩⟩
    ⟨p.1.1, ⟨c p.1.1 + c (prevSide p.1.1) - 1 - p.1.2, by omega⟩⟩

/-- Every spot is one end of one strand. -/
theorem bijective_strandEnd : Function.Bijective (strandEnd c) := by
  constructor
  · rintro ⟨⟨h, i⟩, b⟩ ⟨⟨h', j⟩, b'⟩ e
    have e₁ := congrArg (fun q : Spot c => q.1) e
    have e₂ := congrArg (fun q : Spot c => (q.2 : ℕ)) e
    cases b <;> cases b' <;> simp only [strandEnd, cond_false, cond_true] at e₁ e₂
    · subst e₁
      obtain rfl : i = j := Fin.ext (by have := i.2; have := j.2; omega)
      rfl
    · subst e₁
      have := i.2
      have := j.2
      rw [prevSide_nextSide] at e₂
      omega
    · subst e₁
      have := i.2
      have := j.2
      rw [prevSide_nextSide] at e₂
      omega
    · obtain rfl : h = h' := by simpa using congrArg prevSide e₁
      obtain rfl : i = j := Fin.ext e₂
      rfl
  · rintro ⟨h, i⟩
    by_cases hi : (i : ℕ) < c (prevSide h)
    · exact ⟨(⟨prevSide h, ⟨i, hi⟩⟩, true), Spot.ext (nextSide_prevSide h) rfl⟩
    · refine ⟨(⟨h, ⟨c h + c (prevSide h) - 1 - i, by omega⟩⟩, false), Spot.ext rfl ?_⟩
      show c h + c (prevSide h) - 1 - (c h + c (prevSide h) - 1 - (i : ℕ)) = i
      omega

/-- The strands and their ends as the spots. -/
def strandEndEquiv : Strand c × Bool ≃ Spot c := Equiv.ofBijective _ (bijective_strandEnd c)

/-- The spot at the other end of the strand at a spot. -/
def otherEnd (q : Spot c) : Spot c :=
  strandEnd c (((strandEndEquiv c).symm q).1, !((strandEndEquiv c).symm q).2)

/-- The other end of an end of a strand. -/
theorem otherEnd_strandEnd (k : Strand c) (b : Bool) :
    otherEnd c (strandEnd c (k, b)) = strandEnd c (k, !b) := by
  rw [otherEnd, show strandEnd c (k, b) = strandEndEquiv c (k, b) from rfl,
    Equiv.symm_apply_apply]

/-- Going to the other end twice comes back. -/
theorem involutive_otherEnd : Function.Involutive (otherEnd c) := fun q => by
  obtain ⟨⟨k, b⟩, rfl⟩ := (bijective_strandEnd c).2 q
  rw [otherEnd_strandEnd, otherEnd_strandEnd, Bool.not_not]

/-- The other end is another spot. -/
theorem otherEnd_ne (q : Spot c) : otherEnd c q ≠ q := fun h => by
  obtain ⟨⟨k, b⟩, rfl⟩ := (bijective_strandEnd c).2 q
  rw [otherEnd_strandEnd] at h
  have := congrArg Prod.snd ((bijective_strandEnd c).1 h)
  cases b <;> simp at this

/-- The place of a spot on the line of its band: the spots are symmetric about zero. -/
def spotPos (q : Spot c) : ℝ := 2 * (q.2 : ℕ) + 1 - (c q.1 + c (prevSide q.1) : ℕ)

/-- Spots of one side lie at their places in the same order. -/
theorem spotPos_lt_iff {q q' : Spot c} (h : q.1 = q'.1) :
    spotPos c q < spotPos c q' ↔ (q.2 : ℕ) < q'.2 := by
  have e : c q.1 + c (prevSide q.1) = c q'.1 + c (prevSide q'.1) := by rw [h]
  simp only [spotPos, e, sub_lt_sub_iff_right, add_lt_add_iff_right]
  rw [mul_lt_mul_iff_right₀ two_pos, Nat.cast_lt]

/-- Different spots of one side lie at different places. -/
theorem spotPos_eq_iff {q q' : Spot c} (h : q.1 = q'.1) : spotPos c q = spotPos c q' ↔ q = q' := by
  refine ⟨fun e => Spot.ext h ?_, fun e => by rw [e]⟩
  rcases lt_trichotomy (q.2 : ℕ) q'.2 with h' | h' | h'
  · exact absurd e ((spotPos_lt_iff c h).2 h').ne
  · exact h'
  · exact absurd e ((spotPos_lt_iff c h.symm).2 h').ne'

variable (G : TriangleGluing E F)

open scoped Classical in
/-- The other side of the edge of a side, and the side itself on the boundary. -/
def glueSide (h : F × Fin 3) : F × Fin 3 :=
  if hh : ∃ g, g ≠ h ∧ G.side g.1 g.2 = G.side h.1 h.2 then hh.choose else h

variable {G}

/-- The glued side lies on the same edge. -/
theorem side_glueSide (h : F × Fin 3) :
    G.side (G.glueSide h).1 (G.glueSide h).2 = G.side h.1 h.2 := by
  unfold glueSide
  split_ifs with hh
  exacts [hh.choose_spec.2, rfl]

/-- Another side on the edge of a side is the glued one. -/
theorem glueSide_eq_of_side_eq {h g : F × Fin 3} (hne : g ≠ h)
    (e : G.side g.1 g.2 = G.side h.1 h.2) : G.glueSide h = g := by
  have hh : ∃ g, g ≠ h ∧ G.side g.1 g.2 = G.side h.1 h.2 := ⟨g, hne, e⟩
  rw [glueSide, dif_pos hh]
  rcases incidences_eq_or_eq_or_eq (G := G) (a := h) rfl hh.choose_spec.2 e with h' | h' | h'
  exacts [absurd h'.symm hh.choose_spec.1, absurd h'.symm hne, h']

/-- A side glued to itself is on the boundary. -/
theorem glueSide_eq_self_iff [Finite F] {h : F × Fin 3} :
    G.glueSide h = h ↔ G.IsBoundarySide h := by
  constructor
  · intro e
    refine Set.ncard_eq_one.2 ⟨h, Set.eq_singleton_iff_unique_mem.2 ⟨rfl, fun g hg => ?_⟩⟩
    by_contra hne
    exact hne ((glueSide_eq_of_side_eq hne hg).symm.trans e)
  · intro hb
    by_contra hne
    exact not_isBoundarySide_of_side_eq (side_glueSide h).symm (Ne.symm hne) hb

/-- Gluing sides is an involution. -/
theorem involutive_glueSide : Function.Involutive G.glueSide := fun h => by
  by_cases e : G.glueSide h = h
  · rw [e, e]
  · exact glueSide_eq_of_side_eq (Ne.symm e) (side_glueSide h).symm

variable {c}

/-- The two sides of an edge have equally many spots. -/
theorem card_spot_glueSide (hc : G.IsCornerData fun k => (c k : ℤ)) (h : F × Fin 3) :
    c (G.glueSide h) + c (prevSide (G.glueSide h)) = c h + c (prevSide h) := by
  have := hc _ _ (side_glueSide h)
  simp only at this
  exact_mod_cast this

open scoped Classical in
/-- The spot glued to a spot: on the other side of the edge in opposite order. -/
def glueSpot (hc : G.IsCornerData fun k => (c k : ℤ)) (q : Spot c) : Spot c :=
  if G.glueSide q.1 = q.1 then q
  else ⟨G.glueSide q.1, Fin.cast (card_spot_glueSide hc q.1).symm q.2.rev⟩

variable (hc : G.IsCornerData fun k => (c k : ℤ))

/-- The side of the glued spot is the glued side. -/
theorem glueSpot_fst (q : Spot c) : (glueSpot hc q).1 = G.glueSide q.1 := by
  unfold glueSpot
  split_ifs with h
  exacts [h.symm, rfl]

/-- A glued spot other than the spot counts from the other end of the row. -/
theorem glueSpot_val {q : Spot c} (h : G.glueSide q.1 ≠ q.1) :
    ((glueSpot hc q).2 : ℕ) = c q.1 + c (prevSide q.1) - (q.2 + 1) := by
  rw [glueSpot, if_neg h, Fin.val_cast, Fin.val_rev]

/-- A glued spot other than the spot lies at the opposite place. -/
theorem spotPos_glueSpot {q : Spot c} (h : G.glueSide q.1 ≠ q.1) :
    spotPos c (glueSpot hc q) = -spotPos c q := by
  rw [glueSpot, if_neg h]
  simp only [spotPos, Fin.val_cast, Fin.val_rev, card_spot_glueSide hc]
  rw [Nat.cast_sub q.2.2]
  push_cast
  ring

/-- Gluing spots is an involution. -/
theorem involutive_glueSpot : Function.Involutive (glueSpot hc) := fun q => by
  by_cases h : G.glueSide q.1 = q.1
  · have : glueSpot hc q = q := by rw [glueSpot, if_pos h]
    rw [this, this]
  have h' : G.glueSide (glueSpot hc q).1 ≠ (glueSpot hc q).1 := by
    rw [glueSpot_fst, involutive_glueSide]
    exact Ne.symm h
  refine Spot.ext ?_ ?_
  · rw [glueSpot_fst, glueSpot_fst, involutive_glueSide]
  · have hrow : c (glueSpot hc q).1 + c (prevSide (glueSpot hc q).1) =
        c q.1 + c (prevSide q.1) := by
      rw [glueSpot_fst, card_spot_glueSide hc]
    have := q.2.2
    rw [glueSpot_val hc h', glueSpot_val hc h, hrow]
    omega

end Canon.TriangleGluing

end
