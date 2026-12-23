import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.Link
import Canon.Other.Proofs.Lemmas.Skein.Torus.LatticePaths.RoundedPath

/-!
# The mosaic of a family of staircases

Staircases visit a lattice point once, along one tile, or twice, once horizontally and once
vertically. So they fill the cells of a mosaic, with the higher passage on top at the crossings,
and rounded staircases meet only at crossings.
-/

noncomputable section

open Real Set

namespace Canon.Skein.Torus

/-- The tile with one strand between two sides. -/
def Tile.join (a b : Side) : Tile :=
  if a.1 = b.1 then .straight a.1 else if a.1 then .corner b.2 a.2 else .corner a.2 b.2

/-- The tile of one strand joins its two sides only. -/
lemma Tile.partner_join {a b : Side} (h : b ≠ a) {x y : Side} :
    (Tile.join a b).partner x = some y ↔ (a = x ∧ b = y) ∨ (b = x ∧ a = y) := by
  revert h
  obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := b <;> obtain ⟨_ | _, _ | _⟩ := x <;>
    obtain ⟨_ | _, _ | _⟩ := y <;> decide

/-- The side towards a unit lattice vector. -/
def Side.ofVec (p : ℤ × ℤ) : Side := (decide (p.1 = 0), decide (p.1 + p.2 < 0))

/-- The step across the side towards a unit vector is that vector. -/
lemma Side.vec_ofVec {p : ℤ × ℤ}
    (h : (p.2 = 0 ∧ (p.1 = 1 ∨ p.1 = -1)) ∨ (p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = -1))) :
    (Side.ofVec p).vec = p := by
  obtain ⟨a, b⟩ := p
  simp only at h
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> rfl

/-- The axis of a side is that of its step. -/
lemma Side.axis_eq {a : Side} : (a.vec.2 = 0 ↔ a.1 = false) ∧ (a.vec.1 = 0 ↔ a.1 = true) := by
  obtain ⟨_ | _, _ | _⟩ := a <;> simp [Side.vec]

/-- A straight strand runs straight. -/
lemma tilePoint_opp (r : ℝ → ℝ) (a : Side) (s : ℝ) : tilePoint r a a.opp s = (-s) • a.dir := by
  simp only [tilePoint, Side.dir, Side.vec_opp, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  ext <;> simp <;> ring

/-- Strands on the two axes meet only at the centre. -/
lemma eq_zero_of_straight {r : ℝ → ℝ} {a c : Side} {s s' : ℝ} (ha : a.1 = false) (hc : c.1 = true)
    (h : tilePoint r a a.opp s = tilePoint r c c.opp s') : s = 0 ∧ s' = 0 := by
  rw [tilePoint_opp, tilePoint_opp, Prod.ext_iff] at h
  obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := c <;>
    simp [Side.dir, Side.vec] at ha hc h ⊢ <;> constructor <;> linarith [h.1, h.2]

/-- Strands of two cells meet only at the middle of the side between them. -/
lemma vec_of_point_eq {r : ℝ → ℝ} (hr : IsStrandRamp r) {t t' : Tile} {a b c d : Side}
    (h : t.partner a = some b) (h' : t'.partner c = some d) {p q : ℤ × ℤ} (hne : p ≠ q) {s s' : ℝ}
    (hs : s ∈ Ico (-(1 / 2) : ℝ) (1 / 2)) (hs' : s' ∈ Ico (-(1 / 2) : ℝ) (1 / 2))
    (he : Mosaic.latticePoint p + tilePoint r a b s = Mosaic.latticePoint q + tilePoint r c d s') :
    q = p + a.vec ∧ c = a.opp := by
  obtain ⟨b1, b2⟩ := abs_tilePoint_le hr h (abs_le.2 ⟨hs.1, hs.2.le⟩)
  obtain ⟨b3, b4⟩ := abs_tilePoint_le hr h' (abs_le.2 ⟨hs'.1, hs'.2.le⟩)
  rcases hs.1.eq_or_lt with e | e
  · rcases hs'.1.eq_or_lt with e' | e'
    · rw [← e, ← e', tilePoint_start hr, tilePoint_start hr] at he
      have hd : 2 * p.1 + a.vec.1 = 2 * q.1 + c.vec.1 ∧ 2 * p.2 + a.vec.2 = 2 * q.2 + c.vec.2 := by
        simp only [Prod.ext_iff, Mosaic.latticePoint, Side.dir, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at he
        constructor <;> rw [← Int.cast_inj (α := ℝ)] <;> push_cast <;> linarith [he.1, he.2]
      have hne' : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
        by_contra hh; push Not at hh; exact hne (Prod.ext hh.1 hh.2)
      obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := c <;>
        simp [Side.vec, Side.opp, Prod.ext_iff] at hd hne' ⊢ <;> omega
    · obtain ⟨c1, c2⟩ := abs_tilePoint_lt hr h' ⟨e', hs'.2⟩
      exact absurd (Mosaic.eq_of_latticePoint he (by linarith) (by linarith)) hne
  · obtain ⟨c1, c2⟩ := abs_tilePoint_lt hr h ⟨e, hs.2⟩
    exact absurd (Mosaic.eq_of_latticePoint he (by linarith) (by linarith)) hne

namespace Lattice.Corners

open Mosaic (cell latticePoint scale)

variable {N n : ℕ} (C : Corners N n) {i j : Fin n} {m l : ℤ}

/-- The side at which a staircase enters the cell of the time `m`. -/
def inSide (i : Fin n) (m : ℤ) : Side := Side.ofVec (-C.step i (m - 1))

/-- The side at which a staircase leaves the cell of the time `m`. -/
def outSide (i : Fin n) (m : ℤ) : Side := Side.ofVec (C.step i m)

/-- The step across the entry leads back. -/
lemma vec_inSide : (C.inSide i m).vec = -C.step i (m - 1) := by
  refine Side.vec_ofVec ?_
  simp only [Prod.fst_neg, Prod.snd_neg, neg_eq_zero, neg_inj]
  have := C.step_unit i (m - 1)
  omega

/-- The step across the exit is the next one. -/
lemma vec_outSide : (C.outSide i m).vec = C.step i m := Side.vec_ofVec (C.step_unit i m)

/-- A staircase does not leave where it entered. -/
lemma outSide_ne_inSide : C.outSide i m ≠ C.inSide i m := fun h => by
  have h' := congrArg Side.vec h
  rw [vec_outSide, vec_inSide] at h'
  have := C.step_succ_ne_neg i (m - 1)
  rw [sub_add_cancel] at this
  exact this h'

/-- A staircase enters the next cell opposite to its exit. -/
lemma inSide_succ : C.inSide i (m + 1) = (C.outSide i m).opp :=
  Side.vec_injective (by rw [vec_inSide, Side.vec_opp, vec_outSide, add_sub_cancel_right])

/-- A staircase does not pass one time in both directions. -/
lemma not_pass_both (h : C.IsHorizontalPass i m) (h' : C.IsVerticalPass i m) : False := by
  have := C.step_unit i m
  have := h.2
  have := h'.2
  omega

/-- A horizontal passage runs straight between horizontal sides. -/
lemma sides_of_horizontal (h : C.IsHorizontalPass i m) :
    (C.inSide i m).1 = false ∧ C.outSide i m = (C.inSide i m).opp := by
  have h1 : (C.inSide i m).1 = false := Side.axis_eq.1.1 (by rw [vec_inSide]; simp [h.1])
  have h2 : (C.outSide i m).1 = false := Side.axis_eq.1.1 (by rw [vec_outSide]; exact h.2)
  refine ⟨h1, ?_⟩
  have hne := C.outSide_ne_inSide (i := i) (m := m)
  generalize C.inSide i m = a at *
  generalize C.outSide i m = b at *
  obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := b <;> simp_all [Side.opp]

/-- A vertical passage runs straight between vertical sides. -/
lemma sides_of_vertical (h : C.IsVerticalPass i m) :
    (C.inSide i m).1 = true ∧ C.outSide i m = (C.inSide i m).opp := by
  have h1 : (C.inSide i m).1 = true := Side.axis_eq.2.1 (by rw [vec_inSide]; simp [h.1])
  have h2 : (C.outSide i m).1 = true := Side.axis_eq.2.1 (by rw [vec_outSide]; exact h.2)
  refine ⟨h1, ?_⟩
  have hne := C.outSide_ne_inSide (i := i) (m := m)
  generalize C.inSide i m = a at *
  generalize C.outSide i m = b at *
  obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := b <;> simp_all [Side.opp]

/-- After whole rounds a staircase is at its old point, moved by turns. -/
lemma path_add_mul (i : Fin n) (m q : ℤ) :
    C.path i (m + C.steps i * q) =
      C.path i m + (q * ((C.shift i).1 * N), q * ((C.shift i).2 * N)) :=
  Prod.ext
    (add_mul_period (f := fun t => (C.path i t).1) (fun t => by simp [C.path_add_steps]) m q)
    (add_mul_period (f := fun t => (C.path i t).2) (fun t => by simp [C.path_add_steps]) m q)

/-- After whole rounds the steps are the same. -/
lemma step_add_mul (i : Fin n) (m q : ℤ) : C.step i (m + C.steps i * q) = C.step i m := by
  rw [step, step, show m + C.steps i * q + 1 = m + 1 + C.steps i * q by ring, C.path_add_mul,
    C.path_add_mul, add_sub_add_right_eq_sub]

/-- Lattice points have one cell exactly if they are congruent. -/
lemma cell_eq_iff {p q : ℤ × ℤ} : cell N p = cell N q ↔ Congruent N p q := by
  simp only [cell, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub, Congruent]
  rw [dvd_sub_comm, dvd_sub_comm (b := q.2)]

/-- Visits a whole number of rounds apart fill one tile in one way. -/
lemma same_visit (h : C.steps i ∣ m - l) :
    cell N (C.path i m) = cell N (C.path i l) ∧ C.inSide i m = C.inSide i l ∧
      C.outSide i m = C.outSide i l ∧ (C.IsHorizontalPass i m ↔ C.IsHorizontalPass i l) ∧
      (C.IsVerticalPass i m ↔ C.IsVerticalPass i l) := by
  obtain ⟨q, hq⟩ := h
  obtain rfl : m = l + C.steps i * q := by linarith
  have h1 := C.step_add_mul i l q
  have h2 : C.step i (l + C.steps i * q - 1) = C.step i (l - 1) := by
    rw [show l + C.steps i * q - 1 = l - 1 + C.steps i * q by ring, C.step_add_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [C.path_add_mul, cell_eq_iff]
    exact ⟨⟨q * (C.shift i).1, by simp; ring⟩, q * (C.shift i).2, by simp; ring⟩
  all_goals simp only [inSide, outSide, IsHorizontalPass, IsVerticalPass, h1, h2]

/-- A horizontal and a vertical passage through one cell. -/
def IsCrossing (v : ZMod N × ZMod N) (i : Fin n) (m : ℤ) (j : Fin n) (l : ℤ) : Prop :=
  cell N (C.path i m) = v ∧ cell N (C.path j l) = v ∧ C.IsHorizontalPass i m ∧ C.IsVerticalPass j l

/-- Two visits of one cell are one up to whole rounds or make a crossing. -/
lemma eq_or_isCrossing {v : ZMod N × ZMod N} (h : cell N (C.path i m) = v)
    (h' : cell N (C.path j l) = v) :
    (i = j ∧ C.steps i ∣ m - l) ∨ C.IsCrossing v i m j l ∨ C.IsCrossing v j l i m :=
  (C.eq_or_pass_of_congruent i (cell_eq_iff.1 (h.trans h'.symm))).imp_right
    (Or.imp (fun p => ⟨h, h', p.1, p.2⟩) fun p => ⟨h', h, p.2, p.1⟩)

/-- All horizontal passages through a cell are one up to whole rounds, and so are all vertical
ones. -/
lemma eq_of_isCrossing {v : ZMod N × ZMod N} {i' j' : Fin n} {m' l' : ℤ}
    (h : C.IsCrossing v i m j l) (h' : C.IsCrossing v i' m' j' l') :
    (i = i' ∧ C.steps i ∣ m - m') ∧ (j = j' ∧ C.steps j ∣ l - l') := by
  obtain ⟨a, b, c, d⟩ := h
  obtain ⟨a', b', c', d'⟩ := h'
  constructor
  · exact (C.eq_or_isCrossing a a').resolve_right fun e => e.elim
      (fun e => C.not_pass_both c' e.2.2.2) fun e => C.not_pass_both c e.2.2.2
  · exact (C.eq_or_isCrossing b b').resolve_right fun e => e.elim
      (fun e => C.not_pass_both e.2.2.1 d) fun e => C.not_pass_both e.2.2.1 d'

variable (z : Fin n → ℤ → ℝ)

/-- The vertical passage is above the horizontal one. -/
def IsVerticalOver (v : ZMod N × ZMod N) : Prop :=
  ∃ i m j l, C.IsCrossing v i m j l ∧ z i m < z j l

open Classical in
/-- The tile of a cell, with the higher passage on top at a crossing. -/
def tile (v : ZMod N × ZMod N) : Tile :=
  if ∃ i m j l, C.IsCrossing v i m j l then .cross (decide (C.IsVerticalOver z v))
  else if h : ∃ p : Fin n × ℤ, cell N (C.path p.1 p.2) = v then
    Tile.join (C.inSide h.choose.1 h.choose.2) (C.outSide h.choose.1 h.choose.2)
  else .empty

/-- The sides joined in a cell are those joined by the staircases through it. -/
lemma partner_tile {v : ZMod N × ZMod N} {a b : Side} :
    (C.tile z v).partner a = some b ↔ ∃ i m, cell N (C.path i m) = v ∧
      ((C.inSide i m = a ∧ C.outSide i m = b) ∨ (C.outSide i m = a ∧ C.inSide i m = b)) := by
  unfold tile
  split_ifs with hX hV
  · obtain ⟨i, m, j, l, hX⟩ := hX
    simp only [Tile.partner, Option.some.injEq]
    constructor
    · rintro rfl
      have key : ∀ k c, cell N (C.path k c) = v → (C.inSide k c).1 = a.1 →
          C.outSide k c = (C.inSide k c).opp → ∃ i m, cell N (C.path i m) = v ∧
            ((C.inSide i m = a ∧ C.outSide i m = a.opp) ∨
              (C.outSide i m = a ∧ C.inSide i m = a.opp)) := by
        refine fun k c hk hax ho => ⟨k, c, hk, ?_⟩
        rw [ho]
        generalize C.inSide k c = e at hax
        obtain ⟨_ | _, _ | _⟩ := e <;> obtain ⟨_ | _, _ | _⟩ := a <;> simp_all [Side.opp]
      obtain ⟨hi, hj, hH, hV⟩ := hX
      rcases ha : a.1 with - | -
      · exact key i m hi ((C.sides_of_horizontal hH).1.trans ha.symm) (C.sides_of_horizontal hH).2
      · exact key j l hj ((C.sides_of_vertical hV).1.trans ha.symm) (C.sides_of_vertical hV).2
    · rintro ⟨k, c, hk, hs⟩
      have ho : C.outSide k c = (C.inSide k c).opp := by
        rcases C.eq_or_isCrossing hX.1 hk with ⟨rfl, hd⟩ | e | e
        · exact (C.sides_of_horizontal ((C.same_visit hd).2.2.2.1.1 hX.2.2.1)).2
        · exact (C.sides_of_vertical e.2.2.2).2
        · exact (C.sides_of_horizontal e.2.2.1).2
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ho.symm
      · rw [ho, Side.opp_opp]
  · rw [Tile.partner_join C.outSide_ne_inSide]
    refine ⟨fun h => ⟨_, _, hV.choose_spec, h⟩, ?_⟩
    rintro ⟨k, c, hk, hs⟩
    rcases C.eq_or_isCrossing hV.choose_spec hk with ⟨e, hd⟩ | e | e
    · subst e
      obtain ⟨-, e1, e2, -⟩ := C.same_visit hd
      rwa [e1, e2]
    · exact absurd ⟨_, _, _, _, e⟩ hX
    · exact absurd ⟨_, _, _, _, e⟩ hX
  · simp only [Tile.partner, reduceCtorEq, false_iff]
    rintro ⟨k, c, hk, -⟩
    exact hV ⟨(k, c), hk⟩

/-- A staircase joins its entry to its exit. -/
lemma partner_inSide (i : Fin n) (m : ℤ) :
    (C.tile z (cell N (C.path i m))).partner (C.inSide i m) = some (C.outSide i m) :=
  (C.partner_tile z).2 ⟨i, m, rfl, .inl ⟨rfl, rfl⟩⟩

/-- A side met in a cell is met from the neighbouring cell. -/
lemma isSome_neighbour {v : ZMod N × ZMod N} {a : Side}
    (h : ((C.tile z v).partner a).isSome) :
    ((C.tile z (v + ((a.vec.1 : ZMod N), (a.vec.2 : ZMod N)))).partner a.opp).isSome := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨i, m, rfl, hs⟩ := (C.partner_tile z).1 hb
  rw [Option.isSome_iff_exists]
  rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · refine ⟨_, (C.partner_tile z).2 ⟨i, m - 1, ?_, .inr ⟨?_, rfl⟩⟩⟩
    · rw [show C.path i (m - 1) = C.path i m + (C.inSide i m).vec by
        rw [vec_inSide, step, sub_add_cancel]; abel, Mosaic.cell_add]
      rfl
    · have := C.inSide_succ (i := i) (m := m - 1)
      rw [sub_add_cancel] at this
      rw [this, Side.opp_opp]
  · refine ⟨_, (C.partner_tile z).2 ⟨i, m + 1, ?_, .inl ⟨C.inSide_succ, rfl⟩⟩⟩
    rw [show C.path i (m + 1) = C.path i m + (C.outSide i m).vec by rw [vec_outSide, step]; abel,
      Mosaic.cell_add]
    rfl

/-- The mosaic of the staircases. -/
def mosaic : Mosaic N where
  tile := C.tile z
  matching v a := Bool.eq_iff_iff.2 ⟨C.isSome_neighbour z, fun h => by
    have h' := C.isSome_neighbour z h
    rwa [Side.opp_opp, Side.vec_opp, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, Int.cast_neg,
      ← Prod.neg_mk, add_neg_cancel_right] at h'⟩

/-- The height coefficients along a staircase. -/
def bumps (i : Fin n) (m : ℤ) : ℝ := (C.tile z (cell N (C.path i m))).bump (C.inSide i m)

/-- The height coefficients repeat. -/
lemma bumps_add_steps (i : Fin n) (m : ℤ) : C.bumps z i (m + C.steps i) = C.bumps z i m := by
  obtain ⟨h1, h2, -⟩ := C.same_visit (i := i) (m := m + C.steps i) (l := m)
    (by rw [add_sub_cancel_left])
  rw [bumps, bumps, h1, h2]

/-- At a crossing the higher passage is the one with the bump. -/
lemma bumps_of_isCrossing {v : ZMod N × ZMod N} (h : C.IsCrossing v i m j l)
    (hz : ∀ k a b, C.steps k ∣ a - b → z k a = z k b) (hne : z i m ≠ z j l) :
    (z i m < z j l ∧ C.bumps z i m = 0 ∧ C.bumps z j l = 1) ∨
      (z j l < z i m ∧ C.bumps z i m = 1 ∧ C.bumps z j l = 0) := by
  have hX : ∃ i m j l, C.IsCrossing v i m j l := ⟨i, m, j, l, h⟩
  have hover : C.IsVerticalOver z v ↔ z i m < z j l := by
    refine ⟨?_, fun hlt => ⟨i, m, j, l, h, hlt⟩⟩
    rintro ⟨i', m', j', l', h', hlt⟩
    obtain ⟨⟨rfl, d⟩, rfl, d'⟩ := C.eq_of_isCrossing h h'
    rwa [← hz _ _ _ d, ← hz _ _ _ d'] at hlt
  have hb : C.bumps z i m = (if z i m < z j l then 0 else 1) ∧
      C.bumps z j l = if z i m < z j l then 1 else 0 := by
    obtain ⟨hi, hj, hH, hV⟩ := h
    rw [bumps, bumps, hi, hj, tile, if_pos hX]
    simp only [Tile.bump, (C.sides_of_horizontal hH).1, (C.sides_of_vertical hV).1]
    by_cases hlt : z i m < z j l
    · simp [hover.2 hlt, hlt]
    · simp [mt hover.1 hlt, hlt]
  rcases hne.lt_or_gt with hlt | hlt
  · exact .inl ⟨hlt, by rw [hb.1, if_pos hlt], by rw [hb.2, if_pos hlt]⟩
  · exact .inr ⟨hlt, by rw [hb.1, if_neg hlt.asymm], by rw [hb.2, if_neg hlt.asymm]⟩

/-- Near the time `m` a rounded staircase is the strand of its tile. -/
lemma curve_eq {τ : ℝ} (h : |τ - m| ≤ 3 / 4) :
    C.curve i τ = scale N • (latticePoint (C.path i m) +
      tilePoint edgeRamp (C.inSide i m) (C.outSide i m) (τ - m)) := by
  have hp : ∀ p q : ℤ × ℤ, latticePoint q - latticePoint p =
      (((q - p).1 : ℝ), ((q - p).2 : ℝ)) := fun p q => by simp [latticePoint]
  rw [curve, ← cornerPath_edgeRamp, cornerPath_eq isRamp_edgeRamp h, cornerPiece, vertex, vertex,
    vertex, ← smul_sub, ← smul_sub, hp, hp, tilePoint, Side.dir, Side.dir, vec_inSide, vec_outSide,
    step, step, sub_add_cancel]
  simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, ← Prod.neg_mk]
  module

/-- Rounded staircases meet only at whole times where two passages cross. -/
theorem eq_or_isCrossing_of_curve [NeZero N] {τ σ : ℝ}
    (h : angleMap 1 (C.curve i τ) = angleMap 1 (C.curve j σ)) :
    (i = j ∧ ∃ q : ℤ, σ = τ + q * C.steps i) ∨ ∃ m l : ℤ, τ = m ∧ σ = l ∧
      (C.IsCrossing (cell N (C.path i m)) i m j l ∨
        C.IsCrossing (cell N (C.path i m)) j l i m) := by
  set m := round τ
  set l := round σ
  have hrange : ∀ x : ℝ, x - round x ∈ Ico (-(1 / 2) : ℝ) (1 / 2) := fun x => by
    rw [round_eq, mem_Ico]
    constructor <;> linarith [Int.floor_le (x + 1 / 2), Int.lt_floor_add_one (x + 1 / 2)]
  have hr := isRamp_edgeRamp.isStrandRamp
  rw [C.curve_eq (m := m) ((abs_sub_round τ).trans (by norm_num)),
    C.curve_eq (m := l) ((abs_sub_round σ).trans (by norm_num)), Mosaic.angleMap_scale_eq_iff] at h
  obtain ⟨w, hw⟩ := h
  rw [add_right_comm, ← Mosaic.latticePoint_add] at hw
  have hj : cell N (C.path j l + (N : ℤ) • w) = cell N (C.path j l) := by simp [cell]
  have hin := C.partner_inSide 0 i m
  have hout := C.partner_inSide 0 j l
  by_cases hpq : C.path i m = C.path j l + (N : ℤ) • w
  · rw [hpq] at hw
    have he := add_left_cancel hw
    rcases C.eq_or_isCrossing (v := cell N (C.path i m)) rfl (hj.symm.trans (by rw [hpq])) with
      ⟨rfl, hd⟩ | e | e
    · obtain ⟨-, e1, e2, -⟩ := C.same_visit hd
      rw [← e1, ← e2] at he
      have hjoin : (Tile.join (C.inSide i m) (C.outSide i m)).partner (C.inSide i m) =
          some (C.outSide i m) := (Tile.partner_join C.outSide_ne_inSide).2 (.inl ⟨rfl, rfl⟩)
      rcases strand_eq_of_point_eq hr hjoin hjoin he (by
          unfold Tile.join; split_ifs <;> simp [Tile.bump, tileHeight]) with ⟨-, -, hs⟩ | hs
      · obtain ⟨q, hq⟩ := hd
        refine .inl ⟨rfl, -q, ?_⟩
        have hq' : (m : ℝ) - l = C.steps i * q := mod_cast hq
        push_cast
        linarith
      · exact absurd hs C.outSide_ne_inSide.symm
    · obtain ⟨a1, a2⟩ := C.sides_of_horizontal e.2.2.1
      obtain ⟨a3, a4⟩ := C.sides_of_vertical e.2.2.2
      rw [a2, a4] at he
      obtain ⟨x, y⟩ := eq_zero_of_straight a1 a3 he
      exact .inr ⟨m, l, sub_eq_zero.1 x, sub_eq_zero.1 y, .inl e⟩
    · obtain ⟨a1, a2⟩ := C.sides_of_horizontal e.2.2.1
      obtain ⟨a3, a4⟩ := C.sides_of_vertical e.2.2.2
      rw [a2, a4] at he
      obtain ⟨y, x⟩ := eq_zero_of_straight a1 a3 he.symm
      exact .inr ⟨m, l, sub_eq_zero.1 x, sub_eq_zero.1 y, .inr e⟩
  · exfalso
    obtain ⟨h1, h2⟩ := vec_of_point_eq hr hin hout hpq (hrange τ) (hrange σ) hw
    have e1 : C.step j (l - 1) = -C.step i (m - 1) := by
      have := congrArg Side.vec h2
      rw [vec_inSide, Side.vec_opp, vec_inSide] at this
      exact neg_inj.1 (by simpa using this)
    have hcell : cell N (C.path j (l - 1)) = cell N (C.path i m) := by
      rw [show C.path i m = C.path j (l - 1) + (N : ℤ) • w by
        rw [← add_neg_cancel_right (C.path i m) (C.inSide i m).vec, ← h1, vec_inSide, neg_neg,
          ← neg_neg (C.step i (m - 1)), ← e1, step, sub_add_cancel]
        abel]
      simp [cell]
    rcases C.eq_or_isCrossing (v := cell N (C.path i m)) rfl hcell with ⟨rfl, q, hq⟩ | e | e
    · have hs := C.step_add_mul i (l - 1) q
      rw [← hq, add_sub_cancel, e1] at hs
      have := C.step_succ_ne_neg i (m - 1)
      rw [sub_add_cancel] at this
      exact this hs
    · have h3 := C.step_unit i (m - 1)
      have h4 := e.2.2.1.1
      have h5 := e.2.2.2.2
      rw [e1, Prod.fst_neg, neg_eq_zero] at h5
      omega
    · have h3 := C.step_unit i (m - 1)
      have h4 := e.2.2.1.2
      have h5 := e.2.2.2.1
      rw [e1, Prod.snd_neg, neg_eq_zero] at h4
      omega

/-- The rounded staircases with their bumps run over the mosaic. -/
lemma mem_cover (i : Fin n) (τ : ℝ) :
    (C.curve i τ, bumpPath (C.bumps z i) τ) ∈ (C.mosaic z).cover edgeRamp :=
  ⟨C.path i (round τ), C.inSide i (round τ), C.outSide i (round τ), τ - round τ,
    C.partner_inSide z i _, abs_sub_round τ, C.curve_eq ((abs_sub_round τ).trans (by norm_num)),
    bumpPath_eq _ ((abs_sub_round τ).trans (by norm_num))⟩

/-- Every point over the mosaic lies on a rounded staircase with its bumps, up to full turns. -/
lemma exists_of_mem_cover [NeZero N] {x : (ℝ × ℝ) × ℝ} (hx : x ∈ (C.mosaic z).cover edgeRamp) :
    ∃ i τ, angleMap 1 x.1 = angleMap 1 (C.curve i τ) ∧ x.2 = bumpPath (C.bumps z i) τ := by
  obtain ⟨v, a, b, s, hab, hs, hX, hZ⟩ := hx
  have hr := isRamp_edgeRamp.isStrandRamp
  obtain ⟨i, m, hcell, hd⟩ := (C.partner_tile z).1 hab
  obtain ⟨σ, hσ, hpt, hht⟩ : ∃ σ : ℝ, |σ| ≤ 1 / 2 ∧
      tilePoint edgeRamp (C.inSide i m) (C.outSide i m) σ = tilePoint edgeRamp a b s ∧
      tileHeight (C.bumps z i m) σ = x.2 := by
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨s, hs, rfl, by rw [hZ, bumps, hcell]; rfl⟩
    · refine ⟨-s, by rwa [abs_neg], tilePoint_rev hr _ _ _, ?_⟩
      rw [hZ, tileHeight_neg, bumps, hcell, ← Tile.bump_partner hab]
      rfl
  obtain ⟨⟨w1, hw1⟩, w2, hw2⟩ := cell_eq_iff.1 hcell
  have hsub : |m + σ - (m : ℝ)| ≤ 3 / 4 := by rw [add_sub_cancel_left]; linarith
  refine ⟨i, m + σ, ?_, ?_⟩
  · rw [hX, C.curve_eq hsub, add_sub_cancel_left, hpt, Mosaic.angleMap_scale_eq_iff]
    refine ⟨(-w1, -w2), ?_⟩
    rw [add_right_comm, ← Mosaic.latticePoint_add]
    congr 2
    ext <;> simp <;> linarith
  · rw [bumpPath_eq _ hsub, ← hht]
    show _ = tileHeight (C.bumps z i m) ((m : ℝ) + σ - m)
    rw [add_sub_cancel_left]

end Lattice.Corners

end Canon.Skein.Torus

end
