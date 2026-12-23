import Mathlib.Data.ZMod.Basic
import Canon.Other.Proofs.Lemmas.Skein.Torus.CornerPath

/-!
# Mosaics on the torus

A mosaic fills each cell of an `N` by `N` lattice on the torus with a tile, so that strands cross
the sides of the cells in matching pairs. The cells are centred at the lattice points, and on each
tile the strands are straight or turn with a rounded corner; a crossing has a bump of height on
the upper strand.
-/

noncomputable section

open Real Set

namespace Canon.Skein.Torus

/-- The four sides of a cell: whether the axis is the second one, and whether the sign is
negative. -/
abbrev Side : Type := Bool × Bool

namespace Side

/-- The step to the neighbouring cell across a side. -/
def vec : Side → ℤ × ℤ
  | (false, false) => (1, 0)
  | (false, true) => (-1, 0)
  | (true, false) => (0, 1)
  | (true, true) => (0, -1)

/-- The opposite side. -/
def opp (a : Side) : Side := (a.1, !a.2)

/-- The step across the opposite side is opposite. -/
lemma vec_opp (a : Side) : vec a.opp = -vec a := by
  obtain ⟨_ | _, _ | _⟩ := a <;> simp [opp, vec]

/-- The opposite of the opposite side is the side. -/
lemma opp_opp (a : Side) : a.opp.opp = a := by simp [opp]

/-- A side differs from its opposite. -/
lemma opp_ne (a : Side) : a.opp ≠ a := by
  obtain ⟨_ | _, _ | _⟩ := a <;> simp [opp]

/-- Steps across two sides are equal only for equal sides. -/
lemma vec_injective : Function.Injective vec := by
  rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ h <;> simp [vec] at h ⊢

/-- The step across a side in the real plane. -/
def dir (a : Side) : ℝ × ℝ := ((vec a).1, (vec a).2)

end Side

/-- The kinds of tiles: no strand, one straight strand along an axis, one turn between a
horizontal and a vertical side, a crossing with the given axis on top, and two turns, which join
sides of opposite or of equal signs. -/
inductive Tile
  | empty
  | straight (vertical : Bool)
  | corner (horizontalNeg verticalNeg : Bool)
  | cross (verticalOver : Bool)
  | turns (mixed : Bool)

namespace Tile

/-- The side where the strand entering at a given side leaves the tile. -/
def partner : Tile → Side → Option Side
  | .empty, _ => none
  | .straight w, a => if a.1 = w then some a.opp else none
  | .corner h v, a =>
      if a = (false, h) then some (true, v) else if a = (true, v) then some (false, h) else none
  | .cross _, a => some a.opp
  | .turns m, a => some (!a.1, xor a.2 m)

/-- Whether the strand at a side is the upper strand of a crossing. -/
def bump : Tile → Side → ℝ
  | .cross o, a => if a.1 = o then 1 else 0
  | _, _ => 0

/-- The height coefficient of a strand is at most one. -/
lemma abs_bump_le (t : Tile) (a : Side) : |t.bump a| ≤ 1 := by
  cases t <;> simp [bump]
  split_ifs <;> simp

/-- Strands have no direction. -/
lemma partner_symm {t : Tile} {a b : Side} (h : t.partner a = some b) : t.partner b = some a := by
  obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := b <;>
    rcases t with _ | (_ | _) | ⟨_ | _, _ | _⟩ | _ | (_ | _) <;>
    simp_all [partner, Side.opp]

/-- A strand does not return to its side. -/
lemma partner_ne {t : Tile} {a b : Side} (h : t.partner a = some b) : b ≠ a := by
  obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := b <;>
    rcases t with _ | (_ | _) | ⟨_ | _, _ | _⟩ | _ | (_ | _) <;>
    simp_all [partner, Side.opp]

/-- Both ends of a strand have the same height coefficient. -/
lemma bump_partner {t : Tile} {a b : Side} (h : t.partner a = some b) : t.bump b = t.bump a := by
  cases t <;> simp only [bump]
  simp only [partner, Option.some.injEq] at h
  subst h
  rfl

/-- Whether two strands cross in the tile. -/
def IsCrossing : Tile → Prop
  | .cross _ => True
  | _ => False

/-- Which sides are met is the same for a crossing and for both pairs of turns. -/
lemma isSome_turns (o m : Bool) (a : Side) :
    ((turns m).partner a).isSome = ((cross o).partner a).isSome := rfl

end Tile

/-- The point at time `s` on the strand of a tile from side `a` to side `b`, relative to the
centre. -/
def tilePoint (r : ℝ → ℝ) (a b : Side) (s : ℝ) : ℝ × ℝ := (r s - s) • a.dir + r s • b.dir

/-- The height at time `s` on a strand with height coefficient `c`. -/
def tileHeight (c s : ℝ) : ℝ := 1 / 2 + c * (bend ((8 * s) ^ 2) / 8)

/-- A mosaic on the `N` by `N` lattice of the torus: a tile in each cell, strands matching along
the sides. -/
@[ext]
structure Mosaic (N : ℕ) where
  /-- The tile in each cell. -/
  tile : ZMod N × ZMod N → Tile
  matching : ∀ v a, ((tile v).partner a).isSome =
    ((tile (v + ((a.vec.1 : ZMod N), (a.vec.2 : ZMod N)))).partner a.opp).isSome

namespace Mosaic

variable {N : ℕ}

/-- The cell of a lattice point. -/
def cell (N : ℕ) (v : ℤ × ℤ) : ZMod N × ZMod N := (v.1, v.2)

/-- Adding lattice points adds the cells. -/
lemma cell_add (v w : ℤ × ℤ) : cell N (v + w) = cell N v + cell N w := by simp [cell]

/-- Every cell is that of a lattice point. -/
lemma cell_surjective : Function.Surjective (cell N) := fun x =>
  ⟨(x.1.cast, x.2.cast), Prod.ext (ZMod.intCast_zmod_cast _) (ZMod.intCast_zmod_cast _)⟩

/-- The scale from the lattice to the angles. -/
def scale (N : ℕ) : ℝ := 2 * π / N

/-- A lattice point in the plane. -/
def latticePoint (v : ℤ × ℤ) : ℝ × ℝ := (v.1, v.2)

/-- Lattice points add in the plane. -/
lemma latticePoint_add (v w : ℤ × ℤ) : latticePoint (v + w) = latticePoint v + latticePoint w := by
  simp [latticePoint]

variable (D : Mosaic N)

/-- The points over a mosaic in the plane of angles and heights, with corners rounded by a ramp. -/
def cover (r : ℝ → ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {x | ∃ (v : ℤ × ℤ) (a b : Side) (s : ℝ), (D.tile (cell N v)).partner a = some b ∧
    |s| ≤ 1 / 2 ∧ x.1 = scale N • (latticePoint v + tilePoint r a b s) ∧
    x.2 = tileHeight ((D.tile (cell N v)).bump a) s}

/-- The number of crossings of a mosaic. -/
def crossingNumber : ℕ := {v | (D.tile v).IsCrossing}.ncard

/-- A mosaic without crossings. -/
def IsCrossingless : Prop := ∀ v, ¬(D.tile v).IsCrossing

open Classical in
/-- Replace a crossing by one of the two pairs of turns. -/
def smooth (v : ZMod N × ZMod N) {o : Bool} (h : D.tile v = .cross o) (m : Bool) : Mosaic N where
  tile w := if w = v then .turns m else D.tile w
  matching w a := by
    have key : ∀ u c, ((if u = v then Tile.turns m else D.tile u).partner c).isSome =
        ((D.tile u).partner c).isSome := fun u c => by
      split_ifs with hu
      · rw [hu, h, Tile.isSome_turns o]
      · rfl
    rw [key, key]
    exact D.matching w a

/-- Smoothing a crossing leaves the other tiles alone. -/
lemma smooth_tile_of_ne {v : ZMod N × ZMod N} {o : Bool} (h : D.tile v = .cross o) (m : Bool)
    {w : ZMod N × ZMod N} (hw : w ≠ v) : (D.smooth v h m).tile w = D.tile w := by
  simp [smooth, hw]

/-- The smoothed tile. -/
lemma smooth_tile_self {v : ZMod N × ZMod N} {o : Bool} (h : D.tile v = .cross o) (m : Bool) :
    (D.smooth v h m).tile v = .turns m := by
  simp [smooth]

/-- Smoothing removes one crossing. -/
lemma crossingNumber_smooth_lt [NeZero N] {v : ZMod N × ZMod N} {o : Bool}
    (h : D.tile v = .cross o) (m : Bool) :
    (D.smooth v h m).crossingNumber < D.crossingNumber := by
  refine Set.ncard_lt_ncard ⟨fun w hw => ?_, fun hs => ?_⟩
  · rcases eq_or_ne w v with rfl | hwv
    · simp [h, Tile.IsCrossing]
    · simpa [D.smooth_tile_of_ne h m hwv] using hw
  · have := hs (show v ∈ {w | (D.tile w).IsCrossing} by simp [h, Tile.IsCrossing])
    simp [D.smooth_tile_self h m, Tile.IsCrossing] at this

end Mosaic

end Canon.Skein.Torus

end
