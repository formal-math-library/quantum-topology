import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.Trace

/-!
# Points on the tiles of a mosaic

The points of a strand lie in its cell, on the boundary only at its two ends. Two strands of one
tile meet only where they are the same strand, since the two turns keep to opposite quadrants and
a crossing separates its strands by height. So points of a mosaic coincide only on one strand, or
where two neighbouring cells meet. All this needs less of the ramp than its flatness near the sides
of the cell.
-/

noncomputable section

open Real Set

namespace Canon.Skein.Torus

variable {r : ℝ → ℝ}

/-- A ramp that keeps a strand inside its cell: zero up to the side where it enters, symmetric
about the centre and positive at it, and less than one half up to the side where it leaves. -/
structure IsStrandRamp (r : ℝ → ℝ) : Prop where
  of_le : ∀ s ≤ -(1 / 2 : ℝ), r s = 0
  neg : ∀ s, r (-s) = r s - s
  nonneg : ∀ s, 0 ≤ r s
  pos_zero : 0 < r 0
  lt_half : ∀ {s : ℝ}, s < 1 / 2 → r s < 1 / 2

/-- A ramp keeps strands inside their cells. -/
lemma IsRamp.isStrandRamp (hr : IsRamp r) : IsStrandRamp r :=
  ⟨fun s hs => hr.of_le s (by linarith), hr.neg, hr.nonneg, hr.pos_zero, fun h => hr.lt_half h⟩

namespace IsStrandRamp

variable (hr : IsStrandRamp r)
include hr

/-- From the side where it leaves on, the ramp is the identity. -/
lemma of_ge {s : ℝ} (hs : 1 / 2 ≤ s) : r s = s := by
  have := hr.neg s
  rw [hr.of_le (-s) (by linarith)] at this
  linarith

/-- The ramp is at least the identity. -/
lemma le_self (s : ℝ) : s ≤ r s := by
  linarith [hr.neg s, hr.nonneg (-s)]

/-- After the start of the step the other weight is less than one half. -/
lemma sub_lt_half {s : ℝ} (hs : -(1 / 2) < s) : r s - s < 1 / 2 := by
  rw [← hr.neg]
  exact hr.lt_half (by linarith)

/-- The two weights of a strand do not vanish together. -/
lemma ne_zero_or (s : ℝ) : r s ≠ 0 ∨ r s - s ≠ 0 := by
  by_contra h
  push Not at h
  obtain rfl : s = 0 := by linarith [h.1, h.2]
  exact hr.pos_zero.ne' h.1

/-- Convex combinations keep strands inside their cells. -/
lemma combination {r' : ℝ → ℝ} (hr' : IsStrandRamp r') {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsStrandRamp fun s => (1 - u) * r s + u * r' s := by
  have h1 : 0 ≤ 1 - u := by linarith [hu.2]
  refine ⟨fun s hs => by simp [hr.of_le s hs, hr'.of_le s hs],
    fun s => by rw [hr.neg, hr'.neg]; ring,
    fun s => add_nonneg (mul_nonneg h1 (hr.nonneg s)) (mul_nonneg hu.1 (hr'.nonneg s)), ?_,
    fun {s} hs => ?_⟩
  · rcases hu.1.eq_or_lt with h | h
    · subst h; simpa using hr.pos_zero
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1 hr.pos_zero.le) (mul_pos h hr'.pos_zero)
  · rcases hu.1.eq_or_lt with h | h
    · subst h; simpa using hr.lt_half hs
    · nlinarith [mul_le_mul_of_nonneg_left (hr.lt_half hs).le h1,
        mul_lt_mul_of_pos_left (hr'.lt_half hs) h]

end IsStrandRamp

/-- The first coordinate of a point on a strand. -/
lemma tilePoint_fst (a b : Side) (s : ℝ) :
    (tilePoint r a b s).1 = (r s - s) * a.dir.1 + r s * b.dir.1 := rfl

/-- The second coordinate of a point on a strand. -/
lemma tilePoint_snd (a b : Side) (s : ℝ) :
    (tilePoint r a b s).2 = (r s - s) * a.dir.2 + r s * b.dir.2 := rfl

/-- A strand traversed backwards has the same points. -/
lemma tilePoint_rev (hr : IsStrandRamp r) (a b : Side) (s : ℝ) :
    tilePoint r b a (-s) = tilePoint r a b s := by
  rw [tilePoint, tilePoint, hr.neg, show r s - s - -s = r s by ring, add_comm]

/-- The height along a strand is even in time. -/
lemma tileHeight_neg (c s : ℝ) : tileHeight c (-s) = tileHeight c s := by
  simp [tileHeight]

/-- A strand starts in the middle of its side. -/
lemma tilePoint_start (hr : IsStrandRamp r) (a b : Side) :
    tilePoint r a b (-(1 / 2)) = (1 / 2 : ℝ) • a.dir := by
  rw [tilePoint, hr.of_le _ le_rfl]
  simp

/-- A strand keeps to its cell. -/
lemma abs_tilePoint_le (hr : IsStrandRamp r) {t : Tile} {a b : Side} (h : t.partner a = some b)
    {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |(tilePoint r a b s).1| ≤ 1 / 2 ∧ |(tilePoint r a b s).2| ≤ 1 / 2 := by
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have h1 := hr.nonneg s
  have h2 := hr.le_self s
  have h3 : r s ≤ 1 / 2 := by
    rcases s2.lt_or_eq with h' | h'
    · exact (hr.lt_half h').le
    · rw [h', hr.of_ge le_rfl]
  have h4 : r s - s ≤ 1 / 2 := by
    rcases s1.lt_or_eq with h' | h'
    · exact (hr.sub_lt_half h').le
    · rw [← h', hr.of_le _ le_rfl]; norm_num
  have hne := Tile.partner_ne h
  rw [tilePoint_fst, tilePoint_snd, abs_le, abs_le]
  obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := b <;>
    first
      | exact absurd rfl hne
      | (norm_num [Side.dir, Side.vec]
         refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
      | (norm_num [Side.dir, Side.vec]
         constructor <;> linarith)

/-- Apart from its ends a strand stays in the open cell. -/
lemma abs_tilePoint_lt (hr : IsStrandRamp r) {t : Tile} {a b : Side} (h : t.partner a = some b)
    {s : ℝ} (hs : s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    |(tilePoint r a b s).1| < 1 / 2 ∧ |(tilePoint r a b s).2| < 1 / 2 := by
  have h1 := hr.nonneg s
  have h2 := hr.le_self s
  have h3 := hr.lt_half hs.2
  have h4 := hr.sub_lt_half hs.1
  have hne := Tile.partner_ne h
  rw [tilePoint_fst, tilePoint_snd, abs_lt, abs_lt]
  obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := b <;>
    first
      | exact absurd rfl hne
      | (norm_num [Side.dir, Side.vec]
         refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hs.1, hs.2])
      | (norm_num [Side.dir, Side.vec]
         constructor <;> linarith [hs.1, hs.2])

/-- Strands of one tile meet only along one strand. -/
lemma strand_eq_of_point_eq (hr : IsStrandRamp r) {t : Tile} {a b a' b' : Side}
    (h : t.partner a = some b) (h' : t.partner a' = some b') {s s' : ℝ}
    (hp : tilePoint r a b s = tilePoint r a' b' s')
    (hz : tileHeight (t.bump a) s = tileHeight (t.bump a') s') :
    (a' = a ∧ b' = b ∧ s' = s) ∨ a' = b := by
  rw [Prod.ext_iff, tilePoint_fst, tilePoint_fst, tilePoint_snd, tilePoint_snd] at hp
  obtain ⟨e1, e2⟩ := hp
  have n1 := hr.nonneg s
  have n2 := hr.le_self s
  have n3 := hr.nonneg s'
  have n4 := hr.le_self s'
  have n5 := hr.ne_zero_or s
  have hb : ∀ u : ℝ, u = 0 → 0 < bend ((8 * u) ^ 2) := fun u hu => bend_pos (by simp [hu])
  obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := a' <;>
    rcases t with _ | (_ | _) | ⟨_ | _, _ | _⟩ | (_ | _) | (_ | _) <;>
    simp [Tile.partner, Side.opp] at h h' <;> subst h h' <;>
    simp [Side.dir, Side.vec] at e1 e2 <;>
    first
      | exact .inr rfl
      | exact .inl ⟨rfl, rfl, by linarith⟩
      | exact n5.elim (fun q => absurd (show r s = 0 by linarith) q)
          fun q => absurd (show r s - s = 0 by linarith) q
      | (simp [Tile.bump, tileHeight] at hz
         linarith [hb s (by linarith), hb s' (by linarith)])

/-- Lattice points in the plane are distinct. -/
lemma Mosaic.eq_of_latticePoint {v w : ℤ × ℤ} {x y : ℝ × ℝ}
    (h : Mosaic.latticePoint v + x = Mosaic.latticePoint w + y)
    (h1 : |x.1| + |y.1| < 1) (h2 : |x.2| + |y.2| < 1) : v = w := by
  simp only [Prod.ext_iff, Mosaic.latticePoint, Prod.fst_add, Prod.snd_add] at h
  have key : ∀ {m n : ℤ} {p q : ℝ}, (m : ℝ) + p = n + q → |p| + |q| < 1 → m = n := by
    intro m n p q he hl
    have : |((m - n : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [show (m : ℝ) - n = q - p by linarith]
      linarith [abs_sub q p]
    have := Int.abs_lt_one_iff.1 (by exact_mod_cast this : |m - n| < 1)
    omega
  exact Prod.ext (key h.1 h1) (key h.2 h2)

namespace Mosaic

variable {N : ℕ} {D : Mosaic N}

/-- The point at time `s` of the strand of an entry, in lattice units. -/
def entryPoint (r : ℝ → ℝ) (p : D.Lift) (s : ℝ) : ℝ × ℝ :=
  latticePoint p.1.1 + tilePoint r p.1.2 p.exit s

/-- The height at time `s` of the strand of an entry. -/
def entryHeight (p : D.Lift) (s : ℝ) : ℝ :=
  tileHeight ((D.tile (cell N p.1.1)).bump p.1.2) s

/-- Two entries have one point only if they are equal, reversed, or meet between two cells. -/
lemma entry_eq_of_point_eq (hr : IsStrandRamp r) {p q : D.Lift} {s s' : ℝ}
    (hs : s ∈ Ico (-(1 / 2) : ℝ) (1 / 2)) (hs' : s' ∈ Ico (-(1 / 2) : ℝ) (1 / 2))
    (hp : entryPoint r p s = entryPoint r q s') (hz : entryHeight p s = entryHeight q s') :
    (q = p ∧ s' = s) ∨ q = p.rev ∨ q = D.stepLift p.rev := by
  have hP : ∀ (x : D.Lift) {u : ℝ}, u ∈ Ico (-(1 / 2) : ℝ) (1 / 2) →
      (u = -(1 / 2) ∧ tilePoint r x.1.2 x.exit u = (1 / 2 : ℝ) • x.1.2.dir) ∨
        |(tilePoint r x.1.2 x.exit u).1| < 1 / 2 ∧ |(tilePoint r x.1.2 x.exit u).2| < 1 / 2 := by
    intro x u hu
    rcases hu.1.eq_or_lt with h | h
    · exact .inl ⟨h.symm, h ▸ tilePoint_start hr _ _⟩
    · exact .inr (abs_tilePoint_lt hr x.partner_eq ⟨h, hu.2⟩)
  have hle : ∀ (x : D.Lift) {u : ℝ}, u ∈ Ico (-(1 / 2) : ℝ) (1 / 2) →
      |(tilePoint r x.1.2 x.exit u).1| ≤ 1 / 2 ∧ |(tilePoint r x.1.2 x.exit u).2| ≤ 1 / 2 :=
    fun x u hu => abs_tilePoint_le hr x.partner_eq (abs_le.2 ⟨hu.1, hu.2.le⟩)
  by_cases hv : p.1.1 = q.1.1
  · have e : tilePoint r p.1.2 p.exit s = tilePoint r q.1.2 q.exit s' :=
      add_left_cancel (a := latticePoint p.1.1)
        (by rw [entryPoint, entryPoint, ← hv] at hp; exact hp)
    have hq : (D.tile (cell N p.1.1)).partner q.1.2 = some q.exit := by rw [hv]; exact q.partner_eq
    rw [entryHeight, entryHeight, ← hv] at hz
    rcases strand_eq_of_point_eq hr p.partner_eq hq e hz with ⟨ha, -, hs⟩ | ha
    · exact .inl ⟨Subtype.ext (Prod.ext hv.symm ha), hs⟩
    · exact .inr (.inl (Subtype.ext (Prod.ext hv.symm ha)))
  · rcases hP p hs with ⟨rfl, ep⟩ | hp'
    · rcases hP q hs' with ⟨rfl, eq⟩ | hq'
      · right; right
        rw [entryPoint, entryPoint, ep, eq] at hp
        have hd : (2 * p.1.1.1 + p.1.2.vec.1, 2 * p.1.1.2 + p.1.2.vec.2) =
            (2 * q.1.1.1 + q.1.2.vec.1, 2 * q.1.1.2 + q.1.2.vec.2) := by
          simp only [Prod.ext_iff, latticePoint, Side.dir, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp
          refine Prod.ext ?_ ?_ <;> rw [← Int.cast_inj (α := ℝ)] <;> push_cast <;>
            linarith [hp.1, hp.2]
        have hne : p.1.1.1 ≠ q.1.1.1 ∨ p.1.1.2 ≠ q.1.1.2 := by
          simp only [Prod.ext_iff] at hv; tauto
        refine Subtype.ext (Prod.ext ?_ ?_)
        · show q.1.1 = p.1.1 + p.rev.exit.vec
          rw [Entry.exit_rev]
          revert hd hne
          generalize p.1.2 = a
          generalize q.1.2 = b
          obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := b <;>
            simp [Side.vec, Prod.ext_iff] <;> omega
        · show q.1.2 = p.rev.exit.opp
          rw [Entry.exit_rev]
          revert hd hne
          generalize p.1.2 = a
          generalize q.1.2 = b
          obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := b <;>
            simp [Side.vec, Side.opp, Prod.ext_iff] <;> omega
      · exact absurd (eq_of_latticePoint hp (by linarith [(hle p hs).1, hq'.1])
          (by linarith [(hle p hs).2, hq'.2])) hv
    · exact absurd (eq_of_latticePoint hp (by linarith [(hle q hs').1, hp'.1])
        (by linarith [(hle q hs').2, hp'.2])) hv

end Mosaic

end Canon.Skein.Torus

end
