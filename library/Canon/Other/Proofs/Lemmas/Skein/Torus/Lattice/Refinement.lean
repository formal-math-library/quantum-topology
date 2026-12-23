import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.CycleCurve

/-!
# Components of crossingless mosaics as lattice cycles

On the lattice refined three times a strand of a tile runs through the next vertices on its two
sides and, between them, through the corner that they span. So the two turns of a tile no longer
share a vertex and every component of a crossingless mosaic becomes a lattice cycle. The rounded
cycle, seen on the old lattice, is again made of strands of the same tiles, for another ramp.
-/

noncomputable section

open Real Set

namespace Canon.Skein.Torus

namespace Side

/-- The coordinates of a step have odd sum. -/
lemma odd_vec (a : Side) : Odd (a.vec.1 + a.vec.2) := by
  obtain ⟨_ | _, _ | _⟩ := a <;> decide

/-- A step has coordinates of absolute value at most one. -/
lemma abs_vec_le (a : Side) : |a.vec.1| ≤ 1 ∧ |a.vec.2| ≤ 1 := by
  obtain ⟨_ | _, _ | _⟩ := a <;> decide

/-- Two different steps add up to coordinates of absolute value at most one. -/
lemma abs_vec_add_le {a b : Side} (h : a ≠ b) :
    |a.vec.1 + b.vec.1| ≤ 1 ∧ |a.vec.2 + b.vec.2| ≤ 1 := by
  obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := b <;>
    first
      | exact absurd rfl h
      | decide

/-- The steps are unit steps of the lattice. -/
lemma isStep_vec (a : Side) : Lattice.IsStep a.vec := by
  obtain ⟨_ | _, _ | _⟩ := a <;> simp [Lattice.IsStep, vec]

end Side

/-- In a tile without crossing the corner spanned by a strand determines it up to direction. -/
lemma Tile.eq_or_eq_of_vec_add_eq {t : Tile} (ht : ¬t.IsCrossing) {a b a' b' : Side}
    (h : t.partner a = some b) (h' : t.partner a' = some b')
    (he : a.vec + b.vec = a'.vec + b'.vec) : a' = a ∨ a' = b := by
  obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := a' <;>
    rcases t with _ | (_ | _) | ⟨_ | _, _ | _⟩ | _ | (_ | _) <;>
    simp_all [Tile.partner, Tile.IsCrossing, Side.opp] <;> subst h h' <;> simp_all [Side.vec]

/-- A tile without crossing has no bump. -/
lemma Tile.bump_eq_zero {t : Tile} (ht : ¬t.IsCrossing) (a : Side) : t.bump a = 0 := by
  cases t <;> simp_all [Tile.IsCrossing, Tile.bump]

/-- The ramp of a strand that is rounded at the three vertices of the refined lattice. -/
def refineRamp (r : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ -(1 / 6) then r (3 * s + 1) / 3
  else if s ≤ 1 / 6 then (1 - r (-(3 * s))) / 3 else (1 + r (3 * s - 1)) / 3

/-- The ramp of the refined lattice keeps strands inside their cells. -/
lemma IsRamp.isStrandRamp_refineRamp {r : ℝ → ℝ} (hr : IsRamp r) :
    IsStrandRamp (refineRamp r) := by
  refine ⟨fun s hs => ?_, fun s => ?_, fun s => ?_, ?_, fun {s} hs => ?_⟩
  · rw [refineRamp, if_pos (by linarith), hr.of_le _ (by linarith), zero_div]
  · have h1 : r (1 / 2) = 1 / 2 := hr.of_ge (by norm_num)
    have h2 : r (-(1 / 2)) = 0 := hr.of_le _ (by norm_num)
    have hn : ∀ x y : ℝ, y = -x → r y = r x - x := fun x y hxy => hxy ▸ hr.neg x
    rcases lt_trichotomy s (-(1 / 6)) with h | rfl | h
    · rw [refineRamp, refineRamp, if_neg (by linarith), if_neg (by linarith), if_pos h.le,
        hn (3 * s + 1) (3 * -s - 1) (by ring)]
      ring
    · norm_num [refineRamp, h1, h2]
    · rcases lt_trichotomy s (1 / 6) with h' | rfl | h'
      · rw [refineRamp, refineRamp, if_neg (by linarith), if_pos (by linarith),
          if_neg (by linarith), if_pos h'.le, hn (-(3 * s)) (-(3 * -s)) (by ring)]
        ring
      · norm_num [refineRamp, h1, h2]
      · rw [refineRamp, refineRamp, if_pos (by linarith), if_neg (by linarith),
          if_neg (by linarith), hn (3 * s - 1) (3 * -s + 1) (by ring)]
        ring
  · simp only [refineRamp]
    split_ifs with h h'
    · linarith [hr.nonneg (3 * s + 1)]
    · linarith [hr.lt_half (show -(3 * s) < 1 / 2 by linarith)]
    · linarith [hr.nonneg (3 * s - 1)]
  · simp only [refineRamp, if_neg (show ¬(0 : ℝ) ≤ -(1 / 6) by norm_num),
      if_pos (show (0 : ℝ) ≤ 1 / 6 by norm_num), mul_zero, neg_zero]
    linarith [hr.le_quarter 0 (by norm_num)]
  · simp only [refineRamp]
    split_ifs with h h'
    · rcases h.eq_or_lt with e | e
      · rw [e, hr.of_ge (by norm_num)]; norm_num
      · linarith [hr.lt_half (show 3 * s + 1 < 1 / 2 by linarith)]
    · linarith [hr.nonneg (-(3 * s))]
    · linarith [hr.lt_half (show 3 * s - 1 < 1 / 2 by linarith)]

namespace Mosaic

open Canon.Skein.Torus.Lattice (Cong sidePeriods Cycle)

variable {N : ℕ} [NeZero N] (D : Mosaic N)

/-- The lattice point of a component at each step. -/
def site (i : Fin D.numComponents) (k : ℤ) : ℤ × ℤ := (D.walk i k).1.1

/-- The next site is across the exit. -/
lemma site_succ (i : Fin D.numComponents) (k : ℤ) :
    D.site i (k + 1) = D.site i k + (D.walk i k).exit.vec := by
  rw [site, walk_succ]; rfl

/-- The previous site is across the entry. -/
lemma site_pred (i : Fin D.numComponents) (k : ℤ) :
    D.site i (k - 1) = D.site i k + (D.walk i k).1.2.vec := by
  have h := D.site_succ i (k - 1)
  have h2 : (D.walk i k).1.2 = (D.walk i (k - 1)).exit.opp := by
    have h' := D.walk_succ i (k - 1)
    rw [sub_add_cancel] at h'
    rw [h']; rfl
  rw [sub_add_cancel] at h
  rw [h, h2, Side.vec_opp, add_neg_cancel_right]

/-- The vertices of a component on the lattice refined three times. -/
def refinedPoint (i : Fin D.numComponents) (m : ℤ) : ℤ × ℤ :=
  D.site i ((m - 1) / 3) + D.site i ((m + 1) / 3) + D.site i ((m + 3) / 3)

variable (i : Fin D.numComponents) (k : ℤ)

/-- Before the corner a refined component is one step beyond the centre towards the entry. -/
lemma refinedPoint_sub_one :
    D.refinedPoint i (3 * k - 1) = (3 : ℤ) • D.site i k + (D.walk i k).1.2.vec := by
  rw [refinedPoint, show (3 * k - 1 - 1) / 3 = k - 1 by omega,
    show (3 * k - 1 + 1) / 3 = k by omega, show (3 * k - 1 + 3) / 3 = k by omega, D.site_pred]
  module

/-- At the corner a refined component is beyond the centre towards both sides. -/
lemma refinedPoint_three_mul :
    D.refinedPoint i (3 * k) =
      (3 : ℤ) • D.site i k + ((D.walk i k).1.2.vec + (D.walk i k).exit.vec) := by
  rw [refinedPoint, show (3 * k - 1) / 3 = k - 1 by omega, show (3 * k + 1) / 3 = k by omega,
    show (3 * k + 3) / 3 = k + 1 by omega, D.site_pred, D.site_succ]
  module

/-- After the corner a refined component is one step beyond the centre towards the exit. -/
lemma refinedPoint_add_one :
    D.refinedPoint i (3 * k + 1) = (3 : ℤ) • D.site i k + (D.walk i k).exit.vec := by
  rw [refinedPoint, show (3 * k + 1 - 1) / 3 = k by omega,
    show (3 * k + 1 + 1) / 3 = k by omega, show (3 * k + 1 + 3) / 3 = k + 1 by omega, D.site_succ]
  module

/-- Two steps before the corner a refined component is two steps from the centre. -/
lemma refinedPoint_sub_two :
    D.refinedPoint i (3 * k - 2) = (3 : ℤ) • D.site i k + (2 : ℤ) • (D.walk i k).1.2.vec := by
  rw [refinedPoint, show (3 * k - 2 - 1) / 3 = k - 1 by omega,
    show (3 * k - 2 + 1) / 3 = k - 1 by omega, show (3 * k - 2 + 3) / 3 = k by omega, D.site_pred]
  module

/-- Two steps after the corner a refined component is two steps from the centre. -/
lemma refinedPoint_add_two :
    D.refinedPoint i (3 * k + 2) = (3 : ℤ) • D.site i k + (2 : ℤ) • (D.walk i k).exit.vec := by
  rw [refinedPoint, show (3 * k + 2 - 1) / 3 = k by omega,
    show (3 * k + 2 + 1) / 3 = k + 1 by omega, show (3 * k + 2 + 3) / 3 = k + 1 by omega,
    D.site_succ]
  module

omit k

/-- A refined component makes a step of the old one at each step. -/
lemma refinedPoint_succ (m : ℤ) : ∃ q, D.refinedPoint i (m + 1) - D.refinedPoint i m =
    (D.walk i q).exit.vec := by
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, m = 3 * k - 1 ∨ m = 3 * k ∨ m = 3 * k + 1 :=
    ⟨(m + 1) / 3, by omega⟩
  · exact ⟨k, by rw [sub_add_cancel, refinedPoint_three_mul, refinedPoint_sub_one]; abel⟩
  · refine ⟨k - 1, ?_⟩
    have h := D.site_succ i (k - 1)
    rw [sub_add_cancel, D.site_pred, add_assoc, left_eq_add] at h
    rw [refinedPoint_add_one, refinedPoint_three_mul, eq_neg_of_add_eq_zero_right h]
    abel
  · refine ⟨k, ?_⟩
    rw [show 3 * k + 1 + 1 = 3 * k + 2 by ring, refinedPoint_add_two, refinedPoint_add_one]
    module

/-- A refined component does not go back. -/
lemma refinedPoint_add_two_ne (m : ℤ) : D.refinedPoint i (m + 2) ≠ D.refinedPoint i m := by
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, m = 3 * k - 1 ∨ m = 3 * k ∨ m = 3 * k + 1 :=
    ⟨(m + 1) / 3, by omega⟩ <;> intro h
  · rw [show 3 * k - 1 + 2 = 3 * k + 1 by ring, refinedPoint_add_one, refinedPoint_sub_one] at h
    exact Tile.partner_ne (D.walk i k).partner_eq (Side.vec_injective (add_left_cancel h))
  · rw [refinedPoint_add_two, refinedPoint_three_mul, two_smul, add_left_cancel_iff,
      add_left_inj] at h
    exact Tile.partner_ne (D.walk i k).partner_eq (Side.vec_injective h)
  · rw [show 3 * k + 1 + 2 = 3 * (k + 1) by ring, refinedPoint_three_mul, refinedPoint_add_one,
      D.site_succ, ← sub_eq_zero] at h
    have h2 := congrArg Side.vec (show (D.walk i (k + 1)).1.2 = (D.walk i k).exit.opp by
      rw [walk_succ]; rfl)
    refine Tile.partner_ne (D.walk i (k + 1)).partner_eq (Side.vec_injective ?_)
    rw [h2, Side.vec_opp, ← sub_eq_zero, ← h]
    rw [h2, Side.vec_opp]
    module

/-- A refined component repeats after three times the length. -/
lemma refinedPoint_add_length : ∃ w : ℤ × ℤ, ∀ m,
    D.refinedPoint i (m + (3 * D.length i : ℕ)) = D.refinedPoint i m + ((3 * N : ℕ) : ℤ) • w := by
  obtain ⟨w, hw⟩ := D.exists_winding i
  refine ⟨w, fun m => ?_⟩
  have hs : ∀ k, D.site i (k + D.length i) = D.site i k + (N : ℤ) • w := fun k => by
    rw [site, hw]; rfl
  push_cast
  simp only [refinedPoint]
  rw [show (m + 3 * (D.length i : ℤ) - 1) / 3 = (m - 1) / 3 + D.length i by omega,
    show (m + 3 * (D.length i : ℤ) + 1) / 3 = (m + 1) / 3 + D.length i by omega,
    show (m + 3 * (D.length i : ℤ) + 3) / 3 = (m + 3) / 3 + D.length i by omega, hs, hs, hs]
  module

/-- The three offsets from the centre of the vertices of a strand on the refined lattice. -/
lemma exists_refinedPoint_eq (m : ℤ) :
    ∃ k j o, m = 3 * k + j ∧ D.refinedPoint i m = (3 : ℤ) • D.site i k + o ∧
      ((j = -1 ∧ o = (D.walk i k).1.2.vec) ∨
        (j = 0 ∧ o = (D.walk i k).1.2.vec + (D.walk i k).exit.vec) ∨
        (j = 1 ∧ o = (D.walk i k).exit.vec)) := by
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, m = 3 * k - 1 ∨ m = 3 * k ∨ m = 3 * k + 1 :=
    ⟨(m + 1) / 3, by omega⟩
  · exact ⟨k, -1, _, by ring, D.refinedPoint_sub_one i k, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨k, 0, _, by ring, D.refinedPoint_three_mul i k, .inr (.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨k, 1, _, rfl, D.refinedPoint_add_one i k, .inr (.inr ⟨rfl, rfl⟩)⟩

variable {D}

/-- Refined components of a crossingless mosaic visit each vertex once. -/
lemma refinedPoint_injective (hD : D.IsCrossingless) {m m' : ℤ}
    (h : Cong (sidePeriods (3 * N)) (D.refinedPoint i m) (D.refinedPoint i m')) :
    ∃ q : ℤ, m = m' + q * (3 * D.length i : ℕ) := by
  obtain ⟨k, j, o, rfl, hm, ho⟩ := D.exists_refinedPoint_eq i m
  obtain ⟨l, j', o', rfl, hm', ho'⟩ := D.exists_refinedPoint_eq i m'
  rw [hm, hm'] at h
  set p := D.walk i k
  set q := D.walk i l
  have hne := fun x : D.Lift => (Tile.partner_ne x.partner_eq).symm
  have hbd : ∀ {x : D.Lift} {e : ℤ} {d : ℤ × ℤ}, ((e = -1 ∧ d = x.1.2.vec) ∨
      (e = 0 ∧ d = x.1.2.vec + x.exit.vec) ∨ (e = 1 ∧ d = x.exit.vec)) →
      |d.1| ≤ 1 ∧ |d.2| ≤ 1 := by
    rintro x e d (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩)
    exacts [Side.abs_vec_le _, Side.abs_vec_add_le (hne x), Side.abs_vec_le _]
  obtain ⟨o1, o2⟩ := hbd ho
  obtain ⟨o1', o2'⟩ := hbd ho'
  rw [abs_le] at o1 o2 o1' o2'
  obtain ⟨⟨x, hx⟩, y, hy⟩ := h
  simp only [sidePeriods, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at hx hy
  obtain ⟨X, hX⟩ : ∃ X, (N : ℤ) * x = X := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, (N : ℤ) * y = Y := ⟨_, rfl⟩
  rw [hX] at hx
  rw [hY] at hy
  obtain rfl : o = o' := Prod.ext (by omega) (by omega)
  have hc : cell N p.1.1 = cell N q.1.1 := by
    refine Prod.ext ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).2 ⟨-x, ?_⟩)
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).2 ⟨-y, ?_⟩) <;>
      simp only [p, q, mul_neg] at * <;> simp only [site] at * <;> omega
  have hrev : q.1.2 ≠ p.exit := fun e => D.walk_ne_rev i i l k <| by
    rw [← project_walk, ← project_walk, ← project_rev]
    exact Subtype.ext (Prod.ext hc.symm e)
  have hq : (D.tile (cell N p.1.1)).partner q.1.2 = some q.exit := hc ▸ q.partner_eq
  have hodd : ∀ a b c : Side, a.vec ≠ b.vec + c.vec := fun a b c e => by
    obtain ⟨u, hu⟩ := a.odd_vec
    obtain ⟨v, hv⟩ := b.odd_vec
    obtain ⟨w, hw⟩ := c.odd_vec
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [Prod.fst_add, Prod.snd_add] at e1 e2
    omega
  have key : j = j' ∧ q.1.2 = p.1.2 := by
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases ho' with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩
    · exact ⟨rfl, Side.vec_injective he.symm⟩
    · exact absurd he (hodd _ _ _)
    · refine absurd (Option.some_injective _ ?_) hrev
      rw [← Tile.partner_symm hq, ← Side.vec_injective he]
      exact p.partner_eq
    · exact absurd he.symm (hodd _ _ _)
    · exact ⟨rfl, (Tile.eq_or_eq_of_vec_add_eq (hD _) p.partner_eq hq he).resolve_right hrev⟩
    · exact absurd he.symm (hodd _ _ _)
    · exact absurd (Side.vec_injective he).symm hrev
    · exact absurd he (hodd _ _ _)
    · refine ⟨rfl, Option.some_injective _ ?_⟩
      rw [← Tile.partner_symm hq, ← Side.vec_injective he]
      exact Tile.partner_symm p.partner_eq
  obtain ⟨-, u, hu⟩ := D.walk_eq_iff.1 (show (D.step ^ l) (D.base i) = (D.step ^ k) (D.base i) by
    rw [← project_walk, ← project_walk]
    exact Subtype.ext (Prod.ext hc.symm key.2))
  exact ⟨u, by rw [key.1, hu]; push_cast; ring⟩

/-- A component of a crossingless mosaic as a cycle of the refined lattice. -/
def componentCycle (hD : D.IsCrossingless) (i : Fin D.numComponents) :
    Cycle (sidePeriods (3 * N)) where
  length := 3 * D.length i
  point := D.refinedPoint i
  shift := D.refinedPoint i (3 * D.length i : ℕ) - D.refinedPoint i 0
  length_pos := Nat.mul_pos (by norm_num) (D.length_pos i)
  shift_cong := by
    obtain ⟨w, hw⟩ := D.refinedPoint_add_length i
    have h := hw 0
    rw [zero_add] at h
    rw [h, add_sub_cancel_left]
    constructor <;> simp [sidePeriods]
  periodic m := by
    obtain ⟨w, hw⟩ := D.refinedPoint_add_length i
    have h := hw 0
    rw [zero_add] at h
    rw [hw, h, add_sub_cancel_left]
  step m := by
    obtain ⟨q, hq⟩ := D.refinedPoint_succ i m
    rw [hq]
    exact Side.isStep_vec _
  injective _ _ h := refinedPoint_injective i hD h
  no_backtrack := D.refinedPoint_add_two_ne i

/-- The rounded cycle of a component is made of the strands of its tiles for the refined ramp. -/
lemma rounded_componentCycle (hD : D.IsCrossingless) {r : ℝ → ℝ} (hr : IsRamp r)
    (i : Fin D.numComponents) {k : ℤ} {t : ℝ} (h : |t - k| ≤ 7 / 12) :
    (componentCycle hD i).rounded r (3 * t) =
      (3 : ℝ) • entryPoint (refineRamp r) (D.walk i k) (t - k) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hpt : ∀ (c : ℤ) (v o : ℤ × ℤ),
      latticePoint (c • v + o) = (c : ℝ) • latticePoint v + latticePoint o := fun c v o => by
    simp [latticePoint]
  have hdir : ∀ a : Side, a.dir = latticePoint a.vec := fun a => rfl
  have h2a : ∀ v : ℤ × ℤ, latticePoint ((2 : ℤ) • v) = (2 : ℝ) • latticePoint v := fun v => by
    simp [latticePoint]
  rw [Cycle.rounded, show (componentCycle hD i).point = D.refinedPoint i from rfl, entryPoint,
    tilePoint, hdir, hdir, refineRamp]
  split_ifs with hl hm
  · rw [cornerPath_eq hr (k := 3 * k - 1) (by rw [abs_le]; push_cast; constructor <;> linarith),
      cornerPiece]
    simp only [Function.comp_apply]
    rw [sub_add_cancel, show 3 * k - 1 - 1 = 3 * k - 2 by ring, D.refinedPoint_sub_one,
      D.refinedPoint_three_mul, D.refinedPoint_sub_two, hpt, hpt, hpt, latticePoint_add, h2a]
    push_cast
    rw [show 3 * t - (3 * (k : ℝ) - 1) = 3 * (t - k) + 1 by ring, site]
    module
  · rw [cornerPath_eq hr (k := 3 * k) (by rw [abs_le]; push_cast; constructor <;> linarith),
      cornerPiece]
    simp only [Function.comp_apply]
    rw [D.refinedPoint_sub_one, D.refinedPoint_three_mul, D.refinedPoint_add_one, hpt, hpt, hpt,
      latticePoint_add, hr.neg]
    push_cast
    rw [show 3 * t - 3 * (k : ℝ) = 3 * (t - k) by ring, site]
    module
  · rw [cornerPath_eq hr (k := 3 * k + 1) (by rw [abs_le]; push_cast; constructor <;> linarith),
      cornerPiece]
    simp only [Function.comp_apply]
    rw [add_sub_cancel_right, show 3 * k + 1 + 1 = 3 * k + 2 by ring, D.refinedPoint_add_one,
      D.refinedPoint_three_mul, D.refinedPoint_add_two, hpt, hpt, hpt, latticePoint_add, h2a]
    push_cast
    rw [show 3 * t - (3 * (k : ℝ) + 1) = 3 * (t - k) - 1 by ring, site]
    module

end Mosaic

end Canon.Skein.Torus

end
