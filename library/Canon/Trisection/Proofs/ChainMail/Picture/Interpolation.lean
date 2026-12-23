/-
Waypoints given by tables are carried onto each other if directions separate their tubes.
-/
import Canon.Trisection.Proofs.ChainMail.Picture.Blocks

/-!
# Interpolation of tables

A table gives ten tubes along rounded polygons with whole coordinates.  Two tables carry their
stages onto each other if the tubes stay apart in all interpolations.  This file reduces that to
inequalities between whole numbers: for windows of the tubes there are directions along which one
tube is below the other in both tables, hence in between as well.

## Main definitions

* `HandleCalculus.ChainMail.Interpolation.Directions`: directions for the windows of the tubes
* `HandleCalculus.ChainMail.Interpolation.Separates`: the directions separate the tubes of a table
* `HandleCalculus.ChainMail.Interpolation.FramesMix`: the frames at the ends agree in orientation

## Main results

* `HandleCalculus.ChainMail.Interpolation.carried_of_separates`
-/

open Set Function
open Canon.CraneYetter

noncomputable section

namespace HandleCalculus.ChainMail.Interpolation

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-! ### Windows -/

section Windows

variable {α : Type*} {P Q : ℕ → ℕ → α → Prop}

/-- Windows given by their last elements cover the numbers from `a` to sixteen, and each satisfies
a condition together with what is kept with it. -/
def Covers (P : ℕ → ℕ → α → Prop) : ℕ → List (ℕ × α) → Prop
  | a, [] => 16 < a
  | a, (b, x) :: L => P a b x ∧ Covers P (b + 1) L

instance decidableCovers [∀ a b x, Decidable (P a b x)] : ∀ a L, Decidable (Covers P a L)
  | a, [] => inferInstanceAs (Decidable (16 < a))
  | a, (b, x) :: L =>
    have := decidableCovers (b + 1) L
    inferInstanceAs (Decidable (P a b x ∧ Covers P (b + 1) L))

theorem Covers.exists_window : ∀ {L : List (ℕ × α)} {a p : ℕ}, Covers P a L → a ≤ p → p ≤ 16 →
    ∃ a' b x, a' ≤ p ∧ p ≤ b ∧ P a' b x
  | [], _, _, h, ha, hp => absurd (lt_of_lt_of_le h ha) hp.not_gt
  | (b, x) :: _, a, p, h, ha, hp => by
    rcases le_or_gt p b with hb | hb
    · exact ⟨a, b, x, ha, hb, h.1⟩
    · exact h.2.exists_window hb hp

theorem Covers.and : ∀ {L : List (ℕ × α)} {a : ℕ}, Covers P a L → Covers Q a L →
    Covers (fun a b x => P a b x ∧ Q a b x) a L
  | [], _, h, _ => h
  | _ :: _, _, h, h' => ⟨⟨h.1, h'.1⟩, h.2.and h'.2⟩

end Windows

/-! ### Pieces of rounded polygons -/

/-- A mean of positive numbers is positive. -/
theorem mean_pos {v a b : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - v) • a + v • b :=
  convex_Ioi (0 : ℝ) ha hb (sub_nonneg.2 hv.2) hv.1 (sub_add_cancel 1 v)

/-- The greatest of the doubled heights of the corners of the pieces from `a` to `b` of a polygon.
The greater of two numbers is a sum, which the kernel evaluates fast. -/
def top (f : ℕ → ℕ) (a b : ℕ) : ℕ :=
  let m := 2 * (List.range' a (b + 1 - a)).foldr (fun k m => f k - m + m) 0
  let m := f b + f (min (b + 1) 16) - m + m
  f (a - 1) + f a - m + m

theorem two_mul_le_top (f : ℕ → ℕ) {a b k : ℕ} (ha : a ≤ k) (hb : k ≤ b) :
    2 * f k ≤ top f a b := by
  have h : ∀ L : List ℕ, k ∈ L → f k ≤ L.foldr (fun k m => f k - m + m) 0 := fun L => by
    induction L with
    | nil => simp
    | cons i L ih =>
      intro hk
      rw [List.foldr_cons]
      rcases List.mem_cons.1 hk with rfl | hk
      · omega
      · have := ih hk
        omega
  have := h (List.range' a (b + 1 - a)) (by rw [List.mem_range'_1]; omega)
  rw [top]
  omega

/-- A time belongs to a piece of the rounded polygons. -/
def OnPiece (x : ℝ) (p : ℕ) : Prop := ∃ l : Fin 3 → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
  ∀ Q : ℕ → ℝ, roundedPolygon Q 16 x = ∑ i, l i • pieceCorner Q p i

theorem exists_onPiece {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) :
    ∃ p : ℕ, p ≤ 16 ∧ |x - p| ≤ 1 / 2 ∧ OnPiece x p := by
  obtain ⟨p, l, hp, hx, hl⟩ := exists_roundedPolygon_piece (V := ℝ) hx
  exact ⟨p, hp, hx, l, hl⟩

/-- A piece of a rounded polygon is below the top of each window around it. -/
theorem OnPiece.two_mul_le_top {x : ℝ} {p : ℕ} (h : OnPiece x p) {g : ℕ → ℝ} {f : ℕ → ℕ} {c : ℝ}
    (hf : ∀ k, g k + c ≤ f k) {a b : ℕ} (ha : a ≤ p) (hb : p ≤ b) :
    2 * (roundedPolygon g 16 x + c) ≤ top f a b := by
  obtain ⟨l, hl, hs, hx⟩ := h
  have hle : ∀ k, a ≤ k → k ≤ b → 2 * f k ≤ top f a b := fun k => Interpolation.two_mul_le_top f
  have h0 : f (p - 1) + f p ≤ top f a b := by
    rcases ha.eq_or_lt with rfl | h
    · rw [top]
      omega
    · linarith [hle (p - 1) (by omega) (by omega), hle p ha hb]
  have h2 : p < 16 → f p + f (p + 1) ≤ top f a b := fun hp => by
    rcases hb.eq_or_lt with rfl | h
    · rw [top, min_eq_left (show p + 1 ≤ 16 from hp)]
      omega
    · linarith [hle (p + 1) (by omega) h, hle p ha hb]
  have key : ∀ i, 2 * (pieceCorner g p i + c) ≤ top f a b := fun i => by
    have e0 : (f (p - 1) + f p : ℝ) ≤ top f a b := by exact_mod_cast h0
    have e1 : (2 * f p : ℝ) ≤ top f a b := by exact_mod_cast hle p ha hb
    fin_cases i
    · simp [pieceCorner]
      linarith [hf (p - 1), hf p]
    · simp [pieceCorner]
      linarith [hf p]
    · by_cases h : p < 16
      · have e2 : (f p + f (p + 1) : ℝ) ≤ top f a b := by exact_mod_cast h2 h
        simp [pieceCorner, h]
        linarith [hf (p + 1), hf p]
      · simp [pieceCorner, h]
        linarith [hf p]
  have e : roundedPolygon g 16 x + c = ∑ i, l i * (pieceCorner g p i + c) := by
    simp only [hx, smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
  rw [e, Finset.mul_sum, ← one_mul ((top f a b : ℕ) : ℝ), ← hs, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (key i) (hl i)

theorem roundedPolygon_add (P Q : ℕ → ℝ) (x : ℝ) :
    roundedPolygon (fun k => P k + Q k) 16 x = roundedPolygon P 16 x + roundedPolygon Q 16 x := by
  have h : ∀ i : ℕ, cornerRamp (x - (i + 1)) *
      (P (i + 2) + Q (i + 2) - (P (i + 1) + Q (i + 1)) - (P (i + 1) + Q (i + 1) - (P i + Q i))) =
      cornerRamp (x - (i + 1)) * (P (i + 2) - P (i + 1) - (P (i + 1) - P i)) +
        cornerRamp (x - (i + 1)) * (Q (i + 2) - Q (i + 1) - (Q (i + 1) - Q i)) := fun i => by ring
  simp only [roundedPolygon, smul_eq_mul, h, Finset.sum_add_distrib]
  ring

/-- A margin that vanishes at the two ends of a tube alone: the number of a vertex, counted from the
start, but zero at the last vertex, rounded. -/
def offEnds : ℝ → ℝ := roundedPolygon (fun k => ((k % 16 : ℕ) : ℝ)) 16

theorem offEnds_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) (h0 : x ≠ 0) (h16 : x ≠ 16) :
    0 < offEnds x := by
  rcases le_or_gt x (3 / 4) with h | h
  · rw [offEnds, roundedPolygon_first _ h]
    simpa using lt_of_le_of_ne hx.1 h0.symm
  rcases le_or_gt (15 + 1 / 4) x with h' | h'
  · rw [offEnds, roundedPolygon_last _ h']
    norm_num
    linarith [lt_of_le_of_ne hx.2 h16]
  obtain ⟨p, -, hp, l, hl, hs, hx⟩ := exists_onPiece hx
  rw [abs_le] at hp
  have h0 : (1 : ℝ) ≤ p := by
    have : (0 : ℝ) < p := by linarith
    exact_mod_cast this
  have h16 : p < 16 := by
    have : (p : ℝ) < 16 := by linarith
    exact_mod_cast this
  have key : ∀ i, 1 / 2 ≤ pieceCorner (fun k => ((k % 16 : ℕ) : ℝ)) p i := fun i => by
    have e0 : (0 : ℝ) ≤ ((p - 1) % 16 : ℕ) := Nat.cast_nonneg _
    have e1 : (0 : ℝ) ≤ ((p + 1) % 16 : ℕ) := Nat.cast_nonneg _
    fin_cases i <;> simp [pieceCorner, h16, Nat.mod_eq_of_lt h16] <;> linarith
  have e : ∑ i, l i • (1 / 2 : ℝ) = 1 / 2 := by rw [← Finset.sum_smul, hs, one_smul]
  rw [offEnds, hx]
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    smul_le_smul_of_nonneg_left (key i) (hl i)]

theorem offEnds_nonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) : 0 ≤ offEnds x := by
  by_cases h0 : x = 0
  · subst h0
    rw [offEnds, roundedPolygon_first _ (by norm_num)]
    norm_num
  by_cases h16 : x = 16
  · subst h16
    rw [offEnds, roundedPolygon_last _ (by norm_num)]
    norm_num
  exact (offEnds_pos hx h0 h16).le

section Polygon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (φ : V →L[ℝ] ℝ) (P : ℕ → V)

theorem map_roundedPolygon (x : ℝ) :
    φ (roundedPolygon P 16 x) = roundedPolygon (fun k => φ (P k)) 16 x := by
  simp [roundedPolygon]

variable {P}

/-- A linear form that increases along the edges next to a window increases along the rounded
polygon. -/
theorem map_deriv_roundedPolygon_pos {a b : ℕ}
    (h : ∀ k < 16, a ≤ k + 1 → k ≤ b + 1 → 0 < φ (P (k + 1) - P k)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 16) (ha : a - 1 / 2 ≤ x) (hb : x < b + 3 / 2) :
    0 < φ (deriv (roundedPolygon P 16) x) := by
  rcases lt_or_ge x (1 / 2) with h0 | h0
  · rw [deriv_roundedPolygon_first P (by linarith)]
    have : (a : ℝ) < 1 := by linarith
    exact h 0 (by norm_num) (by exact_mod_cast this.le) (by omega)
  rcases lt_or_ge x (15 + 1 / 2) with h1 | h1
  · have h2 := Nat.floor_le (show 0 ≤ x - 1 / 2 by linarith)
    have h3 := Nat.lt_floor_add_one (x - 1 / 2)
    set k := ⌊x - 1 / 2⌋₊
    have hk : k + 1 < 16 := by
      have : (k : ℝ) + 1 < 16 := by linarith
      exact_mod_cast this
    have hak : a < k + 2 := by
      have : (a : ℝ) < k + 2 := by linarith
      exact_mod_cast this
    have hkb : k < b + 1 := by
      have : (k : ℝ) < b + 1 := by linarith
      exact_mod_cast this
    obtain ⟨-, -, σ, -, -, -, hσ, -, he⟩ :=
      exists_roundedPolygon_corner P 16 hk (x := x) ⟨by linarith, by linarith⟩
    rw [he, map_add, map_smul, map_smul]
    exact mean_pos hσ (h k (by omega) (by omega) (by omega)) (h (k + 1) hk (by omega) (by omega))
  · rw [deriv_roundedPolygon_last P (by linarith)]
    have h2 : (a : ℝ) < 17 := by linarith [hx.2]
    have h3 : (13 : ℝ) < b := by linarith
    have h2 : a < 17 := by exact_mod_cast h2
    have h3 : 13 < b := by exact_mod_cast h3
    exact h 15 (by norm_num) (by omega) (by omega)

end Polygon

/-! ### Heights in a table -/

/-- A natural number that is at least `a * x + 4000000 * |a|`. -/
def part : ℤ → ℤ → ℕ
  | .ofNat a, x => a * (x + 4000000).toNat
  | .negSucc a, x => (a + 1) * (4000000 - x).toNat

theorem le_part (a x : ℤ) : a * x + a.natAbs * 4000000 ≤ part a x := by
  cases a with
  | ofNat a =>
    rw [part, Nat.cast_mul]
    change (a : ℤ) * x + a * 4000000 ≤ _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (Int.self_le_toNat _) a.cast_nonneg
  | negSucc a =>
    have := mul_le_mul_of_nonneg_left (Int.self_le_toNat (4000000 - x)) (a + 1).cast_nonneg (α := ℤ)
    rw [part, Int.natAbs_negSucc, Int.negSucc_eq]
    push_cast at this ⊢
    linarith

/-- The height of a point along a direction above a level far below, or a greater number. -/
def height (n p : IntVec) : ℕ := part n.1 p.1 + part n.2.1 p.2.1 + part n.2.2 p.2.2

/-- The depth of that level. -/
def depth (n : IntVec) : ℕ := (n.1.natAbs + n.2.1.natAbs + n.2.2.natAbs) * 4000000

theorem le_height (n p : IntVec) :
    (n.1 * p.1 + n.2.1 * p.2.1 + n.2.2 * p.2.2 + depth n : ℝ) ≤ height n p := by
  have h := add_le_add (add_le_add (le_part n.1 p.1) (le_part n.2.1 p.2.1)) (le_part n.2.2 p.2.2)
  have h' : (n.1 * p.1 + n.2.1 * p.2.1 + n.2.2 * p.2.2 + depth n : ℤ) ≤ height n p := by
    rw [height, depth]
    push_cast
    push_cast at h
    linarith
  exact_mod_cast h'

/-- The height of a point of space along a direction, in the units of the tables. -/
def heightMap (n : IntVec) : E →L[ℝ] ℝ :=
  (6000 : ℝ) • ((n.1 : ℝ) • EuclideanSpace.proj 0 + (n.2.1 : ℝ) • EuclideanSpace.proj 1 +
    (n.2.2 : ℝ) • EuclideanSpace.proj 2)

theorem heightMap_intVec_le (n p : IntVec) : heightMap n (intVec p) + depth n ≤ height n p := by
  refine le_of_eq_of_le ?_ (le_height n p)
  simp [heightMap, intVec]
  ring

theorem heightMap_neg (n : IntVec) : heightMap (-n) = -heightMap n := by
  ext x
  simp [heightMap]
  ring

/-- The top of a part of a tube along a direction, where points off the ends count as higher. -/
def crest (T : WaypointTable) (n : IntVec) (j : Fin 10) (a b : ℕ) : ℕ :=
  top (fun k => height n (T.vertexAt j k) + k % 16) a b

/-- Along a direction the pieces from `a` to `b` of one tube are below those from `c` to `d` of
another; if `ε = 0` they may be level with them at ends of both tubes. -/
abbrev Below (T : WaypointTable) (n : IntVec) (i : Fin 10) (a b : ℕ) (j : Fin 10) (c d ε : ℕ) :
    Prop := crest T n i a b + crest T (-n) j c d + ε ≤ 4 * depth n

theorem two_mul_height_le {T : WaypointTable} (h : T.Valid) {x : ℝ} {p : ℕ} (hx : OnPiece x p)
    (n : IntVec) (j : Fin 10) {a b : ℕ} (ha : a ≤ p) (hb : p ≤ b) :
    2 * (heightMap n ((T.waypoint h).axis j x) + offEnds x + depth n) ≤ crest T n j a b := by
  rw [offEnds, BlockWaypoint.axis, map_roundedPolygon, ← roundedPolygon_add]
  refine hx.two_mul_le_top (fun k => ?_) ha hb
  have : heightMap n ((T.waypoint h).vertex j k) + depth n ≤ height n (T.vertexAt j k) :=
    heightMap_intVec_le n _
  push_cast
  linarith

section Step

variable {T T' : WaypointTable} (h : T.Valid) (h' : T'.Valid) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
include hv

/-- If in both tables a part of a tube is below one of another then so it is in between. -/
theorem heightMap_sub_le {x y : ℝ} {p q : ℕ} (hx : OnPiece x p) (hy : OnPiece y q) {n : IntVec}
    {i j : Fin 10} {a b c d ε : ℕ} (hb : Below T n i a b j c d ε) (hb' : Below T' n i a b j c d ε)
    (hap : a ≤ p) (hpb : p ≤ b) (hcq : c ≤ q) (hqd : q ≤ d) :
    2 * (heightMap n (((T.waypoint h).mix (T'.waypoint h') v).axis i x -
      ((T.waypoint h).mix (T'.waypoint h') v).axis j y) + offEnds x + offEnds y) + ε ≤ 0 := by
  have key : ∀ {T : WaypointTable} (h : T.Valid), Below T n i a b j c d ε →
      2 * (heightMap n ((T.waypoint h).axis i x) - heightMap n ((T.waypoint h).axis j y) +
        offEnds x + offEnds y) + ε ≤ 0 := fun {T} h hb => by
    have h1 := two_mul_height_le h hx n i hap hpb
    have h2 := two_mul_height_le h hy (-n) j hcq hqd
    have h3 : (crest T n i a b + crest T (-n) j c d + ε : ℝ) ≤ 4 * depth n := by exact_mod_cast hb
    rw [heightMap_neg, neg_apply, show depth (-n) = depth n by simp [depth]] at h2
    linarith
  have e : ∀ i x, ((T.waypoint h).mix (T'.waypoint h') v).axis i x =
      (1 - v) • (T.waypoint h).axis i x + v • (T'.waypoint h').axis i x :=
    fun i x => roundedPolygon_mix _ _ v x
  rw [e, e, map_sub, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (key h hb) (show 0 ≤ 1 - v by linarith [hv.2]),
    mul_le_mul_of_nonneg_left (key h' hb') hv.1]

end Step

/-! ### Directions that separate the tubes -/

/-- Directions for windows of the tubes, each with the last piece of its window. -/
structure Directions where
  /-- For each tube the directions along which its turns are negative. -/
  turn : List (List (ℕ × IntVec))
  /-- For each tube the directions in the plane along which it falls next to a window, and those
  along which what comes later in the tube is above the window. -/
  self : List (List (ℕ × (ℤ × ℤ) × IntVec))
  /-- For each tube and each tube before it, by the windows of the latter, the directions along
  which it is above the latter. -/
  pair : List (List (List (ℕ × List (ℕ × IntVec))))

/-- The height of a turn of a tube along a direction. -/
def turnHeight (T : WaypointTable) (n : IntVec) (j : Fin 10) (k : ℕ) : ℕ :=
  height n ((T.gaussAt j k).1, (T.gaussAt j k).2, 0)

/-- The directions separate the tubes of a table. -/
def Separates (T : WaypointTable) (D : Directions) : Prop :=
  (∀ j : Fin 10, Covers (fun a b n => top (turnHeight T n j) a b < 2 * depth n) 0
    (D.turn.getD j [])) ∧
  (∀ j : Fin 10, Covers (fun a b s =>
    (∀ k ∈ List.range' (a - 1) (b + 2 - (a - 1)), k < 16 →
      height (s.1.1, s.1.2, 0) (T.vertexAt j (k + 1) - T.vertexAt j k) <
        depth (s.1.1, s.1.2, 0)) ∧
    (16 < b + 2 ∨ Below T s.2 j a b j (b + 2) 16 1)) 0 (D.self.getD j [])) ∧
  ∀ j i : Fin 10, i < j → Covers (fun a b L => Covers (fun c d n =>
    Below T n i a b j c d 0) 0 L) 0 ((D.pair.getD j []).getD i [])

instance (T : WaypointTable) (D : Directions) : Decidable (Separates T D) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

section Step

variable {T T' : WaypointTable} (h : T.Valid) (h' : T'.Valid) {D : Directions} (hD : Separates T D)
  (hD' : Separates T' D) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
include hD hD' hv

theorem turnAt_ne_zero (j : Fin 10) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) :
    ((T.waypoint h).mix (T'.waypoint h') v).turnAt j x ≠ 0 := by
  obtain ⟨p, hp, -, hpx⟩ := exists_onPiece hx
  obtain ⟨a, b, n, ha, hb, hn, hn'⟩ := ((hD.1 j).and (hD'.1 j)).exists_window p.zero_le hp
  set φ : ℂ →L[ℝ] ℝ := (n.1 : ℝ) • Complex.reCLM + (n.2.1 : ℝ) • Complex.imCLM with hφ
  have key : ∀ {T : WaypointTable} (h : T.Valid), top (turnHeight T n j) a b < 2 * depth n →
      0 < -φ ((T.waypoint h).turnAt j x) := fun {T} h hn => by
    have h1 := hpx.two_mul_le_top (g := fun k => φ ((T.waypoint h).turn j k)) (c := depth n)
      (f := turnHeight T n j) (fun k => by
        simpa [hφ, WaypointTable.waypoint, intTurn, turnHeight] using
          le_height n ((T.gaussAt j k).1, (T.gaussAt j k).2, 0)) ha hb
    have h2 : (top (turnHeight T n j) a b : ℝ) < 2 * depth n := by exact_mod_cast hn
    rw [BlockWaypoint.turnAt, map_roundedPolygon]
    linarith
  intro h0
  have h1 := mean_pos hv (key h hn) (key h' hn')
  have h2 : ((T.waypoint h).mix (T'.waypoint h') v).turnAt j x = _ := roundedPolygon_mix _ _ v x
  rw [h2] at h0
  have h3 := congrArg φ h0
  rw [map_add, map_smul, map_smul, map_zero] at h3
  simp only [BlockWaypoint.turnAt, smul_neg] at h1
  linarith

omit hD hD' in
/-- Along a tube of the interpolation the direction of the window falls. -/
theorem heightMap_deriv_neg {j : Fin 10} {a b : ℕ} {n : IntVec}
    (hn : ∀ k ∈ List.range' (a - 1) (b + 2 - (a - 1)), k < 16 →
      height n (T.vertexAt j (k + 1) - T.vertexAt j k) < depth n)
    (hn' : ∀ k ∈ List.range' (a - 1) (b + 2 - (a - 1)), k < 16 →
      height n (T'.vertexAt j (k + 1) - T'.vertexAt j k) < depth n)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) (ha : a - 1 / 2 ≤ x) (hb : x < b + 3 / 2) :
    heightMap n (deriv (((T.waypoint h).mix (T'.waypoint h') v).axis j) x) < 0 := by
  have key := map_deriv_roundedPolygon_pos (-heightMap n)
    (P := ((T.waypoint h).mix (T'.waypoint h') v).vertex j) (fun k h0 h1 h2 => ?_) hx ha hb
  · exact neg_pos.1 key
  have hk : k ∈ List.range' (a - 1) (b + 2 - (a - 1)) := by rw [List.mem_range'_1]; omega
  have e : ∀ {T : WaypointTable} (h : T.Valid),
      height n (T.vertexAt j (k + 1) - T.vertexAt j k) < depth n →
      0 < -heightMap n ((T.waypoint h).vertex j (k + 1) - (T.waypoint h).vertex j k) :=
    fun {T} h hn => by
      have h3 := heightMap_intVec_le n (T.vertexAt j (k + 1) - T.vertexAt j k)
      have h4 : (height n (T.vertexAt j (k + 1) - T.vertexAt j k) : ℝ) < depth n := by
        exact_mod_cast hn
      rw [WaypointTable.intVec_sub] at h3
      rw [neg_pos]
      change heightMap n (intVec (T.vertexAt j (k + 1)) - intVec (T.vertexAt j k)) < 0
      linarith
  refine lt_of_lt_of_eq (mean_pos hv (e h (hn k hk h0)) (e h' (hn' k hk h0))) ?_
  rw [neg_apply, smul_neg, smul_neg, ← neg_add, ← map_smul, ← map_smul, ← map_add]
  simp only [BlockWaypoint.mix]
  congr 2
  module

theorem shadow_regular (j : Fin 10) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) :
    deriv (((T.waypoint h).mix (T'.waypoint h') v).axis j) x 0 ≠ 0 ∨
      deriv (((T.waypoint h).mix (T'.waypoint h') v).axis j) x 1 ≠ 0 := by
  obtain ⟨p, hp, hpx, -⟩ := exists_onPiece hx
  obtain ⟨a, b, s, ha, hb, ⟨hs, -⟩, hs', -⟩ :=
    ((hD.2.1 j).and (hD'.2.1 j)).exists_window p.zero_le hp
  have ha' : (a : ℝ) ≤ p := by exact_mod_cast ha
  have hb' : (p : ℝ) ≤ b := by exact_mod_cast hb
  rw [abs_le] at hpx
  have h1 := heightMap_deriv_neg h h' hv hs hs' hx (by linarith) (by linarith)
  by_contra h0
  push Not at h0
  simp [heightMap, h0] at h1

theorem axis_injective (j : Fin 10) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) (hy : y ∈ Icc (0 : ℝ) 16)
    (hxy : ((T.waypoint h).mix (T'.waypoint h') v).axis j x =
      ((T.waypoint h).mix (T'.waypoint h') v).axis j y) : x = y := by
  wlog hlt : x < y generalizing x y
  · rcases (not_lt.1 hlt).eq_or_lt with h | h
    · exact h.symm
    · exact (this hy hx hxy.symm h).symm
  exfalso
  obtain ⟨p, hp, hpx, hP⟩ := exists_onPiece hx
  obtain ⟨q, hq, hqy, hQ⟩ := exists_onPiece hy
  obtain ⟨a, b, s, ha, hb, ⟨hs, ht⟩, hs', ht'⟩ :=
    ((hD.2.1 j).and (hD'.2.1 j)).exists_window p.zero_le hp
  have ha' : (a : ℝ) ≤ p := by exact_mod_cast ha
  rw [abs_le] at hpx hqy
  rcases le_or_gt (b + 2) q with hbq | hbq
  · -- the second point is on a later part, which is above the window
    have h1 := heightMap_sub_le h h' hv hP hQ (ht.resolve_left (by omega))
      (ht'.resolve_left (by omega)) ha hb hbq hq
    rw [hxy, sub_self, map_zero] at h1
    push_cast at h1
    linarith [offEnds_nonneg hx, offEnds_nonneg hy]
  · -- between the points the tube falls
    have hq' : (q : ℝ) ≤ b + 1 := by exact_mod_cast (show q ≤ b + 1 by omega)
    set U := (T.waypoint h).mix (T'.waypoint h') v
    set φ := heightMap (s.1.1, s.1.2, 0)
    have hd : ∀ z, HasDerivAt (fun z => φ (U.axis j z)) (φ (deriv (U.axis j) z)) z := fun z =>
      φ.hasFDerivAt.comp_hasDerivAt z
        ((U.contDiff_axis j).differentiable (by simp) z).hasDerivAt
    have hm : StrictAntiOn (fun z => φ (U.axis j z)) (Icc x y) :=
      strictAntiOn_of_deriv_neg (convex_Icc x y)
        (fun z _ => (hd z).continuousAt.continuousWithinAt) fun z hz => by
          rw [interior_Icc] at hz
          rw [(hd z).deriv]
          exact heightMap_deriv_neg h h' hv hs hs' ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
            (by linarith [hz.1]) (by linarith [hz.2])
    exact (hm (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt).ne (by simp only [hxy])

/-- Two different tubes of the interpolation meet at ends only. -/
theorem eq_end_of_axis_eq {i j : Fin 10} (hij : i < j) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 16)
    (hy : y ∈ Icc (0 : ℝ) 16) (hxy : ((T.waypoint h).mix (T'.waypoint h') v).axis i x =
      ((T.waypoint h).mix (T'.waypoint h') v).axis j y) :
    (x = 0 ∨ x = 16) ∧ (y = 0 ∨ y = 16) := by
  obtain ⟨p, hp, -, hP⟩ := exists_onPiece hx
  obtain ⟨q, hq, -, hQ⟩ := exists_onPiece hy
  obtain ⟨a, b, L, ha, hb, hL, hL'⟩ :=
    ((hD.2.2 j i hij).and (hD'.2.2 j i hij)).exists_window p.zero_le hp
  obtain ⟨c, d, n, hc, hd, hn, hn'⟩ := (hL.and hL').exists_window q.zero_le hq
  have h1 := heightMap_sub_le h h' hv hP hQ hn hn' ha hb hc hd
  rw [hxy, sub_self, map_zero] at h1
  push_cast at h1
  have h2 := offEnds_nonneg hx
  have h3 := offEnds_nonneg hy
  constructor <;> by_contra! h0
  · linarith [offEnds_pos hx h0.1 h0.2]
  · linarith [offEnds_pos hy h0.1 h0.2]

/-- The tubes of the interpolation meet at their nodes only. -/
theorem axis_meet {i j : Fin 10} {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) (hy : y ∈ Icc (0 : ℝ) 16)
    (hxy : ((T.waypoint h).mix (T'.waypoint h') v).axis i x =
      ((T.waypoint h).mix (T'.waypoint h') v).axis j y) :
    i = j ∧ x = y ∨ ∃ e e', (arcEnd true i e).1 = (arcEnd true j e').1 ∧
      x = endIndex e ∧ y = endIndex e' := by
  rcases eq_or_ne i j with rfl | hij
  · exact .inl ⟨rfl, axis_injective h h' hD hD' hv i hx hy hxy⟩
  refine .inr ?_
  have hends : (x = 0 ∨ x = 16) ∧ (y = 0 ∨ y = 16) := by
    rcases hij.lt_or_gt with hlt | hlt
    · exact eq_end_of_axis_eq h h' hD hD' hv hlt hx hy hxy
    · exact (eq_end_of_axis_eq h h' hD hD' hv hlt hy hx hxy.symm).symm
  have hend : ∀ {x : ℝ}, x = 0 ∨ x = 16 → ∃ e, x = endIndex e := fun h =>
    h.elim (fun h => ⟨false, by simp [h, endIndex]⟩) fun h => ⟨true, by simp [h, endIndex]⟩
  obtain ⟨e, rfl⟩ := hend hends.1
  obtain ⟨e', rfl⟩ := hend hends.2
  refine ⟨e, e', ?_, rfl, rfl⟩
  set U := (T.waypoint h).mix (T'.waypoint h') v
  have hc : ∀ j e, U.axis j (endIndex e) = U.centre (arcEnd true j e).1 := fun j e => by
    rw [← U.vertex_end]
    cases e
    · simpa [endIndex, BlockWaypoint.axis] using
        roundedPolygon_first (U.vertex j) (x := 0) (by norm_num)
    · refine (roundedPolygon_last (U.vertex j) (x := 16) (by norm_num)).trans ?_
      norm_num [endIndex]
  rw [hc, hc] at hxy
  by_contra hne
  -- a tube joins the two nodes, so its ends would agree
  have key : ∀ k k' : Fin 5, k ≠ k' →
      ∃ m f, (arcEnd true m f).1 = k ∧ (arcEnd true m !f).1 = k' := by
    decide
  obtain ⟨m, f, h1, h2⟩ := key _ _ hne
  rw [← h1, ← h2, ← hc, ← hc] at hxy
  have h3 := axis_injective h h' hD hD' hv m (by cases f <;> simp [endIndex])
    (by cases f <;> simp [endIndex]) hxy
  cases f <;> simp [endIndex] at h3

end Step

/-! ### Frames at the ends -/

/-- The scalar product. -/
def dot (a b : IntVec) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- The vector product. -/
def cross (a b : IntVec) : IntVec :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

/-- The point at the time `v` on the way from one vector to another. -/
def between (v : ℝ) (p p' : IntVec) : E := (1 - v) • intVec p + v • intVec p'

/-- The coefficients of the volume of two vectors on their ways and of a third one that is quadratic
with the coefficients `e`, as a form of degree four in `1 - v` and `v`. -/
def volumeCoeff (c c' a a' : IntVec) (e : Fin 3 → IntVec) : Fin 5 → ℤ :=
  let k₀ := cross c a
  let k₁ := cross c a' + cross c' a
  let k₂ := cross c' a'
  ![dot k₀ (e 0), dot k₀ (e 1) + dot k₁ (e 0), dot k₀ (e 2) + dot k₁ (e 1) + dot k₂ (e 0),
    dot k₁ (e 2) + dot k₂ (e 1), dot k₂ (e 2)]

/-- A form of degree four in `1 - v` and `v`. -/
def quartic (v : ℝ) (k : Fin 5 → ℝ) : ℝ :=
  ∑ i : Fin 5, (1 - v) ^ (4 - i : ℕ) * v ^ (i : ℕ) * k i

theorem tripleVolume_between (v : ℝ) (c c' a a' : IntVec) (e : Fin 3 → IntVec) :
    tripleVolume (between v c c') (between v a a')
      ((1 - v) ^ 2 • intVec (e 0) + ((1 - v) * v) • intVec (e 1) + v ^ 2 • intVec (e 2)) =
      quartic v (fun i => volumeCoeff c c' a a' e i) / 6000 ^ 3 := by
  simp [tripleVolume, between, intVec, volumeCoeff, cross, dot, quartic, Fin.sum_univ_five]
  ring

theorem quartic_nonneg {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) {k : Fin 5 → ℝ} (hk : ∀ i, 0 ≤ k i) :
    0 ≤ quartic v k :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.2 hv.2) _) (pow_nonneg hv.1 _)) (hk i)

theorem quartic_pos {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) {k : Fin 5 → ℝ} (hk : ∀ i, 0 < k i) :
    0 < quartic v k := by
  refine (quartic_nonneg hv fun i => (hk i).le).lt_of_ne fun h => ?_
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (mul_nonneg
    (pow_nonneg (sub_nonneg.2 hv.2) _) (pow_nonneg hv.1 _)) (hk i).le).1 h.symm
  have h0 := h 0 (Finset.mem_univ _)
  have h4 := h 4 (Finset.mem_univ _)
  simp [(hk _).ne'] at h0 h4
  linarith

/-- The vector across a velocity that a turn gives, in whole numbers. -/
def across (g : ℤ × ℤ) (c : IntVec) : IntVec := (-g.1 * c.2.1, g.1 * c.1, 150 * g.2)

/-- The coefficients of the vector across a velocity that a turn gives, both on their ways. -/
def acrossCoeff (g g' : ℤ × ℤ) (c c' : IntVec) : Fin 3 → IntVec :=
  ![across g c, across g c' + across g' c, across g' c']

theorem eyeFrame_between (v : ℝ) (g g' : ℤ × ℤ) (c c' : IntVec) :
    eyeFrame ((1 - v) • intTurn g + v • intTurn g') (between v c c') =
      (1 - v) ^ 2 • intVec (acrossCoeff g g' c c' 0) +
        ((1 - v) * v) • intVec (acrossCoeff g g' c c' 1) +
        v ^ 2 • intVec (acrossCoeff g g' c c' 2) := by
  ext i
  fin_cases i <;> simp [eyeFrame, shadowLeft, intTurn, intVec, acrossCoeff, across, between,
    eyeHeight] <;> ring

/-- A condition on a velocity, two fields and a turn at each of two ends under which the fields keep
their orientation on the ways from one end to the other. -/
def FrameMixes (c c' a a' b b' : IntVec) (g g' : ℤ × ℤ) (i : Fin 5) : Prop :=
  let x := volumeCoeff c c' a a' (acrossCoeff (-g.2, g.1) (-g'.2, g'.1) c c') i
  let y := volumeCoeff c c' b b' (acrossCoeff g g' c c') i
  0 < volumeCoeff c c' a a' ![b, b + b', b'] i ∧ 17 * y ≤ 5 * x ∧ 7 * y ≤ 2 * x

instance (c c' a a' b b' : IntVec) (g g' : ℤ × ℤ) (i : Fin 5) :
    Decidable (FrameMixes c c' a a' b b' g g' i) := inferInstanceAs (Decidable (_ ∧ _))

theorem tripleVolume_pos {c c' a a' b b' : IntVec} {g g' : ℤ × ℤ}
    (h : ∀ i, FrameMixes c c' a a' b b' g g' i) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    0 < tripleVolume (between v c c') (between v a a') (between v b b') := by
  have e := tripleVolume_between v c c' a a' ![b, b + b', b']
  have e' : between v b b' = (1 - v) ^ 2 • intVec b + ((1 - v) * v) • intVec (b + b') +
      v ^ 2 • intVec b' := by
    rw [between, WaypointTable.intVec_add]
    module
  simp only [Matrix.cons_val] at e
  rw [e', e]
  exact div_pos (quartic_pos hv fun i => by exact_mod_cast (h i).1) (by norm_num)

theorem mixedVolume_nonneg {c c' a a' b b' : IntVec} {g g' : ℤ × ℤ}
    (h : ∀ i, FrameMixes c c' a a' b b' g g' i) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    0 ≤ mixedVolume (between v c c') ((1 / 6 : ℝ) • between v a a') ((√3)⁻¹ • between v b b')
      ((1 - v) • intTurn g + v • intTurn g') := by
  have hI : ((1 - v) • intTurn g + v • intTurn g') * Complex.I =
      (1 - v) • intTurn (-g.2, g.1) + v • intTurn (-g'.2, g'.1) := by
    apply Complex.ext <;> simp [intTurn]
    ring
  have e : ∀ (c a b : E) (t : ℂ), mixedVolume c ((1 / 6 : ℝ) • a) ((√3)⁻¹ • b) t =
      (tripleVolume c a (eyeFrame (t * Complex.I) c) -
        6 / √3 * tripleVolume c b (eyeFrame t c)) / 6 := fun c a b t => by
    simp [mixedVolume, tripleVolume]
    ring
  -- the number `r` is between `17 / 5` and `7 / 2`
  have hr : (6 / √3) ^ 2 = 12 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hr0 : 0 < 6 / √3 := by positivity
  set r := 6 / √3
  rw [e, hI, eyeFrame_between, eyeFrame_between, tripleVolume_between, tripleVolume_between]
  refine div_nonneg ?_ (by norm_num)
  rw [← mul_div_assoc, ← sub_div, quartic, quartic, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (by norm_num)
  rw [mul_left_comm, ← mul_sub]
  refine mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.2 hv.2) _) (pow_nonneg hv.1 _)) ?_
  have h1 := Int.cast_le (R := ℝ).2 (h i).2.1
  have h2 := Int.cast_le (R := ℝ).2 (h i).2.2
  generalize volumeCoeff c c' a a' _ i = x at h1 h2 ⊢
  generalize volumeCoeff c c' b b' _ i = y at h1 h2 ⊢
  push_cast at h1 h2
  have h3 : 17 / 5 < r := by nlinarith
  have h4 : r < 7 / 2 := by nlinarith
  rcases le_total 0 (y : ℝ) with hy | hy <;> nlinarith

/-- The frames at the ends of the tubes keep their orientation from one table to the other. -/
def FramesMix (T T' : WaypointTable) : Prop := ∀ (j : Fin 10) (e : Bool) (i : Fin 5),
  FrameMixes (T.intVelocity j e) (T'.intVelocity j e) (T.intFieldOne j e) (T'.intFieldOne j e)
    (T.intFieldI j e) (T'.intFieldI j e) (T.gaussAt j (endIndex e)) (T'.gaussAt j (endIndex e)) i

instance (T T' : WaypointTable) : Decidable (FramesMix T T') :=
  inferInstanceAs (Decidable (∀ _ _ _, _))

/-- Two tables whose tubes the same directions separate carry their stages onto each other. -/
theorem carried_of_separates {T T' : WaypointTable} (h : T.Valid) (h' : T'.Valid) {D : Directions}
    (hD : Separates T D) (hD' : Separates T' D) (hF : FramesMix T T') :
    (T.waypoint h).stage.Carried (T'.waypoint h').stage := by
  refine BlockWaypoint.carried _ _ (fun v hv j e => ?_)
    (fun _ hv j _ hx => shadow_regular h h' hD hD' hv j hx)
    (fun _ hv j _ hx => turnAt_ne_zero h h' hD hD' hv j hx)
    fun _ hv _ _ _ hx _ hy hxy => axis_meet h h' hD hD' hv hx hy hxy
  intro U
  have hw : ∀ w, U.endField j e w =
      (1 - v) • (T.waypoint h).endField j e w + v • (T'.waypoint h').endField j e w := fun w => by
    simp only [BlockWaypoint.endField, U, BlockWaypoint.mix, frameMap]
    module
  have ea : U.endField j e 1 =
      (1 / 6 : ℝ) • between v (T.intFieldOne j e) (T'.intFieldOne j e) := by
    rw [hw, T.endField_one h, T'.endField_one h', between]
    module
  have eb : U.endField j e Complex.I =
      (√3)⁻¹ • between v (T.intFieldI j e) (T'.intFieldI j e) := by
    rw [hw, T.endField_I h, T'.endField_I h', between]
    module
  have ec : U.endVelocity j e = between v (T.intVelocity j e) (T'.intVelocity j e) := by
    rw [between, ← T.endVelocity_eq h, ← T'.endVelocity_eq h']
    simp only [BlockWaypoint.endVelocity, U, BlockWaypoint.mix, frameMap]
    module
  rw [ea, eb, ec]
  refine ⟨?_, mixedVolume_nonneg (hF j e) hv⟩
  have := tripleVolume_pos (hF j e) hv
  have e1 : ∀ c a b : E, tripleVolume c ((1 / 6 : ℝ) • a) ((√3)⁻¹ • b) =
      (√3)⁻¹ / 6 * tripleVolume c a b := fun c a b => by
    simp [tripleVolume]
    ring
  rw [e1]
  positivity

end HandleCalculus.ChainMail.Interpolation
