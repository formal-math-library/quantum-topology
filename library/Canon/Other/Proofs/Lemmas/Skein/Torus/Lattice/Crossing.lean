import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.Link
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# Resolving the crossings of a mosaic

Around a crossing of a mosaic a window turns the tile into the crossing model and the two pairs of
turns into its smoothings. So on a lattice of odd size the class of a mosaic in the punctured
torus is a combination of those of the two smoothed mosaics, and lies in every submodule that
contains the classes of all mosaics without crossings.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set

namespace Canon.Skein.Torus

/-- A crossing tile is met in straight strands along the axes. -/
lemma cross_strand_iff {o : Bool} {q : ℝ × ℝ} {z : ℝ} (hq : |q.1| ≤ 1 / 2 ∧ |q.2| ≤ 1 / 2)
    {r : ℝ → ℝ} :
    (∃ a b s, (Tile.cross o).partner a = some b ∧ |s| ≤ 1 / 2 ∧ tilePoint r a b s = q ∧
      z = tileHeight ((Tile.cross o).bump a) s) ↔
    (q.2 = 0 ∧ z = tileHeight (if o then 0 else 1) q.1) ∨
      (q.1 = 0 ∧ z = tileHeight (if o then 1 else 0) q.2) := by
  constructor
  · rintro ⟨a, b, s, hab, -, rfl, rfl⟩
    simp only [Tile.partner, Option.some.injEq] at hab
    subst hab
    obtain ⟨_ | _, _ | _⟩ := a <;> cases o <;>
      simp [Tile.bump, tilePoint, Side.dir, Side.vec, Side.opp, tileHeight] <;> ring_nf <;> simp
  · rintro (⟨h0, rfl⟩ | ⟨h0, rfl⟩)
    · refine ⟨(false, true), _, q.1, rfl, hq.1, ?_, ?_⟩
      · simp [tilePoint, Side.dir, Side.vec, Side.opp, Prod.ext_iff, h0]
      · cases o <;> simp [Tile.bump]
    · refine ⟨(true, true), _, q.2, rfl, hq.2, ?_, ?_⟩
      · simp [tilePoint, Side.dir, Side.vec, Side.opp, Prod.ext_iff, h0]
      · cases o <;> simp [Tile.bump]

/-- The product of the weights of the ramp of the models is the bend of the smoothing models. -/
lemma modelRamp_mul_sub (s : ℝ) :
    modelRamp s * (modelRamp s - s) = bend ((8 * s) ^ 2) / 64 := by
  have h := cornerDist_sq (2 * s)
  have e : 2 * s / modelScale = 8 * s := by unfold modelScale; ring
  rw [e] at h
  simp only [modelRamp, modelScale] at h ⊢
  linear_combination h / 16

/-- A pair of turns is met along the hyperbolas of a smoothing model. -/
lemma turns_strand_iff {m : Bool} {q : ℝ × ℝ} {z : ℝ} (hq : |q.1| < 1 / 8 ∧ |q.2| < 1 / 8) :
    (∃ a b s, (Tile.turns m).partner a = some b ∧ |s| ≤ 1 / 2 ∧ tilePoint modelRamp a b s = q ∧
      z = tileHeight ((Tile.turns m).bump a) s) ↔
    (64 * (q.1 * q.2) = (if m then -1 else 1) *
      bend ((8 * (q.1 + (if m then 1 else -1) * q.2)) ^ 2) ∧ z = 1 / 2) := by
  constructor
  · rintro ⟨a, b, s, hab, -, rfl, rfl⟩
    simp only [Tile.partner, Option.some.injEq] at hab
    subst hab
    have h := modelRamp_mul_sub s
    have hsq : ∀ x y : ℝ, x = y ∨ x = -y → bend ((8 * x) ^ 2) = bend ((8 * y) ^ 2) := by
      rintro x y (rfl | rfl) <;> ring_nf
    refine ⟨?_, by simp [Tile.bump, tileHeight]⟩
    obtain ⟨_ | _, _ | _⟩ := a <;> cases m <;>
      simp [tilePoint_fst, tilePoint_snd, Side.dir, Side.vec] <;>
      rw [hsq _ s (by first | (left; linarith) | (right; linarith))] <;>
      first | linear_combination 64 * h | linear_combination -64 * h
  · rintro ⟨he, rfl⟩
    have hb := bend_nonneg ((8 * (q.1 + (if m then 1 else -1) * q.2)) ^ 2)
    have hs : ∀ {P Q : ℝ}, 0 ≤ P → 0 ≤ Q → 64 * (P * Q) = bend ((8 * (Q - P)) ^ 2) →
        modelRamp (Q - P) = Q ∧ modelRamp (Q - P) - (Q - P) = P := by
      intro P Q hP hQ hPQ
      have h : cornerDist (2 * (Q - P)) = 2 * (P + Q) := by
        refine (sq_eq_sq₀ (cornerDist_pos _).le (by positivity)).1 ?_
        rw [cornerDist_sq, show 2 * (Q - P) / modelScale = 8 * (Q - P) by unfold modelScale; ring,
          ← hPQ]
        unfold modelScale; ring
      constructor <;> simp only [modelRamp, h] <;> ring
    obtain ⟨ha, hb'⟩ := abs_lt.1 hq.1
    obtain ⟨hc, hd⟩ := abs_lt.1 hq.2
    cases m <;>
      simp only [Bool.false_eq_true, if_false, if_true, one_mul, neg_mul, ← sub_eq_add_neg]
      at he hb
    · have hne : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
        by_contra h
        push Not at h
        simp [h] at he
        linarith [bend_pos (s := (0 : ℝ)) (by norm_num)]
      by_cases hp : 0 ≤ q.1 ∧ 0 ≤ q.2
      · obtain ⟨e1, e2⟩ := hs hp.1 hp.2 (by rw [he]; congr 1; ring)
        refine ⟨(false, false), _, q.2 - q.1, rfl, abs_le.2 ⟨by linarith, by linarith⟩, ?_,
          by simp [Tile.bump, tileHeight]⟩
        simp [tilePoint, Side.dir, Side.vec, e1]
      · obtain ⟨hn1, hn2⟩ : q.1 ≤ 0 ∧ q.2 ≤ 0 := by
          rcases hne with h | h <;> rcases h.lt_or_gt with h' | h' <;> constructor <;>
            by_contra hh <;> push Not at hh <;> refine hp ⟨?_, ?_⟩ <;> nlinarith
        obtain ⟨e1, e2⟩ := hs (neg_nonneg.2 hn1) (neg_nonneg.2 hn2) (by
          rw [neg_mul_neg, he]; congr 1; ring)
        refine ⟨(false, true), _, -q.2 - -q.1, rfl, abs_le.2 ⟨by linarith, by linarith⟩, ?_,
          by simp [Tile.bump, tileHeight]⟩
        simp only [tilePoint, e1]
        simp [Side.dir, Side.vec]
    · have hne : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
        by_contra h
        push Not at h
        simp [h] at he
        linarith [bend_pos (s := (0 : ℝ)) (by norm_num)]
      by_cases hp : 0 ≤ q.1 ∧ q.2 ≤ 0
      · obtain ⟨e1, e2⟩ := hs hp.1 (neg_nonneg.2 hp.2) (by
          rw [mul_neg, mul_neg, he, neg_neg]; congr 1; ring)
        refine ⟨(false, false), _, -q.2 - q.1, rfl, abs_le.2 ⟨by linarith, by linarith⟩, ?_,
          by simp [Tile.bump, tileHeight]⟩
        simp only [tilePoint, e1]
        simp [Side.dir, Side.vec]
      · obtain ⟨hn1, hn2⟩ : q.1 ≤ 0 ∧ 0 ≤ q.2 := by
          rcases hne with h | h <;> rcases h.lt_or_gt with h' | h' <;> constructor <;>
            by_contra hh <;> push Not at hh <;> refine hp ⟨?_, ?_⟩ <;> nlinarith
        obtain ⟨e1, e2⟩ := hs (neg_nonneg.2 hn1) hn2 (by
          rw [neg_mul, mul_neg, he, neg_neg]; congr 1; ring)
        refine ⟨(false, true), _, q.2 - -q.1, rfl, abs_le.2 ⟨by linarith, by linarith⟩, ?_,
          by simp [Tile.bump, tileHeight]⟩
        simp only [tilePoint, e1]
        simp [Side.dir, Side.vec]

/-- Outside the middle of a tile a strand of the models lies on the arm to one of its sides. -/
lemma strand_arm {a b : Side} {s : ℝ} (h : s ≤ -(1 / 8)) :
    tilePoint modelRamp a b s = (-s) • a.dir := by
  rw [tilePoint, modelRamp_of_le (by linarith)]
  simp

/-- Outside the middle of a tile a strand has height one half. -/
lemma tileHeight_arm (c : ℝ) {s : ℝ} (h : s ≤ -(1 / 8)) : tileHeight c s = 1 / 2 := by
  simp [tileHeight, bend_eq_zero (show (1 : ℝ) / 4 ≤ (8 * s) ^ 2 by nlinarith)]

/-- The middle of a tile, where the models are compared. -/
def tileBox : Set ((ℝ × ℝ) × ℝ) := {x | |x.1.1| < 1 / 8 ∧ |x.1.2| < 1 / 8 ∧ |x.2 - 1 / 2| < 1 / 8}

/-- In the middle of its time a strand is in the middle of its tile. -/
lemma strand_mem_tileBox {t : Tile} {a b : Side} (hab : t.partner a = some b) {s : ℝ}
    (hs : |s| < 1 / 8) :
    (tilePoint modelRamp a b s, tileHeight (t.bump a) s) ∈ tileBox := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  have n1 := isRamp_modelRamp.nonneg s
  have n2 := isRamp_modelRamp.le_self s
  obtain ⟨u1, u2⟩ : modelRamp s < 1 / 8 ∧ modelRamp s - s < 1 / 8 := by
    rcases lt_or_ge |2 * s| (1 / 8) with h | h
    · have := cornerDist_le h
      obtain ⟨h3, h4⟩ := abs_lt.1 h
      constructor <;> unfold modelRamp <;> linarith
    · have := cornerDist_eq_abs h
      rcases abs_choice (2 * s) with e | e <;> rw [e] at this <;>
        constructor <;> unfold modelRamp <;> linarith
  have hne := Tile.partner_ne hab
  refine ⟨?_, ?_, ?_⟩
  · rw [tilePoint_fst, abs_lt]
    obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := b <;>
      first
        | exact absurd rfl hne
        | (norm_num [Side.dir, Side.vec]; constructor <;> linarith)
        | norm_num [Side.dir, Side.vec]
  · rw [tilePoint_snd, abs_lt]
    obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := b <;>
      first
        | exact absurd rfl hne
        | (norm_num [Side.dir, Side.vec]; constructor <;> linarith)
        | norm_num [Side.dir, Side.vec]
  · obtain ⟨c1, c2⟩ := abs_le.1 (Tile.abs_bump_le t a)
    have := bend_nonneg ((8 * s) ^ 2)
    have := bend_le ((8 * s) ^ 2)
    simp only [tileHeight, add_sub_cancel_left, abs_lt]
    constructor <;> nlinarith

/-- Outside the middle, tiles that meet the same sides have the same strands. -/
lemma strand_outside {t t' : Tile} (h : ∀ a, (t.partner a).isSome → (t'.partner a).isSome)
    {a b : Side} {s : ℝ} (hab : t.partner a = some b) (hs : |s| ≤ 1 / 2)
    (hout : (tilePoint modelRamp a b s, tileHeight (t.bump a) s) ∉ tileBox) :
    ∃ a' b' s', t'.partner a' = some b' ∧ |s'| ≤ 1 / 2 ∧
      tilePoint modelRamp a' b' s' = tilePoint modelRamp a b s ∧
      tileHeight (t'.bump a') s' = tileHeight (t.bump a) s := by
  have key : ∀ {a b : Side} {s : ℝ}, t.partner a = some b → |s| ≤ 1 / 2 → s ≤ -(1 / 8) →
      ∃ a' b' s', t'.partner a' = some b' ∧ |s'| ≤ 1 / 2 ∧
        tilePoint modelRamp a' b' s' = tilePoint modelRamp a b s ∧
        tileHeight (t'.bump a') s' = tileHeight (t.bump a) s := by
    intro a b s hab hs h8
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 (h a (by rw [hab]; rfl))
    exact ⟨a, b', s, hb', hs, by rw [strand_arm h8, strand_arm h8],
      by rw [tileHeight_arm _ h8, tileHeight_arm _ h8]⟩
  rcases le_or_gt (1 / 8) |s| with h8 | h8
  · rcases le_total s 0 with hneg | hpos
    · exact key hab hs (by rw [abs_of_nonpos hneg] at h8; linarith)
    · obtain ⟨a', b', s', h1, h2, h3, h4⟩ := key (Tile.partner_symm hab) (s := -s)
        (by rwa [abs_neg]) (by rw [abs_of_nonneg hpos] at h8; linarith)
      exact ⟨a', b', s', h1, h2, by rw [h3, tilePoint_rev isRamp_modelRamp.isStrandRamp],
        by rw [h4, tileHeight_neg, Tile.bump_partner hab]⟩
  · exact absurd (strand_mem_tileBox hab h8) hout

namespace Mosaic

variable {N : ℕ} [NeZero N] {D : Mosaic N}

/-- The points of a mosaic in angle coordinates are those over its strands. -/
lemma mem_coverSet_iff {r : ℝ → ℝ} (hr : IsRamp r) {v : ℝ × ℝ} {z : ℝ} :
    (v, z) ∈ coverSet (D.angles r) D.heights ↔
      ∃ (u : ℤ × ℤ) (a b : Side) (s : ℝ), (D.tile (cell N u)).partner a = some b ∧ |s| ≤ 1 / 2 ∧
        angleMap 1 v = angleMap 1 (scale N • (latticePoint u + tilePoint r a b s)) ∧
        z = tileHeight ((D.tile (cell N u)).bump a) s := by
  refine (D.mem_cover_iff hr).symm.trans ⟨?_, ?_⟩
  · rintro ⟨y, ⟨u, a, b, s, h1, h2, h3, h4⟩, hv, rfl⟩
    exact ⟨u, a, b, s, h1, h2, h3 ▸ hv, h4⟩
  · rintro ⟨u, a, b, s, h1, h2, h3, h4⟩
    exact ⟨(_, z), ⟨u, a, b, s, h1, h2, rfl, h4⟩, h3, rfl⟩

/-- In the middle of a cell the points of a mosaic are those of the strands of its tile. -/
lemma mem_coverSet_near (u : ℤ × ℤ) {q : ℝ × ℝ} {z : ℝ} (hq : |q.1| < 1 / 8 ∧ |q.2| < 1 / 8) :
    (scale N • (latticePoint u + q), z) ∈ coverSet (D.angles modelRamp) D.heights ↔
      ∃ a b s, (D.tile (cell N u)).partner a = some b ∧ |s| ≤ 1 / 2 ∧
        tilePoint modelRamp a b s = q ∧ z = tileHeight ((D.tile (cell N u)).bump a) s := by
  rw [mem_coverSet_iff isRamp_modelRamp]
  constructor
  · rintro ⟨u', a, b, s, h1, h2, h3, h4⟩
    obtain ⟨w, hw⟩ := angleMap_scale_eq_iff.1 h3
    obtain ⟨b1, b2⟩ := abs_tilePoint_le isRamp_modelRamp.isStrandRamp h1 h2
    rw [add_right_comm, ← latticePoint_add] at hw
    obtain rfl := eq_of_latticePoint hw (by linarith [hq.1]) (by linarith [hq.2])
    have hc : cell N (u' + (N : ℤ) • w) = cell N u' := by simp [cell]
    rw [hc]
    exact ⟨a, b, s, h1, h2, (add_left_cancel hw).symm, h4⟩
  · rintro ⟨a, b, s, h1, h2, h3, h4⟩
    exact ⟨u, a, b, s, h1, h2, by rw [h3], h4⟩

/-- The window at a cell, turned so that the given axis is on top. -/
def window (N : ℕ) [NeZero N] (u : ℤ × ℤ) (o : Bool) : Window where
  centre := scale N • latticePoint u
  fstEdge := if o then (0, scale N / 8) else (scale N / 8, 0)
  sndEdge := if o then (-(scale N / 8), 0) else (0, scale N / 8)
  det_pos := by
    have := scale_pos (N := N)
    cases o <;> simp <;> positivity
  small_fst := by
    have h1 := scale_pos (N := N)
    have h2 : scale N ≤ 2 * π := div_le_self two_pi_pos.le
      (by exact_mod_cast NeZero.one_le (n := N))
    have := pi_le_four
    cases o <;> simp [abs_of_pos (show 0 < scale N / 8 by positivity)] <;> linarith
  small_snd := by
    have h1 := scale_pos (N := N)
    have h2 : scale N ≤ 2 * π := div_le_self two_pi_pos.le
      (by exact_mod_cast NeZero.one_le (n := N))
    have := pi_le_four
    cases o <;> simp [abs_of_pos (show 0 < scale N / 8 by positivity)] <;> linarith

/-- The offset in lattice units of a point of the window. -/
def offset (o : Bool) (x y : ℝ) : ℝ × ℝ := if o then (-y / 8, x / 8) else (x / 8, y / 8)

/-- The angles of a point of the window. -/
lemma angles_window (u : ℤ × ℤ) (o : Bool) (x y : ℝ) :
    (window N u o).angles x y = scale N • (latticePoint u + offset o x y) := by
  cases o <;> simp [Window.angles, window, offset, Prod.ext_iff, smul_add] <;>
    constructor <;> ring

/-- In a window a crossing and the two pairs of turns are the three models. -/
lemma mem_coverSet_window {u : ℤ × ℤ} {o : Bool} (h : D.tile (cell N u) = .cross o)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ modelBox) :
    (((window N u o).angles (p 0) (p 1), Window.height (p 2)) ∈
        coverSet (D.angles modelRamp) D.heights ↔ p ∈ crossingModel) ∧
      (((window N u o).angles (p 0) (p 1), Window.height (p 2)) ∈
        coverSet ((D.smooth _ h (!o)).angles modelRamp) (D.smooth _ h (!o)).heights ↔
          p ∈ smoothingModelA) ∧
      (((window N u o).angles (p 0) (p 1), Window.height (p 2)) ∈
        coverSet ((D.smooth _ h o).angles modelRamp) (D.smooth _ h o).heights ↔
          p ∈ smoothingModelB) := by
  have hq : |(offset o (p 0) (p 1)).1| < 1 / 8 ∧ |(offset o (p 0) (p 1)).2| < 1 / 8 := by
    obtain ⟨a1, a2⟩ := abs_lt.1 (hp 0)
    obtain ⟨c1, c2⟩ := abs_lt.1 (hp 1)
    cases o <;> simp only [offset, Bool.false_eq_true, if_false, if_true, abs_lt] <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hb : ∀ x y : ℝ, x = y ∨ x = -y → bend (x ^ 2) = bend (y ^ 2) := by
    rintro x y (rfl | rfl) <;> ring_nf
  rw [angles_window, mem_coverSet_near u hq, mem_coverSet_near u hq, mem_coverSet_near u hq]
  simp only [h, smooth_tile_self D h, turns_strand_iff hq,
    cross_strand_iff ⟨hq.1.le.trans (by norm_num), hq.2.le.trans (by norm_num)⟩]
  refine ⟨?_, ?_, ?_⟩
  · simp only [crossingModel, mem_union, mem_ofPred_eq, Window.height, tileHeight]
    cases o <;> simp [offset, show ∀ x : ℝ, 8 * (x / 8) = x from fun x => by ring]
    all_goals
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
        first | exact .inl ⟨by linarith, by linarith⟩ | exact .inr ⟨by linarith, by linarith⟩
  · simp only [smoothingModelA, mem_ofPred_eq, Window.height]
    cases o <;> simp only [offset, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false,
        if_true] <;>
      rw [hb (8 * _) (p 0 + p 1) (by first | (left; linarith) | (right; linarith))] <;>
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · simp only [smoothingModelB, mem_ofPred_eq, Window.height]
    cases o <;> simp only [offset, Bool.false_eq_true, if_false, if_true] <;>
      rw [hb (8 * _) (p 0 - p 1) (Or.inl (by ring))] <;>
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Outside the window a mosaic and its smoothing have the same points. -/
lemma mem_coverSet_smooth_outside {u : ℤ × ℤ} {o : Bool} (h : D.tile (cell N u) = .cross o)
    (m : Bool) {v : ℝ × ℝ} {z : ℝ} (hout : (v, z) ∉ (window N u o).boxSet) :
    (v, z) ∈ coverSet ((D.smooth _ h m).angles modelRamp) (D.smooth _ h m).heights ↔
      (v, z) ∈ coverSet (D.angles modelRamp) D.heights := by
  have hbox : ∀ {u' : ℤ × ℤ}, cell N u' = cell N u → ∀ {q : ℝ × ℝ},
      angleMap 1 v = angleMap 1 (scale N • (latticePoint u' + q)) → (q, z) ∉ tileBox := by
    rintro u' hc q hv ⟨h1, h2, h3⟩
    obtain ⟨w, hw⟩ : ∃ w : ℤ × ℤ, u' = u + (N : ℤ) • w := by
      simp only [cell, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub] at hc
      obtain ⟨⟨m, hm⟩, n, hn⟩ := hc
      exact ⟨(-m, -n), by ext <;> simp <;> linarith⟩
    obtain ⟨a1, a2⟩ := abs_lt.1 h1
    obtain ⟨b1, b2⟩ := abs_lt.1 h2
    obtain ⟨c1, c2⟩ := abs_lt.1 h3
    refine hout ⟨!₂[if o then 8 * q.2 else 8 * q.1, if o then -(8 * q.1) else 8 * q.2,
      8 * (z - 1 / 2)], fun k => ?_, ?_, ?_⟩
    · simp only at h1 h2 h3
      cases o <;> fin_cases k <;> norm_num [abs_mul] at h1 h2 h3 ⊢ <;> linarith
    · refine hv.trans (angleMap_scale_eq_iff.2 ⟨w, ?_⟩ |>.trans (congrArg _
        (angles_window u o _ _).symm))
      rw [hw, latticePoint_add]
      cases o <;> simp [offset, mul_div_cancel_left₀, add_right_comm]
    · simp [Window.height]
  rw [mem_coverSet_iff isRamp_modelRamp, mem_coverSet_iff isRamp_modelRamp]
  constructor <;> rintro ⟨u', a, b, s, h1, h2, h3, h4⟩ <;>
    by_cases hc : cell N u' = cell N u
  · rw [hc, smooth_tile_self] at h1 h4
    obtain ⟨a', b', s', g1, g2, g3, g4⟩ := strand_outside (t' := .cross o)
      (fun c hc' => by rw [← Tile.isSome_turns o m]; exact hc') h1 h2 (h4 ▸ hbox hc h3)
    exact ⟨u', a', b', s', by rw [hc, h]; exact g1, g2, by rw [g3]; exact h3,
      by rw [hc, h, g4]; exact h4⟩
  · rw [smooth_tile_of_ne D h m hc] at h1 h4
    exact ⟨u', a, b, s, h1, h2, h3, h4⟩
  · rw [hc, h] at h1 h4
    obtain ⟨a', b', s', g1, g2, g3, g4⟩ := strand_outside (t' := .turns m)
      (fun c hc' => by rw [Tile.isSome_turns o m]; exact hc') h1 h2 (h4 ▸ hbox hc h3)
    exact ⟨u', a', b', s', by rw [hc, smooth_tile_self]; exact g1, g2, by rw [g3]; exact h3,
      by rw [hc, smooth_tile_self, g4]; exact h4⟩
  · exact ⟨u', a, b, s, by rw [smooth_tile_of_ne D h m hc]; exact h1, h2, h3,
      by rw [smooth_tile_of_ne D h m hc]; exact h4⟩

/-- At a crossing a mosaic agrees with the crossing model, and its two smoothings with the two
smoothing models, the same outside. -/
lemma agreesWith_crossing {u : ℤ × ℤ} {o : Bool} (h : D.tile (cell N u) = .cross o) :
    ∃ K, AgreesWith (window N u o).chart K crossingModel
        (D.link modelRamp isRamp_modelRamp (1 / 8) (by norm_num)) ∧
      AgreesWith (window N u o).chart K smoothingModelA
        ((D.smooth _ h (!o)).link modelRamp isRamp_modelRamp (1 / 8) (by norm_num)) ∧
      AgreesWith (window N u o).chart K smoothingModelB
        ((D.smooth _ h o).link modelRamp isRamp_modelRamp (1 / 8) (by norm_num)) :=
  ⟨_, Window.agreesWith_angleLink (P := coverSet (D.angles modelRamp) D.heights) _
      (fun _ hp => (mem_coverSet_window h hp).1) fun _ _ _ _ => Iff.rfl,
    Window.agreesWith_angleLink _ (fun _ hp => (mem_coverSet_window h hp).2.1)
      fun _ _ _ hb => mem_coverSet_smooth_outside h _ hb,
    Window.agreesWith_angleLink _ (fun _ hp => (mem_coverSet_window h hp).2.2)
      fun _ _ _ hb => mem_coverSet_smooth_outside h _ hb⟩

/-- The window of a cell misses the puncture when the size is odd. -/
lemma planeMap_window_mem_punctured (hN : Odd N) (u : ℤ × ℤ) (o : Bool)
    (p : EuclideanSpace ℝ (Fin 3)) :
    angleMap 1 ((window N u o).planeMap p).1 ∈ punctured := by
  refine angleMap_mem_punctured fun m n hm _ => ?_
  change ((window N u o).angles (squash (p 0)) (squash (p 1))).1 = _ at hm
  rw [angles_window] at hm
  simp only [Prod.smul_fst, Prod.fst_add, latticePoint, smul_eq_mul] at hm
  refine scale_add_ne_pi hN u.1 m ?_ hm
  have e0 := abs_lt.1 (squash_abs_lt (p 0))
  have e1 := abs_lt.1 (squash_abs_lt (p 1))
  cases o <;> simp only [offset, Bool.false_eq_true, if_false, if_true, abs_lt] <;>
    constructor <;> linarith [e0.1, e0.2, e1.1, e1.2]

/-- The window of a cell in the thickened punctured torus. -/
def puncturedWindow (N : ℕ) [NeZero N] (u : ℤ × ℤ) (o : Bool) (p : EuclideanSpace ℝ (Fin 3)) :
    punctured × openUnitInterval :=
  (toPunctured ((window N u o).planeMap p).1, ((window N u o).planeMap p).2)

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The Kauffman bracket relation at a crossing of a mosaic in the punctured torus. -/
theorem mk_puncturedLink_crossing (hN : Odd N) {u : ℤ × ℤ} {o : Bool}
    (h : D.tile (cell N u) = .cross o) :
    SkeinAlgebra.mk puncturedOrientation R A
        (D.puncturedLink hN modelRamp isRamp_modelRamp (1 / 8) (by norm_num)) =
      (A : R) • SkeinAlgebra.mk puncturedOrientation R A
          ((D.smooth _ h (!o)).puncturedLink hN modelRamp isRamp_modelRamp (1 / 8) (by norm_num)) +
        (↑A⁻¹ : R) • SkeinAlgebra.mk puncturedOrientation R A
          ((D.smooth _ h o).puncturedLink hN modelRamp isRamp_modelRamp (1 / 8) (by norm_num)) := by
  have hmem := planeMap_window_mem_punctured hN u o
  have hcomp : puncturedInclusion ∘ puncturedWindow N u o = (window N u o).chart :=
    funext fun p => Prod.ext (coe_toPunctured (hmem p)) rfl
  have hs : ContMDiff (𝓡 3) torusModel ∞ (puncturedWindow N u o) :=
    (contMDiff_toPunctured (fun p => ((window N u o).contMDiff_planeMap p).fst) hmem).prodMk
      fun p => ((window N u o).contMDiff_planeMap p).snd
  obtain ⟨K, hK, hKA, hKB⟩ := agreesWith_crossing h
  rw [← hcomp] at hK hKA hKB
  have hi := isOrientationPreserving_puncturedInclusion.injective_mfderiv
  refine SkeinModule.mk_kauffmanTriple ⟨puncturedWindow N u o,
    tangentMap torusModel torusModel puncturedInclusion ⁻¹' K,
    .of_comp (hcomp ▸ (window N u o).isPositiveEmbedding_chart) hs contMDiff_puncturedInclusion
      puncturedInclusion_injective isOrientationPreserving_puncturedInclusion,
    hK.of_map hs contMDiff_puncturedInclusion puncturedInclusion_injective hi
      (D.image_support_puncturedLink hN _ _).symm,
    hKA.of_map hs contMDiff_puncturedInclusion puncturedInclusion_injective hi
      (Mosaic.image_support_puncturedLink _ hN _ _).symm,
    hKB.of_map hs contMDiff_puncturedInclusion puncturedInclusion_injective hi
      (Mosaic.image_support_puncturedLink _ hN _ _).symm⟩

/-- A submodule with the classes in the punctured torus of all mosaics without crossings has
those of all mosaics. -/
theorem mk_puncturedLink_mem (hN : Odd N)
    {S : Submodule R (SkeinAlgebra puncturedOrientation R A)}
    (hS : ∀ D : Mosaic N, D.IsCrossingless → SkeinAlgebra.mk puncturedOrientation R A
      (D.puncturedLink hN modelRamp isRamp_modelRamp (1 / 8) (by norm_num)) ∈ S) (D : Mosaic N) :
    SkeinAlgebra.mk puncturedOrientation R A
      (D.puncturedLink hN modelRamp isRamp_modelRamp (1 / 8) (by norm_num)) ∈ S := by
  induction hn : D.crossingNumber using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    by_cases hD : D.IsCrossingless
    · exact hS D hD
    · simp only [IsCrossingless, not_forall, not_not] at hD
      obtain ⟨x, hx⟩ := hD
      obtain ⟨u, rfl⟩ := cell_surjective x
      obtain ⟨o, ho⟩ : ∃ o, D.tile (cell N u) = .cross o := by
        revert hx
        cases D.tile (cell N u) <;> simp [Tile.IsCrossing]
      rw [mk_puncturedLink_crossing A hN ho]
      exact S.add_mem (S.smul_mem _ (ih _ (hn ▸ D.crossingNumber_smooth_lt ho _) _ rfl))
        (S.smul_mem _ (ih _ (hn ▸ D.crossingNumber_smooth_lt ho _) _ rfl))

end Mosaic

end Canon.Skein.Torus

end
