/-
A second system of meridian discs of the standard handlebody.
-/
import Canon.Lemmas.Manifold3.DoubleDiagram

/-!
# Two disjoint systems of meridian discs

In the disc with `g` holes the segments of the positive real axis between the holes and the
vertical segments that go up from the holes to the outer circle are two systems of disjoint
chords, disjoint from each other, each with connected complement.  So the standard handlebody
has two disjoint complete systems of meridian discs.

## Main results

* `HandleCalculus.exists_disjoint_discSystems`.
-/

open Set Metric Complex Function

noncomputable section

namespace HandleCalculus

open Manifold3

/-- The height at which the vertical line over `i` leaves the disc with `g` holes. -/
def roofHeight (g i : ℕ) : ℝ :=
  Real.sqrt (((g : ℝ) + 1) ^ 2 - (i : ℝ) ^ 2)

/-- The roof is at height at least one. -/
theorem one_le_roofHeight {g i : ℕ} (hi : i < g) : 1 ≤ roofHeight g i := by
  have h : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
  rw [roofHeight, Real.one_le_sqrt]
  nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

/-- The square of the roof. -/
theorem roofHeight_sq {g i : ℕ} (hi : i < g) :
    roofHeight g i ^ 2 = ((g : ℝ) + 1) ^ 2 - (i : ℝ) ^ 2 := by
  have h : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
  exact Real.sq_sqrt (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])

/-- The vertical segment over a hole lies in the disc with holes and meets its frontier in its
ends only. -/
theorem verticalArc {g i : ℕ} (hi : i < g) {y : ℝ} (hy : y ∈ Icc (1 / 4) (roofHeight g i)) :
    (⟨i, y⟩ : ℂ) ∈ discWithHoles g ∧
      ((⟨i, y⟩ : ℂ) ∈ frontier (discWithHoles g) ↔ y = 1 / 4 ∨ y = roofHeight g i) := by
  have hg : (0 : ℝ) ≤ (g : ℝ) + 1 := by positivity
  have hy0 : 0 ≤ y := le_trans (by norm_num) hy.1
  have hroof := one_le_roofHeight hi
  have hsq := roofHeight_sq hi
  have hn : ‖(⟨i, y⟩ : ℂ)‖ ≤ g + 1 ∧ (‖(⟨i, y⟩ : ℂ)‖ = g + 1 ↔ y = roofHeight g i) := by
    rw [norm_eq_sqrt_sq_add_sq]
    refine ⟨Real.sqrt_le_iff.2 ⟨hg, ?_⟩, ?_⟩
    · dsimp only
      nlinarith [hy.2]
    · rw [Real.sqrt_eq_iff_eq_sq (by positivity) hg]
      dsimp only
      exact ⟨fun h => (pow_left_inj₀ hy0 (by linarith) two_ne_zero).1 (by linarith),
        fun h => by rw [h]; linarith⟩
  have hk : ∀ k : ℕ, 1 / 4 ≤ ‖(⟨i, y⟩ : ℂ) - k‖ ∧
      (‖(⟨i, y⟩ : ℂ) - k‖ = 1 / 4 ↔ k = i ∧ y = 1 / 4) := fun k => by
    rcases eq_or_ne k i with rfl | hne
    · have h : ‖(⟨k, y⟩ : ℂ) - k‖ = y := by
        rw [norm_eq_sqrt_sq_add_sq]
        simp [hy0]
      exact ⟨h.symm ▸ hy.1, by simp [h]⟩
    · have h1 : (1 : ℝ) ≤ |(i : ℝ) - k| := by
        rcases Nat.lt_or_ge k i with h | h
        · exact le_trans (le_sub_iff_add_le'.2 (by exact_mod_cast h)) (le_abs_self _)
        · rw [abs_sub_comm]
          exact le_trans (le_sub_iff_add_le'.2 (by exact_mod_cast (Nat.lt_of_le_of_ne h hne.symm)))
            (le_abs_self _)
      have h2 : 1 ≤ ‖(⟨i, y⟩ : ℂ) - k‖ :=
        h1.trans (by simpa using abs_re_le_norm ((⟨i, y⟩ : ℂ) - k))
      exact ⟨le_trans (by norm_num) h2, ⟨fun h => by linarith, fun h => absurd h.1 hne⟩⟩
  have hmem : (⟨i, y⟩ : ℂ) ∈ discWithHoles g := ⟨hn.1, fun k _ => (hk k).1⟩
  refine ⟨hmem, ?_⟩
  rw [frontier_discWithHoles]
  constructor
  · rintro ⟨-, h | ⟨k, -, h⟩⟩
    exacts [Or.inr (hn.2.1 h), Or.inl ((hk k).2.1 h).2]
  · rintro (h | h)
    exacts [⟨hmem, Or.inr ⟨i, hi, (hk i).2.2 ⟨rfl, h⟩⟩⟩, ⟨hmem, Or.inl (hn.2.2 h)⟩]

/-- The meridian disc over the vertical segment over a hole. -/
theorem exists_verticalDisc {g i : ℕ} (hi : i < g) :
    ∃ φ : closedBall (0 : ℂ) 1 → ℂ × ℝ, Continuous φ ∧ Injective φ ∧
      (∀ z, φ z ∈ handlebody g) ∧ (∀ z, φ z ∈ frontier (handlebody g) ↔ ‖(z : ℂ)‖ = 1) ∧
      range φ = {x : ℂ × ℝ | x.1.re = i ∧ x.1.im ∈ Icc (1 / 4) (roofHeight g i) ∧
        x.2 ∈ Icc (0 : ℝ) 1} := by
  have hroof := one_le_roofHeight hi
  set r := roofHeight g i
  have hpt : ∀ t : ℝ, (⟨i, 1 / 4⟩ : ℂ) + t * ((⟨i, r⟩ : ℂ) - ⟨i, 1 / 4⟩) =
      ⟨i, 1 / 4 + t * (r - 1 / 4)⟩ := fun t => by
    apply Complex.ext <;> simp
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 4 + t * (r - 1 / 4) ∈ Icc (1 / 4) r := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  obtain ⟨φ, hc, hinj, hH, hF, hr⟩ := exists_chordDisc (g := g) (p := ⟨i, 1 / 4⟩) (q := ⟨i, r⟩)
    (fun h => by have := congrArg Complex.im h; simp at this; linarith)
    (fun t ht => by rw [hpt]; exact (verticalArc hi (hI t ht)).1)
    (fun t ht => by
      rw [hpt, (verticalArc hi (hI t ht)).2]
      constructor
      · rintro (h | h)
        exacts [Or.inl (by nlinarith), Or.inr (by nlinarith)]
      · rintro (rfl | rfl)
        exacts [Or.inl (by ring), Or.inr (by ring)])
  refine ⟨φ, hc, hinj, hH, hF, hr.trans ?_⟩
  ext x
  simp only [mem_ofPred_eq, ← and_assoc]
  refine and_congr_left fun _ => ⟨?_, fun ⟨hre, him⟩ => ?_⟩
  · rintro ⟨t, ht, hx⟩
    rw [hpt] at hx
    rw [hx]
    exact ⟨rfl, hI t ht⟩
  · have hpos : 0 < r - 1 / 4 := by linarith
    refine ⟨(x.1.im - 1 / 4) / (r - 1 / 4),
      ⟨div_nonneg (by linarith [him.1]) hpos.le, (div_le_one hpos).2 (by linarith [him.2])⟩, ?_⟩
    rw [hpt, div_mul_cancel₀ _ hpos.ne']
    exact Complex.ext hre (by ring)

/-- The disc with holes stays connected without the vertical segments over the holes. -/
theorem isPathConnected_discWithHoles_vertical {g : ℕ} :
    IsPathConnected {z : ℂ | z ∈ discWithHoles g ∧ ∀ i < g, z.re = (i : ℕ) → z.im ≤ 0} := by
  set S := {z : ℂ | z ∈ discWithHoles g ∧ ∀ i < g, z.re = (i : ℕ) → z.im ≤ 0}
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hR : closedBall (0 : ℂ) (g + 1) ∩ {z | (g : ℝ) - 3 / 4 ≤ z.re} ⊆ S := fun z hz => by
    have h : (g : ℝ) - 3 / 4 ≤ z.re := hz.2
    refine ⟨⟨mem_closedBall_zero_iff.1 hz.1, fun k hk => ?_⟩, fun i hi e => ?_⟩
    · have h3 : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
      refine le_trans ?_ (abs_re_le_norm _)
      rw [sub_re, natCast_re]
      exact le_trans (by linarith) (le_abs_self _)
    · have h3 : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
      linarith
  have hL : closedBall (0 : ℂ) (g + 1) ∩ {z | z.re ≤ -(1 / 4)} ⊆ S := fun z hz => by
    have h : z.re ≤ -(1 / 4) := hz.2
    refine ⟨⟨mem_closedBall_zero_iff.1 hz.1, fun k _ => ?_⟩, fun i _ e => ?_⟩
    · have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      refine le_trans ?_ (abs_re_le_norm _)
      rw [sub_re, natCast_re, abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hB : closedBall (0 : ℂ) (g + 1) ∩ {z | z.im ≤ -(1 / 4)} ⊆ S := fun z hz => by
    have h : z.im ≤ -(1 / 4) := hz.2
    refine ⟨⟨mem_closedBall_zero_iff.1 hz.1, fun k _ => ?_⟩, fun i _ _ => by linarith⟩
    refine le_trans ?_ (abs_im_le_norm _)
    rw [sub_im, natCast_im, sub_zero]
    exact le_trans (by linarith) (neg_le_abs _)
  have hball : ∀ x y : ℝ, -(1 / 4) ≤ x → x ≤ g → y ^ 2 ≤ 1 / 16 →
      (⟨x, y⟩ : ℂ) ∈ closedBall (0 : ℂ) (g + 1) := fun x y h1 h2 h3 => by
    rw [mem_closedBall_zero_iff, norm_eq_sqrt_sq_add_sq, Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith [sq_nonneg (x + 1 / 4)]⟩
  -- a point off the holes in a strip, down to the lower part
  have hdown : ∀ x y : ℝ, (⟨x, y⟩ : ℂ) ∈ S → -(1 / 4) ≤ x → x ≤ g →
      ((∀ i < g, 1 / 4 ≤ |x - (i : ℕ)|) ∨ y ≤ 0) →
        JoinedIn S ⟨x, y⟩ (⟨x, min y (-(1 / 4))⟩ : ℂ) := fun x y hS h1 h2 h3 => by
    refine JoinedIn.of_segment_subset fun u hu => ?_
    rw [segment_eq_image'] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    have hu : (⟨x, y⟩ : ℂ) + t • ((⟨x, min y (-(1 / 4))⟩ : ℂ) - ⟨x, y⟩) =
        ⟨x, y + t * (min y (-(1 / 4)) - y)⟩ := by
      apply Complex.ext <;> simp
    dsimp only
    rw [hu]
    set w := y + t * (min y (-(1 / 4)) - y) with hw
    have hwy : w ≤ y := by nlinarith [ht.1, min_le_left y (-(1 / 4))]
    have hwm : min y (-(1 / 4)) ≤ w := by nlinarith [ht.2, min_le_left y (-(1 / 4))]
    have hn := mem_closedBall_zero_iff.1 (mem_closedBall_zero_iff.2 hS.1.1)
    refine ⟨⟨?_, fun k hk => ?_⟩, fun i hi e => ?_⟩
    · rw [norm_eq_sqrt_sq_add_sq, Real.sqrt_le_iff] at hn ⊢
      refine ⟨hn.1, ?_⟩
      rcases le_total 0 w with h | h
      · nlinarith [hn.2]
      · rcases min_choice y (-(1 / 4)) with e | e
        · nlinarith [hn.2]
        · have := hball x w h1 h2 (by nlinarith)
          rw [mem_closedBall_zero_iff, norm_eq_sqrt_sq_add_sq, Real.sqrt_le_iff] at this
          exact this.2
    · rcases h3 with h3 | h3
      · exact (h3 k hk).trans (by simpa using abs_re_le_norm ((⟨x, w⟩ : ℂ) - k))
      · refine (hS.1.2 k hk).trans ?_
        rw [norm_eq_sqrt_sq_add_sq, norm_eq_sqrt_sq_add_sq]
        refine Real.sqrt_le_sqrt ?_
        simp only [sub_re, sub_im, natCast_re, natCast_im, sub_zero]
        nlinarith
    · rcases h3 with h3 | h3
      · have := h3 i hi
        rw [show x - (i : ℕ) = 0 from sub_eq_zero.2 e, abs_zero] at this
        linarith
      · exact hwy.trans h3
  -- a point over a hole, off its segment, sideways out of the hole's strip
  have hside : ∀ x y : ℝ, (⟨x, y⟩ : ℂ) ∈ S → 0 < y → ∀ i < g, |x - (i : ℕ)| < 1 / 4 →
      ∃ x' y' : ℝ, -(1 / 4) ≤ x' ∧ x' ≤ g ∧ (∀ j < g, 1 / 4 ≤ |x' - (j : ℕ)|) ∧
        JoinedIn S ⟨x, y⟩ (⟨x', y'⟩ : ℂ) := fun x y hS hy i hi hxi => by
    have hi' : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hxi
    have hne : x ≠ i := fun e => absurd (hS.2 i hi e) (not_le.2 hy)
    set h := min y (1 / 4) with hh
    set x' : ℝ := if x < i then i - 1 / 4 else i + 1 / 4 with hx'
    have hx'' : |x' - i| = 1 / 4 := by
      rw [hx']; split_ifs <;> norm_num
    have hfar : ∀ j : ℕ, j ≠ i → ∀ u : ℝ, |u - i| ≤ 1 / 4 → 1 / 4 ≤ |u - j| := fun j hj u hu => by
      have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
        rcases Nat.lt_or_ge j i with h | h
        · exact le_trans (le_sub_iff_add_le'.2 (by exact_mod_cast h)) (le_abs_self _)
        · rw [abs_sub_comm]
          exact le_trans (le_sub_iff_add_le'.2 (by exact_mod_cast (Nat.lt_of_le_of_ne h hj.symm)))
            (le_abs_self _)
      have := abs_sub_le (i : ℝ) u (j : ℝ)
      rw [abs_sub_comm (i : ℝ) u] at this
      linarith
    have hh0 : 0 < h := lt_min hy (by norm_num)
    have hS' : ∀ u w : ℝ, |u - i| ≤ 1 / 4 → |x - i| ≤ |u - i| → h ≤ w → w ≤ y →
        (u = x ∨ w = h) → u ≠ i → (⟨u, w⟩ : ℂ) ∈ S := fun u w hu hxu hw hwy hor hui => by
      obtain ⟨hu1, hu2⟩ := abs_le.1 hu
      refine ⟨⟨?_, fun j hj => ?_⟩, fun j hj e => ?_⟩
      · rcases hor with rfl | rfl
        · have hn := hS.1.1
          rw [norm_eq_sqrt_sq_add_sq, Real.sqrt_le_iff] at hn ⊢
          exact ⟨hn.1, by nlinarith [hn.2, mul_self_le_mul_self (hh0.le.trans hw) hwy]⟩
        · exact mem_closedBall_zero_iff.1 (hball u h (by linarith) (by linarith)
            (by nlinarith [min_le_right y (1 / 4)]))
      · rcases eq_or_ne j i with rfl | hji
        · rcases le_or_gt (1 / 4) w with h4 | h4
          · refine h4.trans ((le_abs_self _).trans ?_)
            simpa using abs_im_le_norm ((⟨u, w⟩ : ℂ) - j)
          · have hwy' : w = y := le_antisymm hwy (le_trans (le_min le_rfl (by
              rcases min_choice y (1 / 4) with e | e
              · linarith [e, min_le_right y (1 / 4)]
              · linarith [hh.trans e])) hw)
            refine (hS.1.2 j hj).trans ?_
            rw [norm_eq_sqrt_sq_add_sq, norm_eq_sqrt_sq_add_sq, hwy']
            refine Real.sqrt_le_sqrt (add_le_add ?_ le_rfl)
            simpa using sq_le_sq.2 hxu
        · exact (hfar j hji u hu).trans (by simpa using abs_re_le_norm ((⟨u, w⟩ : ℂ) - j))
      · have e' : u = j := e
        rcases eq_or_ne j i with rfl | hji
        · exact absurd e' hui
        · have := hfar j hji u hu
          rw [e', sub_self, abs_zero] at this
          linarith
    have hseg : JoinedIn S (⟨x, y⟩ : ℂ) ⟨x, h⟩ ∧ JoinedIn S (⟨x, h⟩ : ℂ) ⟨x', h⟩ := by
      refine ⟨JoinedIn.of_segment_subset fun u hu => ?_, JoinedIn.of_segment_subset fun u hu => ?_⟩
      · rw [segment_eq_image'] at hu
        obtain ⟨t, ht, rfl⟩ := hu
        have hu : (⟨x, y⟩ : ℂ) + t • ((⟨x, h⟩ : ℂ) - ⟨x, y⟩) = ⟨x, y + t * (h - y)⟩ := by
          apply Complex.ext <;> simp
        dsimp only
        rw [hu]
        exact hS' x _ hxi.le le_rfl (by nlinarith [ht.2, min_le_left y (1 / 4)])
          (by nlinarith [ht.1, min_le_left y (1 / 4)]) (Or.inl rfl) hne
      · rw [segment_eq_image'] at hu
        obtain ⟨t, ht, rfl⟩ := hu
        have hu : (⟨x, h⟩ : ℂ) + t • ((⟨x', h⟩ : ℂ) - ⟨x, h⟩) = ⟨x + t * (x' - x), h⟩ := by
          apply Complex.ext <;> simp
        dsimp only
        rw [hu]
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have e : x' = i - 1 / 4 := if_pos hlt
          have h1 : x + t * (x' - x) ≤ x := by nlinarith [ht.1]
          refine hS' _ h ?_ ?_ le_rfl (min_le_left _ _) (Or.inr rfl) (by linarith)
          · exact abs_le.2 ⟨by nlinarith [ht.2], by linarith⟩
          · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
            linarith
        · have e : x' = i + 1 / 4 := if_neg (not_lt.2 hlt.le)
          have h1 : x ≤ x + t * (x' - x) := by nlinarith [ht.1]
          refine hS' _ h ?_ ?_ le_rfl (min_le_left _ _) (Or.inr rfl) (by linarith)
          · exact abs_le.2 ⟨by linarith, by nlinarith [ht.2]⟩
          · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
            linarith
    obtain ⟨h1', h2'⟩ := abs_le.1 hx''.le
    exact ⟨x', h, by linarith, by linarith, fun j hj => by
      rcases eq_or_ne j i with rfl | hji
      exacts [hx''.ge, hfar j hji x' hx''.le], hseg.1.trans hseg.2⟩
  -- everything is joined to the lower part
  let p : ℂ := ⟨0, -(1 / 4)⟩
  have hp : p ∈ S := hB ⟨hball 0 _ (by norm_num) hg (by norm_num), le_refl (-(1 / 4) : ℝ)⟩
  have hlow : ∀ w ∈ closedBall (0 : ℂ) (g + 1) ∩ {z | z.im ≤ -(1 / 4)}, JoinedIn S p w :=
    fun w hw => JoinedIn.of_segment_subset ((((convex_closedBall 0 _).inter
      (convex_halfSpace_im_le _)).segment_subset
        ⟨hball 0 _ (by norm_num) hg (by norm_num), le_refl (-(1 / 4) : ℝ)⟩ hw).trans hB)
  have hfinish : ∀ x y : ℝ, (⟨x, y⟩ : ℂ) ∈ S → -(1 / 4) ≤ x → x ≤ g →
      ((∀ i < g, 1 / 4 ≤ |x - (i : ℕ)|) ∨ y ≤ 0) → JoinedIn S p ⟨x, y⟩ := fun x y hS h1 h2 h3 =>
    (hlow _ ⟨mem_closedBall_zero_iff.2 ((hdown x y hS h1 h2 h3).target_mem.1.1),
      show min y (-(1 / 4)) ≤ -(1 / 4) from min_le_right _ _⟩).trans (hdown x y hS h1 h2 h3).symm
  refine ⟨p, hp, fun {z} hz => ?_⟩
  have hzb : z ∈ closedBall (0 : ℂ) (g + 1) := mem_closedBall_zero_iff.2 hz.1.1
  rcases le_or_gt z.re (-(1 / 4)) with h1 | h1
  · exact (hlow ⟨-(1 / 4), -(1 / 4)⟩ ⟨hball _ _ le_rfl (by linarith) (by norm_num),
      le_refl (-(1 / 4) : ℝ)⟩).trans (JoinedIn.of_segment_subset
        ((((convex_closedBall 0 _).inter (convex_halfSpace_re_le _)).segment_subset
          ⟨hball _ _ le_rfl (by linarith) (by norm_num), le_refl (-(1 / 4) : ℝ)⟩
          ⟨hzb, h1⟩).trans hL))
  rcases le_or_gt ((g : ℝ) - 3 / 4) z.re with h2 | h2
  · have hq : (⟨max (-(1 / 4)) ((g : ℝ) - 3 / 4), -(1 / 4)⟩ : ℂ) ∈ closedBall (0 : ℂ) (g + 1) :=
      hball _ _ (le_max_left _ _) (max_le (by linarith) (by linarith)) (by norm_num)
    exact (hlow _ ⟨hq, le_refl (-(1 / 4) : ℝ)⟩).trans (JoinedIn.of_segment_subset
      ((((convex_closedBall 0 _).inter (convex_halfSpace_re_ge _)).segment_subset
        ⟨hq, (le_max_right _ _ : (g : ℝ) - 3 / 4 ≤ max (-(1 / 4)) _)⟩ ⟨hzb, h2⟩).trans hR))
  rcases le_or_gt z.im 0 with h3 | h3
  · exact hfinish z.re z.im hz h1.le (by linarith) (Or.inr h3)
  by_cases h4 : ∀ i < g, 1 / 4 ≤ |z.re - (i : ℕ)|
  · exact hfinish z.re z.im hz h1.le (by linarith) (Or.inl h4)
  push Not at h4
  obtain ⟨i, hi, hzi⟩ := h4
  obtain ⟨x', y', hx1, hx2, hx3, hj⟩ := hside z.re z.im hz h3 i hi hzi
  exact (hfinish x' y' hj.target_mem hx1 hx2 (Or.inl hx3)).trans hj.symm

/-- The boundary circles of the real meridian discs and of the vertical ones are disjoint systems
with connected complement. -/
theorem exists_disjoint_discSystems (g : ℕ) :
    ∃ φ ψ : Fin g → closedBall (0 : ℂ) 1 → ℂ × ℝ,
      (∀ i, Continuous (φ i) ∧ Injective (φ i) ∧ (∀ z, φ i z ∈ handlebody g) ∧
        ∀ z, φ i z ∈ frontier (handlebody g) ↔ ‖(z : ℂ)‖ = 1) ∧
      (∀ i, Continuous (ψ i) ∧ Injective (ψ i) ∧ (∀ z, ψ i z ∈ handlebody g) ∧
        ∀ z, ψ i z ∈ frontier (handlebody g) ↔ ‖(z : ℂ)‖ = 1) ∧
      (Pairwise fun i j => Disjoint (range (φ i)) (range (φ j))) ∧
      (Pairwise fun i j => Disjoint (range (ψ i)) (range (ψ j))) ∧
      (∀ i j, Disjoint (range (φ i)) (range (ψ j))) ∧
      IsConnected (frontier (handlebody g) \ ⋃ i, range (φ i)) ∧
      IsConnected (frontier (handlebody g) \ ⋃ i, range (ψ i)) := by
  choose φ hc hi hH hF hr using fun i : Fin g => exists_meridianDisc i.2
  choose ψ hc' hi' hH' hF' hr' using fun i : Fin g => exists_verticalDisc i.2
  have hfsub : frontier (handlebody g) ⊆ handlebody g := (isClosed_handlebody g).frontier_subset
  refine ⟨φ, ψ, fun i => ⟨hc i, hi i, hH i, hF i⟩, fun i => ⟨hc' i, hi' i, hH' i, hF' i⟩,
    fun i j hij => ?_, fun i j hij => ?_, fun i j => ?_, ?_, ?_⟩
  · show Disjoint _ _
    rw [hr, hr, disjoint_left]
    rintro x ⟨-, h1, h2, -⟩ ⟨-, h3, h4, -⟩
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ j) with h | h
    · linarith [arcEnd_lt h j.2]
    · linarith [arcEnd_lt h i.2]
  · show Disjoint _ _
    rw [hr', hr', disjoint_left]
    rintro x ⟨h1, -, -⟩ ⟨h2, -, -⟩
    exact hij (Fin.ext (Nat.cast_injective (h1.symm.trans h2)))
  · rw [hr, hr', disjoint_left]
    rintro x ⟨h1, -, -, -⟩ ⟨-, h2, -⟩
    linarith [h2.1]
  · rcases Nat.eq_zero_or_pos g with rfl | hg
    · simpa using isConnected_frontier_handlebody 0
    · refine Eq.subst (motive := IsConnected) ?_ (isConnected_frontier_handlebody_slit hg)
      ext x
      simp only [mem_ofPred_eq, mem_sdiff, mem_iUnion, hr, not_exists]
      refine and_congr_right fun hx => ⟨fun h i hi => ?_, fun h h0 => ?_⟩
      · obtain ⟨h0, h1, -, -⟩ := hi
        linarith [h h0, (Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))]
      · by_contra hpos
        rw [not_le] at hpos
        obtain ⟨k, hk, -, h1, h2⟩ := (exists_realArc_iff hg (hfsub hx).1).2 ⟨h0, hpos⟩
        exact h ⟨k, hk⟩ ⟨h0, h1, h2, (hfsub hx).2⟩
  · refine Eq.subst (motive := IsConnected) ?_
      (isConnected_frontier_handlebody_inter (P := fun z => ∀ i < g, z.re = (i : ℕ) → z.im ≤ 0)
        isPathConnected_discWithHoles_vertical.isConnected.isPreconnected
        (neg_mem_frontier_discWithHoles g) fun i _ e => by simp at e ⊢)
    ext x
    simp only [mem_ofPred_eq, mem_sdiff, mem_iUnion, hr', not_exists]
    refine and_congr_right fun hx => ⟨fun h i hi => ?_, fun h i hi e => ?_⟩
    · obtain ⟨h1, h2, -⟩ := hi
      linarith [h i i.2 h1, h2.1]
    · by_contra hpos
      rw [not_le] at hpos
      have hz := (hfsub hx).1
      have h4 := hz.2 i hi
      have hnorm := hz.1
      rw [norm_eq_sqrt_sq_add_sq, sub_re, sub_im, natCast_re, natCast_im, e, sub_self, sub_zero,
        zero_pow two_ne_zero, zero_add, Real.sqrt_sq hpos.le] at h4
      rw [norm_eq_sqrt_sq_add_sq, Real.sqrt_le_iff, e] at hnorm
      exact h ⟨i, hi⟩ ⟨e, ⟨h4, Real.le_sqrt_of_sq_le (by linarith [hnorm.2])⟩, (hfsub hx).2⟩

end HandleCalculus

end
