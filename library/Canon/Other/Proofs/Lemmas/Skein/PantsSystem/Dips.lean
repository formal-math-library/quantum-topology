import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.Dip

/-!
# Bays and duals of cuts in the standard planar region

A bay hangs from the upper rim round one hole and passes below it. A dual of a cut comes down from
the segment of the upper rim before the item left of the cut, passes below both neighbouring items
and below their bays, and goes up again past the item right of the cut; at the two ends of the row
it ends in the outermost hole.

## Main definitions

* `Canon.StandardSurface.bay`: the bay round a hole.

## Main results

* `Canon.StandardSurface.exists_bay`: the bay is an arc crossing the lower section of its hole once.
* `Canon.StandardSurface.exists_cutDual`: an arc dual to a cut.
-/

noncomputable section

open Set
open scoped ContDiff Topology

namespace Canon.StandardSurface

open HandlebodyProfile

variable {g p : ℕ}

/-- The height of the bay round a hole. -/
def bayHeight (g i : ℕ) : ℝ → ℝ :=
  dip g (1 / 2) (1 / 100) (1 / 100) (3 * ((i : ℝ) + 1) - 13 / 10) (3 * ((i : ℝ) + 1) + 13 / 10)

/-- The bay round a hole. -/
def bay (g i : ℕ) : Set (ℝ × ℝ) :=
  graphArc g (bayHeight g i) (3 * ((i : ℝ) + 1) - 13 / 10) (3 * ((i : ℝ) + 1) + 13 / 10)

/-- The bay lies in a strip about the centre. -/
theorem abs_sub_lt_of_mem_bay {i : ℕ} {q : ℝ × ℝ} (hq : q ∈ bay g i) :
    |q.1 - 3 * ((i : ℝ) + 1)| < 13 / 10 := by
  obtain ⟨⟨h₁, h₂⟩, -⟩ := hq
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The rim is at least twelve fifths over the holes and a little beyond. -/
theorem twelve_fifths_le_rim (hg : 1 ≤ g) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3 * (g : ℝ) + 13 / 10) :
    12 / 5 ≤ rim g x := by
  have : (1 : ℝ) ≤ g := by exact_mod_cast hg
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- A graph far enough below the axis passes a hole outside it. -/
theorem graphFactor_some_pos {f : ℝ → ℝ} {i : Fin g} {x : ℝ}
    (h : 1 < |x - 3 * (((i : ℕ) : ℝ) + 1)| ∨ f x < -1) : 0 < graphFactor g f (some i) x := by
  rw [graphFactor_some]
  rcases h with h | h
  · nlinarith [sq_abs (x - 3 * (((i : ℕ) : ℝ) + 1)), sq_nonneg (f x)]
  · nlinarith [sq_nonneg (x - 3 * (((i : ℕ) : ℝ) + 1))]

/-- Centres of holes are three apart. -/
theorem three_le_abs_centre_sub {i j : ℕ} (h : i ≠ j) :
    3 ≤ |3 * ((i : ℝ) + 1) - 3 * ((j : ℝ) + 1)| := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact le_abs.2 (.inr (by linarith))
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    exact le_abs.2 (.inl (by linarith))

/-- A graph between the rims is positive for the factor of the rim. -/
theorem graphFactor_none_pos {f : ℝ → ℝ} {x : ℝ} (hx : |x| ≤ 3 * (g : ℝ) + 2)
    (h₁ : -rim g x < f x) (h₂ : f x < rim g x) : 0 < graphFactor g f none x := by
  have hr : rim g x ^ 2 = (3 * (g : ℝ) + 2) ^ 2 - x ^ 2 :=
    Real.sq_sqrt (sub_nonneg.2 (sq_le_sq' (neg_le_of_abs_le hx) (le_of_abs_le hx)))
  simp [graphFactor, factor]
  nlinarith [mul_pos (show 0 < rim g x - f x by linarith) (show 0 < rim g x + f x by linarith)]

/-- The poles of a dip away from them. -/
theorem dip_le {c A B l r L R : ℝ} (hA : 0 < A) (hB : 0 < B) {x : ℝ} (hl : l < L) (hr : R < r)
    (hx : x ∈ Icc L R) : dip g c A B l r x ≤ A / (L - l) + B / (r - R) - c * rim g x := by
  have h₁ : A / (x - l) ≤ A / (L - l) :=
    div_le_div_of_nonneg_left hA.le (by linarith) (by linarith [hx.1])
  have h₂ : B / (r - x) ≤ B / (r - R) :=
    div_le_div_of_nonneg_left hB.le (by linarith) (by linarith [hx.2])
  simp only [dip]
  linarith

/-- The bay is an arc from the upper rim before the centre to the upper rim after it, below the
centre where it is over it, and crosses the section below the hole once, transversely. -/
theorem exists_bay {i : ℕ} (hi : i < g) :
    ∃ O e e', IsSectionArc g (fun q => q.2 - bayHeight g i q.1) O (bay g i) e e' ∧
      (∀ q ∈ bay g i, ∀ l : ℕ, l < g → q.1 = 3 * ((l : ℝ) + 1) → q.2 < 0) ∧
      (factor g none !₂[e.1, e.2, 0] = 0 ∧ 0 < e.2 ∧ e.1 < 3 * ((i : ℝ) + 1)) ∧
      (factor g none !₂[e'.1, e'.2, 0] = 0 ∧ 0 < e'.2 ∧ 3 * ((i : ℝ) + 1) < e'.1) ∧
      ∃ q, 0 < planeProfile g q ∧ bay g i ∩ holeSection g i false = {q} ∧
        ∀ v, fderiv ℝ (fun w : ℝ × ℝ => w.2 - bayHeight g i w.1) q v = 0 →
          fderiv ℝ (fun w : ℝ × ℝ => w.1 - 3 * ((i : ℝ) + 1)) q v = 0 → v = 0 := by
  set a := 3 * ((i : ℝ) + 1) with ha
  have hg : 1 ≤ g := by omega
  have hig : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  have hl : -(3 * (g : ℝ) + 2) ≤ a - 13 / 10 := by linarith
  have hr : a + 13 / 10 ≤ 3 * (g : ℝ) + 2 := by linarith
  set f := bayHeight g i with hf
  have hlow : ∀ x ∈ Icc (a - 1) (a + 1), f x < -1 ∧ f x < rim g x ∧ -rim g x < f x := by
    intro x hx
    have h := dip_le (g := g) (c := 1 / 2) (A := 1 / 100) (B := 1 / 100) (l := a - 13 / 10)
      (r := a + 13 / 10) (by norm_num) (by norm_num) (by linarith) (by linarith) hx
    have hrim := twelve_fifths_le_rim hg (x := x) (by linarith [hx.1]) (by linarith [hx.2])
    simp only [hf, bayHeight, ← ha]
    norm_num at h ⊢
    refine ⟨by linarith, by linarith, ?_⟩
    have := rim_add_dip_pos (g := g) (c := 1 / 2) (A := 1 / 100) (B := 1 / 100) (l := a - 13 / 10)
      (r := a + 13 / 10) (by norm_num) (by norm_num) (by norm_num)
      (x := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    norm_num at this
    linarith
  obtain ⟨x₀, hx₀, he₀, hz₀, hd₀, hout₀, hin₀⟩ := exists_left_rim (g := g) (c := 1 / 2)
    (A := 1 / 100) (B := 1 / 100) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) hl hr
    (m := a - 1) ⟨by linarith, by linarith⟩ (hlow (a - 1) ⟨le_rfl, by linarith⟩).2.1
  obtain ⟨x₁, hx₁, he₁, hz₁, hd₁, hout₁, hin₁⟩ := exists_right_rim (g := g) (c := 1 / 2)
    (A := 1 / 100) (B := 1 / 100) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) hl hr
    (m := a + 1) ⟨by linarith, by linarith⟩ (hlow (a + 1) ⟨by linarith, le_rfl⟩).2.1
  have hhole : ∀ x ∈ Ioo (a - 13 / 10) (a + 13 / 10), ∀ j : Fin g,
      0 < graphFactor g f (some j) x := by
    intro x hx j
    refine graphFactor_some_pos ?_
    by_cases hj : (j : ℕ) = i
    · by_cases h : x ∈ Icc (a - 1) (a + 1)
      · exact .inr (hlow x h).1
      · refine .inl (lt_abs.2 ?_)
        rw [hj, ← ha]
        rcases not_and_or.1 h with h | h
        · exact .inr (by linarith [not_le.1 h])
        · exact .inl (by linarith [not_le.1 h])
    · refine .inl (lt_abs.2 ?_)
      have := three_le_abs_centre_sub hj
      rcases le_abs.1 this with h | h
      · exact .inr (by linarith [hx.2])
      · exact .inl (by linarith [hx.1])
  have hin : ∀ x ∈ Ioo x₀ x₁, ∀ k, 0 < graphFactor g f k x := by
    rintro x hx (_ | j)
    · rcases le_or_gt x (a - 1) with h | h
      · exact hin₀ x ⟨hx.1, h⟩
      rcases le_or_gt (a + 1) x with h' | h'
      · exact hin₁ x ⟨h', hx.2⟩
      obtain ⟨-, h₂, h₃⟩ := hlow x ⟨h.le, h'.le⟩
      exact graphFactor_none_pos (abs_le.2 ⟨by linarith, by linarith⟩) h₃ h₂
    · exact hhole x ⟨hx₀.1.trans hx.1, hx.2.trans hx₁.2⟩ j
  obtain ⟨hS, -⟩ := isSectionArc_graphArc (f := f) (contDiffOn_dip hl hr) hx₀.1
    (by linarith [hx₀.2, hx₁.1]) hx₁.2 (fun x hx hn => (not_and_or.1 hn).elim
      (fun h => ⟨none, hout₀ x ⟨hx.1, not_le.1 h⟩⟩) fun h => ⟨none, hout₁ x ⟨not_le.1 h, hx.2⟩⟩)
    hin hz₀ hd₀ hz₁ hd₁
  have hrim : ∀ x ∈ Ioo (a - 13 / 10) (a + 13 / 10), 0 < rim g x := fun x hx =>
    rim_pos (by linarith [hx.1]) (by linarith [hx.2])
  have hmem : ∀ q ∈ bay g i, ∀ l : ℕ, l < g → q.1 = 3 * ((l : ℝ) + 1) → l = i ∧ q.2 < 0 := by
    intro q hq l _ he
    have hs := abs_lt.1 (abs_sub_lt_of_mem_bay hq)
    have hli : l = i := by
      by_contra hne
      rcases le_abs.1 (three_le_abs_centre_sub hne) with h | h <;> linarith
    subst hli
    refine ⟨rfl, ?_⟩
    rw [hq.2.2, he]
    linarith [(hlow a ⟨by linarith, by linarith⟩).1]
  refine ⟨{q | q.1 ∈ Ioo (a - 13 / 10) (a + 13 / 10)}, (x₀, f x₀), (x₁, f x₁), hS,
    fun q hq l hl he => (hmem q hq l hl he).2, ⟨hz₀, ?_, by linarith [hx₀.2]⟩,
    ⟨hz₁, ?_, by linarith [hx₁.1]⟩, (a, f a), profile_pos_iff.2
      (hin a ⟨by linarith [hx₀.2], by linarith [hx₁.1]⟩), ?_, fun v hv hv' => ?_⟩
  · show 0 < f x₀
    rw [show f x₀ = rim g x₀ from he₀]
    exact hrim x₀ ⟨hx₀.1, by linarith [hx₀.2]⟩
  · show 0 < f x₁
    rw [show f x₁ = rim g x₁ from he₁]
    exact hrim x₁ ⟨by linarith [hx₁.1], hx₁.2⟩
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ?_)
    · rintro q ⟨hq, hh⟩
      exact mem_singleton_iff.2 (Prod.ext hh.1 (by rw [hq.2.2, hh.1]))
    · have hr' := fun k => (hin a ⟨by linarith [hx₀.2], by linarith [hx₁.1]⟩ k).le
      refine ⟨⟨⟨by linarith, by linarith⟩, hr', rfl⟩, rfl, hr', ?_⟩
      simp [sign]
      linarith [(hlow a ⟨by linarith, by linarith⟩).1]
  · refine graph_vertical (((contDiffOn_dip hl hr).differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)) v hv ?_
    simpa [((hasFDerivAt_fst (𝕜 := ℝ) (p := (a, f a))).sub_const a).fderiv] using hv'

/-- The count of items left of an abscissa from their places. -/
theorem itemsBelow_eq {x : ℝ} {m : ℕ} (hm : m ≤ g + p)
    (hh : ∀ i : Fin g, 3 * (((i : ℕ) : ℝ) + 1) < x ↔ (i : ℕ) < m)
    (hp : ∀ j : Fin p, markAbscissa g p j < x ↔ g + (j : ℕ) < m) : itemsBelow g p x = m := by
  rw [itemsBelow, leftCount, Finset.filter_congr fun i _ => hh i, Fin.card_filter_val_lt,
    countBelow, Finset.filter_congr fun j _ =>
      (hp j).trans (show g + (j : ℕ) < m ↔ (j : ℕ) < m - g by omega), Fin.card_filter_val_lt]
  omega

/-- The cuts past the holes are an odd number of steps past the last. -/
theorem cutAbscissa_mark {j : ℕ} :
    cutAbscissa g p (g + j + 1) =
      3 * (g : ℝ) + 3 / 2 + (2 * (j : ℝ) + 3) * (1 / (4 * ((p : ℝ) + 1))) := by
  rw [cutAbscissa, if_neg (by omega), show g + j + 1 - g = j + 1 by omega]
  push_cast
  ring

/-- The chosen points are an even number of steps past the last hole. -/
theorem markAbscissa_step (j : Fin p) :
    markAbscissa g p j =
      3 * (g : ℝ) + 3 / 2 + (2 * ((j : ℕ) : ℝ) + 2) * (1 / (4 * ((p : ℝ) + 1))) := by
  rw [markAbscissa]
  field_simp
  ring

/-- The first cut past the holes is no further than the first step. -/
theorem cutAbscissa_add_le (j : ℕ) :
    cutAbscissa g p (g + j) ≤
      3 * (g : ℝ) + 3 / 2 + (2 * (j : ℝ) + 1) * (1 / (4 * ((p : ℝ) + 1))) := by
  rcases j with _ | j
  · rw [add_zero, cutAbscissa, if_pos le_rfl]
    linarith [show (0 : ℝ) < 1 / (4 * ((p : ℝ) + 1)) by positivity,
      show ((0 : ℕ) : ℝ) = 0 from Nat.cast_zero]
  · rw [← add_assoc, cutAbscissa_mark]
    push_cast
    linarith

/-- The wall, the pole, the start of the domain and the near end of the low part of the dual of a
cut on the left. -/
theorem exists_dualLeft {k : ℕ} (hk : 1 ≤ k) (hkn : k < g + p) (hk1 : k = 1 → 0 < g) :
    ∃ l A lo L : ℝ, 0 < A ∧ 0 ≤ l ∧ l ≤ lo ∧ lo < L ∧ L < cutAbscissa g p k ∧
      cutAbscissa g p (k - 1) ≤ lo ∧ A / (L - l) ≤ 1 / (10 * ((p : ℝ) + 1)) ∧
      (∀ x ∈ Ioc lo L, ∀ i : ℕ, i < g → (k = 1 → i ≠ 0) →
        13 / 10 ≤ |x - 3 * ((i : ℝ) + 1)|) ∧
      if k = 1 then lo = 3 ∧ L = 4 ∧ l < 3 ∧ A / (3 - l) = 3 / 4 * rim g 3 - 1 / 2
      else lo = l ∧ ∀ x ∈ Ioo lo L,
        itemsBelow g p x = k - 1 ∧ ∀ j : Fin p, x ≠ markAbscissa g p j := by
  have hp : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  rcases eq_or_ne k 1 with rfl | h1
  · have hg : (1 : ℝ) ≤ g := by exact_mod_cast hk1 rfl
    let δ : ℝ := 1 / (100 * ((g : ℝ) + 1) * ((p : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ p + 1 by simp)
        (show (0 : ℝ) ≤ 100 * ((g : ℝ) + 1) by positivity)]
    have hrim : rim g 3 ≤ 3 * (g : ℝ) + 2 :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have hrim' : 12 / 5 ≤ rim g 3 := twelve_fifths_le_rim (hk1 rfl) (by norm_num) (by linarith)
    refine ⟨3 - δ, δ * (3 / 4 * rim g 3 - 1 / 2), 3, 4, by nlinarith, by linarith, by linarith,
      by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cutAbscissa, if_pos (by omega)]; norm_num
    · rw [cutAbscissa, if_pos (by omega)]; norm_num
    · refine (div_le_self (by nlinarith) (by linarith)).trans ?_
      calc δ * (3 / 4 * rim g 3 - 1 / 2) ≤ δ * (10 * ((g : ℝ) + 1)) := by gcongr; linarith
        _ = _ := by simp only [δ]; field_simp; ring
    · intro x hx i _ hi
      have : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (hi rfl)
      exact le_abs.2 (.inr (by linarith [hx.2]))
    · rw [if_pos rfl]
      refine ⟨rfl, rfl, by linarith, ?_⟩
      rw [sub_sub_cancel, mul_comm, mul_div_assoc, div_self hδ.ne', mul_one]
  simp only [if_neg h1]
  rcases le_or_gt k g with hkg | hkg
  · have hkg' : (k : ℝ) ≤ g := by exact_mod_cast hkg
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    refine ⟨3 * k - 7 / 5, 1 / (100 * ((p : ℝ) + 1) ^ 2), 3 * k - 7 / 5, 3 * k - 13 / 10,
      by positivity, by linarith, le_rfl, by linarith, ?_, ?_, ?_, ?_, rfl, fun x hx => ?_⟩
    · rw [cutAbscissa, if_pos hkg]; linarith
    · rw [cutAbscissa, if_pos (by omega), Nat.cast_sub hk]; push_cast; linarith
    · rw [show 3 * (k : ℝ) - 13 / 10 - (3 * k - 7 / 5) = 1 / 10 by ring, div_le_iff₀ (by norm_num),
        div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (p : ℝ)]
    · intro x hx i _ _
      rcases Nat.lt_or_ge i (k - 1) with h | h
      · have : (i : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : i + 2 ≤ k)
        exact le_abs.2 (.inl (by linarith [hx.1]))
      · have : (k : ℝ) ≤ i + 1 := by exact_mod_cast (by omega : k ≤ i + 1)
        exact le_abs.2 (.inr (by linarith [hx.2]))
    · refine ⟨itemsBelow_eq (by omega) (fun i => ⟨fun h => ?_, fun h => ?_⟩) (fun j =>
        iff_of_false (by linarith [(markAbscissa_mem (g := g) j).1, hx.2]) (by omega)),
        fun j => (ne_of_lt (by linarith [(markAbscissa_mem (g := g) j).1, hx.2]))⟩
      · by_contra hc
        have : (k : ℝ) ≤ (i : ℕ) + 1 := by exact_mod_cast (by omega : k ≤ (i : ℕ) + 1)
        linarith [hx.2]
      · have : ((i : ℕ) : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : (i : ℕ) + 2 ≤ k)
        linarith [hx.1]
  · obtain ⟨j, rfl⟩ : ∃ j, k = g + j + 1 := ⟨k - g - 1, by omega⟩
    have hjp : j < p := by omega
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / (4 * ((p : ℝ) + 1)) := ⟨_, rfl⟩
    have he0 : 0 < e := by rw [he]; positivity
    have hg0 : (0 : ℝ) ≤ g := g.cast_nonneg
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have hje : 0 ≤ (j : ℝ) * e := by positivity
    refine ⟨3 * (g : ℝ) + 3 / 2 + (2 * (j : ℝ) + 3 / 2) * e, 1 / (100 * ((p : ℝ) + 1) ^ 2),
      3 * (g : ℝ) + 3 / 2 + (2 * (j : ℝ) + 3 / 2) * e, 3 * (g : ℝ) + 3 / 2 + (2 * (j : ℝ) + 2) * e,
      by positivity, by positivity, le_rfl, by linarith, ?_, ?_, ?_, ?_, rfl, fun x hx => ?_⟩
    · rw [cutAbscissa_mark, ← he]; linarith
    · rw [add_tsub_cancel_right]
      exact (cutAbscissa_add_le j).trans (by rw [← he]; linarith)
    · have hd : ∀ b : ℝ, b + (2 * (j : ℝ) + 2) * e - (b + (2 * (j : ℝ) + 3 / 2) * e) =
          1 / (8 * ((p : ℝ) + 1)) := fun b => by rw [he]; field_simp; ring
      rw [hd, div_div_div_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · intro x hx i hi _
      have : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
      exact le_abs.2 (.inl (by linarith [hx.1]))
    · have hstep : ∀ i : Fin p, (i : ℕ) < j → markAbscissa g p i < x := fun i h => by
        rw [markAbscissa_step, ← he]
        have : ((i : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast h
        nlinarith [hx.1]
      have hstep' : ∀ i : Fin p, j ≤ (i : ℕ) → x < markAbscissa g p i := fun i h => by
        rw [markAbscissa_step, ← he]
        have : (j : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
        nlinarith [hx.2]
      refine ⟨itemsBelow_eq (by omega) (fun i => iff_of_true ?_ (by omega)) fun i => ?_,
        fun i => (lt_or_ge (i : ℕ) j).elim (fun h => (hstep i h).ne') fun h => (hstep' i h).ne⟩
      · have : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
        linarith [hx.1]
      · rcases lt_or_ge (i : ℕ) j with h | h
        · exact iff_of_true (hstep i h) (by omega)
        · exact iff_of_false (hstep' i h).le.not_gt (by omega)

/-- The wall, the pole, the end of the domain and the near end of the low part of the dual of a
cut on the right. -/
theorem exists_dualRight {k : ℕ} (hk : 1 ≤ k) (hkn : k < g + p) (hend : k + 1 = g + p → p = 0) :
    ∃ r B hi R : ℝ, 0 < B ∧ r ≤ 3 * (g : ℝ) + 2 ∧ hi ≤ r ∧ R < hi ∧ cutAbscissa g p k < R ∧
      hi ≤ cutAbscissa g p (k + 1) ∧ B / (r - R) ≤ 1 / (10 * ((p : ℝ) + 1)) ∧
      (∀ x ∈ Ico R hi, ∀ i : ℕ, i < g → (k + 1 = g + p → i ≠ k) →
        13 / 10 ≤ |x - 3 * ((i : ℝ) + 1)|) ∧
      if k + 1 = g + p then hi = 3 * (g : ℝ) ∧ R = 3 * (g : ℝ) - 1 ∧ 3 * (g : ℝ) < r ∧
        B / (r - 3 * (g : ℝ)) = 3 / 4 * rim g (3 * g) - 1 / 2
      else hi = r ∧ ∀ x ∈ Ioo R hi,
        itemsBelow g p x = k + 1 ∧ ∀ j : Fin p, x ≠ markAbscissa g p j := by
  have hp : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  rcases eq_or_ne (k + 1) (g + p) with h1 | h1
  · obtain rfl := hend h1
    have hgk : (g : ℝ) = k + 1 := by exact_mod_cast (by omega : g = k + 1)
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    let δ : ℝ := 1 / (100 * ((g : ℝ) + 1) * (((0 : ℕ) : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := div_le_one_of_le₀ (by push_cast; linarith) (by positivity)
    have hrim : rim g (3 * g) ≤ 3 * (g : ℝ) + 2 :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have hrim' : 12 / 5 ≤ rim g (3 * (g : ℝ)) :=
      twelve_fifths_le_rim (by omega) (by positivity) (by linarith)
    refine ⟨3 * (g : ℝ) + δ, δ * (3 / 4 * rim g (3 * g) - 1 / 2), 3 * g, 3 * (g : ℝ) - 1,
      by nlinarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cutAbscissa, if_pos (by omega)]; linarith
    · rw [h1, add_zero, cutAbscissa, if_pos le_rfl]; linarith
    · refine (div_le_self (by nlinarith) (by linarith)).trans ?_
      calc δ * (3 / 4 * rim g (3 * g) - 1 / 2) ≤ δ * (10 * ((g : ℝ) + 1)) := by gcongr; linarith
        _ = _ := by simp only [δ]; field_simp; ring
    · intro x hx i hi hik
      have : (i : ℝ) + 2 ≤ g := by
        exact_mod_cast (by have := hik h1; omega : i + 2 ≤ g)
      exact le_abs.2 (.inl (by linarith [hx.1]))
    · rw [if_pos h1]
      refine ⟨rfl, rfl, by linarith, ?_⟩
      rw [add_sub_cancel_left, mul_comm, mul_div_assoc, div_self hδ.ne', mul_one]
  simp only [if_neg h1]
  rcases lt_or_ge k g with hkg | hkg
  · have hkg' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hkg
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    refine ⟨3 * ((k : ℝ) + 1) + 7 / 5, 1 / (100 * ((p : ℝ) + 1) ^ 2), 3 * ((k : ℝ) + 1) + 7 / 5,
      3 * ((k : ℝ) + 1) + 13 / 10, by positivity, by linarith, le_rfl, by linarith, ?_, ?_, ?_, ?_,
      rfl, fun x hx => ?_⟩
    · rw [cutAbscissa, if_pos hkg.le]; linarith
    · rw [cutAbscissa, if_pos (by omega)]; push_cast; linarith
    · rw [show 3 * ((k : ℝ) + 1) + 7 / 5 - (3 * (k + 1) + 13 / 10) = 1 / 10 by ring,
        div_le_iff₀ (by norm_num), div_mul_div_comm, one_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (p : ℝ)]
    · intro x hx i _ _
      rcases Nat.lt_or_ge k i with h | h
      · have : (k : ℝ) + 1 ≤ i := by exact_mod_cast h
        exact le_abs.2 (.inr (by linarith [hx.2]))
      · have : (i : ℝ) ≤ k := by exact_mod_cast h
        exact le_abs.2 (.inl (by linarith [hx.1]))
    · refine ⟨itemsBelow_eq (by omega) (fun i => ⟨fun h => ?_, fun h => ?_⟩) (fun j =>
        iff_of_false (by linarith [(markAbscissa_mem (g := g) j).1, hx.2]) (by omega)),
        fun j => (ne_of_lt (by linarith [(markAbscissa_mem (g := g) j).1, hx.2]))⟩
      · by_contra hc
        have : (k : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast (by omega : k + 1 ≤ (i : ℕ))
        linarith [hx.2]
      · have : ((i : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 h
        linarith [hx.1]
  · obtain ⟨j, rfl⟩ : ∃ j, k = g + j := ⟨k - g, by omega⟩
    have hjp : j + 1 < p := by
      by_contra hc
      have := hend (by omega)
      omega
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / (4 * ((p : ℝ) + 1)) := ⟨_, rfl⟩
    have he0 : 0 < e := by rw [he]; positivity
    have hje : 0 ≤ (j : ℝ) * e := by positivity
    have htop : (2 * (j : ℝ) + 5 / 2) * e ≤ 1 / 2 := by
      have : (j : ℝ) + 2 ≤ p := by exact_mod_cast hjp
      rw [he, mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    refine ⟨3 * (g : ℝ) + 3 / 2 + (2 * (j : ℝ) + 5 / 2) * e, 1 / (100 * ((p : ℝ) + 1) ^ 2),
      3 * (g : ℝ) + 3 / 2 + (2 * (j : ℝ) + 5 / 2) * e, 3 * (g : ℝ) + 3 / 2 + (2 * (j : ℝ) + 2) * e,
      by positivity, by linarith, le_rfl, by linarith, ?_, ?_, ?_, ?_, rfl, fun x hx => ?_⟩
    · exact (cutAbscissa_add_le j).trans_lt (by rw [← he]; linarith)
    · rw [cutAbscissa_mark, ← he]; linarith
    · have hd : ∀ b : ℝ, b + (2 * (j : ℝ) + 5 / 2) * e - (b + (2 * (j : ℝ) + 2) * e) =
          1 / (8 * ((p : ℝ) + 1)) := fun b => by rw [he]; field_simp; ring
      rw [hd, div_div_div_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · intro x hx i hi _
      have : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
      exact le_abs.2 (.inl (by linarith [hx.1]))
    · have hstep : ∀ i : Fin p, (i : ℕ) ≤ j → markAbscissa g p i < x := fun i h => by
        rw [markAbscissa_step, ← he]
        have : ((i : ℕ) : ℝ) ≤ j := by exact_mod_cast h
        nlinarith [hx.1]
      have hstep' : ∀ i : Fin p, j < (i : ℕ) → x < markAbscissa g p i := fun i h => by
        rw [markAbscissa_step, ← he]
        have : (j : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
        nlinarith [hx.2]
      refine ⟨itemsBelow_eq (by omega) (fun i => iff_of_true ?_ (by omega)) fun i => ?_,
        fun i => (le_or_gt (i : ℕ) j).elim (fun h => (hstep i h).ne') fun h => (hstep' i h).ne⟩
      · have : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
        linarith [hx.1]
      · rcases le_or_gt (i : ℕ) j with h | h
        · exact iff_of_true (hstep i h) (by omega)
        · exact iff_of_false (hstep' i h).le.not_gt (by omega)

/-- The dual of the cut with number `k`: an arc below the centres where it is over them, missing
the other cuts, the upper sections over centres and the bays, and crossing the cut once,
transversely. It ends on the rim with one item fewer and one more to the left, or in the outermost
holes. -/
theorem exists_cutDual {k : ℕ} (hk : 1 ≤ k) (hkn : k < g + p) (hk1 : k = 1 → 0 < g)
    (hend : k + 1 = g + p → p = 0) :
    ∃ h O S e e', IsSectionArc g h O S e e' ∧
      (∀ q ∈ S, ∀ l : ℕ, l < g → q.1 = 3 * ((l : ℝ) + 1) → q.2 < 0) ∧
      (∀ l : ℕ, l ≠ k → Disjoint (cutSection g p l) S) ∧
      (∀ l : ℕ, l < g → Disjoint (holeSection g l true) S) ∧
      (∀ i : ℕ, i < g → 1 ≤ i → i + 1 < g + p → Disjoint (bay g i) S) ∧
      (∀ q, q = e ∨ q = e' → ∀ j : Fin p, q.1 ≠ markAbscissa g p j) ∧
      (∃ q, 0 < planeProfile g q ∧ cutSection g p k ∩ S = {q} ∧
        ∀ v, fderiv ℝ (fun w : ℝ × ℝ => w.1 - cutAbscissa g p k) q v = 0 →
          fderiv ℝ h q v = 0 → v = 0) ∧
      (if k = 1 then ∃ l : Fin g, (l : ℕ) = 0 ∧ factor g (some l) !₂[e.1, e.2, 0] = 0
        else factor g none !₂[e.1, e.2, 0] = 0 ∧ 0 < e.2 ∧ itemsBelow g p e.1 = k - 1) ∧
      if k + 1 = g + p then ∃ l : Fin g, (l : ℕ) = k ∧ factor g (some l) !₂[e'.1, e'.2, 0] = 0
        else factor g none !₂[e'.1, e'.2, 0] = 0 ∧ 0 < e'.2 ∧ itemsBelow g p e'.1 = k + 1 := by
  obtain ⟨l, A, lo, L, hA, hl0, hllo, hloL, hLc, hclo, hAL, hfarL, hsideL⟩ :=
    exists_dualLeft hk hkn hk1
  obtain ⟨r, B, hi, R, hB, hrM, hhir, hRhi, hcR, hhic, hBR, hfarR, hsideR⟩ :=
    exists_dualRight hk hkn hend
  set c := cutAbscissa g p k
  have hlL : l < L := hllo.trans_lt hloL
  have hRr : R < r := hRhi.trans_le hhir
  have hl : -(3 * (g : ℝ) + 2) ≤ l := by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
  have hsub : Ioo lo hi ⊆ Ioo l r := fun x hx => ⟨hllo.trans_lt hx.1, hx.2.trans_le hhir⟩
  set f := dip g (3 / 4) A B l r with hf
  set ε : ℝ := 1 / (10 * ((p : ℝ) + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 10 := by
    rw [hε]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    linarith [(p.cast_nonneg : (0 : ℝ) ≤ p)]
  have hRtop : R ≤ 3 * (g : ℝ) + 2 - 1 / (4 * ((p : ℝ) + 1)) := by
    refine (hRhi.le.trans hhic).trans ?_
    rcases le_or_gt (k + 1) g with h | h
    · rw [cutAbscissa, if_pos h]
      have : ((k + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast h
      have : 1 / (4 * ((p : ℝ) + 1)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [(p.cast_nonneg : (0 : ℝ) ≤ p)])
      linarith
    · obtain ⟨j, hj, hjp⟩ : ∃ j, k + 1 = g + j ∧ j ≤ p := ⟨k + 1 - g, by omega, by omega⟩
      rw [hj]
      refine (cutAbscissa_add_le j).trans ?_
      have : (j : ℝ) ≤ p := by exact_mod_cast hjp
      field_simp
      nlinarith
  have hf2 : ∀ x ∈ Icc L R, f x ≤ 2 * ε - 3 / 4 * rim g x := fun x hx =>
    (dip_le (g := g) hA hB hlL hRr hx).trans (by linarith)
  have hIlr : ∀ x ∈ Icc L R, x ∈ Ioo l r := fun x hx =>
    ⟨hlL.trans_le hx.1, hx.2.trans_lt hRr⟩
  have hbelow : ∀ x ∈ Icc L R, f x < rim g x := fun x hx => by
    have hrx : 2 * ε < 7 / 4 * rim g x := by
      have h : 1 / (2 * ((p : ℝ) + 1)) ≤ rim g x := by
        refine Real.le_sqrt_of_sq_le ?_
        have h1 : 1 / (4 * ((p : ℝ) + 1)) * 2 ≤
            (3 * (g : ℝ) + 2 - x) * (3 * g + 2 + x) := by
          have h0 : (0 : ℝ) < 1 / (4 * ((p : ℝ) + 1)) := by positivity
          refine mul_le_mul (by linarith [hx.2]) ?_ (by norm_num) (by linarith [hx.2])
          linarith [hx.1, (g.cast_nonneg : (0 : ℝ) ≤ g)]
        have h2 : (1 / (2 * ((p : ℝ) + 1))) ^ 2 ≤ 1 / (4 * ((p : ℝ) + 1)) * 2 := by
          rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg (p : ℝ)]
        linarith
      have : ε * 2 < 7 / 4 * (1 / (2 * ((p : ℝ) + 1))) := by
        rw [hε]
        field_simp
        norm_num
      linarith
    linarith [hf2 x hx]
  have hdeep : 1 ≤ g → ∀ x ∈ Icc L R, x ≤ 3 * (g : ℝ) + 13 / 10 →
      f x ≤ 1 / 5 - 3 / 4 * rim g x ∧ 12 / 5 ≤ rim g x := fun hg x hx hx' =>
    ⟨by linarith [hf2 x hx], twelve_fifths_le_rim hg (by linarith [hx.1]) hx'⟩
  have hlowhole : ∀ x ∈ Icc L R, ∀ i : ℕ, i < g → |x - 3 * ((i : ℝ) + 1)| ≤ 13 / 10 →
      f x < -1 ∧ f x < -(1 / 2) * rim g x := fun x hx i hig h => by
    have : (i : ℝ) + 1 ≤ g := by exact_mod_cast hig
    obtain ⟨h₁, h₂⟩ := hdeep (by omega) x hx (by linarith [le_of_abs_le h])
    constructor <;> linarith
  have hnone : ∀ x ∈ Icc L R, 0 < graphFactor g f none x := fun x hx => by
    obtain ⟨h1, h2⟩ := hIlr x hx
    refine graphFactor_none_pos (abs_le.2 ⟨by linarith, by linarith⟩) ?_ (hbelow x hx)
    linarith [rim_add_dip_pos (g := g) (c := 3 / 4) (by norm_num) hA hB (hIlr x hx)]
  have hsome : ∀ x ∈ Icc L R, ∀ i : Fin g, 0 < graphFactor g f (some i) x := fun x hx i => by
    refine graphFactor_some_pos ?_
    by_cases h : |x - 3 * (((i : ℕ) : ℝ) + 1)| ≤ 1
    · exact .inr (hlowhole x hx i i.2 (by linarith)).1
    · exact .inl (not_le.1 h)
  have hfL : k = 1 → f L < -1 := fun h => by
    rw [if_pos h] at hsideL
    have : (1 : ℝ) ≤ g := by exact_mod_cast hk1 h
    obtain ⟨h₁, h₂⟩ := hdeep (hk1 h) L ⟨le_rfl, by linarith⟩ (by linarith [hsideL.2.1])
    linarith
  have hfR : k + 1 = g + p → f R < -1 := fun h => by
    rw [if_pos h] at hsideR
    obtain ⟨h₁, h₂⟩ := hdeep (by have := hend h; omega) R ⟨by linarith, le_rfl⟩
      (by linarith [hsideR.2.1])
    linarith
  -- the left end
  obtain ⟨x₀, k₀, hx₀, hz₀, hd₀, hout₀, hin₀, he₀⟩ : ∃ x₀, ∃ k₀ : Option (Fin g),
      x₀ ∈ Ioo lo L ∧ graphFactor g f k₀ x₀ = 0 ∧ deriv (graphFactor g f k₀) x₀ ≠ 0 ∧
      (∀ x ∈ Ioo lo x₀, graphFactor g f k₀ x < 0) ∧
      (∀ x ∈ Ioc x₀ L, ∀ o, 0 < graphFactor g f o x) ∧
      (∀ j : Fin p, x₀ ≠ markAbscissa g p j) ∧
      if k = 1 then ∃ i : Fin g, (i : ℕ) = 0 ∧ k₀ = some i
        else k₀ = none ∧ 0 < f x₀ ∧ itemsBelow g p x₀ = k - 1 := by
    rcases eq_or_ne k 1 with h | h
    · simp only [if_pos h] at hsideL ⊢
      obtain ⟨rfl, rfl, hl3, hA3⟩ := hsideL
      have hg : (1 : ℝ) ≤ g := by exact_mod_cast hk1 h
      have h3 : f 3 ∈ Ioo (-1 : ℝ) 0 := by
        have hpos : 0 < B / (r - 3) := div_pos hB (by linarith)
        have hle : B / (r - 3) ≤ 1 / 10 :=
          (div_le_div_of_nonneg_left hB.le (by linarith) (by linarith)).trans (hBR.trans hε1)
        simp only [hf, dip, hA3]
        constructor <;> linarith
      let i₀ : Fin g := ⟨0, hk1 h⟩
      obtain ⟨z, hz, h1, h2, h4, h5, h6⟩ := exists_left_circle (g := g) (c := 3 / 4) (by norm_num)
        hA hB hl hrM (a := 3) ⟨hl3, by linarith⟩ h3 (by norm_num; exact hfL h)
      norm_num at hz h5 h6
      have hG : graphFactor g f (some i₀) = fun x => (x - 3) ^ 2 + f x ^ 2 - 1 := by
        rw [graphFactor_some]
        norm_num [i₀]
      refine ⟨z, some i₀, hz, by rw [hG]; exact h1, by rw [hG]; exact h2,
        fun x hx => by rw [hG]; exact h4 x hx, ?_,
        fun j e => by linarith [(markAbscissa_mem (g := g) j).1, hz.2], i₀, rfl, rfl⟩
      rintro x hx (_ | i)
      · have hxlr : x ∈ Ioo l r := ⟨by linarith [hx.1, hz.1], by linarith [hx.2]⟩
        refine graphFactor_none_pos (abs_le.2 ⟨by linarith [hxlr.1], by linarith [hxlr.2]⟩) ?_
          ((h6 x (by linarith [hx.1, hz.1]) hx.2).trans_le (Real.sqrt_nonneg _))
        linarith [rim_add_dip_pos (g := g) (c := 3 / 4) (by norm_num) hA hB hxlr]
      · rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
        · obtain rfl : i = i₀ := Fin.ext hi0
          rw [hG]
          exact sub_pos.2 (h5 x hx.1 hx.2)
        · exact graphFactor_some_pos (.inl (by
            linarith [hfarL x ⟨hz.1.trans hx.1, hx.2⟩ i i.2 fun _ => hi0]))
    · simp only [if_neg h] at hsideL ⊢
      obtain ⟨hlo, hitems⟩ := hsideL
      subst hlo
      have hLI : L ∈ Icc L R := ⟨le_rfl, by linarith⟩
      obtain ⟨z, hz, h1, h2, h4, h5, h6⟩ := exists_left_rim (g := g) (c := 3 / 4)
        ⟨by norm_num, by norm_num⟩ hA hB hl hrM (hIlr L hLI) (hbelow L hLI)
      refine ⟨z, none, hz, h2, h4, h5, ?_, (hitems z hz).2, rfl, ?_, (hitems z hz).1⟩
      · rintro x hx (_ | i)
        · exact h6 x hx
        · exact graphFactor_some_pos (.inl (by
            linarith [hfarL x ⟨hz.1.trans hx.1, hx.2⟩ i i.2 fun e => absurd e h]))
      · rw [show f z = rim g z from h1]
        exact rim_pos (by linarith [hz.1]) (by linarith [hz.2])
  -- the right end
  obtain ⟨x₁, k₁, hx₁, hz₁, hd₁, hout₁, hin₁, he₁⟩ : ∃ x₁, ∃ k₁ : Option (Fin g),
      x₁ ∈ Ioo R hi ∧ graphFactor g f k₁ x₁ = 0 ∧ deriv (graphFactor g f k₁) x₁ ≠ 0 ∧
      (∀ x ∈ Ioo x₁ hi, graphFactor g f k₁ x < 0) ∧
      (∀ x ∈ Ico R x₁, ∀ o, 0 < graphFactor g f o x) ∧
      (∀ j : Fin p, x₁ ≠ markAbscissa g p j) ∧
      if k + 1 = g + p then ∃ i : Fin g, (i : ℕ) = k ∧ k₁ = some i
        else k₁ = none ∧ 0 < f x₁ ∧ itemsBelow g p x₁ = k + 1 := by
    rcases eq_or_ne (k + 1) (g + p) with h | h
    · simp only [if_pos h] at hsideR ⊢
      obtain ⟨rfl, rfl, hr3, hB3⟩ := hsideR
      obtain rfl := hend h
      have hgk : g = k + 1 := by omega
      have hg : (g : ℝ) = k + 1 := by exact_mod_cast hgk
      have h3 : f (3 * g) ∈ Ioo (-1 : ℝ) 0 := by
        have hpos : 0 < A / (3 * (g : ℝ) - l) := div_pos hA (by linarith)
        have hle : A / (3 * (g : ℝ) - l) ≤ 1 / 10 :=
          (div_le_div_of_nonneg_left hA.le (by linarith) (by linarith)).trans (hAL.trans hε1)
        simp only [hf, dip, hB3]
        constructor <;> linarith
      let i₁ : Fin g := ⟨k, by omega⟩
      obtain ⟨z, hz, h1, h2, h4, h5, h6⟩ := exists_right_circle (g := g) (c := 3 / 4) (by norm_num)
        hA hB hl hrM (a := 3 * g) ⟨by linarith, hr3⟩ h3 (hfR h)
      have hG : graphFactor g f (some i₁) = fun x => (x - 3 * g) ^ 2 + f x ^ 2 - 1 := by
        rw [graphFactor_some, hg]
      refine ⟨z, some i₁, hz, by rw [hG]; exact h1, by rw [hG]; exact h2,
        fun x hx => by rw [hG]; exact h4 x hx, ?_, fun j => j.elim0, i₁, rfl, rfl⟩
      rintro x hx (_ | i)
      · have hxlr : x ∈ Ioo l r := ⟨by linarith [hx.1], by linarith [hx.2, hz.2]⟩
        refine graphFactor_none_pos (abs_le.2 ⟨by linarith [hxlr.1], by linarith [hxlr.2]⟩) ?_
          ((h6 x ⟨hx.1, (hx.2.trans hz.2).le⟩).trans_le (Real.sqrt_nonneg _))
        linarith [rim_add_dip_pos (g := g) (c := 3 / 4) (by norm_num) hA hB hxlr]
      · rcases eq_or_ne (i : ℕ) k with hik | hik
        · obtain rfl : i = i₁ := Fin.ext hik
          rw [hG]
          exact h5 x hx
        · exact graphFactor_some_pos (.inl (by
            linarith [hfarR x ⟨hx.1, hx.2.trans hz.2⟩ i i.2 fun _ => hik]))
    · simp only [if_neg h] at hsideR ⊢
      obtain ⟨hhi, hitems⟩ := hsideR
      subst hhi
      have hRI : R ∈ Icc L R := ⟨by linarith, le_rfl⟩
      obtain ⟨z, hz, h1, h2, h4, h5, h6⟩ := exists_right_rim (g := g) (c := 3 / 4)
        ⟨by norm_num, by norm_num⟩ hA hB hl hrM (hIlr R hRI) (hbelow R hRI)
      refine ⟨z, none, hz, h2, h4, h5, ?_, (hitems z hz).2, rfl, ?_, (hitems z hz).1⟩
      · rintro x hx (_ | i)
        · exact h6 x hx
        · exact graphFactor_some_pos (.inl (by
            linarith [hfarR x ⟨hx.1, hx.2.trans hz.2⟩ i i.2 fun e => absurd e h]))
      · rw [show f z = rim g z from h1]
        exact rim_pos (by linarith [hz.1]) (by linarith [hz.2])
  obtain ⟨hm₀, he₀⟩ := he₀
  obtain ⟨hm₁, he₁⟩ := he₁
  have hinside : ∀ x ∈ Ioo x₀ x₁, ∀ o, 0 < graphFactor g f o x := by
    intro x hx o
    rcases le_or_gt x L with h | h
    · exact hin₀ x ⟨hx.1, h⟩ o
    rcases le_or_gt R x with h' | h'
    · exact hin₁ x ⟨h', hx.2⟩ o
    cases o with
    | none => exact hnone x ⟨h.le, h'.le⟩
    | some i => exact hsome x ⟨h.le, h'.le⟩ i
  obtain ⟨hS, -⟩ := isSectionArc_graphArc (f := f) ((contDiffOn_dip hl hrM).mono hsub) hx₀.1
    (by linarith [hx₀.2, hx₁.1]) hx₁.2 (fun x hx hn => (not_and_or.1 hn).elim
      (fun h => ⟨k₀, hout₀ x ⟨hx.1, not_le.1 h⟩⟩) fun h => ⟨k₁, hout₁ x ⟨not_le.1 h, hx.2⟩⟩)
    hinside hz₀ hd₀ hz₁ hd₁
  -- near a centre or in the strip of a bay the graph is low
  have hnear : ∀ q ∈ graphArc g f lo hi, ∀ i : ℕ, i < g → (k = 1 → i ≠ 0) →
      (k + 1 = g + p → i ≠ k) → |q.1 - 3 * ((i : ℝ) + 1)| < 13 / 10 →
      q.2 < -1 ∧ q.2 < -(1 / 2) * rim g q.1 := fun q hq i hig h1 h2 hd => by
    have hL : L ≤ q.1 := le_of_not_ge fun hc =>
      hd.not_ge (hfarL q.1 ⟨hq.1.1, hc⟩ i hig h1)
    have hR : q.1 ≤ R := le_of_not_ge fun hc =>
      hd.not_ge (hfarR q.1 ⟨hc, hq.1.2⟩ i hig h2)
    rw [hq.2.2]
    exact hlowhole q.1 ⟨hL, hR⟩ i hig hd.le
  have hcentre : ∀ q ∈ graphArc g f lo hi, ∀ i : ℕ, i < g → q.1 = 3 * ((i : ℝ) + 1) →
      q.2 < 0 := by
    intro q hq i hig he
    refine lt_trans (hnear q hq i hig (fun h e => ?_) (fun h e => ?_)
      (by rw [he, sub_self, abs_zero]; norm_num)).1 (by norm_num)
    · rw [if_pos h] at hsideL
      subst e
      linarith [hq.1.1, show q.1 = 3 by rw [he]; norm_num]
    · rw [if_pos h] at hsideR
      subst e
      have : (i : ℝ) + 1 = g := by exact_mod_cast (show i + 1 = g by have := hend h; omega)
      linarith [hq.1.2]
  refine ⟨fun q => q.2 - f q.1, {q | q.1 ∈ Ioo lo hi}, graphArc g f lo hi, (x₀, f x₀), (x₁, f x₁),
    hS, hcentre, fun m hm => ?_, fun i hig => ?_, fun i hig hi1 hin' => ?_, ?_,
    ⟨(c, f c), profile_pos_iff.2 (hinside c ⟨by linarith [hx₀.2], by linarith [hx₁.1]⟩), ?_, ?_⟩,
    ?_, ?_⟩
  · refine disjoint_left.2 fun q hq hq' => ?_
    have hmono := (strictMono_cutAbscissa (g := g) (p := p)).monotone
    have h1 := hq'.1.1
    have h2 := hq'.1.2
    rw [hq.1] at h1 h2
    rcases Nat.lt_or_gt_of_ne hm with h | h
    · linarith [hmono (show m ≤ k - 1 by omega)]
    · linarith [hmono (show k + 1 ≤ m by omega)]
  · refine disjoint_left.2 fun q hq hq' => ?_
    have h1 := hcentre q hq' i hig hq.1
    have h2 := hq.2.2
    simp [sign] at h2
    linarith
  · refine disjoint_left.2 fun q hq hq' => ?_
    have h := (hnear q hq' i hig (fun _ => by omega) (fun _ => by omega)
      (abs_sub_lt_of_mem_bay hq)).2
    obtain ⟨hI, -, hy⟩ := hq
    rw [hy, bayHeight] at h
    simp only [dip] at h
    linarith [div_pos (show (0 : ℝ) < 1 / 100 by norm_num) (sub_pos.2 hI.1),
      div_pos (show (0 : ℝ) < 1 / 100 by norm_num) (sub_pos.2 hI.2)]
  · rintro q (rfl | rfl)
    exacts [hm₀, hm₁]
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ?_)
    · rintro q ⟨hq, hq'⟩
      exact mem_singleton_iff.2 (Prod.ext hq.1 (by rw [hq'.2.2, hq.1]))
    · have hr' := fun o => (hinside c ⟨by linarith [hx₀.2], by linarith [hx₁.1]⟩ o).le
      exact ⟨⟨rfl, hr'⟩, ⟨by linarith, by linarith⟩, hr', rfl⟩
  · refine fun v hv hv' => graph_vertical (((contDiffOn_dip hl hrM).differentiableOn
      (by simp)).differentiableAt (isOpen_Ioo.mem_nhds (hIlr c ⟨hLc.le, hcR.le⟩))) v hv' ?_
    simpa [((hasFDerivAt_fst (𝕜 := ℝ) (p := (c, f c))).sub_const c).fderiv] using hv
  · by_cases h : k = 1
    · rw [if_pos h] at he₀ ⊢
      obtain ⟨i, hi0, rfl⟩ := he₀
      exact ⟨i, hi0, hz₀⟩
    · rw [if_neg h] at he₀ ⊢
      obtain ⟨rfl, hy, hn⟩ := he₀
      exact ⟨hz₀, hy, hn⟩
  · by_cases h : k + 1 = g + p
    · rw [if_pos h] at he₁ ⊢
      obtain ⟨i, hik, rfl⟩ := he₁
      exact ⟨i, hik, hz₁⟩
    · rw [if_neg h] at he₁ ⊢
      obtain ⟨rfl, hy, hn⟩ := he₁
      exact ⟨hz₁, hy, hn⟩

end Canon.StandardSurface

end
