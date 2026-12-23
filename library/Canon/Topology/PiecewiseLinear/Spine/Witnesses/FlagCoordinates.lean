/-
Points of the boundary of the 4-simplex in its first barycentric subdivision.
-/
import Canon.Models.BipyramidComplements
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.NumberedComplex
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Weights on the centres of faces

A nonempty set of the five corners of the 4-simplex is labelled by the number with these binary
digits. Weights on a chain of such sets give weights on the corners, and all weights with a zero
come from exactly one chain: the facets of the 4-simplex are subdivided by their flags.  The largest
weight is attained twice when no set of the chain has one member alone.

This file contains lemmas and auxiliary definitions.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex LayerCake BipyramidSpines

namespace SpineModels

/-- The label of a set of corners. -/
def label (S : Finset (Fin 5)) : Fin 52 :=
  ⟨∑ i ∈ S, 2 ^ (i : ℕ), (Finset.sum_le_sum_of_subset S.subset_univ).trans_lt (by decide +kernel)⟩

theorem label_injective : Function.Injective label := by decide +kernel

/-- The weights of the corners at the point with given weights on the centres of sets of corners. -/
def place : (Fin 52 → ℝ) →ₗ[ℝ] Fin 5 → ℝ where
  toFun x := layerSum fun S => x (label S) * (S.card : ℝ)⁻¹
  map_add' x y := by
    funext i
    simp only [layerSum, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
  map_smul' r x := by
    funext i
    simp only [layerSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring

theorem place_apply (x : Fin 52 → ℝ) :
    place x = layerSum fun S => x (label S) * (S.card : ℝ)⁻¹ := rfl

/-- The centre of a set of corners. -/
theorem place_corner (S : Finset (Fin 5)) (i : Fin 5) :
    place (corner (label S)) i = if i ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  rw [place_apply, layerSum, Finset.sum_eq_single S]
  · simp [corner]
  · intro T _ hT
    simp [corner, label_injective.ne hT]
  · exact fun h => absurd (Finset.mem_univ S) h

/-- The point with given weights on the centres of the sets of a flag. -/
def flagPoint (a b c d : Fin 5) (p : Fin 4 → ℝ) : Fin 52 → ℝ :=
  p 0 • corner (label {a}) + p 1 • corner (label {a, b}) + p 2 • corner (label {a, b, c}) +
    p 3 • corner (label {a, b, c, d})

/-- The number with digits at the labels of the sets of a flag but the first. -/
def dualFlag (a b c d : ℕ) : ℕ :=
  2 ^ (2 ^ a ||| 2 ^ b) |||
    (2 ^ (2 ^ a ||| 2 ^ b ||| 2 ^ c) ||| 2 ^ (2 ^ a ||| 2 ^ b ||| 2 ^ c ||| 2 ^ d))

/-- The number with digits at the labels of the sets of a flag. -/
def flag (a b c d : ℕ) : ℕ := 2 ^ 2 ^ a ||| dualFlag a b c d

/-- The labels of the sets of a flag. -/
theorem label_flag : ∀ a b c d : Fin 5, [a, b, c, d].Nodup →
    (label {a} : ℕ) = 2 ^ (a : ℕ) ∧ (label {a, b} : ℕ) = 2 ^ (a : ℕ) ||| 2 ^ (b : ℕ) ∧
      (label {a, b, c} : ℕ) = 2 ^ (a : ℕ) ||| 2 ^ (b : ℕ) ||| 2 ^ (c : ℕ) ∧
        (label {a, b, c, d} : ℕ) = 2 ^ (a : ℕ) ||| 2 ^ (b : ℕ) ||| 2 ^ (c : ℕ) ||| 2 ^ (d : ℕ) ∧
          [label {a}, label {a, b}, label {a, b, c}, label {a, b, c, d}].Nodup := by
  decide +kernel

/-- The digits of the numbers of a flag. -/
theorem testBit_flag {a b c d : Fin 5} (h : [a, b, c, d].Nodup) (m : Fin 52) :
    ((flag a b c d).testBit m ↔
      m = label {a} ∨ m = label {a, b} ∨ m = label {a, b, c} ∨ m = label {a, b, c, d}) ∧
    ((dualFlag a b c d).testBit m ↔ (flag a b c d).testBit m ∧ m ≠ label {a}) := by
  obtain ⟨h₁, h₂, h₃, h₄, hn⟩ := label_flag a b c d h
  have hd : (dualFlag a b c d).testBit m ↔
      m = label {a, b} ∨ m = label {a, b, c} ∨ m = label {a, b, c, d} := by
    rw [dualFlag, ← h₄, ← h₃, ← h₂]
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
    exact or_congr eq_comm (or_congr eq_comm eq_comm)
  have hf : (flag a b c d).testBit m ↔ m = label {a} ∨ (dualFlag a b c d).testBit m := by
    rw [flag, ← h₁, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      Fin.ext_iff, eq_comm]
  refine ⟨by rw [hf, hd], fun hm => ⟨hf.2 (.inr hm), ?_⟩, fun hm => (hf.1 hm.1).resolve_left hm.2⟩
  rintro rfl
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  exact hn.1 (hd.1 hm)

/-- The coordinates of a point of a flag. -/
theorem flagPoint_apply {a b c d : Fin 5} (h : [a, b, c, d].Nodup) (p : Fin 4 → ℝ) :
    flagPoint a b c d p (label {a}) = p 0 ∧ flagPoint a b c d p (label {a, b}) = p 1 ∧
      flagPoint a b c d p (label {a, b, c}) = p 2 ∧ flagPoint a b c d p (label {a, b, c, d}) = p 3 ∧
        ∀ m : Fin 52, ¬(flag a b c d).testBit m → flagPoint a b c d p m = 0 := by
  obtain ⟨-, -, -, -, hn⟩ := label_flag a b c d h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hn
  obtain ⟨⟨h₁₂, h₁₃, h₁₄⟩, ⟨h₂₃, h₂₄⟩, h₃₄⟩ := hn
  refine ⟨?_, ?_, ?_, ?_, fun m hm => ?_⟩
  on_goal 5 =>
    rw [(testBit_flag h m).1, not_or, not_or, not_or] at hm
    simp [flagPoint, corner, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
  all_goals
    simp [flagPoint, corner, h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄, Ne.symm h₁₂, Ne.symm h₁₃, Ne.symm h₁₄,
      Ne.symm h₂₃, Ne.symm h₂₄, Ne.symm h₃₄]

/-- The points on the labels of a flag. -/
theorem mem_cell_flag {a b c d : Fin 5} (h : [a, b, c, d].Nodup) {x : Fin 52 → ℝ} :
    x ∈ cell 52 (flag a b c d) ↔
      ∃ p : Fin 4 → ℝ, (∀ i, 0 ≤ p i) ∧ p 0 + p 1 + p 2 + p 3 = 1 ∧ flagPoint a b c d p = x := by
  have hsum : ∀ f : Fin 52 → ℝ, (∀ m : Fin 52, ¬(flag a b c d).testBit m → f m = 0) →
      ∑ m, f m =
        f (label {a}) + f (label {a, b}) + f (label {a, b, c}) + f (label {a, b, c, d}) := by
    intro f hf
    obtain ⟨-, -, -, -, hn⟩ := label_flag a b c d h
    have := List.sum_toFinset f hn
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      ← add_assoc] at this
    rw [← this]
    exact (Finset.sum_subset (Finset.subset_univ _) fun m _ hm => hf m fun hb => hm
      (by simpa using (testBit_flag h m).1.1 hb)).symm
  constructor
  · rintro ⟨h0, h1, hx⟩
    have hx' : ∀ m : Fin 52, ¬(flag a b c d).testBit m → x m = 0 := fun m hm =>
      by_contra fun hne => hm (hx m hne)
    let p : Fin 4 → ℝ :=
      ![x (label {a}), x (label {a, b}), x (label {a, b, c}), x (label {a, b, c, d})]
    obtain ⟨e₁, e₂, e₃, e₄, hoff⟩ := flagPoint_apply h p
    refine ⟨p, fun i => ?_, (hsum x hx').symm.trans h1, funext fun m => ?_⟩
    · fin_cases i <;> exact h0 _
    · by_cases hm : (flag a b c d).testBit m
      · rcases (testBit_flag h m).1.1 hm with rfl | rfl | rfl | rfl
        exacts [e₁, e₂, e₃, e₄]
      · rw [hoff m hm, hx' m hm]
  · rintro ⟨p, h0, h1, rfl⟩
    obtain ⟨e₁, e₂, e₃, e₄, hoff⟩ := flagPoint_apply h p
    refine ⟨fun m => ?_, by rw [hsum _ hoff, e₁, e₂, e₃, e₄, h1],
      fun m hm => by_contra fun hb => hm (hoff m hb)⟩
    by_cases hm : (flag a b c d).testBit m
    · rcases (testBit_flag h m).1.1 hm with rfl | rfl | rfl | rfl
      exacts [e₁ ▸ h0 0, e₂ ▸ h0 1, e₃ ▸ h0 2, e₄ ▸ h0 3]
    · exact (hoff m hm).ge

/-- The weights of the corners at a point of a flag. -/
theorem place_flagPoint {a b c d : Fin 5} (h : [a, b, c, d].Nodup) (p : Fin 4 → ℝ) :
    place (flagPoint a b c d p) a = p 0 + p 1 / 2 + p 2 / 3 + p 3 / 4 ∧
      place (flagPoint a b c d p) b = p 1 / 2 + p 2 / 3 + p 3 / 4 ∧
        place (flagPoint a b c d p) c = p 2 / 3 + p 3 / 4 ∧
          place (flagPoint a b c d p) d = p 3 / 4 ∧
          ∀ e, [a, b, c, d, e].Nodup → place (flagPoint a b c d p) e = 0 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at h ⊢
  obtain ⟨⟨h₁₂, h₁₃, h₁₄⟩, ⟨h₂₃, h₂₄⟩, h₃₄⟩ := h
  have hc : ({a, b} : Finset (Fin 5)).card = 2 ∧ ({a, b, c} : Finset (Fin 5)).card = 3 ∧
      ({a, b, c, d} : Finset (Fin 5)).card = 4 := by
    simp [Finset.card_insert_of_notMem, *]
  refine ⟨?_, ?_, ?_, ?_, fun e ⟨⟨_, _, _, ha⟩, ⟨_, _, hb⟩, ⟨_, hc'⟩, hd⟩ => ?_⟩
  on_goal 5 => simp [flagPoint, place_corner, Ne.symm ha, Ne.symm hb, Ne.symm hc', Ne.symm hd]
  all_goals
    simp [flagPoint, place_corner, hc, h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄, Ne.symm h₁₂, Ne.symm h₁₃,
      Ne.symm h₁₄, Ne.symm h₂₃, Ne.symm h₂₄, Ne.symm h₃₄, div_eq_mul_inv]

/-- Corners different from those in a list. -/
def others (l : List (Fin 5)) : List (Fin 5) := (List.finRange 5).filter (· ∉ l)

/-- The numbers of all flags without one of the corners in a list. -/
def flags (g : ℕ → ℕ → ℕ → ℕ → ℕ) (J : List (Fin 5)) : List ℕ :=
  J.flatMap fun e => (others [e]).flatMap fun d => (others [d, e]).flatMap fun c =>
    (others [c, d, e]).flatMap fun b => (others [b, c, d, e]).map fun a : Fin 5 => g a b c d

theorem mem_flags {g : ℕ → ℕ → ℕ → ℕ → ℕ} {J : List (Fin 5)} {t : ℕ} :
    t ∈ flags g J ↔ ∃ a b c d e : Fin 5, [a, b, c, d, e].Nodup ∧ e ∈ J ∧ g a b c d = t := by
  simp only [flags, others, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil,
    and_true]
  constructor
  · rintro ⟨e, he, d, hd, c, hc, b, hb, a, ha, rfl⟩
    exact ⟨a, b, c, d, e, ⟨ha, hb, hc, hd⟩, he, rfl⟩
  · rintro ⟨a, b, c, d, e, ⟨ha, hb, hc, hd⟩, he, rfl⟩
    exact ⟨e, he, d, hd, c, hc, b, hb, a, ha, rfl⟩

/-- The first four of five different corners. -/
theorem nodup_init {a b c d e : Fin 5} (h : [a, b, c, d, e].Nodup) : [a, b, c, d].Nodup :=
  h.sublist (by simp)

/-- Five different corners are all corners. -/
theorem toFinset_eq_univ {a b c d e : Fin 5} (h : [a, b, c, d, e].Nodup) :
    [a, b, c, d, e].toFinset = Finset.univ :=
  Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup h]; rfl)

/-- The corners but one in the order of their weights. -/
theorem exists_order (w : Fin 5 → ℝ) (e : Fin 5) :
    ∃ a b c d, [a, b, c, d, e].Nodup ∧ w b ≤ w a ∧ w c ≤ w b ∧ w d ≤ w c := by
  let σ := Tuple.sort fun i : Fin 4 => -w (e.succAbove i)
  have hσ : ∀ i j, i ≤ j → w (e.succAbove (σ j)) ≤ w (e.succAbove (σ i)) := fun i j h =>
    neg_le_neg_iff.1 (Tuple.monotone_sort (fun i : Fin 4 => -w (e.succAbove i)) h)
  refine ⟨e.succAbove (σ 0), e.succAbove (σ 1), e.succAbove (σ 2), e.succAbove (σ 3), ?_,
    hσ 0 1 (by decide), hσ 1 2 (by decide), hσ 2 3 (by decide)⟩
  simp [σ.injective.eq_iff, Fin.succAbove_ne]

/-- Weights with a zero come from a flag. -/
theorem exists_flagPoint {w : Fin 5 → ℝ} (hw : IsWeight w) {e : Fin 5} (he : w e = 0) :
    ∃ a b c d p, [a, b, c, d, e].Nodup ∧ (∀ i, 0 ≤ p i) ∧ p 0 + p 1 + p 2 + p 3 = 1 ∧
      place (flagPoint a b c d p) = w := by
  obtain ⟨a, b, c, d, h, hab, hbc, hcd⟩ := exists_order w e
  have h' := nodup_init h
  have hu := toFinset_eq_univ h
  have hsum : w a + (w b + (w c + (w d + w e))) = 1 := by
    have := List.sum_toFinset w h
    rw [hu, hw.2] at this
    simpa using this.symm
  let p : Fin 4 → ℝ := ![w a - w b, 2 * (w b - w c), 3 * (w c - w d), 4 * w d]
  refine ⟨a, b, c, d, p, h, fun i => ?_, ?_, funext fun i => ?_⟩
  · have := hw.1 d
    fin_cases i <;> simp [p] <;> linarith
  · simp [p]
    linarith
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := place_flagPoint h' p
    have hi : i ∈ [a, b, c, d, e] := List.mem_toFinset.1 (hu ▸ Finset.mem_univ i)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · rw [h₁]; simp [p]
    · rw [h₂]; simp [p]
    · rw [h₃]; simp [p]
    · rw [h₄]; simp [p]
    · rw [h₅ _ h, he]

/-- The weights at a point of a flag, and when the largest is attained twice. -/
theorem isWeight_flagPoint {a b c d e : Fin 5} (h : [a, b, c, d, e].Nodup) {p : Fin 4 → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : p 0 + p 1 + p 2 + p 3 = 1) :
    IsWeight (place (flagPoint a b c d p)) ∧ place (flagPoint a b c d p) e = 0 ∧
      (IsTopTwice (place (flagPoint a b c d p)) ↔ p 0 = 0) := by
  have h' := nodup_init h
  have hu := toFinset_eq_univ h
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := place_flagPoint h' p
  set w := place (flagPoint a b c d p)
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have hall : ∀ P : Fin 5 → Prop, P a → P b → P c → P d → P e → ∀ i, P i := by
    intro P ha hb hc hd he i
    have hi : i ∈ [a, b, c, d, e] := List.mem_toFinset.1 (hu ▸ Finset.mem_univ i)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> assumption
  have he := h₅ e h
  have hle : ∀ i, i ≠ a → w i ≤ w b :=
    hall _ (fun h => absurd rfl h) (fun _ => le_rfl) (fun _ => by linarith) (fun _ => by linarith)
      fun _ => by linarith
  refine ⟨⟨hall _ (by linarith) (by linarith) (by linarith) (by linarith) he.ge, ?_⟩, he, ?_, ?_⟩
  · have := List.sum_toFinset w h
    rw [hu] at this
    rw [this]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h₁, h₂, h₃, h₄, he]
    linarith
  · rintro ⟨i, j, hij, he, hmax⟩
    have := hmax a
    rcases eq_or_ne i a with rfl | hi
    · linarith [hle j hij.symm]
    · linarith [hle i hi]
  · intro hp0
    simp only [List.nodup_cons, List.mem_cons, not_or] at h
    exact ⟨a, b, h.1.1, by linarith, fun i => (em (i = a)).elim (fun h => h ▸ le_rfl)
      fun hi => (hle i hi).trans (by linarith)⟩

/-- The complex of the flags without one of the corners in a list. -/
def solidPart (J : List (Fin 5)) : SimplicialComplex ℝ (Fin 52 → ℝ) :=
  realise (numbered 52 (flags flag J))

/-- The subcomplex dual to the facets without one of the corners in a list. -/
def dualPart (J : List (Fin 5)) : SimplicialComplex ℝ (Fin 52 → ℝ) :=
  realise (numbered 52 (flags dualFlag J))

variable {J : List (Fin 5)} {x : Fin 52 → ℝ}

theorem mem_solidPart_iff : x ∈ (solidPart J).space ↔ ∃ a b c d e p, [a, b, c, d, e].Nodup ∧ e ∈ J ∧
    (∀ i, 0 ≤ p i) ∧ p 0 + p 1 + p 2 + p 3 = 1 ∧ flagPoint a b c d p = x := by
  rw [solidPart, mem_space_numbered_iff]
  constructor
  · rintro ⟨t, ht, hx⟩
    obtain ⟨a, b, c, d, e, h, he, rfl⟩ := mem_flags.1 ht
    obtain ⟨p, hp⟩ := (mem_cell_flag (nodup_init h)).1 hx
    exact ⟨a, b, c, d, e, p, h, he, hp⟩
  · rintro ⟨a, b, c, d, e, p, h, he, hp⟩
    exact ⟨_, mem_flags.2 ⟨a, b, c, d, e, h, he, rfl⟩,
      (mem_cell_flag (nodup_init h)).2 ⟨p, hp⟩⟩

/-- The dual part is where the largest weight is attained twice. -/
theorem mem_dualPart_iff :
    x ∈ (dualPart J).space ↔ x ∈ (solidPart J).space ∧ IsTopTwice (place x) := by
  rw [dualPart, mem_space_numbered_iff]
  constructor
  · rintro ⟨t, ht, h0, h1, hx⟩
    obtain ⟨a, b, c, d, e, h, he, rfl⟩ := mem_flags.1 ht
    have h' := nodup_init h
    obtain ⟨p, hp, hp', rfl⟩ := (mem_cell_flag h').1
      ⟨h0, h1, fun m hm => ((testBit_flag h' m).2.1 (hx m hm)).1⟩
    refine ⟨mem_solidPart_iff.2 ⟨a, b, c, d, e, p, h, he, hp, hp', rfl⟩,
      (isWeight_flagPoint h hp hp').2.2.2 ?_⟩
    rw [← (flagPoint_apply h' p).1]
    exact by_contra fun hm => ((testBit_flag h' _).2.1 (hx _ hm)).2 rfl
  · rintro ⟨hx, ht⟩
    obtain ⟨a, b, c, d, e, p, h, he, hp, hp', rfl⟩ := mem_solidPart_iff.1 hx
    have h' := nodup_init h
    obtain ⟨h0, h1, hx⟩ := (mem_cell_flag h').2 ⟨p, hp, hp', rfl⟩
    refine ⟨_, mem_flags.2 ⟨a, b, c, d, e, h, he, rfl⟩, h0, h1, fun m hm =>
      (testBit_flag h' m).2.2 ⟨hx m hm, ?_⟩⟩
    rintro rfl
    exact hm ((flagPoint_apply h' p).1.trans ((isWeight_flagPoint h hp hp').2.2.1 ht))

/-- The weights that occur. -/
theorem image_place_solidPart :
    place '' (solidPart J).space = {w | IsWeight w ∧ ∃ e ∈ J, w e = 0} := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, b, c, d, e, p, h, he, hp, hp', rfl⟩ := mem_solidPart_iff.1 hx
    obtain ⟨h₁, h₂, -⟩ := isWeight_flagPoint h hp hp'
    exact ⟨h₁, e, he, h₂⟩
  · rintro ⟨hw, e, he, hwe⟩
    obtain ⟨a, b, c, d, p, h, hp, hp', rfl⟩ := exists_flagPoint hw hwe
    exact ⟨_, mem_solidPart_iff.2 ⟨a, b, c, d, e, p, h, he, hp, hp', rfl⟩, rfl⟩

/-- A point is determined by the weights of the corners. -/
theorem injOn_place {J' : List (Fin 5)} {y : Fin 52 → ℝ} (hx : x ∈ (solidPart J).space)
    (hy : y ∈ (solidPart J').space) (h : place x = place y) : x = y := by
  have key : ∀ {J : List (Fin 5)} {x : Fin 52 → ℝ}, x ∈ (solidPart J).space →
      (IsChainWeight fun S => x (label S) * (S.card : ℝ)⁻¹) ∧
        ∀ m, x m ≠ 0 → ∃ S, S.Nonempty ∧ label S = m := by
    intro J x hx
    obtain ⟨a, b, c, d, e, p, h, he, hp, hp', rfl⟩ := mem_solidPart_iff.1 hx
    have h' := nodup_init h
    obtain ⟨h0, -, hx⟩ := (mem_cell_flag h').2 ⟨p, hp, hp', rfl⟩
    have hm := fun m hm => (testBit_flag h' m).1.1 (hx m hm)
    have hS : ∀ S : Finset (Fin 5), flagPoint a b c d p (label S) * (S.card : ℝ)⁻¹ ≠ 0 →
        S = {a} ∨ S = {a, b} ∨ S = {a, b, c} ∨ S = {a, b, c, d} := fun S hS => by
      simpa only [label_injective.eq_iff] using hm _ (left_ne_zero_of_mul hS)
    refine ⟨⟨fun S => mul_nonneg (h0 _) (by positivity), fun S h => ?_, fun S T h h' => ?_⟩,
      fun m h => ?_⟩
    · rcases hS S h with rfl | rfl | rfl | rfl <;> simp
    · rcases hS S h with rfl | rfl | rfl | rfl <;> rcases hS T h' with rfl | rfl | rfl | rfl <;>
        simp [Finset.insert_subset_iff]
    · rcases hm m h with rfl | rfl | rfl | rfl <;> exact ⟨_, by simp, rfl⟩
  obtain ⟨hc, hs⟩ := key hx
  obtain ⟨hc', hs'⟩ := key hy
  have e := hc.eq_of_layerSum_eq hc' h
  have : ∀ S : Finset (Fin 5), S.Nonempty → x (label S) = y (label S) := fun S hS =>
    mul_right_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_pos.2 hS).ne')) (congrFun e S)
  funext m
  by_cases hm : x m = 0 ∧ y m = 0
  · rw [hm.1, hm.2]
  · obtain ⟨S, hS, rfl⟩ : ∃ S, S.Nonempty ∧ label S = m := by
      rcases not_and_or.1 hm with hm | hm
      exacts [hs m hm, hs' m hm]
    exact this S hS

end SpineModels

end
