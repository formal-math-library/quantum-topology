/-
Tests for rational tangles and Montesinos tangles in space.
-/
import Canon.Lemmas.Links2.ConwayTangle.Examples
import Canon.Lemmas.Links2.ConwayTangle.Slope
import Canon.Published2.ConwayTangle.Rational
import Canon.Published2.ConwayTangle.Row.Sanity
import Canon.Tangle.Presents.Sanity

/-!
# Tests for rational tangles and Montesinos tangles

A single crossing and two vertical strands are rational tangles.  Isotopic tangles have the same
slopes, and a tangle is the rational tangle of one slope at most.  The slopes of a Montesinos tangle
have a sum that depends only on the tangle.
-/

namespace Published2.ConwayTangle.RationalSanity

open Diagram TangleB Links.ConwayTangle

/-! ### Rational tangles -/

/-- The diagram of the tangle of slope `1` or `-1` is a diagram of a crossing. -/
theorem exists_presents_rationalTangle_one (pos : Bool) :
    ∃ o, (rationalTangle [if pos then 1 else -1]).Presents o (integerCrossing pos) := by
  have h : (PD.Example.crossing pos).Presents (PD.Example.crossingOrient pos true)
      (integerCrossing pos) := by
    refine presents_of_shift (T := crossing pos true true) (1 / 2) rfl (fun i t => ?_)
      (PD.presents_crossing pos true)
    fin_cases i
    · show (1 + 1 * Curve.smoothStep t, _, _) = ((1 / 2 + 1 * Curve.smoothStep t + 1 / 2 : ℝ), _, _)
      exact Prod.ext (by ring) rfl
    · show (2 + -1 * Curve.smoothStep t, _, _) =
        ((3 / 2 + -1 * Curve.smoothStep t + 1 / 2 : ℝ), _, _)
      exact Prod.ext (by ring) rfl
  cases pos
  · exact presents_of_relabel (P := PD.Example.crossing false) (Q := rationalTangle [-1])
      (Equiv.refl (Fin 1)) (fun _ => true) (Sum.map (fun x => (x.1, x.2 + 2)) id) (fun _ _ => rfl)
      (fun _ => rfl) (by decide) (by decide) rfl h
  · exact presents_of_relabel (P := PD.Example.crossing true) (Q := rationalTangle [1])
      (Equiv.refl (Fin 1)) (fun _ => true) (Sum.map (fun x => (x.1, x.2 + 2)) id) (fun _ _ => rfl)
      (fun _ => rfl) (by decide) (by decide) rfl h

/-- A crossing is the rational tangle of slope `1` or `-1`: the slope is `1` if the arc from the
lower left end to the upper right end passes in front. -/
theorem isRational_integerCrossing :
    IsRational 1 1 (integerCrossing true) ∧ IsRational (-1) 1 (integerCrossing false) := by
  obtain ⟨o, h⟩ := exists_presents_rationalTangle_one true
  obtain ⟨o', h'⟩ := exists_presents_rationalTangle_one false
  exact ⟨⟨isCoprime_one_right, [1], rfl, o, _, isTangleOfType_integerCrossing true, h,
      isotopic_equivalence.refl _⟩,
    ⟨isCoprime_one_right, [-1], by simp [HasValue, fraction], o', _,
      isTangleOfType_integerCrossing false, h', isotopic_equivalence.refl _⟩⟩

/-- Two vertical strands are the rational tangle of slope `∞`. -/
theorem isRational_integerStrands : IsRational 1 0 (integerStrands 2) := by
  obtain ⟨o, h⟩ := exists_presents_inftyTangle
  exact ⟨isCoprime_one_left, [], rfl, o, _, isTangleOfType_integerStrands, h,
    isotopic_equivalence.refl _⟩

variable {c : ℕ} {S T : TangleB 2 0} {U V : TangleB 2 c} {p q p' q' : ℤ} {x : List (ℤ × ℤ)}

/-- Isotopic tangles have the same slope. -/
theorem isRational_of_isotopic (h : S.IsotopicB T) (hS : IsRational p q S) : IsRational p q T := by
  obtain ⟨hc, a, ha, o, S', hS', hP, hi⟩ := hS
  exact ⟨hc, a, ha, o, S', hS', hP, isotopic_equivalence.trans hi h⟩

/-- The slope is a fraction: both signs may be changed. -/
theorem isRational_neg_neg (h : IsRational p q T) : IsRational (-p) (-q) T := by
  obtain ⟨hc, a, ha, h⟩ := h
  refine ⟨hc.neg_neg, a, ?_, h⟩
  unfold HasValue at ha ⊢
  linarith

/-- A tangle is the rational tangle of one slope at most. -/
theorem isRational_unique (h : IsRational p q T) (h' : IsRational p' q' T) : p * q' = p' * q := by
  obtain ⟨-, a, ha, o, S, hS, hP, hi⟩ := h
  obtain ⟨-, a', ha', o', S', hS', hP', hi'⟩ := h'
  have key := slope_eq_of_isotopic hS hS' hP hP'
    (isotopic_equivalence.trans hi (isotopic_equivalence.symm hi'))
    (fun A hA => hasSlope_rationalTangle hA a) (fun A hA => hasSlope_rationalTangle hA a')
  have h1 := mul_eq_mul_of_isCoprime (isCoprime_fraction a) ha
    (key.trans (mul_comm _ _))
  refine mul_eq_mul_of_isCoprime (isCoprime_fraction a') ?_ ha'
  rw [← h1, mul_comm]

/-- No tangle has the slope `0 / 0`. -/
theorem not_isRational_zero : ∀ T : TangleB 2 0, ¬ IsRational 0 0 T :=
  fun _ h => not_isCoprime_zero_zero h.1

/-- The crossings of the two kinds are not isotopic, and neither is a crossing to two vertical
strands. -/
theorem not_isotopic_integerCrossing :
    ¬ (integerCrossing true).IsotopicB (integerCrossing false) ∧
      ¬ (integerCrossing true).IsotopicB (integerStrands 2) := by
  obtain ⟨h1, h2⟩ := isRational_integerCrossing
  constructor
  · intro h
    have := isRational_unique (isRational_of_isotopic h h1) h2
    omega
  · intro h
    have := isRational_unique (isRational_of_isotopic h h1) isRational_integerStrands
    omega

/-! ### Montesinos tangles -/

/-- Isotopic tangles are sums of rational tangles of the same slopes. -/
theorem isMontesinos_of_isotopic (h : U.IsotopicB V) (hU : IsMontesinos x U) :
    IsMontesinos x V := by
  obtain ⟨hx, a, ha, o, S, hS, hP, hi⟩ := hU
  exact ⟨hx, a, ha, o, S, hS, hP, isotopic_equivalence.trans hi h⟩

/-- A sum with a single summand is a rational tangle. -/
theorem isMontesinos_singleton : IsMontesinos [(p, q)] T ↔ IsRational p q T := by
  constructor
  · rintro ⟨hx, a, ha, h⟩
    cases ha with
    | cons h1 h2 =>
      cases h2
      rw [List.map_singleton, RowSanity.row_singleton] at h
      exact ⟨hx _ (List.mem_singleton_self _), _, h1, h⟩
  · rintro ⟨hx, a, ha, h⟩
    refine ⟨fun s hs => List.mem_singleton.1 hs ▸ hx, [a], .cons ha .nil, ?_⟩
    rwa [List.map_singleton, RowSanity.row_singleton]

/-- The tangle of slope `0` may be added on the left and on the right. -/
theorem isMontesinos_zero (h : IsMontesinos x U) :
    IsMontesinos ((0, 1) :: x) U ∧ IsMontesinos (x ++ [(0, 1)]) U := by
  obtain ⟨hx, a, ha, h⟩ := h
  have h0 : HasValue [0] 0 1 := by simp [HasValue, fraction]
  have hc : IsCoprime (0 : ℤ) 1 := isCoprime_one_right
  refine ⟨⟨List.forall_mem_cons.2 ⟨hc, hx⟩, [0] :: a, .cons h0 ha, ?_⟩,
    ⟨List.forall_mem_append.2 ⟨hx, List.forall_mem_singleton.2 hc⟩, a ++ [[0]],
      List.rel_append ha (.cons h0 .nil), ?_⟩⟩
  · convert h using 1
    exact tangleSum_zeroTangle_left _
  · rw [List.map_append, RowSanity.row_append]
    convert h using 1
    exact (congrArg (tangleSum _) (RowSanity.row_singleton _)).trans (tangleSum_rightUnit _)

/-- The slopes of a list of rational numbers, as fractions in lowest terms. -/
abbrev slopes (x : List ℚ) : List (ℤ × ℤ) := x.map fun r => (r.num, (r.den : ℤ))

/-- If all slopes are rational, their sum depends only on the tangle. -/
theorem isMontesinos_sum {x y : List ℚ} (h : IsMontesinos (slopes x) U)
    (h' : IsMontesinos (slopes y) U) : x.sum = y.sum := by
  obtain ⟨-, a, ha, o, S, hS, hP, hi⟩ := h
  obtain ⟨-, a', ha', o', S', hS', hP', hi'⟩ := h'
  obtain ⟨p, q, hq, hx, hs⟩ := hasSlope_row (List.forall₂_map_right_iff.1 ha) (R := ℂ)
  obtain ⟨p', q', hq', hy, hs'⟩ := hasSlope_row (List.forall₂_map_right_iff.1 ha') (R := ℂ)
  have key := slope_eq_of_isotopic hS hS' hP hP'
    (isotopic_equivalence.trans hi (isotopic_equivalence.symm hi')) hs hs'
  rw [← hx, ← hy, div_eq_div_iff (by exact_mod_cast hq) (by exact_mod_cast hq')]
  exact_mod_cast key

/-- The two vertical strands, of slope `∞`, are not a sum of tangles with rational slopes. -/
theorem not_isMontesinos_integerStrands :
    ∀ x : List ℚ, ¬ IsMontesinos (slopes x) (integerStrands 2) := by
  rintro x ⟨-, a, ha, o, S, hS, hP, hi⟩
  obtain ⟨o', h'⟩ := exists_presents_inftyTangle
  obtain ⟨p, q, hq, -, hs⟩ := hasSlope_row (List.forall₂_map_right_iff.1 ha) (R := ℂ)
  have key := slope_eq_of_isotopic hS isTangleOfType_integerStrands hP h' hi hs
    (fun A hA => hasSlope_rationalTangle hA [])
  simp [fraction] at key
  exact hq key.symm

end Published2.ConwayTangle.RationalSanity
