/-
Tests for the crossing pairing of two curves of a marked surface.
-/
import Canon.Skein.Muller.CrossingPairing
import Canon.Skein.Muller.QuantumBracelet.Sanity

/-!
# Tests for the crossing pairing

The real examples are in the closed half-plane with its standard orientation: the near arc and
the far arc, which run from the boundary points `(0, -8)` and `(0, -10)` to the common boundary
point `(0, 9)`, where the near arc lies clockwise to the far arc, and the teardrop, an arc that
leaves the boundary point `(0, 0)` and comes back to it.

* Two ends that run along the boundary in opposite directions have the signs `1` and `-1`.
* The sign of a pair of ends: it is `0` for an end and itself, and for two curves that meet at
  arbitrarily small parameters, as two parametrisations of one germ; it depends on the germs
  of the two curves only; it changes its sign when the two ends are exchanged, for continuous
  curves that leave the point and do not come back at once; at the two ends of the teardrop it
  is `1` for the end against the start and `-1` for the start against the end; it is the
  opposite of the exponent of the pair of ends that enters the class of Muller of a bracelet, for
  ends that are never at opposite points of a small circle.
* The pairing: it is the opposite of the exponent of the ends of the first curve against the
  ends of the second in the class of Muller; it is `0` when one of the two curves has no end at
  a marked point, as a loop, and when no end of the first curve is at the point of an end of the
  second; for two arcs between marked points it is the sum of the four signs; it does not depend
  on the direction in which either curve is run, and it depends on the curves near their end
  points only; it changes its sign when the two curves are exchanged, under the conditions
  above; the pairing of a curve with two different end points with itself is `0`, and so is
  that of the teardrop with itself.
* Values: the pairing of the near arc with the far arc is `1` and that of the far arc with the
  near arc is `-1`, as soon as `(0, 9)` is a marked point, and both are `0` otherwise; so the
  pairing is not symmetric.
* The skein algebra: in the skein algebra of Muller of the half-plane with the three marked
  points, the classes `a` of the near arc and `b` of the far arc satisfy
  `a * b = q ^ Λ • (b * a)` with `Λ` the pairing of the near arc with the far arc, and the class
  of Muller of the two arcs together is `v ^ (-Λ) • (a * b)`.
-/

namespace Skein.CrossingPairingSanity

open scoped Manifold ContDiff

open Set Skein.MullerSkein

/-! ### The sign of a pair of ends -/

/-- The two ends of a curve: the curve itself, run from its start, and the curve run backwards
from its end. -/
theorem endGerm_eq {S : Type*} (x : ℝ → S) :
    IsQuantumBracelet.endGerm x false = x ∧
      IsQuantumBracelet.endGerm x true = fun s => x (1 - s) :=
  ⟨funext fun s => by simp [IsQuantumBracelet.endGerm],
    funext fun s => by simp [IsQuantumBracelet.endGerm]⟩

section EndSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] (o : Manifold.Orientation I S)

/-- An end that lies clockwise to another in the sense of the class of Muller of a bracelet lies
clockwise to it. -/
theorem isClockwiseEnd_of_isClockwiseAt {p : S} {a b : ℝ → S}
    (h : IsQuantumBracelet.IsClockwiseAt o p a b) :
    crossingPairing.IsClockwiseEnd o p a b := by
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, fun s hs s' hs' e => Or.inl (h s hs s' hs' e)⟩

omit [NormedSpace ℝ E] [IsManifold I ∞ S] in
/-- A vector and its opposite are no positively oriented basis. -/
theorem not_isPositivePair_neg_self {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (w : Orientation ℝ V (Fin n)) (a : V) : ¬ IsQuantumBracelet.IsPositivePair w a (-a) := by
  rintro ⟨e, β, -, h0, h1⟩
  have := congr_arg (fun v => β.repr v (e 1)) (show β (e 1) = -β (e 0) by rw [h0, h1])
  simp at this

/-- A vector that makes a positively oriented basis with another is not `0`. -/
theorem ne_zero_of_isPositivePair {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {w : Orientation ℝ V (Fin n)} {a b : V} (h : IsQuantumBracelet.IsPositivePair w a b) :
    a ≠ 0 := by
  obtain ⟨e, β, -, h0, -⟩ := h
  exact h0 ▸ β.ne_zero _

/-- An end does not lie clockwise to itself. -/
theorem not_isClockwiseEnd_self (p : S) (a : ℝ → S) :
    ¬ crossingPairing.IsClockwiseEnd o p a a := by
  rintro ⟨ε, hε, h⟩
  rcases h (ε / 2) ⟨by positivity, by linarith⟩ (ε / 2) ⟨by positivity, by linarith⟩ rfl with
    h' | ⟨e, ⟨z, -, hz⟩, -⟩
  · exact QuantumBraceletSanity.not_isPositivePair_self _ _ h'
  · have h2 : (2 : ℝ) • (extChartAt I p (a (ε / 2)) - extChartAt I p p) = 0 := by
      rw [two_smul]
      nth_rw 1 [e]
      exact neg_add_cancel _
    exact ne_zero_of_isPositivePair hz ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- If two ends lie clockwise to one another, they are at no common distance from `p` at small
parameters, and lie clockwise to one another in the sense of the class of Muller of a bracelet. -/
theorem isClockwiseAt_of_isClockwiseEnd_symm {p : S} {a b : ℝ → S}
    (h : crossingPairing.IsClockwiseEnd o p a b) (h' : crossingPairing.IsClockwiseEnd o p b a) :
    IsQuantumBracelet.IsClockwiseAt o p a b := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨ε', hε', h'⟩ := h'
  refine ⟨min ε ε', lt_min hε hε', fun s hs s' hs' e => ?_⟩
  have h1 := h s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩ s'
    ⟨hs'.1, hs'.2.trans_le (min_le_left _ _)⟩ e
  have h2 := h' s' ⟨hs'.1, hs'.2.trans_le (min_le_right _ _)⟩ s
    ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩ e.symm
  rcases h1 with h1 | ⟨e1, -, h1⟩
  · exact h1
  · rcases h2 with h2 | ⟨-, ⟨z, hz, hz'⟩, -⟩
    · rw [e1] at h2
      refine absurd ?_ (not_isPositivePair_neg_self (o.toFun p)
        (-(extChartAt I p (a s) - extChartAt I p p)))
      erw [neg_neg]
      exact h2
    · exact absurd hz' (h1 z hz)

/-- **Clockwise is asymmetric**, for two curves that are continuous on `[0, δ]`, start at `p` and
do not come back to `p` on `(0, δ]`. -/
theorem not_isClockwiseEnd_symm {p : S} {a b : ℝ → S} {δ : ℝ} (hδ : 0 < δ)
    (ha : ContinuousOn a (Icc 0 δ)) (hb : ContinuousOn b (Icc 0 δ)) (h0 : a 0 = p)
    (h0' : b 0 = p) (hne : ∀ s ∈ Ioc 0 δ, a s ≠ p) (hne' : ∀ s ∈ Ioc 0 δ, b s ≠ p)
    (h : crossingPairing.IsClockwiseEnd o p a b) :
    ¬ crossingPairing.IsClockwiseEnd o p b a := fun h' =>
  QuantumBraceletSanity.not_isClockwiseAt_symm o hδ ha hb h0 h0' hne hne'
    (isClockwiseAt_of_isClockwiseEnd_symm o h h') (isClockwiseAt_of_isClockwiseEnd_symm o h' h)

/-- If `a` lies clockwise to `b` and not `b` to `a` in the sense of the class of Muller of a
bracelet, then `b` does not lie clockwise to `a`. -/
theorem not_isClockwiseEnd_of_isClockwiseAt {p : S} {a b : ℝ → S}
    (h : IsQuantumBracelet.IsClockwiseAt o p a b)
    (h' : ¬ IsQuantumBracelet.IsClockwiseAt o p b a) :
    ¬ crossingPairing.IsClockwiseEnd o p b a := fun hb =>
  h' (isClockwiseAt_of_isClockwiseEnd_symm o hb (isClockwiseEnd_of_isClockwiseAt o h))

/-- **The sign and the exponent of Muller.**  If on the small circles round `p` the two curves
are never at opposite points, as for curves that do not both run along the boundary, the sign of
the pair of ends is the opposite of the exponent of the pair in the class of Muller of a
bracelet, in which the first end is the higher. -/
theorem endSign_eq_neg_endPairExponent (p : S) (a b : ℝ → S)
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo 0 δ, ∀ s' ∈ Ioo 0 δ,
      extChartAt I p (b s') - extChartAt I p p ≠ -(extChartAt I p (a s) - extChartAt I p p)) :
    crossingPairing.endSign o p a b = -IsQuantumBracelet.endPairExponent o p a b := by
  classical
  obtain ⟨δ, hδ, h⟩ := h
  have key : ∀ {c d : ℝ → S}, (∀ s ∈ Ioo 0 δ, ∀ s' ∈ Ioo 0 δ,
      extChartAt I p (d s') - extChartAt I p p ≠ -(extChartAt I p (c s) - extChartAt I p p)) →
      (crossingPairing.IsClockwiseEnd o p c d ↔ IsQuantumBracelet.IsClockwiseAt o p c d) := by
    refine fun {c d} hcd => ⟨?_, isClockwiseEnd_of_isClockwiseAt o⟩
    rintro ⟨ε, hε, hc⟩
    refine ⟨min ε δ, lt_min hε hδ, fun s hs s' hs' e => ?_⟩
    exact (hc s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩ s'
      ⟨hs'.1, hs'.2.trans_le (min_le_left _ _)⟩ e).resolve_right fun h2 =>
        hcd s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩ s'
          ⟨hs'.1, hs'.2.trans_le (min_le_right _ _)⟩ h2.1
  have e2 := key (c := b) (d := a) fun s hs s' hs' e => h s' hs' s hs (by rw [e, neg_neg])
  rw [crossingPairing.endSign, IsQuantumBracelet.endPairExponent]
  simp only [key h, e2]
  split_ifs <;> simp

/-- The sign of an end against itself is `0`. -/
theorem endSign_self (p : S) (a : ℝ → S) : crossingPairing.endSign o p a a = 0 := by
  rw [crossingPairing.endSign, if_neg (not_isClockwiseEnd_self o p a),
    if_neg (not_isClockwiseEnd_self o p a)]

/-- The sign of a pair of ends is `1`, `-1` or `0`. -/
theorem endSign_mem (p : S) (a b : ℝ → S) :
    crossingPairing.endSign o p a b = 1 ∨ crossingPairing.endSign o p a b = -1 ∨
      crossingPairing.endSign o p a b = 0 := by
  classical
  rw [crossingPairing.endSign]
  split_ifs <;> simp

/-- **The sign changes when the two ends are exchanged**, for two curves that are continuous on
`[0, δ]`, start at `p` and do not come back to `p` on `(0, δ]`. -/
theorem endSign_swap {p : S} {a b : ℝ → S} {δ : ℝ} (hδ : 0 < δ)
    (ha : ContinuousOn a (Icc 0 δ)) (hb : ContinuousOn b (Icc 0 δ)) (h0 : a 0 = p)
    (h0' : b 0 = p) (hne : ∀ s ∈ Ioc 0 δ, a s ≠ p) (hne' : ∀ s ∈ Ioc 0 δ, b s ≠ p) :
    crossingPairing.endSign o p b a = -crossingPairing.endSign o p a b := by
  classical
  rw [crossingPairing.endSign, crossingPairing.endSign]
  by_cases h : crossingPairing.IsClockwiseEnd o p a b
  · rw [if_neg (not_isClockwiseEnd_symm o hδ ha hb h0 h0' hne hne' h), if_pos h, if_pos h]
  · by_cases h' : crossingPairing.IsClockwiseEnd o p b a
    · rw [if_pos h', if_neg h, if_pos h', neg_neg]
    · rw [if_neg h', if_neg h, if_neg h, if_neg h', neg_zero]

/-- **The sign depends on the germs only.**  If the curves `a` and `a'` agree at the small
positive parameters, and so do the curves `b` and `b'`, the two pairs of ends have one sign. -/
theorem endSign_congr (p : S) {a a' b b' : ℝ → S} {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ s ∈ Ioo 0 δ, a s = a' s) (hb : ∀ s ∈ Ioo 0 δ, b s = b' s) :
    crossingPairing.endSign o p a b = crossingPairing.endSign o p a' b' := by
  classical
  have key : ∀ {c c' d d' : ℝ → S}, (∀ s ∈ Ioo 0 δ, c s = c' s) →
      (∀ s ∈ Ioo 0 δ, d s = d' s) → crossingPairing.IsClockwiseEnd o p c d →
      crossingPairing.IsClockwiseEnd o p c' d' := by
    rintro c c' d d' hc hd ⟨ε, hε, h⟩
    refine ⟨min ε δ, lt_min hε hδ, fun s hs s' hs' => ?_⟩
    have h1 : s ∈ Ioo 0 δ := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
    have h2 : s' ∈ Ioo 0 δ := ⟨hs'.1, lt_of_lt_of_le hs'.2 (min_le_right _ _)⟩
    rw [← hc s h1, ← hd s' h2]
    exact h s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩ s'
      ⟨hs'.1, lt_of_lt_of_le hs'.2 (min_le_left _ _)⟩
  have e1 : crossingPairing.IsClockwiseEnd o p a b ↔ crossingPairing.IsClockwiseEnd o p a' b' :=
    ⟨key ha hb, key (fun s hs => (ha s hs).symm) fun s hs => (hb s hs).symm⟩
  have e2 : crossingPairing.IsClockwiseEnd o p b a ↔ crossingPairing.IsClockwiseEnd o p b' a' :=
    ⟨key hb ha, key (fun s hs => (hb s hs).symm) fun s hs => (ha s hs).symm⟩
  rw [crossingPairing.endSign, crossingPairing.endSign]
  simp only [e1, e2]

/-- **Two parametrisations of one germ.**  If two curves meet at arbitrarily small positive
parameters, neither lies clockwise to the other, and the sign of the pair is `0`. -/
theorem endSign_eq_zero_of_meet (p : S) {a b : ℝ → S}
    (h : ∀ ε : ℝ, 0 < ε → ∃ s ∈ Ioo 0 ε, ∃ s' ∈ Ioo 0 ε, a s = b s') :
    crossingPairing.endSign o p a b = 0 := by
  classical
  have key : ∀ {c d : ℝ → S},
      (∀ ε : ℝ, 0 < ε → ∃ s ∈ Ioo 0 ε, ∃ s' ∈ Ioo 0 ε, c s = d s') →
      ¬ crossingPairing.IsClockwiseEnd o p c d := by
    rintro c d hcd ⟨ε, hε, hcw⟩
    obtain ⟨s, hs, s', hs', e⟩ := hcd ε hε
    have := hcw s hs s' hs' (by rw [e])
    rw [e] at this
    rcases this with h' | ⟨e', ⟨z, -, hz⟩, -⟩
    · exact QuantumBraceletSanity.not_isPositivePair_self _ _ h'
    · have h2 : (2 : ℝ) • (extChartAt I p (d s') - extChartAt I p p) = 0 := by
        rw [two_smul]
        nth_rw 1 [e']
        exact neg_add_cancel _
      exact ne_zero_of_isPositivePair hz ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  rw [crossingPairing.endSign, if_neg (key h), if_neg (key fun ε hε => ?_)]
  obtain ⟨s, hs, s', hs', e⟩ := h ε hε
  exact ⟨s', hs', s, hs, e.symm⟩

/-- The sign of an end against the same end run at half the speed is `0`. -/
theorem endSign_half_speed (p : S) (a : ℝ → S) :
    crossingPairing.endSign o p a (fun s => a (s / 2)) = 0 :=
  endSign_eq_zero_of_meet o p fun ε hε =>
    ⟨ε / 4, ⟨by positivity, by linarith⟩, ε / 2, ⟨by positivity, by linarith⟩,
      by ring_nf⟩

/-- **The sign is the turn of the velocities.**  Let two curves start at `p` with the one-sided
velocities `u` and `u'` in the chart at `p`, continue without coming back at once, and let
`(u, u')` be a positively oriented basis.  Then the first end is clockwise to the second, of sign
`1`, and the sign in the other order is `-1`. -/
theorem endSign_of_hasDerivWithinAt {p : S} {a b : ℝ → S} {δ : ℝ} (hδ : 0 < δ)
    (ha : ContinuousOn a (Icc 0 δ)) (hb : ContinuousOn b (Icc 0 δ)) (h0 : a 0 = p)
    (h0' : b 0 = p) (hne : ∀ s ∈ Ioc 0 δ, a s ≠ p) (hne' : ∀ s ∈ Ioc 0 δ, b s ≠ p) {u u' : E}
    (hu : HasDerivWithinAt (fun s => extChartAt I p (a s)) u (Ici 0) 0)
    (hu' : HasDerivWithinAt (fun s => extChartAt I p (b s)) u' (Ici 0) 0)
    [FiniteDimensional ℝ E] (h : IsQuantumBracelet.IsPositivePair (o.toFun p) u u') :
    crossingPairing.endSign o p a b = 1 ∧ crossingPairing.endSign o p b a = -1 := by
  have hc := QuantumBraceletSanity.isClockwiseAt_of_hasDerivWithinAt o h0 h0' hu hu' h
  have hn := QuantumBraceletSanity.not_isClockwiseAt_symm o hδ ha hb h0 h0' hne hne' hc
  have hc' := isClockwiseEnd_of_isClockwiseAt o hc
  have hn' := not_isClockwiseEnd_of_isClockwiseAt o hc hn
  exact ⟨by rw [crossingPairing.endSign, if_pos hc'],
    by rw [crossingPairing.endSign, if_neg hn', if_pos hc']⟩

end EndSign

/-! ### The pairing -/

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] (o : Manifold.Orientation I S) (P : Set S)

/-- **The pairing and the class of Muller.**  For two curves whose ends at common marked points
are never at opposite points of a small circle, the crossing pairing is the opposite of the
exponent of the ends of the first curve against the ends of the second, which enters the power of
`v` in the class of Muller of a bracelet. -/
theorem crossingPairing_eq_neg_crossExponent (x y : ℝ → S)
    (h : ∀ i j, IsQuantumBracelet.endGerm x i 0 ∈ P →
      IsQuantumBracelet.endGerm x i 0 = IsQuantumBracelet.endGerm y j 0 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo 0 δ, ∀ s' ∈ Ioo 0 δ,
        extChartAt I (IsQuantumBracelet.endGerm x i 0) (IsQuantumBracelet.endGerm y j s') -
            extChartAt I (IsQuantumBracelet.endGerm x i 0) (IsQuantumBracelet.endGerm x i 0) ≠
          -(extChartAt I (IsQuantumBracelet.endGerm x i 0) (IsQuantumBracelet.endGerm x i s) -
            extChartAt I (IsQuantumBracelet.endGerm x i 0) (IsQuantumBracelet.endGerm x i 0))) :
    crossingPairing o P x y = -IsQuantumBracelet.crossExponent o P x y := by
  classical
  rw [crossingPairing, IsQuantumBracelet.crossExponent, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · exact endSign_eq_neg_endPairExponent o _ _ _ (h i j hij.1 hij.2)
  · exact neg_zero.symm

/-- **A curve without ends.**  If neither end point of the first curve is a marked point, as
for a loop, the pairing is `0`. -/
theorem crossingPairing_eq_zero_of_notMem_left {x : ℝ → S} (h0 : x 0 ∉ P) (h1 : x 1 ∉ P)
    (y : ℝ → S) : crossingPairing o P x y = 0 := by
  classical
  rw [crossingPairing]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => if_neg ?_
  rintro ⟨hP, -⟩
  cases i
  · exact h0 (by simpa [IsQuantumBracelet.endGerm] using hP)
  · exact h1 (by simpa [IsQuantumBracelet.endGerm] using hP)

/-- If neither end point of the second curve is a marked point, as for a loop, the pairing is
`0`. -/
theorem crossingPairing_eq_zero_of_notMem_right (x : ℝ → S) {y : ℝ → S} (h0 : y 0 ∉ P)
    (h1 : y 1 ∉ P) : crossingPairing o P x y = 0 := by
  classical
  rw [crossingPairing]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => if_neg ?_
  rintro ⟨hP, e⟩
  rw [e] at hP
  cases j
  · exact h0 (by simpa [IsQuantumBracelet.endGerm] using hP)
  · exact h1 (by simpa [IsQuantumBracelet.endGerm] using hP)

/-- Without marked points no curve has an end, and every pairing is `0`. -/
theorem crossingPairing_empty (x y : ℝ → S) : crossingPairing o ∅ x y = 0 :=
  crossingPairing_eq_zero_of_notMem_left o ∅ (notMem_empty _) (notMem_empty _) y

/-- **Ends at different points.**  If no end point of the first curve is an end point of the
second, the pairing is `0`. -/
theorem crossingPairing_eq_zero_of_ne {x y : ℝ → S} (h00 : x 0 ≠ y 0) (h01 : x 0 ≠ y 1)
    (h10 : x 1 ≠ y 0) (h11 : x 1 ≠ y 1) : crossingPairing o P x y = 0 := by
  classical
  rw [crossingPairing]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => if_neg ?_
  rintro ⟨-, e⟩
  cases i <;> cases j <;> simp [IsQuantumBracelet.endGerm] at e
  · exact h00 e
  · exact h01 e
  · exact h10 e
  · exact h11 e

open Classical in
/-- **The pairing of two arcs.**  For an arc `x` between marked points the pairing with a curve
`y` is the sum of four terms, one for each pair of an end of `x` and an end of `y`: the sign of
the pair of ends if the two ends are at one point, and `0` otherwise. -/
theorem crossingPairing_eq_of_mem {x : ℝ → S} (h0 : x 0 ∈ P) (h1 : x 1 ∈ P)
    (y : ℝ → S) :
    crossingPairing o P x y =
      (if x 0 = y 0 then crossingPairing.endSign o (x 0) x y else 0) +
      (if x 0 = y 1 then crossingPairing.endSign o (x 0) x (fun s => y (1 - s)) else 0) +
      (if x 1 = y 0 then crossingPairing.endSign o (x 1) (fun s => x (1 - s)) y else 0) +
      (if x 1 = y 1 then
        crossingPairing.endSign o (x 1) (fun s => x (1 - s)) (fun s => y (1 - s)) else 0) := by
  rw [crossingPairing]
  simp only [Fintype.sum_bool, (endGerm_eq x).1, (endGerm_eq x).2, (endGerm_eq y).1,
    (endGerm_eq y).2, sub_zero, h0, h1, true_and]
  abel

/-- **The pairing does not depend on the direction of the second curve**: the two ends of a
curve are numbered arbitrarily. -/
theorem crossingPairing_reverse_right (x y : ℝ → S) :
    crossingPairing o P x (fun s => y (1 - s)) = crossingPairing o P x y := by
  have h1 : IsQuantumBracelet.endGerm (fun s => y (1 - s)) false =
      IsQuantumBracelet.endGerm y true := by
    rw [(endGerm_eq _).1, (endGerm_eq y).2]
  have h2 : IsQuantumBracelet.endGerm (fun s => y (1 - s)) true =
      IsQuantumBracelet.endGerm y false := by
    rw [(endGerm_eq _).2, (endGerm_eq y).1]
    exact funext fun s => by rw [sub_sub_cancel]
  rw [crossingPairing, crossingPairing]
  simp only [Fintype.sum_bool]
  rw [h1, h2]
  abel

/-- The pairing does not depend on the direction of the first curve. -/
theorem crossingPairing_reverse_left (x y : ℝ → S) :
    crossingPairing o P (fun s => x (1 - s)) y = crossingPairing o P x y := by
  have h1 : IsQuantumBracelet.endGerm (fun s => x (1 - s)) false =
      IsQuantumBracelet.endGerm x true := by
    rw [(endGerm_eq _).1, (endGerm_eq x).2]
  have h2 : IsQuantumBracelet.endGerm (fun s => x (1 - s)) true =
      IsQuantumBracelet.endGerm x false := by
    rw [(endGerm_eq _).2, (endGerm_eq x).1]
    exact funext fun s => by rw [sub_sub_cancel]
  rw [crossingPairing, crossingPairing]
  simp only [Fintype.sum_bool]
  rw [h1, h2]
  abel

/-- The pairing of a curve with two different end points with itself is `0`: an end has the
sign `0` against itself, and the two ends are at different points. -/
theorem crossingPairing_self_of_ne {x : ℝ → S} (h : x 0 ≠ x 1) :
    crossingPairing o P x x = 0 := by
  classical
  simp [crossingPairing, IsQuantumBracelet.endGerm, h, h.symm, endSign_self]

/-- **The pairing depends on the ends only.**  If the curves `x` and `x'` agree near the
parameters `0` and `1`, and so do the curves `y` and `y'`, the two pairs of curves have one
pairing. -/
theorem crossingPairing_congr {x x' y y' : ℝ → S} {δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ s : ℝ, s < δ ∨ 1 - δ < s → x s = x' s)
    (hy : ∀ s : ℝ, s < δ ∨ 1 - δ < s → y s = y' s) :
    crossingPairing o P x y = crossingPairing o P x' y' := by
  classical
  have key : ∀ {z z' : ℝ → S}, (∀ s : ℝ, s < δ ∨ 1 - δ < s → z s = z' s) →
      ∀ (i : Bool) (s : ℝ), s < δ →
        IsQuantumBracelet.endGerm z i s = IsQuantumBracelet.endGerm z' i s := by
    intro z z' hz i s hs
    cases i
    · rw [(endGerm_eq z).1, (endGerm_eq z').1]
      exact hz s (Or.inl hs)
    · rw [(endGerm_eq z).2, (endGerm_eq z').2]
      exact hz (1 - s) (Or.inr (by linarith))
  rw [crossingPairing, crossingPairing]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [key hx i 0 hδ, key hy j 0 hδ, endSign_congr o _ hδ (fun s hs => key hx i s hs.2)
    fun s hs => key hy j s hs.2]

/-- **The pairing is antisymmetric**, `Λ_{y,x} = -Λ_{x,y}`, for two curves that are continuous
on `[0, 1]` and do not pass through their end points at the parameters of `(0, 1)`. -/
theorem crossingPairing_swap {x y : ℝ → S} (hx : ContinuousOn x (Icc 0 1))
    (hy : ContinuousOn y (Icc 0 1)) (hx' : ∀ s ∈ Ioo (0 : ℝ) 1, x s ≠ x 0 ∧ x s ≠ x 1)
    (hy' : ∀ s ∈ Ioo (0 : ℝ) 1, y s ≠ y 0 ∧ y s ≠ y 1) :
    crossingPairing o P y x = -crossingPairing o P x y := by
  classical
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
  have key : ∀ z : ℝ → S, (∀ s ∈ Ioo (0 : ℝ) 1, z s ≠ z 0 ∧ z s ≠ z 1) →
      ∀ (i : Bool), ∀ s ∈ Ioc (0 : ℝ) (1 / 2),
        IsQuantumBracelet.endGerm z i s ≠ IsQuantumBracelet.endGerm z i 0 := by
    intro z hz i s hs
    cases i
    · rw [(endGerm_eq z).1]
      exact (hz s ⟨hs.1, by linarith [hs.2]⟩).1
    · rw [(endGerm_eq z).2]
      exact fun e => (hz (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2
        (by simpa using e)
  rw [crossingPairing, crossingPairing, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : IsQuantumBracelet.endGerm x i 0 ∈ P ∧
      IsQuantumBracelet.endGerm x i 0 = IsQuantumBracelet.endGerm y j 0
  · rw [if_pos h, if_pos ⟨h.2 ▸ h.1, h.2.symm⟩, ← h.2]
    exact endSign_swap o (δ := 1 / 2) (by norm_num)
      ((QuantumBraceletSanity.continuousOn_endGerm hx i).mono hsub)
      ((QuantumBraceletSanity.continuousOn_endGerm hy j).mono hsub) rfl h.2.symm
      (key x hx' i) fun s hs => h.2 ▸ key y hy' j s hs
  · have h' : ¬ (IsQuantumBracelet.endGerm y j 0 ∈ P ∧
        IsQuantumBracelet.endGerm y j 0 = IsQuantumBracelet.endGerm x i 0) :=
      fun h' => h ⟨h'.2 ▸ h'.1, h'.2.symm⟩
    rw [if_neg h, if_neg h', neg_zero]

end Pairing

/-! ### The teardrop -/

section Teardrop

open HalfPlaneBand MarkedHalfPlane

/-- A real example of the sign `1`: at the marked point `(0, 0)` of the half-plane, the end of
the teardrop curve `t ↦ (t (1 - t), t (1 - t) (1 - 2 t))`, which comes back along the direction
`(1, -1)`, lies clockwise to its start, which leaves along the direction `(1, 1)`. -/
theorem endSign_teardrop :
    crossingPairing.endSign HalfPlaneBand.halfPlaneOrientation (arch teardropCoord 0)
      (fun s => arch teardropCoord (1 - s)) (arch teardropCoord) = 1 := by
  have h := QuantumBraceletSanity.isClockwiseAt_teardrop
  rw [(endGerm_eq _).1, (endGerm_eq _).2] at h
  rw [crossingPairing.endSign, if_pos (isClockwiseEnd_of_isClockwiseAt _ h)]

/-- A real example of the sign `-1`: the start of the teardrop against its end. -/
theorem endSign_teardrop_swap :
    crossingPairing.endSign HalfPlaneBand.halfPlaneOrientation (arch teardropCoord 0)
      (arch teardropCoord) (fun s => arch teardropCoord (1 - s)) = -1 := by
  have h := QuantumBraceletSanity.isClockwiseAt_teardrop
  have h' := QuantumBraceletSanity.not_isClockwiseAt_teardrop
  rw [(endGerm_eq _).1, (endGerm_eq _).2] at h h'
  rw [crossingPairing.endSign, if_neg (not_isClockwiseEnd_of_isClockwiseAt _ h h'),
    if_pos (isClockwiseEnd_of_isClockwiseAt _ h)]

/-- **The pairing of the teardrop with itself is `0`.**  The teardrop has two ends at the marked
point `(0, 0)`; each end has the sign `0` against itself, and the two signs of the end against
the start and of the start against the end cancel. -/
theorem crossingPairing_teardrop :
    crossingPairing HalfPlaneBand.halfPlaneOrientation marks (arch teardropCoord)
      (arch teardropCoord) = 0 := by
  obtain ⟨hm, h10⟩ := QuantumBraceletSanity.arch_teardropCoord_mem_marks
  rw [crossingPairing_eq_of_mem _ _ hm (h10 ▸ hm), if_pos rfl, if_pos h10.symm, if_pos h10,
    if_pos rfl, h10, endSign_self, endSign_self, endSign_teardrop, endSign_teardrop_swap]
  norm_num

end Teardrop

/-! ### Two ends along the boundary -/

section Boundary

open HalfPlaneBand HalfPlaneCrossing EndOrder

/-- At the boundary point `(0, 0)` of the half-plane, the end that runs down the boundary lies
clockwise to the end that runs up it: from the first, the turn through the half-plane to the
second is counterclockwise.  So the signs of the two ends are `1` and `-1`. -/
theorem endSign_boundary :
    crossingPairing.endSign HalfPlaneBand.halfPlaneOrientation (pt 0 0) (fun s => pt 0 (-s))
        (fun s => pt 0 s) = 1 ∧
      crossingPairing.endSign HalfPlaneBand.halfPlaneOrientation (pt 0 0) (fun s => pt 0 s)
        (fun s => pt 0 (-s)) = -1 := by
  classical
  have hv : ∀ (t : ℝ) (i : Fin 2),
      (extChartAt (𝓡∂ 2) (pt 0 0) (pt 0 t) - extChartAt (𝓡∂ 2) (pt 0 0) (pt 0 0)) i =
        if i = 0 then 0 else t := by
    intro t i
    rw [extChartAt_halfPlane, extChartAt_halfPlane]
    fin_cases i <;> simp [pt_val_zero, pt_val_one]
  have hrange : ∀ z ∈ range (𝓡∂ 2), 0 ≤ z 0 := by
    intro z hz
    rw [range_modelWithCornersEuclideanHalfSpace] at hz
    exact hz
  have hc : crossingPairing.IsClockwiseEnd HalfPlaneBand.halfPlaneOrientation (pt 0 0)
      (fun s => pt 0 (-s)) (fun s => pt 0 s) := by
    refine ⟨1, one_pos, fun s hs s' hs' e => Or.inr ?_⟩
    have hss : s = s' := by
      rw [norm_extChartAt_sub_eq_iff] at e
      simp [sqDist, pt_val_zero, pt_val_one] at e
      nlinarith [hs.1, hs'.1, e]
    subst hss
    refine ⟨?_, ⟨(pt 1 0).val, ⟨pt 1 0, rfl⟩, ?_⟩, fun z hz => ?_⟩
    · ext i
      rw [PiLp.neg_apply, hv, hv]
      fin_cases i <;> simp
    · rw [QuantumBraceletSanity.isPositivePair_halfPlane_iff]
      simp only [PiLp.sub_apply, extChartAt_halfPlane]
      simp [pt_val_zero, pt_val_one]
      linarith [hs.1]
    · rw [QuantumBraceletSanity.isPositivePair_halfPlane_iff]
      simp only [PiLp.sub_apply, extChartAt_halfPlane]
      have := hrange z hz
      simp [pt_val_zero, pt_val_one]
      nlinarith [hs.1]
  have hcont : ∀ σ : ℝ, ContinuousOn (fun s => pt 0 (σ * s)) (Icc 0 1) := fun σ =>
    ((𝓡∂ 2).continuous_symm.comp (by fun_prop)).continuousOn
  have hn : ¬ crossingPairing.IsClockwiseEnd HalfPlaneBand.halfPlaneOrientation (pt 0 0)
      (fun s => pt 0 s) (fun s => pt 0 (-s)) :=
    not_isClockwiseEnd_symm _ one_pos (by simpa using hcont (-1)) (by simpa using hcont 1)
      (by simp) rfl (fun s hs h => by rw [pt_eq_iff] at h; norm_num at h; linarith [hs.1])
      (fun s hs h => by rw [pt_eq_iff] at h; norm_num at h; linarith [hs.1]) hc
  exact ⟨by rw [crossingPairing.endSign, if_pos hc],
    by rw [crossingPairing.endSign, if_neg hn, if_pos hc]⟩

end Boundary

/-! ### The near arc and the far arc -/

section TwoArcs

open HalfPlaneBand HalfPlaneCrossing EndOrder

/-- At the boundary point `(0, 9)` of the half-plane, the end of the near arc lies clockwise to
the end of the far arc: the sign of this pair of ends is `1`, and the sign of the pair in the
other order is `-1`. -/
theorem endSign_nearParam_farParam :
    crossingPairing.endSign HalfPlaneBand.halfPlaneOrientation (pt 0 9) (fun s => nearParam (1 - s))
        (fun s => farParam (1 - s)) = 1 ∧
      crossingPairing.endSign HalfPlaneBand.halfPlaneOrientation (pt 0 9)
        (fun s => farParam (1 - s)) (fun s => nearParam (1 - s)) = -1 := by
  have hcw : IsQuantumBracelet.IsClockwiseAt HalfPlaneBand.halfPlaneOrientation (pt 0 9)
      (fun s => nearParam (1 - s)) (fun s => farParam (1 - s)) :=
    (clockwise_halfPlane_iff _ _ _).2 clockwise_nearParam_farParam
  have hncw : ¬ IsQuantumBracelet.IsClockwiseAt HalfPlaneBand.halfPlaneOrientation (pt 0 9)
      (fun s => farParam (1 - s)) (fun s => nearParam (1 - s)) :=
    fun h => not_clockwise_farParam_nearParam ((clockwise_halfPlane_iff _ _ _).1 h)
  have hc := isClockwiseEnd_of_isClockwiseAt _ hcw
  exact ⟨by rw [crossingPairing.endSign, if_pos hc],
    by rw [crossingPairing.endSign, if_neg (not_isClockwiseEnd_of_isClockwiseAt _ hcw hncw),
      if_pos hc]⟩

open Classical in
/-- **The values of the pairing on two arcs.**  The near arc, from `(0, -8)` to `(0, 9)`, and
the far arc, from `(0, -10)` to `(0, 9)`, have one pair of ends at a common point, `(0, 9)`,
where the near arc lies clockwise to the far arc.  So the pairing of the near arc with the far
arc is `1` and the pairing of the far arc with the near arc is `-1`, if `(0, 9)` is a marked
point, and both are `0` otherwise. -/
theorem crossingPairing_nearParam_farParam (P : Set (EuclideanHalfSpace 2)) :
    crossingPairing HalfPlaneBand.halfPlaneOrientation P nearParam farParam =
        (if pt 0 9 ∈ P then 1 else 0) ∧
      crossingPairing HalfPlaneBand.halfPlaneOrientation P farParam nearParam =
        (if pt 0 9 ∈ P then -1 else 0) := by
  have h1 : pt 0 (-8) ≠ pt 0 9 := fun h => by
    rw [pt_eq_iff] at h
    norm_num at h
  have h2 : pt 0 (-10) ≠ pt 0 9 := fun h => by
    rw [pt_eq_iff] at h
    norm_num at h
  have h3 : pt 0 (-8) ≠ pt 0 (-10) := fun h => by
    rw [pt_eq_iff] at h
    norm_num at h
  obtain ⟨e1, e2⟩ := endSign_nearParam_farParam
  constructor
  · simp only [crossingPairing, Fintype.sum_bool, (endGerm_eq nearParam).1,
      (endGerm_eq nearParam).2, (endGerm_eq farParam).1, (endGerm_eq farParam).2, sub_zero,
      nearParam_zero, nearParam_one, farParam_zero, farParam_one, h1, h3, h2.symm, and_false,
      and_true, if_false, e1, add_zero]
  · simp only [crossingPairing, Fintype.sum_bool, (endGerm_eq nearParam).1,
      (endGerm_eq nearParam).2, (endGerm_eq farParam).1, (endGerm_eq farParam).2, sub_zero,
      nearParam_zero, nearParam_one, farParam_zero, farParam_one, h2, h3.symm, h1.symm, and_false,
      and_true, if_false, e2, add_zero]

/-- With the three marked points `(0, -10)`, `(0, -8)` and `(0, 9)`, the pairing of the near arc
with the far arc is `1`, and the pairing of the far arc with the near arc is `-1`. -/
theorem crossingPairing_threeMarks :
    crossingPairing HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks nearParam
        farParam = 1 ∧
      crossingPairing HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks farParam
        nearParam = -1 := by
  classical
  have h := crossingPairing_nearParam_farParam MullerSanity.threeMarks
  rwa [if_pos MullerBraceletSanity.pt_mem_threeMarks.2.1,
    if_pos MullerBraceletSanity.pt_mem_threeMarks.2.1] at h

/-- Something that fails: the pairing is not symmetric. -/
theorem crossingPairing_not_symmetric :
    crossingPairing HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks nearParam
        farParam ≠
      crossingPairing HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks farParam
        nearParam := by
  rw [crossingPairing_threeMarks.1, crossingPairing_threeMarks.2]
  norm_num

/-- The marked points matter: with the two marked points `(0, -10)` and `(0, -8)` only, the near
arc and the far arc have no end at a common marked point, and their pairing is `0`. -/
theorem crossingPairing_twoMarks :
    crossingPairing HalfPlaneBand.halfPlaneOrientation {pt 0 (-10), pt 0 (-8)} nearParam
      farParam = 0 := by
  classical
  rw [(crossingPairing_nearParam_farParam _).1, if_neg]
  simp only [mem_insert_iff, mem_singleton_iff, pt_eq_iff]
  norm_num

end TwoArcs

/-! ### The skein algebra -/

section Algebra

open HalfPlaneBand HalfPlaneCrossing MullerSkein MullerBraceletSanity

/-- The near arc and the far arc, as sets, are the images of the two parametrisations whose
pairing is computed above. -/
theorem nearCurve_eq_image :
    nearCurve = nearParam '' Icc 0 1 ∧ farCurve = farParam '' Icc 0 1 :=
  ⟨rfl, rfl⟩

/-- **The pairing is the exponent of the commutation of two arcs.**  In the skein algebra of
Muller of the half-plane with the three marked points, the classes `a` of the near arc and `b`
of the far arc satisfy `a * b = q ^ Λ • (b * a)`, where `Λ` is the crossing pairing of the near
arc with the far arc. -/
theorem mk_nearArc_mul_mk_farArc_eq (R : Type*) [CommRing R] (q : Rˣ) :
    mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
          (nearArc pt_mem_threeMarks) *
        mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
          (farArc pt_mem_threeMarks) =
      ((q ^ crossingPairing HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks nearParam
          farParam : Rˣ) : R) •
        (mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
            (farArc pt_mem_threeMarks) *
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
            (nearArc pt_mem_threeMarks)) := by
  rw [crossingPairing_threeMarks.1, zpow_one]
  exact mk_nearArc_mul_mk_farArc pt_mem_threeMarks countable_threeMarks R q

/-- In the other order the exponent is the pairing of the far arc with the near arc:
`b * a = q ^ Λ' • (a * b)`. -/
theorem mk_farArc_mul_mk_nearArc_eq (R : Type*) [CommRing R] (q : Rˣ) :
    mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
          (farArc pt_mem_threeMarks) *
        mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
          (nearArc pt_mem_threeMarks) =
      ((q ^ crossingPairing HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks farParam
          nearParam : Rˣ) : R) •
        (mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
            (nearArc pt_mem_threeMarks) *
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R q
            (farArc pt_mem_threeMarks)) := by
  rw [crossingPairing_threeMarks.2, mk_nearArc_mul_mk_farArc pt_mem_threeMarks
    countable_threeMarks R q, smul_smul, ← Units.val_mul, zpow_neg_one, inv_mul_cancel,
    Units.val_one, one_smul]

/-- **The pairing and the class of Muller of two arcs.**  At `q = v ^ 2`, the class of Muller of
the near arc and the far arc together, each with weight `1`, is `v ^ (-Λ) • (a * b)`, where `Λ`
is the crossing pairing of the near arc with the far arc. -/
theorem isBraceletClass_nearCurve_add_farCurve_iff (R : Type*) [CommRing R] (v : Rˣ)
    (x : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)) :
    IsBraceletClass HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R v
        (Finsupp.single nearCurve 1 + Finsupp.single farCurve 1) x ↔
      x = ((v ^ (-crossingPairing HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks
          nearParam farParam) : Rˣ) : R) •
        (mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
            (nearArc pt_mem_threeMarks) *
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
            (farArc pt_mem_threeMarks)) := by
  rw [QuantumBraceletSanity.isBraceletClass_nearCurve_add_farCurve_iff' R v one_ne_zero
    one_ne_zero, crossingPairing_threeMarks.1, mul_one, pow_one, pow_one, pow_one, zpow_neg_one]

end Algebra

end Skein.CrossingPairingSanity
