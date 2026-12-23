import Canon.Associator.Drinfeld.Sanity
import Canon.Lemmas.Links2.ClosedBraid.Braid
import Canon.Published2.ClosedBraid.Closing.Sanity
import Canon.Published2.ClosedBraid.Series

/-!
# Tests for the series of a closed braid

The tests hold for every associator. They give the framing of a closed braid, the linking number of the
closure of the full twist, and the values of the closed braids on two strands that are knots: these are
the torus knots of type `(2, m)`.
-/

noncomputable section

namespace Published2.ClosedBraidSeriesTest

open StrandChord ClosedBraid ClosedBraid.TwoStrands Braid BraidGroup CompletedChordAlgebra
open GradedCompletion ChordDiagram
open StrandChord.Diagram (chord)

variable {R : Type} [CommRing R] [Algebra ℚ R]
  {Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))}

/-- The series of a trivial braid consists of the diagram without chords. -/
theorem series_one (hΦ : Associator.IsDrinfeldAssociator (1 : R) Φ) (n : ℕ)
    (h : ∀ i, ∃! c : Fin n, (toPerm n 1).SameCycle (id c) i) :
    series hΦ 1 id h = ChordSeries.framedTrivialSeries R n := by
  have key : ∀ s : Equiv.Perm (Fin n), s = 1 → ∀ h' : ∀ i, ∃! c : Fin n, s.SameCycle (id c) i,
      closing (isAssociator_evalChords hΦ).unit s id h' 1 = ChordSeries.framedTrivialSeries R n := by
    rintro s rfl h'
    exact ClosedBraidTest.closing_one _ n h'
  refine (congrArg (closing _ _ id h) ?_).trans (key _ (map_one _) h)
  rw [map_one]
  exact map_one _

/-- The term with one chord of the series of a knot is its framing, the exponent sum of the braid, times
half of the diagram with one chord. -/
theorem term_one_series (hΦ : Associator.IsDrinfeldAssociator (1 : R) Φ) {n : ℕ} (β : BraidGroup n)
    (b : Fin 1 → Fin n) (h : ∀ i, ∃! c, (toPerm n β).SameCycle (b c) i) :
    (series hΦ β b h).term 1 = algebraMap ℚ R ((exponentSum n β).toAdd / 2) • Space.of R theta :=
  Terms.term_one_closing_representation hΦ
    (component_zero_evalChords R 1 hΦ.groupLike.component_zero)
    (component_one_evalChords R 1 hΦ.component_one) _ _ _ β
    fun _ _ => Terms.closure_chord_one _ _ _

/-- The two circles of a trivial braid on two strands. -/
def twoCircles : ClosingPattern (Strand 2) 2 where
  walk c := [(.inl c, false), (.inr c, true)]
  sum_count := by decide

/-- The full twist of two strands closes to two circles with linking number one: the term with one chord
is the chord between them. -/
theorem term_one_fullTwist (hΦ : Associator.IsDrinfeldAssociator (1 : R) Φ)
    (h : ∀ i, ∃! c : Fin 2, (toPerm 2 (σ ⟨0, by decide⟩ ^ 2)).SameCycle (id c) i) :
    (series hΦ (σ ⟨0, by decide⟩ ^ 2) id h).term 1 =
      Space.of R (OnCircles.mk ![[0], [0]] (by decide)) := by
  have hs : toPerm 2 (σ ⟨0, by decide⟩ ^ 2) = 1 := by
    rw [map_pow, toPerm, lift_σ]
    decide
  have hP : ∀ s : Equiv.Perm (Fin 2), s = 1 → ∀ h' : ∀ i, ∃! c : Fin 2, s.SameCycle (id c) i,
      pattern s id h' = twoCircles := by
    rintro s rfl h'
    exact pattern_ext (ClosedBraidTest.walk_one 2 h')
  have hD : ∀ a c : Fin 2, a ≠ c →
      twoCircles.close (chord (.inl a) (.inl c)) = OnCircles.mk ![[0], [0]] (by decide) := by decide
  refine (Terms.term_one_closing_representation hΦ
    (component_zero_evalChords R 1 hΦ.groupLike.component_zero)
    (component_one_evalChords R 1 hΦ.component_one) _ _ _ (σ ⟨0, by decide⟩ ^ 2)
    (v := Space.of R (OnCircles.mk ![[0], [0]] (by decide))) fun a c hac => ?_).trans ?_
  · rw [hP _ hs, Terms.closure_chord _ (fun e => hac (Sum.inl_injective e)) ⟨a, .head _⟩ ⟨c, .head _⟩]
    exact congrArg (Space.of R) (hD a c hac)
  · rw [map_pow, exponentSum, lift_σ, toAdd_pow, toAdd_ofAdd]
    norm_num

/-- The term with two chords of an associator. -/
private theorem component_two_evalChords (hΦ : Associator.IsDrinfeldAssociator (1 : R) Φ) :
    component (ChordAlgebra.degreePart R (Fin 3)) 2 (evalChords R 1 Φ) = algebraMap ℚ R 24⁻¹ •
      (ChordAlgebra.of R _ (chord 0 1 * chord 1 2) - ChordAlgebra.of R _ (chord 1 2 * chord 0 1)) := by
  have h := congrArg (PowerSeries.coeff 2) (coe_evalChords R 1 Φ)
  rw [one_smul, one_smul, (Associator.DrinfeldSanity.coeff_low_eval hΦ
    (Associator.DrinfeldSanity.component_two_of_isDrinfeldAssociator hΦ) _ _).2.2, one_pow,
    ← Algebra.algebraMap_eq_smul_one, ← map_mul, ← map_mul] at h
  exact h

/-- The torus knots of type `(2, 2 j + 1)`: the coefficient of two crossing chords is the coefficient
`j (j + 1) / 2` of the Conway polynomial of the knot plus `1 / 24`, the value of the unknot with two
maxima. -/
theorem crossing_series_torus (hΦ : Associator.IsDrinfeldAssociator (1 : R) Φ) (j : ℕ)
    (h : ∀ i, ∃! c : Fin 1, (toPerm 2 (σ ⟨0, by decide⟩ ^ (2 * j + 1))).SameCycle ((fun _ => 0) c) i) :
    crossing (series hΦ (σ ⟨0, by decide⟩ ^ (2 * j + 1)) (fun _ => 0) h) =
      algebraMap ℚ R (j * (j + 1) / 2 + 1 / 24) := by
  have hs : toPerm 2 (σ ⟨0, by decide⟩ ^ (2 * j + 1)) = Equiv.swap 0 1 := by
    have h0 : toPerm 2 (σ ⟨0, by decide⟩) = Equiv.swap 0 1 := by
      rw [toPerm, lift_σ]
      decide
    rw [map_pow, h0, pow_succ, pow_mul, pow_two, Equiv.swap_mul_self, one_pow, one_mul]
  obtain ⟨x0, -, x2⟩ := Terms.component_representation_pow hΦ (2 * j + 1)
  have key : ∀ s : Equiv.Perm (Fin 2), s = Equiv.swap 0 1 →
      ∀ (h' : ∀ i, ∃! c : Fin 1, s.SameCycle ((fun _ => 0) c) i) (x : CompletedChordAlgebra R (Fin 2)),
      closing (isAssociator_evalChords hΦ).unit s (fun _ => 0) h' x =
        closing (isAssociator_evalChords hΦ).unit (Equiv.swap 0 1) (fun _ => 0) isOneCircle x := by
    rintro s rfl h' x
    rfl
  refine (congrArg crossing (key _ hs h _)).trans ((Terms.crossing_closing
    (component_zero_evalChords R 1 hΦ.groupLike.component_zero)
    (component_one_evalChords R 1 hΦ.component_one) (component_two_evalChords hΦ)
    (c := algebraMap ℚ R ((2 * j + 1 : ℕ) ^ 2 / 8)) ?_ ?_).trans ?_)
  · rw [Terms.component_toCompleted, x0, map_one]
  · rw [Terms.component_toCompleted, x2, map_smul, map_mul, Terms.toChordAlgebra_chord, map_mul]
  · rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, ← map_sub]
    congr 1
    push_cast
    ring

end Published2.ClosedBraidSeriesTest

end
