import Canon.Lemmas.Links2.ClosedBraid.TwoStrands
import Canon.Published2.ChordSeries.TrivialSeries
import Canon.Published2.ClosedBraid.Closing

/-!
# Tests for the closing map of series on the strands of a braid
-/

noncomputable section

namespace Published2.ClosedBraidTest

open StrandChord ClosedBraid ClosedBraid.TwoStrands CompletedChordAlgebra
open StrandChord.Diagram (chord)

/-! ### Joining the strands -/

section Pattern

/-- Three strands whose permutation sends each place of the bottom to the next place of the top form
one circle. Down from the place `0` of the top one arrives at the place `2` of the bottom. -/
theorem walk_finRotate (h : ∀ i, ∃! c : Fin 1, (finRotate 3).SameCycle ((fun _ => 0) c) i) :
    (pattern (finRotate 3) (fun _ => 0) h).walk = fun _ =>
      [(.inl 0, false), (.inr 2, true), (.inl 2, false), (.inr 1, true), (.inl 1, false),
        (.inr 0, true)] := by
  have hp : Function.minimalPeriod ((finRotate 3)⁻¹ : Equiv.Perm (Fin 3)) 0 = 3 :=
    Function.minimalPeriod_eq_prime (hp := ⟨Nat.prime_three⟩)
      (by rw [Function.IsPeriodicPt]; decide) (by decide)
  funext c
  change strandsAlong _ ((List.range (Function.minimalPeriod _ 0)).map _) = _
  rw [hp]
  decide +revert

/-- The trivial braid closes to one circle for each strand. -/
theorem walk_one (n : ℕ) (h : ∀ i, ∃! c : Fin n, (1 : Equiv.Perm (Fin n)).SameCycle (id c) i) :
    (pattern 1 id h).walk = fun c => [(.inl c, false), (.inr c, true)] := by
  funext c
  have hp : Function.minimalPeriod ((1 : Equiv.Perm (Fin n))⁻¹ : Equiv.Perm (Fin n)) c = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 rfl
  change strandsAlong _ ((List.range (Function.minimalPeriod _ c)).map _) = _
  rw [hp]
  rfl

/-- The trivial braid on two strands does not close to one circle. -/
theorem not_one_circle (b : Fin 1 → Fin 2) :
    ¬ ∀ i, ∃! c, (1 : Equiv.Perm (Fin 2)).SameCycle (b c) i := fun h => by
  obtain ⟨c, hc, -⟩ := h 0
  obtain ⟨d, hd, -⟩ := h 1
  rw [Equiv.Perm.sameCycle_one] at hc hd
  rw [Subsingleton.elim d c, hc] at hd
  exact absurd hd (by decide)

end Pattern

/-! ### Trivial braids -/

section Trivial

open ChordSeries

variable {R : Type*} [CommRing R]

/-- Closing the series without chords gives the series without chords. -/
theorem closureSeries_one {ι : Type*} [DecidableEq ι] {k : ℕ} (P : ClosingPattern ι k) :
    P.closureSeries R 1 = framedTrivialSeries R k := by
  have hw : ChordClosure.word 1 P.walk = fun _ => [] := funext fun c => by
    rw [ChordClosure.word, List.map_eq_nil_iff, ChordClosure.ends, List.flatMap_eq_nil_iff]
    intro x _
    rw [show (1 : Diagram ι).count x.1 = 0 from rfl]
    split <;> rfl
  have hc : P.close 1 = emptyDiagram k := by
    rw [ClosingPattern.close, emptyDiagram]
    congr 1
  funext d
  refine Subtype.ext ?_
  change P.closure R (GradedCompletion.component _ d 1) = if d = 0 then emptyClass R k else 0
  rw [GradedCompletion.component_one]
  split_ifs with h
  · rw [← map_one (ChordAlgebra.of R ι), P.closure_of, hc, emptyClass,
      show Raw.points (1 : Diagram ι).chords = ∅ from rfl, Finset.filter_empty, Finset.card_empty,
      pow_zero, one_smul]
  · exact map_zero _

/-- The closing map in one formula. -/
theorem closing_apply {n k : ℕ} (Φ : (CompletedChordAlgebra R (Fin 3))ˣ) (s : Equiv.Perm (Fin n))
    (b : Fin k → Fin n) (hb : ∀ i, ∃! c, s.SameCycle (b c) i) (x : CompletedChordAlgebra R (Fin n)) :
    closing Φ s b hb x = (pattern s b hb).closureSeries R ((underMaxima Φ n).val *
      StrandPlacement.placeSeries R Function.Embedding.inl x *
        permute R (s.sumCongr 1) (underMaxima Φ n)⁻¹.val) := rfl

/-- Without associators there are no moves of brackets. -/
theorem underMaxima_one (n : ℕ) : underMaxima (R := R) 1 n = 1 := by
  simp [underMaxima]

/-- Without associators the strands are only joined. -/
theorem closing_one_left {n k : ℕ} (s : Equiv.Perm (Fin n)) (b : Fin k → Fin n)
    (hb : ∀ i, ∃! c, s.SameCycle (b c) i) (x : CompletedChordAlgebra R (Fin n)) :
    closing 1 s b hb x =
      (pattern s b hb).closureSeries R (StrandPlacement.placeSeries R Function.Embedding.inl x) := by
  rw [closing_apply, underMaxima_one, inv_one, Units.val_one, one_mul, map_one, mul_one]

/-- A trivial braid closes to an unlink in a plane, which has no chords whatever the series `Φ` is:
the moves of brackets above and below cancel. -/
theorem closing_one (Φ : (CompletedChordAlgebra R (Fin 3))ˣ) (n : ℕ)
    (h : ∀ i, ∃! c : Fin n, (1 : Equiv.Perm (Fin n)).SameCycle (id c) i) :
    closing Φ 1 id h 1 = framedTrivialSeries R n := by
  rw [closing_apply, map_one, mul_one, Equiv.Perm.sumCongr_one, permute_one, Units.mul_inv,
    closureSeries_one]

end Trivial

/-! ### Two strands in one circle -/

section TwoStrands

/-- The strands of the braid are run through downwards. -/
theorem pattern_swap : pattern (Equiv.swap 0 1) (fun _ => 0) isOneCircle = circle := by
  refine pattern_ext (funext fun c => ?_)
  change strandsAlong _ ((List.range (Function.minimalPeriod _ 0)).map _) = _
  rw [minimalPeriod_swap]
  decide +revert

/-- Under the maximum of the strand `1` of a braid on three strands the strand `0` is the first
word, the strand `1` the second and its returning strand the third; the other strands do not take
part. -/
theorem words_one : words (1 : Fin 3) =
    Sum.elim ![some 0, some 1, none] ![none, some 2, none] := by
  decide

/-- On two strands there is one move of brackets under the maxima: that of the two strands and the
strand that returns to the place `1`. -/
theorem underMaxima_two {R : Type*} [CommRing R] (Φ : (CompletedChordAlgebra R (Fin 3))ˣ) :
    underMaxima Φ 2 = Units.map (StrandPlacement.placeSeries R moved).toMonoidHom Φ := by
  rw [StrandPlacement.placeSeries_eq_pull (f := words (1 : Fin 2)) R
    (fun i a => by revert i a; decide)]
  exact mul_one _

/-- Without associators a chord diagram of order two is placed on the strands of the braid and
closed. -/
theorem crossing_closing_diagram {n : ℕ} {s : Equiv.Perm (Fin n)} {b : Fin 1 → Fin n}
    {hb : ∀ i, ∃! c, s.SameCycle (b c) i} {P : ClosingPattern (Strand n) 1}
    (hP : pattern s b hb = P) {D : Diagram (Fin n)} (hD : D.degree = 2) {E : Diagram (Strand n)}
    (hE : StrandPlacement.placeDiagram Function.Embedding.inl D = E) {m : ℕ}
    (hm : downEnds P E = m) :
    crossing (closing 1 s b hb (ofDiagram ℚ D)) =
      (-1) ^ m * if P.close E = CrossedChords.crossed then 1 else 0 := by
  have h : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Strand n)) 2
      (StrandPlacement.placeSeries ℚ Function.Embedding.inl (ofDiagram ℚ D)) =
      ChordAlgebra.of ℚ _ E := by
    refine (component_pull ℚ _ 2 _).trans ?_
    rw [ofDiagram, GradedCompletion.component_ofHomogeneous, if_pos hD.symm, ← hE]
    exact StrandPlacement.place_of ℚ _ _
  rw [closing_one_left, hP]
  change CrossedChords.coefficient ℚ (ChordSeries.unframe ℚ 1 (P.closure ℚ
    (GradedCompletion.component _ 2 _))) = _
  have hc : ∀ D, CrossedChords.coefficient ℚ (ChordSeries.unframe ℚ 1 (ChordDiagram.Space.of ℚ D)) =
      if D = CrossedChords.crossed then 1 else 0 := fun _ => Finsupp.single_apply
  rw [h, ClosingPattern.closure_of, ← downEnds, hm, map_zsmul, map_zsmul, hc, zsmul_eq_mul]
  norm_num

/-- Three strands joined to one circle in the order `0, 2, 1`. -/
def circleThree : ClosingPattern (Strand 3) 1 where
  walk := fun _ => [(.inl 0, false), (.inr 2, true), (.inl 2, false), (.inr 1, true),
    (.inl 1, false), (.inr 0, true)]
  sum_count := by decide

/-- Down the strand `0` of the braid one comes next to the strand `2` and then to the strand `1`:
the order in which chords are attached to the strands decides whether they cross. -/
theorem crossing_closing_three
    (h : ∀ i, ∃! c : Fin 1, (finRotate 3).SameCycle ((fun _ => 0) c) i) :
    crossing (closing 1 (finRotate 3) (fun _ => 0) h (ofDiagram ℚ (chord 0 1 * chord 0 2))) = 0 ∧
      crossing (closing 1 (finRotate 3) (fun _ => 0) h (ofDiagram ℚ (chord 0 2 * chord 0 1))) = 1 := by
  have hP : pattern (finRotate 3) (fun _ => 0) h = circleThree := pattern_ext (walk_finRotate h)
  constructor
  · rw [crossing_closing_diagram hP (by decide) rfl rfl, if_neg (by decide), mul_zero]
  · rw [crossing_closing_diagram hP (by decide) rfl (m := 4) (by decide), if_pos (by decide)]
    norm_num

/-- Two parallel chords between the strands of the braid cross each other on the circle. -/
theorem crossing_closing_parallel : crossing (closing 1 (Equiv.swap 0 1) (fun _ => 0) isOneCircle
    (ofDiagram ℚ (chord 0 1 * chord 0 1))) = 1 := by
  rw [crossing_closing_diagram pattern_swap (by decide) rfl (m := 4) (by decide), if_pos (by decide)]
  norm_num

/-- The moves of brackets under the maxima and over the minima do not cancel when the strands are
exchanged between them: the term of degree two of `phi` gives parallel chords above and crossing
ones below. -/
theorem crossing_closing_phi :
    crossing (closing phi (Equiv.swap 0 1) (fun _ => 0) isOneCircle 1) = 1 := by
  have h : (underMaxima phi 2).val =
      StrandPlacement.placeSeries ℚ moved (phi ^ (1 : ℤ)).val := by
    rw [underMaxima_two, zpow_one]
    rfl
  have h' : (underMaxima phi 2)⁻¹.val =
      StrandPlacement.placeSeries ℚ moved (phi ^ (-1 : ℤ)).val := by
    rw [underMaxima_two, ← map_inv, zpow_neg_one]
    rfl
  have h3 : downEnds circle (StrandPlacement.placeDiagram
      (moved.trans (Equiv.Perm.sumCongr (Equiv.swap 0 1) 1).toEmbedding) two) = 3 := by decide
  rw [closing_apply, pattern_swap, map_one, mul_one, h, h', permute_placeSeries,
    crossing_closureSeries _ _ (.inl rfl) (.inr rfl), weight_eq, weight_eq, if_neg (by decide),
    if_pos (by decide), h3]
  norm_num

end TwoStrands

end Published2.ClosedBraidTest

end
