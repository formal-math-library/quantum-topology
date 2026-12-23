import Canon.Jacobi.KnotCorrectedSeries
import Canon.Lemmas.Links2.LinkIntegral.GaussIntegral
import Canon.Lemmas.Links2.LinkIntegral.LowDegree
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Published2.JacobiDiagram.ConnSumSeries.Sanity
import Canon.Published2.LinkIntegral.Framing
import Canon.Published2.LinkIntegral.Series.Sanity

/-!
# Tests for the corrected series of a link

The corrected series of a knot is the one of the library, and the corrected series of a link with
two components has the linking number in degree one.
-/

namespace Published2.LinkIntegral.FramingSanity

open Jacobi Published2.JacobiDiagram

variable {S : Type} [Fintype S]

/-! ### Parts of degree one -/

section Degree

variable {k : Type} [Field k] [CharZero k]

/-- A chord put on the circle `s` of two circles without chords. -/
theorem connSum_circleChord (s : Fin 2) :
    TangleSpace.connSum k (fun _ => SiteKind.circle) s (Or.inr rfl) (circleChord k)
        (TangleSpace.of k _ (TangleDiagram.empty (Fin 2))) =
      TangleSpace.of k _ (IntegralSanity.chordBetween s s) := by
  rw [circleChord, TangleSpace.connSum_of_of]
  refine (TangleSpace.of_iso ⟨(Equiv.equivOfIsEmpty _ _ : Empty ⊕ Empty ≃ Fin 0),
    Equiv.sumEmpty (Fin 2) Empty, ?_, fun t => SiteKind.SameLegs.of_eq _ ?_⟩).symm
  · ext z
    rcases z with ⟨v, -⟩ | l
    · exact v.elim0
    · change Fin 2 at l
      fin_cases l <;> rfl
  · fin_cases s <;> fin_cases t <;> rfl

/-- The terms of degree one of a family of series acting on a link with two components. -/
theorem connSumAll_term_one
    (a : Fin 2 → GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle))
    (ha : ∀ i, GradedCompletion.component _ 0 (a i) = 1) (x : GradedCompletion.space
      (TangleSpace.degreePart k fun _ : Fin 2 => SiteKind.circle)) :
    (connSumAll k (fun _ => Or.inr rfl) a x).1 1 = x.1 1 +
      (TangleSpace.connSum k _ 0 (Or.inr rfl) (GradedCompletion.component _ 1 (a 0)) (x.1 0) +
        TangleSpace.connSum k _ 1 (Or.inr rfl) (GradedCompletion.component _ 1 (a 1)) (x.1 0)) := by
  rw [ConnSumSeriesSanity.connSumAll_two, ConnSumSeriesSanity.connSumSeries_term_one,
    ConnSumSeriesSanity.connSumSeries_term_one, ConnSumSeriesSanity.connSumSeries_term_zero, ha, ha,
    ClosedSpace.one_def]
  simp only [TangleSpace.connSum_empty_left]
  abel

end Degree

/-! ### The corrected series -/

section Corrected

open scoped Manifold

variable {k : Type} [Field k] [CharZero k] [Algebra ℝ k]

/-- For a knot the Gauss integral is the one of the library. -/
theorem gaussIntegral_knot (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    gaussIntegral (K 0) = gaussSelfLinking K :=
  integral_singleChord (K 0)

/-- On every component the integral of the diagram with one chord on it is the Gauss integral of
the component. -/
theorem integral_chordBetween_self {m : ℕ} (i : Fin m) (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) :
    integral gaussForm (IntegralSanity.chordBetween i i) {Sum.inr 0} γ = gaussIntegral (γ i) := by
  have hs : ∀ l, (IntegralSanity.chordBetween i i).site l = i := fun l => by
    change Fin 2 at l
    fin_cases l
    exacts [(IntegralSanity.site_chordBetween i i).1, (IntegralSanity.site_chordBetween i i).2]
  have hp (x : (Fin 2 → ℝ) × (Fin 0 → EuclideanSpace ℝ (Fin 3))) :
      vertexPoint (IntegralSanity.chordBetween i i) γ x = vertexPoint
        (Diagram.singleChord.toTangleDiagram fun v => v.elim0) (fun _ => γ i) x := by
    funext a
    rcases a with v | l
    · exact v.elim0
    · exact congrArg (fun j => γ j (x.1 l)) (hs l)
  have hdom : configurationSpace (IntegralSanity.chordBetween i i) γ = configurationSpace
      (Diagram.singleChord.toTangleDiagram fun v => v.elim0) fun _ => γ i := by
    have hl : (IntegralSanity.chordBetween i i).legs i = [0, 1] := by simp
    ext x
    refine and_congr_right fun _ => and_congr ⟨fun H _ => ?_, fun H s => ?_⟩
      (iff_of_eq (congrArg Function.Injective (hp x)))
    · obtain ⟨r, hr, h⟩ := H i
      exact ⟨r, (congrArg (List.IsRotated r) hl).mp hr, h⟩
    · by_cases h : s = i
      · obtain ⟨r, hr, h'⟩ := H ()
        exact ⟨r, (congrArg (List.IsRotated r) (h ▸ hl)).mpr hr, h'⟩
      · exact ⟨[], by simp [h], List.Pairwise.nil⟩
  show ∫ x in configurationSpace (IntegralSanity.chordBetween i i) γ, _ = _
  rw [hdom]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  refine (IntegralSanity.configurationForm_chordBetween i i gaussForm γ x).trans ?_
  exact (IntegralSanity.configurationForm_chordBetween (0 : Fin 1) 0 gaussForm (fun _ => γ i)
    x).symm

/-- When the Gauss integrals of all the components vanish, nothing is corrected. -/
theorem correctedSeries_of_gaussIntegral_eq_zero [LinearOrder S]
    {γ : S → ℝ → EuclideanSpace ℝ (Fin 3)} (h : ∀ i, gaussIntegral (γ i) = 0) :
    correctedSeries k γ = series k γ := by
  simp [correctedSeries, h, GradedCompletion.exp_zero, ← Pi.one_def]

/-- For a knot it is the corrected series of the library. -/
theorem correctedSeries_knot (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (correctedSeries k fun _ : Unit => K 0).1 =
      fun d => GradedCompletion.component _ d (anomalyCorrectedSeries k K) := by
  have h : series k (fun _ : Unit => K 0) = ⟨fun d => GradedCompletion.component _ d
      (knotConfigurationSeries k K), (knotConfigurationSeries k K).2⟩ :=
    Subtype.ext (funext (SeriesSanity.series_knot k K))
  rw [correctedSeries, h, anomalyCorrectedSeries, correctByAnomaly, mul_comm,
    ← ConnSumSeriesSanity.connSumSeries_circle,
    ← ConnSumSeriesSanity.connSumAll_mulSingle fun _ => Or.inr rfl, gaussIntegral_knot]
  congr 4

/-- In degree one the correction takes half of the Gauss integral of a curve times the chord off the
series. -/
theorem correctedSeries_term_one_curve (c : ℝ → EuclideanSpace ℝ (Fin 3)) :
    (correctedSeries k fun _ : Unit => c).1 1 = (series k fun _ : Unit => c).1 1 -
      algebraMap ℝ k (gaussIntegral c / 2) • circleChord k := by
  refine (connSumAll_exp_term_one _ _ (term_zero k _)).trans ?_
  rw [map_smul, component_one_bottTaubesAnomaly, neg_div, map_neg, neg_smul, sub_eq_add_neg]

/-- The part of degree one of the corrected series of a link with two components is the chord
between them, with their linking number. -/
theorem correctedSeries_term_one (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) :
    (correctedSeries k L).1 1 =
      (L.linkingNumber 0 1 : k) • TangleSpace.of k _ (IntegralSanity.chordBetween 0 1) := by
  have h0 : (series k L).1 0 = TangleSpace.of k _ (TangleDiagram.empty (Fin 2)) :=
    SeriesSanity.term_zero k L
  have h1 : (series k L).1 1 = _ := SeriesSanity.term_one k L
  rw [correctedSeries, connSumAll_term_one _ fun i => GradedCompletion.component_zero_exp _, h0, h1,
    integral_chordBetween_self 0 L, integral_chordBetween_self 1 L]
  simp only [GradedCompletion.component_one_exp, map_smul, LinearMap.smul_apply,
    component_one_bottTaubesAnomaly, connSum_circleChord, neg_div, map_neg, neg_smul,
    LinearMap.neg_apply]
  abel

end Corrected

end Published2.LinkIntegral.FramingSanity
