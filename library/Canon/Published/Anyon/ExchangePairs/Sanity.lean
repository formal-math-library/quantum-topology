import Canon.Anyon.MeasurementOnly.Layout.Sanity
import Canon.Lemmas.Anyon.TeleportAttempt
import Canon.Published.Anyon.ExchangePairs

/-!
# Tests for the exchange of two anyons by measurements

* When the inner two of the four anyons are in the vacuum and each attempt succeeds, the protocol
  turns a state into a multiple of its image under the braiding of the outer two, or under the
  inverse braiding, with the inner two again in the vacuum.
* A failed attempt is undone by a measurement of the pair that was in the vacuum before, and then
  made again.
-/

namespace Published.Anyon.ExchangePairsSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory _root_.Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- The pairs that are measured when each attempt succeeds: first `12`, `24` and `23` for the
braiding, and `24`, `12` and `23` for its inverse. -/
theorem next_replicate [IsFusion ℂ C] (ε : Bool) :
    (List.range 4).map (fun n =>
        (exchangeProtocol C ε).next (List.replicate n (SimpleClass.unit ℂ C))) =
      if ε then [some (0, 1), some (1, 3), some (1, 2), none]
      else [some (1, 3), some (0, 1), some (1, 2), none] := by
  cases ε <;> simp [List.range_succ, exchangeProtocol, Measurement.seq, forcedMeasurement,
    List.replicate_succ, Measurement.after]

/-- A forced measurement that is followed by another protocol ends at once if the first attempt
succeeds. If it fails, the measurement starts again after the next outcome. -/
theorem seq_forced [IsFusion ℂ C] (f : Bool → Fin 4 × Fin 4)
    (q : List (SimpleClass C) → Option (Fin 4 × Fin 4)) (h : List (SimpleClass C)) :
    let p := fun h => ((forcedMeasurement C).next h).map f
    Measurement.seq p q (SimpleClass.unit ℂ C :: h) = q h ∧
      ∀ c ≠ SimpleClass.unit ℂ C, ∀ e, Measurement.seq p q (c :: e :: h) =
        Measurement.seq p q h := by
  intro p
  have h1 : p [] = some (f true) := by simp [p, forcedMeasurement]
  constructor
  · have h2 : Measurement.after p (SimpleClass.unit ℂ C) [] = none := by
      simp [p, forcedMeasurement, Measurement.after]
    simp only [Measurement.seq, h1, Measurement.seq_of_eq_none h2]
  · intro c hc e
    have h2 : Measurement.after p c [] = some (f false) := by
      simp [p, forcedMeasurement, Measurement.after, hc]
    have h3 : Measurement.after (Measurement.after p c) e = p := by
      funext h
      exact congrArg (fun P : AdaptiveProtocol Bool (SimpleClass C) => (P.next h).map f)
        (forcedMeasurement_afterFirst (C := C) c e)
    simp only [Measurement.seq, h1, h2, h3]

/-- After a failed attempt the pair is measured that was in the vacuum before, and then, whatever
the outcome, the attempt is made again. -/
theorem next_failure [IsFusion ℂ C] (ε : Bool) (n : Fin 3) {c : SimpleClass C}
    (hc : c ≠ SimpleClass.unit ℂ C) :
    (exchangeProtocol C ε).next (List.replicate n (SimpleClass.unit ℂ C) ++ [c]) =
        some ((if ε then ![(1, 2), (0, 1), (1, 3)] else ![(1, 2), (1, 3), (0, 1)]) n) ∧
      ∀ e h, (exchangeProtocol C ε).next
          (List.replicate n (SimpleClass.unit ℂ C) ++ c :: e :: h) =
        (exchangeProtocol C ε).next (List.replicate n (SimpleClass.unit ℂ C) ++ h) := by
  constructor
  · cases ε <;> fin_cases n <;> simp [exchangeProtocol, Measurement.seq, forcedMeasurement,
      List.replicate_succ, Measurement.after, hc]
  · intro e h
    have h3 : (forcedMeasurement C).next (c :: e :: h) = (forcedMeasurement C).next h :=
      congrArg (fun P : AdaptiveProtocol Bool (SimpleClass C) => P.next h)
        (forcedMeasurement_afterFirst (C := C) c e)
    cases ε <;> fin_cases n <;>
      simp [exchangeProtocol, List.replicate_succ, seq_forced, hc, h3]

/-- **The three measurements exchange the outer anyons**: after the creation of the inner pair the
vacuum projections of the three pairs make a multiple of the braiding or of its inverse, with the
inner pair restored. -/
theorem applyHistory_exchangeProtocol [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C]
    [IsUnitaryBraidedFusion C] [IsCStarFusion C] (a : C) [Simple a] (ε : Bool) :
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ p : UnitaryDual a,
      let row : chargeObj (fun _ : Fin 2 => a) ⟶ chargeObj ![a, p.dual, a, a] :=
        prepare [.anyon ‹Simple a›, .pairDualFirst ‹Simple a› p, .anyon ‹Simple a›]
      ∀ {t : C} (ψ : t ⟶ chargeObj (fun _ : Fin 2 => a)),
        (exchangeProtocol C ε).applyHistory
          (fun ij c φ => φ ≫ segmentProj c ![a, p.dual, a, a] ij.1 ij.2)
          (List.replicate 3 (SimpleClass.unit ℂ C)) (ψ ≫ row) =
            μ • ((ψ ≫ exchange a ε) ≫ row) := by
  obtain ⟨μ, hμ, h⟩ := LayoutSanity.source_braiding (a := a) ε
  refine ⟨μ, hμ, fun p => ?_⟩
  intro row t ψ
  have := congrArg (ψ ≫ ·) (h p)
  cases ε <;> simpa [exchangeProtocol, Measurement.seq, forcedMeasurement,
    List.replicate_succ, Measurement.after, AdaptiveProtocol.applyHistory,
    AdaptiveProtocol.afterFirst] using this

end Published.Anyon.ExchangePairsSanity
