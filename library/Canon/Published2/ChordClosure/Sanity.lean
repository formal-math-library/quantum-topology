import Canon.Lemmas.Kontsevich.Combinatorial.GroupLike
import Canon.Lemmas.StrandChord.GlueAlgebra
import Canon.Published2.ChordClosure
import Canon.StrandChord.SignChange

/-!
# Tests for the closing map of chord diagrams
-/

namespace Published2.ChordClosureTest

open StrandChord ChordDiagram

/-! ### Two strands -/

section TwoStrands

/-- Two strands joined into one circle, the first run through upwards, the second upwards or
downwards. -/
def two (up : Bool) : ClosingPattern (Fin 2) 1 := ⟨fun _ => [(0, true), (1, up)], by decide +revert⟩

/-- Two strands closed to two circles. -/
def apart : ClosingPattern (Fin 2) 2 := ⟨fun c => [(c, true)], by decide⟩

/-- A circle may run through no strand. -/
theorem exists_walk_eq_nil : ∃ P : ClosingPattern (Fin 1) 2, P.walk 1 = [] :=
  ⟨⟨![[(0, true)], []], by decide⟩, rfl⟩

/-- Every strand lies on exactly one circle. -/
theorem exists_mem_walk {ι : Type*} [DecidableEq ι] {k : ℕ} (P : ClosingPattern ι k) (s : ι) :
    ∃! c, s ∈ (P.walk c).map Prod.fst := by
  obtain ⟨comp, -, hc, -⟩ := ChordClosure.exists_comp_up P.sum_count
  exact ⟨comp s, (hc s _).2 rfl, fun c h => ((hc s c).1 h).symm⟩

/-- The two chords that join the first strand to the second without crossing. -/
def ladder : Diagram (Fin 2) := Diagram.chord 0 1 * Diagram.chord 0 1

/-- Two parallel chords become crossing when both strands are run through upwards, and stay parallel
when the second one is run through downwards.  On two circles they join the circles. -/
theorem close_ladder : (two true).close ladder = .mk (fun _ => [0, 1, 0, 1]) (by decide) ∧
    (two false).close ladder = .mk (fun _ => [0, 1, 1, 0]) (by decide) ∧
    apart.close ladder = .mk (fun _ => [0, 1]) (by decide) := by
  decide

/-- The two closed diagrams on one circle are different. -/
theorem close_ladder_ne : (two true).close ladder ≠ (two false).close ladder := by decide

variable (R : Type*) [CommRing R]

/-- The end of a chord on a strand run through backwards gives a sign. -/
theorem closure_chord (up : Bool) : (two up).closure R (.of R (Fin 2) (Diagram.chord 0 1)) =
    (if up then 1 else -1 : ℤ) • Space.of R (.mk (fun _ => [0, 0]) (by decide)) := by
  rw [ClosingPattern.closure_of]
  congr 2
  · decide +revert
  · decide +revert

end TwoStrands

/-! ### The combinatorial Kontsevich integral -/

section Integral

variable {ι : Type*} [DecidableEq ι] {k : ℕ} (R : Type*) [CommRing R]

/-- The series with one term goes to the series with one term, the closure of that term. -/
theorem closureSeries_ofHomogeneous (P : ClosingPattern ι k) {d : ℕ} (x : ChordAlgebra.degreePart R ι d)
    (e : ℕ) : (P.closureSeries R (GradedCompletion.ofHomogeneous _ d x)).term e =
      if e = d then P.closure R x else 0 := by
  change P.closure R (GradedCompletion.component _ e (GradedCompletion.ofHomogeneous _ d x)) = _
  rw [GradedCompletion.component_ofHomogeneous]
  split_ifs
  · rfl
  · exact map_zero _

/-- The closing map, by turning over the strands run through upwards and joining them downwards. -/
theorem closure_eq_closures (P : ClosingPattern ι k) (comp : ι → Fin k) (up : ι → Bool)
    (hc : ∀ s i, s ∈ (P.walk i).map Prod.fst ↔ comp s = i)
    (hn : ∀ i, ((P.walk i).map Prod.fst).Nodup) (hu : ∀ i, ∀ x ∈ P.walk i, up x.1 = x.2) :
    P.closure R = ChordAlgebra.closures R comp (fun c => (P.walk c).map Prod.fst) ∘ₗ
      ChordAlgebra.glue R (fun s => (s, 0)) up := by
  refine LinearMap.ext_on_range (ChordAlgebra.span_range_of R) fun D => ?_
  rw [P.closure_of, LinearMap.comp_apply]
  exact (ChordClosure.closures_glue_of R P.sum_count D comp up hc hn hu).symm

/-- A strand run through backwards is one that is reversed first, with the sign of the operation
`S` of the source. -/
theorem closure_signChange {p : ℕ} (P Q : ClosingPattern (Fin p) k) (i : Fin p)
    (h : ∀ c, Q.walk c = (P.walk c).map fun x => (x.1, xor (decide (x.1 = i)) x.2)) :
    Q.closure R = P.closure R ∘ₗ signChange R p i := by
  obtain ⟨comp, up, hc, hn, hu⟩ := ChordClosure.exists_comp_up P.sum_count
  have hQ : ∀ c, (Q.walk c).map Prod.fst = (P.walk c).map Prod.fst := fun c => by
    rw [h, List.map_map, Function.comp_def]
  have hs : Function.Injective fun s : Fin p => (s, 0) := fun _ _ h => (Prod.mk.inj h).1
  rw [closure_eq_closures R P comp up hc hn hu,
    closure_eq_closures R Q comp (fun s => xor (decide (s = i)) (up s))
      (fun s c => by rw [hQ, hc]) (fun c => by rw [hQ]; exact hn c) fun c x hx => ?_,
    signChange, ChordAlgebra.liftLinear_turnLine, LinearMap.comp_assoc]
  · simp only [hQ]
    congr 1
    refine LinearMap.ext fun x => (ChordAlgebra.glue_glue R hs hs _ _ hs (fun _ => rfl)
      (fun a b _ hlt => (lt_irrefl _ hlt).elim) (fun _ => rfl) x).symm
  · rw [h] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [hu c y hy]

private theorem count_eq {l : List ι} (h : l.Nodup) {s : ι} {p : Prop} [Decidable p]
    (hp : s ∈ l ↔ p) : l.count s = if p then 1 else 0 :=
  h.count.trans (if_congr hp rfl rfl)

open Kontsevich

/-- The components of a parenthesised diagram, as a way to join the strands at its cuts. -/
noncomputable def components (D : ParenthesizedDiagram k) : ClosingPattern D.Strand k where
  walk c := (D.strandsAlong c).map fun s => (s, D.isUp s.1)
  sum_count s := by
    refine (Finset.sum_congr rfl fun c _ => ?_).trans
      ((Finset.sum_ite_eq Finset.univ (D.componentOf s) fun _ => 1).trans
        (if_pos (Finset.mem_univ _)))
    rw [List.map_map, Function.comp_def, List.map_id']
    exact count_eq (D.nodup_strandsAlong c) (D.mem_strandsAlong_iff s c)

/-- The combinatorial Kontsevich integral of a link diagram is obtained by closing up the product of
the elements of its levels along the components. -/
theorem combinatorialIntegral_eq [Algebra ℚ R] (D : ParenthesizedDiagram k)
    (Φ : CompletedChordAlgebra R (Fin 3)) : D.combinatorialIntegral Φ =
      (components D).closureSeries R (List.ofFn (D.levelValue Φ)).prod := by
  have hw : ∀ c, ((components D).walk c).map Prod.fst = D.strandsAlong c := fun c => by
    rw [components, List.map_map, Function.comp_def, List.map_id']
  funext d
  refine Subtype.ext ?_
  change ChordAlgebra.closures R D.componentOf D.strandsAlong
    (GradedCompletion.component _ d (D.composite Φ)) = (components D).closure R _
  rw [closure_eq_closures R (components D) D.componentOf (fun s => D.isUp s.1)
    (fun s i => by rw [hw]; exact D.mem_strandsAlong_iff s i)
    (fun i => by rw [hw]; exact D.nodup_strandsAlong i) (fun i x hx => by
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
      rfl), LinearMap.comp_apply, ParenthesizedDiagram.composite,
    CompletedChordAlgebra.component_glue]
  simp only [hw]

end Integral

end Published2.ChordClosureTest
