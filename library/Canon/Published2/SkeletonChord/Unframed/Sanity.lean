/-
Tests for the unframed chord diagrams on lines and circles.
-/
import Canon.Published2.SkeletonChord.Unframed
import Canon.Topology.Knot.FiniteType.ChordDiagram.Algebra.Sanity

/-!
# Tests for the unframed chord diagrams on lines and circles

* The spaces are the homogeneous parts of the library's graded space.
* The projection from the framed diagrams is onto, and its kernel is spanned by the classes of the
  diagrams with an isolated chord.
* Values: one chord on a line is zero, two crossed chords on a line and chords between two lines are
  not; without lines and circles nothing is divided out.
* The universal property, with a weight system as example.
-/

namespace Published2.SkeletonChord.UnframedSanity

open TangleSkeleton ChordDiagramAlgebraSanity

section Ring

variable (R : Type*) [CommRing R] (X : TangleSkeleton) (n : ℕ)

/-- The unframed chord diagrams in all degrees form the graded space of the library. -/
theorem directSum_unframedSpace :
    DirectSum ℕ (UnframedSpace R X) = X.GradedFramingFreeChordModule R := rfl

/-- The projection keeps the diagrams. -/
theorem ofFramed_mk (D : X.ChordGenerator n) :
    ofFramed R X n (Submodule.Quotient.mk (.single D 1)) = ofDiagram R D := rfl

/-- The projection is onto. -/
theorem ofFramed_surjective : Function.Surjective (ofFramed R X n) :=
  Submodule.factor_surjective le_sup_left

/-- The kernel of the projection is spanned by the classes of the diagrams with an isolated
chord. -/
theorem ker_ofFramed : LinearMap.ker (ofFramed R X n) = Submodule.span R
    {x | ∃ D : X.ChordGenerator n, D.1.HasIsolatedChord ∧
      x = Submodule.Quotient.mk (.single D 1)} := by
  have h : LinearMap.ker (ofFramed R X n) = (oneTerm R X n).map (chordRelations R X n).mkQ := by
    refine (Submodule.ker_mapQ _ _ _ le_sup_left).trans ?_
    rw [Submodule.comap_id, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
  rw [h, oneTerm, oneTermRelations, Submodule.map_span]
  refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩
    exact ⟨D, hD, rfl⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨_, ⟨D, hD, rfl⟩, rfl⟩

variable {X n}

/-- A diagram with an isolated chord is zero. -/
theorem ofDiagram_eq_zero {D : X.ChordGenerator n} (hD : D.1.HasIsolatedChord) :
    ofDiagram R D = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right (Submodule.subset_span ⟨D, hD, rfl⟩))

/-- Configurations of chords that represent the same diagram have the same class. -/
theorem ofDiagram_eq_of_isIso {D D' : X.ChordGenerator n} (h : D.1.IsIso D'.1) :
    ofDiagram R D = ofDiagram R D' :=
  (Submodule.Quotient.eq _).2
    (Submodule.mem_sup_left (Submodule.subset_span (Or.inl ⟨D, D', h, rfl⟩)))

/-- The four-term relation. -/
theorem ofDiagram_fourTerm (D : Fin 4 → X.ChordGenerator n)
    (h : (D 0).1.IsFourTerm (D 1).1 (D 2).1 (D 3).1) :
    ofDiagram R (D 0) - ofDiagram R (D 1) - ofDiagram R (D 2) + ofDiagram R (D 3) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.mem_sup_left (Submodule.subset_span (Or.inr ⟨D, h, rfl⟩)))

variable (X n) in
/-- The classes of the diagrams span the space. -/
theorem span_range_ofDiagram :
    Submodule.span R (Set.range (ofDiagram R : X.ChordGenerator n → _)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction x using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | single D r =>
    rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨D, rfl⟩)

/-- The universal property: a function of chord diagrams with values in a module extends to the
unframed chord diagrams, in one way only, exactly if it satisfies the four-term relation and is zero
on the diagrams with an isolated chord. -/
theorem existsUnique_linearMap {V : Type*} [AddCommGroup V] [Module R V]
    (w : X.ChordGenerator n → V) :
    (∃! f : UnframedSpace R X n →ₗ[R] V, ∀ D, f (ofDiagram R D) = w D) ↔
      (∀ D D' : X.ChordGenerator n, D.1.IsIso D'.1 → w D = w D') ∧
      (∀ D : Fin 4 → X.ChordGenerator n, (D 0).1.IsFourTerm (D 1).1 (D 2).1 (D 3).1 →
        w (D 0) - w (D 1) - w (D 2) + w (D 3) = 0) ∧
      ∀ D : X.ChordGenerator n, D.1.HasIsolatedChord → w D = 0 := by
  constructor
  · rintro ⟨f, hf, -⟩
    refine ⟨fun D D' h => ?_, fun D h => ?_, fun D h => ?_⟩
    · rw [← hf, ← hf, ofDiagram_eq_of_isIso R h]
    · rw [← hf, ← hf, ← hf, ← hf, ← map_sub, ← map_sub, ← map_add, ofDiagram_fourTerm R D h,
        map_zero]
    · rw [← hf, ofDiagram_eq_zero R h, map_zero]
  · rintro ⟨h₁, h₂, h₃⟩
    have hle : chordRelations R X n ⊔ oneTerm R X n ≤
        LinearMap.ker (Finsupp.linearCombination R w) := by
      refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · rintro x (⟨D, D', h, rfl⟩ | ⟨D, h, rfl⟩)
        · simp [h₁ D D' h]
        · simpa using h₂ D h
      · rintro x ⟨D, h, rfl⟩
        simpa using h₃ D h
    refine ⟨Submodule.liftQ _ _ hle, fun D => ?_, fun g hg => ?_⟩
    · simp [ofDiagram]
    · refine LinearMap.ext_on (span_range_ofDiagram R X n) ?_
      rintro _ ⟨D, rfl⟩
      rw [hg]
      simp [ofDiagram]

end Ring

/-- One chord on a line is isolated, so the unframed chord diagrams with one chord on a line are
all zero. -/
theorem subsingleton_line_one : Subsingleton (UnframedSpace ℚ (linesCircles 1 0) 1) :=
  subsingleton_of_forall_eq 0 framingFree_line_one

/-- Neither of two crossed chords on a line is isolated. -/
theorem not_crossing_of_hasIsolatedChord (D : Line.ChordGenerator 2) (h : D.1.HasIsolatedChord) :
    ¬ Crossing D.1 := by
  rintro ⟨a, b, c, d, hab, hbc, hcd, h₁, h₂⟩
  obtain ⟨j, t, t', ht, hp, hb⟩ := h
  obtain rfl := line_comp j
  have h₁' : D.1.pair (.foot l c) = .foot l a := by rw [← h₁, D.1.pair_pair]
  have h₂' : D.1.pair (.foot l d) = .foot l b := by rw [← h₂, D.1.pair_pair]
  have hF : D.1.ends = {.foot l a, .foot l b, .foot l c, .foot l d} := by
    refine ends_eq_of_degree_two D.2.1 D.2.2 ?_ ?_ ?_
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨mem_ends_of_pair_eq _ h₁' (by simp; omega), mem_ends_of_pair_eq _ h₂' (by simp; omega),
        mem_ends_of_pair_eq _ h₁ (by simp; omega), mem_ends_of_pair_eq _ h₂ (by simp; omega)⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;>
        simp <;> omega
    · simp [h₁, h₂, h₁', h₂']
  have hm : .foot l t ∈ D.1.ends := mem_ends_of_pair_ne _ (by rw [hp]; simp; omega)
  obtain hb | ⟨hl, -⟩ := hb
  swap
  · exact absurd hl (by simp [l])
  simp only [hF, Finset.mem_insert, Finset.mem_singleton, JacobiDiagram.HalfEdge.foot.injEq,
    true_and] at hm hb
  rcases hm with rfl | rfl | rfl | rfl
  · obtain rfl := (JacobiDiagram.HalfEdge.foot.inj (h₁.symm.trans hp)).2
    exact hb b hab hbc (by simp)
  · obtain rfl := (JacobiDiagram.HalfEdge.foot.inj (h₂.symm.trans hp)).2
    exact hb c hbc hcd (by simp)
  · have := (JacobiDiagram.HalfEdge.foot.inj (h₁'.symm.trans hp)).2
    omega
  · have := (JacobiDiagram.HalfEdge.foot.inj (h₂'.symm.trans hp)).2
    omega

/-- Two crossed chords on a line are not zero: the weight system that counts the diagrams with
crossed chords takes the value `1`. -/
theorem ofDiagram_crossD_ne_zero :
    ofDiagram ℚ (gen crossD (isChordDiagram_of_ends rfl) (by decide)) ≠ 0 := by
  classical
  intro h
  have hle : oneTerm ℚ Line 2 ≤ LinearMap.ker crossWeight := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨D, hD, rfl⟩
    simp [crossWeight, not_crossing_of_hasIsolatedChord D hD]
  have h₀ := sup_le crossWeight_chordRelations hle ((Submodule.Quotient.mk_eq_zero _).1 h)
  have hx : Crossing crossD :=
    ⟨0, 1, 2, 3, by decide, by decide, by decide, by simp [crossD, fourFeet],
      by simp [crossD, fourFeet]⟩
  simp [crossWeight, gen, hx] at h₀

/-- On two lines there are diagrams with any number of chords that are not zero: the chords that
join the two lines are not isolated. -/
theorem exists_ofDiagram_ne_zero (n : ℕ) :
    ∃ D : (linesCircles 2 0).ChordGenerator n, ofDiagram ℚ D ≠ 0 :=
  ⟨bridgesG n, mk_bridgesG_ne_zero n⟩

/-- Without lines and circles there is no isolated chord, and forgetting the framing is
injective. -/
theorem ofFramed_injective : Function.Injective (ofFramed ℚ (linesCircles 0 0) 0) := by
  refine LinearMap.ker_eq_bot.1 ((ker_ofFramed ..).trans (Submodule.span_eq_bot.2 ?_))
  rintro x ⟨D, ⟨j, -⟩, -⟩
  exact (Sum.elim Fin.elim0 Fin.elim0 j : False).elim

end Published2.SkeletonChord.UnframedSanity
