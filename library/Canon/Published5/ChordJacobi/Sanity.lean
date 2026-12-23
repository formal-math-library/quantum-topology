/-
Tests for the isomorphism between the chord diagrams and the Jacobi diagrams on a skeleton.
-/
import Canon.Published5.ChordJacobi
import Canon.Jacobi.ChordSpace
import Canon.Lemmas.FiniteTypeFoundations.QTangle.ChordStack
import Canon.Lemmas.Jacobi.ChordSubstitution.ClosureJoin
import Canon.Lemmas.Jacobi.LineClosure
import Canon.Lemmas.Jacobi.Resolution.Bijective
import Canon.Lemmas.Jacobi.StrandChords
import Canon.Lemmas.Kontsevich.Bracketed.MarkEnds
import Canon.Lemmas.Published5.OneStrandChords
import Canon.Lemmas.Published5.StrandReversal

/-!
# Tests for the isomorphism between chord diagrams and Jacobi diagrams on a skeleton

* The value on a chord diagram is the class of every Jacobi diagram without trivalent vertices whose
  edges are the chords and whose skeleton meets the end points in the same order
  (`chordJacobiEquiv_of`).
* For one circle the isomorphism is the map `λ` from the chord diagrams on a circle to the closed
  Jacobi diagrams (`exists_circle`), the case of Bar-Natan's theorem.
* On intervals its source is the algebra of the chord diagrams on strands
  (`mk_injective_of_intervals`), and products of chord diagrams go to stacks of Jacobi diagrams
  (`chordJacobiEquiv_mul`).
* It maps chord diagrams with `m` chords to Jacobi diagrams of degree `m` and reaches all of them
  (`map_degreePart`).
* Two chords between two components, parallel or crossed, are equal if one component is a circle
  and different if both are intervals.
* On three intervals the commutator of two chords is a tripod, which is not a chord diagram. The
  three ways to take away its trivalent vertex give the same element.
-/

namespace Published5

namespace ChordJacobiSanity

open StrandChord Jacobi FiniteTypeFoundations

section General

variable (R : Type*) [CommRing R] {X : Type} [Fintype X] [DecidableEq X] (closed : X → Bool)

/-! ### The value on a chord diagram -/

/-- The class of a chord diagram `D` goes to the class of the same diagram, read as a Jacobi
diagram: let `E` be a Jacobi diagram without trivalent vertices whose legs are the end points of the
chords of `D`, with an edge between the two ends of every chord, such that every component of the
skeleton has the end points of `D` on it as its legs and meets them in the order of their heights.
Then `D` goes to `E`. -/
theorem chordJacobiEquiv_of (D : StrandChord.Diagram X) (E : TangleDiagram X) [IsEmpty E.V]
    (e : E.L ≃ {z // z ∈ Raw.points D.chords})
    (hedge : ∀ a b, E.graph.pair (Sum.inr a) = Sum.inr b → s((e a).1, (e b).1) ∈ D.chords)
    (hsite : ∀ s, ∀ a ∈ E.legs s, (e a).1.1 = s)
    (hlegs : ∀ s, (E.legs s).Pairwise fun a b => (e a).1.2 < (e b).1.2) :
    chordJacobiEquiv R closed (Submodule.Quotient.mk (ChordAlgebra.of R X D)) =
      TangleSpace.of R _ E := by
  have hpair : ∀ a : E.L, ∃ b : E.L, E.graph.pair (Sum.inr a) = Sum.inr b := by
    intro a
    rcases h : E.graph.pair (Sum.inr a) with ⟨v, -⟩ | b
    · exact isEmptyElim v
    · exact ⟨b, rfl⟩
  choose τ hτ using hpair
  have hinv : Function.Involutive τ := fun a => by
    have h := E.graph.pair_pair (Sum.inr a)
    rw [hτ, hτ] at h
    exact Sum.inr_injective h
  have hne : ∀ a, τ a ≠ a := fun a h =>
    E.graph.pair_ne (Sum.inr a) ((hτ a).trans (congrArg _ h))
  have hkey : Function.Injective fun a => (e a).1 := Subtype.val_injective.comp e.injective
  have hiso := chordTangle_ofRaw_iso hinv hne hkey D.isValid_chords (fun a => hedge a (τ a) (hτ a))
    (fun z hz => ⟨e.symm ⟨z, hz⟩, by simp⟩) (skeletonKinds closed)
  rw [D.ofRaw_chords] at hiso
  refine (chordsToJacobi_of R closed D).trans (TangleSpace.of_iso (TangleDiagram.Iso.trans ?_ hiso))
  refine TangleDiagram.Iso.of_pair (D := E) (E := placedTangle _ τ hinv hne)
    (Equiv.equivOfIsEmpty E.V (Fin 0)) (Equiv.refl E.L) ?_ fun s => SiteKind.SameLegs.of_eq _
      ((eq_of_increasing (pairwise_sortByHeight hkey s) (hlegs s) fun a =>
        (mem_sortByHeight _).trans ⟨fun h => ?_, hsite s a⟩).trans (List.map_id _).symm)
  · rintro (⟨v, _⟩ | a)
    · exact isEmptyElim v
    · rw [hτ]
      rfl
  · obtain ⟨t, ht⟩ := E.legs_cover a
    rwa [← h, show (e a).1.1 = t from hsite t a ht]

/-! ### One circle -/

/-- One strand, closed to a circle. -/
theorem ofChordSpace_closure_reverseStrands (x : ChordAlgebra R Unit) :
    ofChordSpace R (ChordAlgebra.closure R [()] (reverseStrands R Unit x)) =
      chordsToJacobi R (fun _ => true) x := by
  rw [reverseStrands_eq_glue]
  refine (ofChordSpace_closure_glue_turn R (fun _ => List.mem_singleton_self _)
    (List.nodup_singleton _) x).trans ?_
  refine LinearMap.congr_fun (f := lineClosure R ∘ₗ chordsToJacobi R fun _ => false)
    (LinearMap.ext_on_range (ChordAlgebra.span_range_of R (ι := Unit)) fun D => ?_) x
  exact (congrArg (lineClosure R) (chordsToJacobi_of R (fun _ => false) D)).trans
    ((lineClosure_of R _).trans (chordsToJacobi_of R (fun _ => true) D).symm)

/-- For one circle the source of the isomorphism is the space of the chord diagrams on a circle
modulo the four-term relations, and the isomorphism is the map `λ` to the closed Jacobi diagrams. -/
theorem exists_circle :
    ∃ e : chordJacobiEquiv.ChordSpace R (fun _ : Unit => true) ≃ₗ[R] ChordDiagram.Space R 1,
      (∀ x, e (Submodule.Quotient.mk x) =
        ChordAlgebra.closure R [()] (reverseStrands R Unit x)) ∧
      ∀ y, ofChordSpace R (e y) = chordJacobiEquiv R (fun _ : Unit => true) y := by
  let l := LinearEquiv.ofBijective (ofChordSpace R) (ofChordSpace_bijective R)
  refine ⟨(chordJacobiEquiv R fun _ : Unit => true).trans l.symm, fun x => ?_,
    fun y => l.apply_symm_apply _⟩
  exact l.symm_apply_eq.mpr (ofChordSpace_closure_reverseStrands R x).symm

/-! ### Intervals -/

/-- On a skeleton of intervals the source of the isomorphism is the algebra of the chord diagrams on
strands: there no two of its elements become equal. -/
theorem mk_injective_of_intervals : Function.Injective fun x : ChordAlgebra R X =>
    (Submodule.Quotient.mk x : chordJacobiEquiv.ChordSpace R fun _ : X => false) := fun _ _ h =>
  StrandResolution.chordsToJacobi_injective R (congrArg (chordJacobiEquiv R fun _ : X => false) h)

/-- On a skeleton of intervals a product of chord diagrams, with the first factor on top, goes to
the Jacobi diagram in which the intervals run through the second factor first. -/
theorem chordJacobiEquiv_mul (x y : ChordAlgebra R X) :
    chordJacobiEquiv R (fun _ : X => false) (Submodule.Quotient.mk (x * y)) =
      TangleSpace.stack R (skeletonKinds fun _ : X => false) (fun _ => Or.inl rfl)
        (chordJacobiEquiv R (fun _ : X => false) (Submodule.Quotient.mk y))
        (chordJacobiEquiv R (fun _ : X => false) (Submodule.Quotient.mk x)) :=
  chordsToJacobi_mul R (fun _ => Or.inl rfl) x y

/-! ### Degree -/

/-- The isomorphism maps the span of the chord diagrams with `m` chords onto the span of the Jacobi
diagrams of degree `m`. -/
theorem map_degreePart (m : ℕ) :
    ((ChordAlgebra.degreePart R X m).map (Submodule.mkQ _)).map
        (chordJacobiEquiv R closed).toLinearMap =
      TangleSpace.degreePart R (skeletonKinds closed) m := by
  rw [← Submodule.map_comp]
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact chordsToJacobi_mem_degreePart R closed m hx
  · rintro _ ⟨D, rfl, rfl⟩
    refine Submodule.span_le.mpr ?_ (TangleSpace.of_mem_span_isEmpty_degree
      (skeletonKinds_interval_or_circle closed) D)
    rintro _ ⟨E, hE, hdeg, rfl⟩
    obtain ⟨C, hC, hiso⟩ := StrandResolution.exists_chordTangle_iso E (skeletonKinds closed)
    exact ⟨ChordAlgebra.of R X C, Submodule.subset_span ⟨C, hC.trans hdeg, rfl⟩,
      (chordsToJacobi_of R closed C).trans (TangleSpace.of_iso hiso).symm⟩

end General

/-! ### An interval and a circle -/

/-- Two chords on a skeleton with two components. The legs `0` and `1` lie on the first one and `2`
and `3` on the second one, in this order, and the chords join them by the permutation `σ`. -/
def twoChords (σ : Equiv.Perm (Fin 4)) (h : ∀ l, σ (σ l) = l) (h' : ∀ l, σ l ≠ l) :
    TangleDiagram (Fin 2) where
  V := Empty
  L := Fin 4
  graph := (SmallDiagram.chords σ h h').graph
  legs := ![[0, 1], [2, 3]]
  legs_nodup := by decide
  legs_disjoint := by
    have h : ∀ (s t : Fin 2), s ≠ t → ∀ a : Fin 4,
        a ∈ (![[0, 1], [2, 3]] : Fin 2 → List (Fin 4)) s →
          a ∈ (![[0, 1], [2, 3]] : Fin 2 → List (Fin 4)) t → False := by decide
    exact fun s t hst a => h s t hst a
  legs_cover := by decide
  linked_leg v := v.elim

/-- A chord diagram with two chords on two strands with two end points each, as a Jacobi diagram. -/
theorem chordJacobiEquiv_twoChords (closed : Fin 2 → Bool) (σ : Equiv.Perm (Fin 4))
    (h : ∀ l, σ (σ l) = l) (h' : ∀ l, σ l ≠ l) {T : Finset (Sym2 (Fin 2 × ℕ))}
    (hT : Raw.IsValid T)
    (hmem : ∀ i : Fin 4, s((![(0, 0), (0, 1), (1, 0), (1, 1)] : Fin 4 → Fin 2 × ℕ) i,
      (![(0, 0), (0, 1), (1, 0), (1, 1)] : Fin 4 → Fin 2 × ℕ) (σ i)) ∈ T)
    (hcov : ∀ z ∈ Raw.points T, ∃ i : Fin 4,
      (![(0, 0), (0, 1), (1, 0), (1, 1)] : Fin 4 → Fin 2 × ℕ) i = z) :
    chordJacobiEquiv ℚ closed
        (Submodule.Quotient.mk (ChordAlgebra.of ℚ (Fin 2) (Diagram.ofRaw T))) =
      TangleSpace.of ℚ _ (twoChords σ h h') := by
  let key : Fin 4 → Fin 2 × ℕ := ![(0, 0), (0, 1), (1, 0), (1, 1)]
  have hkey : Function.Injective key := by decide
  have hiso := chordTangle_ofRaw_iso h h' hkey hT hmem hcov (skeletonKinds closed)
  refine (chordsToJacobi_of ℚ closed _).trans (TangleSpace.of_iso (TangleDiagram.Iso.trans ?_ hiso))
  refine TangleDiagram.Iso.of_pair (D := twoChords σ h h') (E := placedTangle key σ _ _)
    (Equiv.equivOfIsEmpty Empty (Fin 0)) (Equiv.refl (Fin 4)) ?_ fun s => SiteKind.SameLegs.of_eq _
      ((eq_of_increasing (pairwise_sortByHeight hkey s)
        (l₂ := (![[0, 1], [2, 3]] : Fin 2 → List (Fin 4)) s) ?_ fun a => ?_).trans
          (List.map_id _).symm)
  · rintro (⟨v, _⟩ | a)
    · exact v.elim
    · rfl
  · revert s
    decide
  · rw [mem_sortByHeight]
    revert a s
    decide

/-- Two chords between two strands that do not cross. -/
def parallel : StrandChord.Diagram (Fin 2) :=
  Diagram.ofRaw {s((0, 0), (1, 0)), s((0, 1), (1, 1))}

/-- Two chords between two strands that cross. -/
def crossed : StrandChord.Diagram (Fin 2) :=
  Diagram.ofRaw {s((0, 0), (1, 1)), s((0, 1), (1, 0))}

theorem chordJacobiEquiv_parallel (closed : Fin 2 → Bool) :
    chordJacobiEquiv ℚ closed (Submodule.Quotient.mk (ChordAlgebra.of ℚ (Fin 2) parallel)) =
      TangleSpace.of ℚ _ (twoChords (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide)) :=
  chordJacobiEquiv_twoChords closed _ _ _ (by decide) (by decide) (by decide)

theorem chordJacobiEquiv_crossed (closed : Fin 2 → Bool) :
    chordJacobiEquiv ℚ closed (Submodule.Quotient.mk (ChordAlgebra.of ℚ (Fin 2) crossed)) =
      TangleSpace.of ℚ _ (twoChords (Equiv.swap 0 3 * Equiv.swap 1 2) (by decide) (by decide)) :=
  chordJacobiEquiv_twoChords closed _ _ _ (by decide) (by decide) (by decide)

/-- If one of the two components is a circle, the two chord diagrams are equal: the end points on
the circle have a cyclic order only. -/
theorem mk_parallel_eq_mk_crossed :
    (Submodule.Quotient.mk (ChordAlgebra.of ℚ (Fin 2) parallel) :
        chordJacobiEquiv.ChordSpace ℚ ![false, true]) =
      Submodule.Quotient.mk (ChordAlgebra.of ℚ (Fin 2) crossed) := by
  refine (chordJacobiEquiv ℚ ![false, true]).injective ?_
  rw [chordJacobiEquiv_parallel, chordJacobiEquiv_crossed]
  let g : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hg : ∀ a : Fin 4, (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) (g a) =
      g ((Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) a) := by decide
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (D := twoChords _ _ _) (E := twoChords _ _ _)
    (Equiv.refl Empty) g ?_ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩))
  · rintro (⟨v, _⟩ | a)
    · exact v.elim
    · exact congrArg Sum.inr (hg a)
  · exact (by decide : ([0, 1] : List (Fin 4)) = [0, 1].map g)
  · exact (⟨1, by decide⟩ : ([2, 3] : List (Fin 4)).IsRotated ([2, 3].map g))

/-- If both components are intervals, they are different, as one sees after the intervals are joined
end to end to a circle. -/
theorem mk_parallel_ne_mk_crossed :
    (Submodule.Quotient.mk (ChordAlgebra.of ℚ (Fin 2) parallel) :
        chordJacobiEquiv.ChordSpace ℚ fun _ : Fin 2 => false) ≠
      Submodule.Quotient.mk (ChordAlgebra.of ℚ (Fin 2) crossed) := by
  intro h
  have h₁ := congrArg (chordJacobiEquiv ℚ fun _ : Fin 2 => false) h
  rw [chordJacobiEquiv_parallel, chordJacobiEquiv_crossed] at h₁
  have hj : ∀ σ h h', joinSpace ℚ (isJoining_circle (o := [(0 : Fin 2), 1]) (by decide) (by decide))
      (TangleSpace.of ℚ _ (twoChords σ h h')) = TangleSpace.of ℚ _ (SmallDiagram.chords σ h h') :=
    fun σ h h' => (joinSpace_of _ _).trans (TangleSpace.of_iso (TangleDiagram.Iso.of_same rfl
      (fun _ => rfl) _ _ _ _ _ _ _ _))
  have h₂ := (hj _ _ _).symm.trans ((congrArg _ h₁).trans (hj _ _ _))
  exact TangleSpace.of_parallelChords_sub_of_crossedChords_ne_zero ℚ (sub_eq_zero.mpr
    (h₂.trans (TangleSpace.of_iso TangleSpace.iso_parallelChords_nestedChords)).symm)

/-! ### A tripod -/

/-- On three intervals, the chord between `0` and `1` goes to the edge between them. -/
theorem chordJacobiEquiv_chord :
    chordJacobiEquiv ℚ (fun _ : Fin 3 => false)
        (Submodule.Quotient.mk (ChordAlgebra.of ℚ (Fin 3) (Diagram.chord 0 1))) =
      TangleSpace.of ℚ _ (SmallDiagram.strandChord 0 1) :=
  chordsToJacobi_of_chord _ (by decide)

/-- On three intervals, the commutator of the chord between `1` and `2` with the chord between `0`
and `1` goes to the tripod with one leg on every interval, which is no chord diagram. -/
theorem chordJacobiEquiv_commutator :
    chordJacobiEquiv ℚ (fun _ : Fin 3 => false) (Submodule.Quotient.mk
        ⁅ChordAlgebra.of ℚ (Fin 3) (Diagram.chord 1 2),
          ChordAlgebra.of ℚ (Fin 3) (Diagram.chord 0 1)⁆) =
      TangleSpace.of ℚ _ (SmallDiagram.strandTripod 1 2 0) := by
  have h : chordJacobiEquiv ℚ (fun _ : Fin 3 => false)
      (Submodule.Quotient.mk (ChordAlgebra.of ℚ (Fin 3) (Diagram.chord 1 2))) =
        TangleSpace.of ℚ _ (SmallDiagram.strandChord 1 2) := chordsToJacobi_of_chord _ (by decide)
  rw [Ring.lie_def, Submodule.Quotient.mk_sub, map_sub, chordJacobiEquiv_mul, chordJacobiEquiv_mul,
    chordJacobiEquiv_chord, h, TangleSpace.stack_of_of, TangleSpace.stack_of_of]
  exact SmallDiagram.of_stack_chord_sub_of_stack_chord ℚ

/-- The trivalent vertex of this tripod can be taken away by an STU relation at each of its legs.
The three commutators of chords that result are equal by the four-term relations. -/
theorem chordJacobiEquiv_commutator_eq :
    chordJacobiEquiv ℚ (fun _ : Fin 3 => false) (Submodule.Quotient.mk
        ⁅ChordAlgebra.of ℚ (Fin 3) (Diagram.chord 0 1),
          ChordAlgebra.of ℚ (Fin 3) (Diagram.chord 0 2)⁆) =
      TangleSpace.of ℚ _ (SmallDiagram.strandTripod 1 2 0) ∧
    chordJacobiEquiv ℚ (fun _ : Fin 3 => false) (Submodule.Quotient.mk
        ⁅ChordAlgebra.of ℚ (Fin 3) (Diagram.chord 0 2),
          ChordAlgebra.of ℚ (Fin 3) (Diagram.chord 1 2)⁆) =
      TangleSpace.of ℚ _ (SmallDiagram.strandTripod 1 2 0) := by
  have h₁ := ChordAlgebra.of_chord_mul_add (R := ℚ) (show (0 : Fin 3) ≠ 1 by decide)
    (show (0 : Fin 3) ≠ 2 by decide) (by decide)
  have h₂ := ChordAlgebra.of_chord_mul_add (R := ℚ) (show (1 : Fin 3) ≠ 2 by decide)
    (show (1 : Fin 3) ≠ 0 by decide) (by decide)
  rw [mul_add, add_mul] at h₁
  rw [Diagram.chord_comm (show (1 : Fin 3) ≠ 0 by decide),
    Diagram.chord_comm (show (2 : Fin 3) ≠ 0 by decide), mul_add, add_mul] at h₂
  rw [← chordJacobiEquiv_commutator]
  refine ⟨congrArg _ (congrArg _ ?_), congrArg _ (congrArg _ ?_)⟩
  · rw [Ring.lie_def, Ring.lie_def, sub_eq_sub_iff_add_eq_add, h₁, add_comm]
  · rw [Ring.lie_def, Ring.lie_def, sub_eq_sub_iff_add_eq_add, h₂, add_comm]

end ChordJacobiSanity

end Published5
