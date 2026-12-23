import Canon.Lemmas.SharedLemmasB.LinearChords.Strand
import Canon.Lemmas.StrandChord.Comul
import Canon.Published3.ChordDiagram.Subdiagram
import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra.Sanity

/-!
# Tests for the sub-diagrams of a chord diagram

The sub-diagrams of a diagram with three chords, the rule that determines a sub-diagram, the
coproduct of chord diagrams as a sum over sub-diagrams, and the agreement with the sub-diagrams of
the library's linear chord diagrams.
-/

namespace Published3.ChordSubdiagramSanity

open StrandChord StrandChord.Diagram

open scoped TensorProduct

variable {ι : Type*} [DecidableEq ι]

/-- The chord diagram on two strands with the chords `a`, from foot `0` to foot `2` of the first
strand, `b`, from foot `1` of the first strand to foot `1` of the second, and `c`, from foot `3` of
the first strand to foot `0` of the second. -/
def threeChords : Diagram (Fin 2) :=
  ofRaw {s((0, 0), (0, 2)), s((0, 1), (1, 1)), s((0, 3), (1, 0))}

/-- Example. Without the chord `a`, the chords `b` and `c` still cross. -/
theorem chordSubdiagram_threeChords :
    chordSubdiagram threeChords {s((0, 1), (1, 1)), s((0, 3), (1, 0))} =
      ofRaw {s((0, 0), (1, 1)), s((0, 1), (1, 0))} := by
  decide

/-- Example. Without the chord `c`, the chord `b` starts between the feet of `a`. -/
theorem chordSubdiagram_threeChords' :
    (chordSubdiagram threeChords {s((0, 0), (0, 2)), s((0, 1), (1, 1))}).chords =
      {s((0, 0), (0, 2)), s((0, 1), (1, 0))} := by
  decide

/-- Non-example. The diagram has no chord from foot `0` of the first strand to foot `0` of the
second, so this chord spans the empty diagram. -/
theorem chordSubdiagram_threeChords_of_notMem :
    chordSubdiagram threeChords {s((0, 0), (1, 0))} = 1 := by
  decide

/-- Example. All the chords span the whole diagram, and no chord spans the empty diagram. -/
theorem chordSubdiagram_chords (D : Diagram ι) :
    chordSubdiagram D D.chords = D ∧ chordSubdiagram D ∅ = 1 := by
  unfold chordSubdiagram
  rw [Finset.inter_self, Finset.inter_empty]
  exact ⟨ofRaw_chords D, rfl⟩

/-- Property. The sub-diagram spanned by `J` is the only diagram whose chords are those of `J` after
a change of the heights that keeps the order of the feet on each strand. -/
theorem eq_chordSubdiagram_iff {D : Diagram ι} {J : Finset (Sym2 (ι × ℕ))} (hJ : J ⊆ D.chords)
    (E : Diagram ι) :
    E = chordSubdiagram D J ↔ ∃ θ : ι → ℕ → ℕ,
      (∀ i h h', (∃ c ∈ J, (i, h) ∈ c) → (∃ c ∈ J, (i, h') ∈ c) → h < h' → θ i h < θ i h') ∧
        E.chords = J.image (Sym2.map fun x => (x.1, θ x.1 x.2)) := by
  have hv : Raw.IsValid J := D.isValid_chords.subset hJ
  rw [chordSubdiagram, Finset.inter_eq_right.mpr hJ]
  constructor
  · rintro rfl
    exact ⟨fun i h => (Raw.rank (Raw.points J) (i, h)).2, fun i h h' h1 _ hlt =>
      Raw.rank_lt_rank (x := (i, h)) (y := (i, h')) (Raw.mem_points.mpr h1) rfl hlt,
      chords_ofRaw_of_isValid hv⟩
  · rintro ⟨θ, h1, h2⟩
    rw [← ofRaw_chords E, h2]
    refine ofRaw_image hv (fun _ _ => rfl) ?_
    rintro ⟨i, h⟩ hx ⟨j, h'⟩ hy rfl hlt
    exact h1 i h h' (Raw.mem_points.mp hx) (Raw.mem_points.mp hy) hlt

/-- Value. The sub-diagram spanned by `J` has the degree `|J|`. -/
theorem degree_chordSubdiagram {D : Diagram ι} {J : Finset (Sym2 (ι × ℕ))} (hJ : J ⊆ D.chords) :
    (chordSubdiagram D J).degree = J.card := by
  rw [chordSubdiagram, Finset.inter_eq_right.mpr hJ, degree_ofRaw (D.isValid_chords.subset hJ)]

/-- Property. The coproduct of the algebra of chord diagrams: `δ(D) = ∑ D_J ⊗ D_J̄`, the sum over
the sets `J` of chords of `D`, where `J̄` is the set of the other chords. -/
theorem comul_eq_sum_chordSubdiagram (R : Type*) [CommRing R] (D : Diagram ι) :
    ChordAlgebra.comul R ι (ChordAlgebra.of R ι D) = ∑ J ∈ D.chords.powerset,
      ChordAlgebra.of R ι (chordSubdiagram D J) ⊗ₜ[R]
        ChordAlgebra.of R ι (chordSubdiagram D (D.chords \ J)) := by
  rw [ChordAlgebra.comul_of]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [chordSubdiagram, chordSubdiagram, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hJ),
    Finset.inter_eq_right.mpr Finset.sdiff_subset]

open SharedLemmasB.LinearChords in
/-- Link. On one strand these are the sub-diagrams of the library's linear chord diagrams, where a
chord is named by the smaller of its feet. -/
theorem chordSubdiagram_toStrand (D : LinearChordDiagram) {J : Finset ℕ} (hJ : J ⊆ D.chords) :
    chordSubdiagram (toStrand D) (J.image fun i => s((0, i), (0, D.pair i))) =
      toStrand (D.restrict J) := by
  set θ := Nat.nth (D.IsKept J) with hθ
  have hdeg := ChordDiagramBialgebraSanity.two_mul_degree_restrict D J
  have hlt : ∀ i < 2 * (D.restrict J).degree,
      ∀ h : (Set.ofPred (D.IsKept J)).Finite, i < h.toFinset.card := fun i hi h =>
    (hdeg ▸ hi).trans_le (Nat.count_le_card h _)
  rw [← ofRaw_drawn (E := D.restrict J) (θ := θ) fun i hi j hj hij =>
    Nat.nth_lt_nth' hij (hlt j hj), chordSubdiagram, chords_toStrand]
  congr 1
  ext c
  simp only [drawn, Finset.mem_inter, Finset.mem_image, Finset.mem_range, id]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, j, hj, hij⟩
    have hk : D.IsKept J i := ⟨hi, by
      have hlt := (Finset.mem_filter.mp (hJ hj)).2
      rcases Sym2.eq_iff.mp hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases h1
        rwa [min_eq_left hlt.le]
      · rw [← (Prod.mk.inj h2).2, D.pair_pair, min_eq_right hlt.le]
        exact hj⟩
    refine ⟨Nat.count (D.IsKept J) i, hdeg ▸ Nat.count_strict_mono hk hi, ?_⟩
    rw [ChordDiagramBialgebraSanity.restrict_pair_count D J hk, hθ, Nat.nth_count hk,
      Nat.nth_count (ChordDiagramBialgebraSanity.isKept_pair D hk)]
  · rintro ⟨k, hk, rfl⟩
    have hp : D.IsKept J (θ k) := Nat.nth_mem k (hlt k hk)
    have hc : Nat.count (D.IsKept J) (θ k) = k := Nat.count_nth (hlt k hk)
    have h := ChordDiagramBialgebraSanity.restrict_pair_count D J hp
    rw [hc] at h
    rw [h, hθ, Nat.nth_count (ChordDiagramBialgebraSanity.isKept_pair D hp), ← hθ]
    refine ⟨⟨θ k, hp.1, rfl⟩, min (θ k) (D.pair (θ k)), hp.2, ?_⟩
    rcases le_total (θ k) (D.pair (θ k)) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, D.pair_pair, Sym2.eq_swap]

end Published3.ChordSubdiagramSanity
