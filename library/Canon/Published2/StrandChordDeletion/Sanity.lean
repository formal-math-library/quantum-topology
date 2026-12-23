/-
Tests for the deletion of a chord on strands.
-/
import Canon.Lemmas.StrandChord.Comul
import Canon.Published2.StrandChordDeletion
import Canon.StrandChord.Coproduct

/-!
# Tests for the deletion of a chord on strands

Deleting a chord lowers the number of chords by one, and the other chords are placed as before up
to strictly increasing maps of heights. From the diagram of two crossing chords on one strand it
leaves the diagram with one chord. The terms of the coproduct in which one chord is split off are
the diagrams with this chord deleted. A chord joins exactly one unordered pair of strands.
-/

namespace Published2.StrandChordDeletion.Sanity

open StrandChord Diagram TensorProduct

section Joins

variable {ι : Type*}

/-- The chord from a point of the strand `a` to a point of the strand `b` joins these two strands,
and no other pair. -/
theorem joinsStrands_mk (a b a' b' : ι) (h k : ℕ) :
    JoinsStrands s((a, h), (b, k)) a' b' ↔ a = a' ∧ b = b' ∨ a = b' ∧ b = a' := by
  rw [JoinsStrands, Sym2.map_mk, Sym2.eq_iff]

/-- The order of the two strands does not matter. -/
theorem joinsStrands_comm (c : Sym2 (ι × ℕ)) (a b : ι) :
    JoinsStrands c a b ↔ JoinsStrands c b a := by
  rw [JoinsStrands, JoinsStrands, Sym2.eq_swap]

/-- A chord joins a strand to itself exactly when all its end points lie on it. -/
theorem joinsStrands_self (c : Sym2 (ι × ℕ)) (a : ι) :
    JoinsStrands c a a ↔ ∀ x ∈ c, x.1 = a := by
  induction c using Sym2.ind with
  | _ x y => simp [joinsStrands_mk x.1 y.1 a a x.2 y.2]

end Joins

variable {ι : Type*} [DecidableEq ι]

/-- Deleting a chord lowers the number of chords by one. -/
theorem degree_deleteChord {D : Diagram ι} {c : Sym2 (ι × ℕ)} (hc : c ∈ D.chords) :
    (deleteChord D c).degree + 1 = D.degree := by
  rw [deleteChord, degree_ofRaw (D.isValid_chords.subset (Finset.erase_subset c D.chords)),
    Finset.card_erase_add_one hc]
  rfl

/-- A pair of points that is not a chord deletes nothing. -/
theorem deleteChord_of_notMem {D : Diagram ι} {c : Sym2 (ι × ℕ)} (hc : c ∉ D.chords) :
    deleteChord D c = D := by
  rw [deleteChord, Finset.erase_eq_of_notMem hc, ofRaw_chords]

/-- If the chords of `D` other than `c` are those of `E`, up to strictly increasing maps of the
heights on each strand, then `E` is the diagram `D` without `c`. -/
theorem deleteChord_eq_of_strictMono {D E : Diagram ι} {c : Sym2 (ι × ℕ)} {f : ι → ℕ → ℕ}
    (hf : ∀ i, StrictMono (f i))
    (h : E.chords.image (Sym2.map fun x => (x.1, f x.1 x.2)) = D.chords.erase c) :
    deleteChord D c = E := by
  rw [deleteChord, ← h]
  refine (ofRaw_image (φ := fun x => (x.1, f x.1 x.2)) E.isValid_chords (fun _ _ => rfl) ?_).trans
    (ofRaw_chords E)
  intro x _ y _ h1 h2
  change f x.1 x.2 < f y.1 y.2
  rw [h1]
  exact hf y.1 h2

/-- Two crossing chords on one strand: after the deletion of one of them, one chord is left. -/
theorem deleteChord_cross :
    deleteChord (ofRaw (ι := Fin 1) {s((0, 0), (0, 2)), s((0, 1), (0, 3))}) s((0, 0), (0, 2)) =
      chord 0 0 := by
  decide

/-- In the coproduct of a chord diagram, the terms whose first part is a single chord have the
diagram without this chord as their second part. -/
theorem comul_of_eq_add (R : Type*) [CommRing R] (D : Diagram ι) :
    ChordAlgebra.comul R ι (ChordAlgebra.of R ι D) =
      ∑ c ∈ D.chords, ChordAlgebra.of R ι (ofRaw {c}) ⊗ₜ[R] ChordAlgebra.of R ι (deleteChord D c) +
      ∑ C ∈ D.chords.powerset with C.card ≠ 1,
        ChordAlgebra.of R ι (ofRaw C) ⊗ₜ[R] ChordAlgebra.of R ι (ofRaw (D.chords \ C)) := by
  rw [ChordAlgebra.comul_of, ← Finset.sum_filter_add_sum_filter_not _ fun C => C.card = 1,
    ← Finset.powersetCard_eq_filter, Finset.powersetCard_one, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [deleteChord, ← Finset.sdiff_singleton_eq_erase]
  rfl

end Published2.StrandChordDeletion.Sanity
