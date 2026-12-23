import Canon.Lemmas.ChordDiagram.Horizontal
import Canon.Lemmas.StrandChord.Chords
import Canon.StrandChord.Omega

/-!
# Horizontal chord diagrams among all chord diagrams

A horizontal chord diagram on `m` strands is a chord diagram on these strands. This gives a
homomorphism from the algebra `A_h(m)` of horizontal chord diagrams to the algebra `A(m)` of all
chord diagrams, and, as it keeps the number of chords, one between their completions.

## Main definitions

* `Published2.HorizontalChords.toChordAlgebra R m`: the homomorphism from `A_h(m)` to `A(m)`.
* `Published2.HorizontalChords.toCompletedChordAlgebra R m`: the homomorphism between the
  completions.
-/

namespace Published2.HorizontalChords

open ChordDiagram StrandChord

variable (R : Type*) [CommRing R] (m : ℕ)

/-- The **natural homomorphism** from the algebra `A_h(m)` of horizontal chord diagrams on `m`
strands to the algebra `A(m)` of all chord diagrams on `m` strands. It takes the class of a
horizontal chord diagram to the class of the same diagram: the generator `u_ij` of `A_h(m)` goes to
the chord diagram `Ω_ij` with one chord, which joins the strands `i` and `j`.

See more: cdm-vassiliev-book p.378 -/
noncomputable def toChordAlgebra : HorizontalAlgebra R m →ₐ[R] LinesAlgebra R m :=
  HorizontalAlgebra.liftFamily (LinesAlgebra.omega R)
    (fun i j => by
      by_cases h : i = j
      · rw [h]
      · exact congrArg _ (Diagram.chord_comm h))
    (fun _ _ _ => ChordAlgebra.of_chord_mul_add)
    (fun _ _ _ _ => ChordAlgebra.of_chord_mul_comm)

variable {R m} in
/-- The natural homomorphism keeps the number of chords. -/
theorem toChordAlgebra_mem_degreePart {d : ℕ} {a : HorizontalAlgebra R m}
    (ha : a ∈ HorizontalAlgebra.gradedPart R m d) :
    toChordAlgebra R m a ∈ ChordAlgebra.degreePart R (Fin m) d := by
  have hι : ∀ c, toChordAlgebra R m (HorizontalAlgebra.ι R c) ∈
      ChordAlgebra.degreePart R (Fin m) 1 := by
    rintro ⟨c, hc⟩
    induction c with | h i j
    have h : toChordAlgebra R m (HorizontalAlgebra.chord R i j fun h => hc h) =
        LinesAlgebra.omega R i j := HorizontalAlgebra.liftFamily_chord _ _ _ _ i j _
    exact h ▸ ChordAlgebra.of_chord_mem_degreePart R i j
  refine (Submodule.span_le (p := (ChordAlgebra.degreePart R (Fin m) d).comap
    (toChordAlgebra R m).toLinearMap)).2 ?_ ha
  clear ha
  rintro _ ⟨w, rfl, rfl⟩
  induction w with
  | nil =>
    rw [SetLike.mem_coe, Submodule.mem_comap, HorizontalAlgebra.ofWord, List.map_nil, List.prod_nil]
    exact (map_one (toChordAlgebra R m)).symm ▸ SetLike.GradedOne.one_mem
  | cons c w ih =>
    rw [SetLike.mem_coe, Submodule.mem_comap, HorizontalAlgebra.ofWord, List.map_cons,
      List.prod_cons, AlgHom.toLinearMap_apply, map_mul, List.length_cons, add_comm]
    exact SetLike.mul_mem_graded (hι c) ih

/-- The **natural homomorphism between the completions** of the algebras `A_h(m)` and `A(m)`: it
takes a formal infinite sum of horizontal chord diagrams to the same sum of chord diagrams on `m`
strands.

See more: cdm-vassiliev-book p.378 -/
noncomputable def toCompletedChordAlgebra : GradedCompletion (HorizontalAlgebra.gradedPart R m) →ₐ[R]
    CompletedChordAlgebra R (Fin m) :=
  GradedCompletion.map (toChordAlgebra R m) fun _ _ => toChordAlgebra_mem_degreePart

end Published2.HorizontalChords
