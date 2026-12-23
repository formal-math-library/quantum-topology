import Canon.Published2.LinearChord.Mirror

/-! # Tests for the mirror image of a linear chord diagram -/

namespace Published2.LinearChord.MirrorTests

open LinearChordDiagram

/-- The partner of an endpoint is an endpoint. -/
theorem pair_lt (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra h
  have h1 := (D.pair_eq_self (D.pair i)).2 (by omega)
  rw [D.pair_pair] at h1
  exact absurd ((D.pair_eq_self i).1 h1.symm) (by omega)

/-- The mirror image has as many chords as the diagram. -/
theorem degree_mirror (D : LinearChordDiagram) : (mirror D).degree = D.degree := rfl

/-- There is a chord from the `i`-th to the `j`-th endpoint exactly when in the mirror image there
is one from the `i`-th to the `j`-th endpoint counted from the end of the line. -/
theorem pair_eq_iff (D : LinearChordDiagram) (i j : Fin (2 * D.degree)) :
    D.pair i = j ↔ (mirror D).pair i.rev = j.rev := by
  have h := pair_lt D i.2
  have e : (mirror D).pair i.rev = if (i.rev : ℕ) < 2 * D.degree then
    2 * D.degree - 1 - D.pair (2 * D.degree - 1 - i.rev) else i.rev := rfl
  rw [e, if_pos i.rev.2, Fin.val_rev, Fin.val_rev,
    show 2 * D.degree - 1 - (2 * D.degree - (i + 1)) = (i : ℕ) by omega]
  omega

/-- Two diagrams with equally many chords are equal when their endpoints have the same partners. -/
theorem eq_of_pair {D E : LinearChordDiagram} (h : D.degree = E.degree)
    (hp : ∀ i < 2 * D.degree, D.pair i = E.pair i) : D = E := by
  ext i
  · exact h
  · by_cases hi : i < 2 * D.degree
    · exact hp i hi
    · rw [(D.pair_eq_self i).2 (by omega), (E.pair_eq_self i).2 (by omega)]

/-- The mirror image of the mirror image is the diagram itself. -/
theorem mirror_mirror (D : LinearChordDiagram) : mirror (mirror D) = D := by
  refine eq_of_pair rfl fun i hi => ?_
  have h := (pair_eq_iff (mirror D) (Fin.rev ⟨i, hi⟩) (Fin.rev ⟨D.pair i, pair_lt D hi⟩)).1
    ((pair_eq_iff D ⟨i, hi⟩ ⟨D.pair i, pair_lt D hi⟩).1 rfl)
  rwa [Fin.rev_rev, Fin.rev_rev] at h

/-- The mirror image of two diagrams in a row is the row of their mirror images in the other
order. -/
theorem mirror_concat (D E : LinearChordDiagram) :
    mirror (D.concat E) = (mirror E).concat (mirror D) := by
  refine eq_of_pair (Nat.add_comm _ _) fun i hi => ?_
  change i < 2 * (D.degree + E.degree) at hi
  have hD := fun h => pair_lt D (i := 2 * D.degree - 1 - (i - 2 * E.degree)) h
  have hE := fun h => pair_lt E (i := 2 * E.degree - 1 - i) h
  change (if i < 2 * (D.degree + E.degree) then 2 * (D.degree + E.degree) - 1 -
      (if 2 * (D.degree + E.degree) - 1 - i < 2 * D.degree then
        D.pair (2 * (D.degree + E.degree) - 1 - i) else
        E.pair (2 * (D.degree + E.degree) - 1 - i - 2 * D.degree) + 2 * D.degree) else i) =
    if i < 2 * E.degree then
      (if i < 2 * E.degree then 2 * E.degree - 1 - E.pair (2 * E.degree - 1 - i) else i) else
      (if i - 2 * E.degree < 2 * D.degree then
        2 * D.degree - 1 - D.pair (2 * D.degree - 1 - (i - 2 * E.degree)) else
        i - 2 * E.degree) + 2 * E.degree
  by_cases h1 : i < 2 * E.degree
  · have := hE (by omega)
    rw [if_pos hi, if_neg (by omega), if_pos h1, if_pos h1,
      show 2 * (D.degree + E.degree) - 1 - i - 2 * D.degree = 2 * E.degree - 1 - i by omega]
    omega
  · have := hD (by omega)
    rw [if_pos hi, if_pos (by omega), if_neg h1, if_pos (by omega),
      show 2 * (D.degree + E.degree) - 1 - i = 2 * D.degree - 1 - (i - 2 * E.degree) by omega]
    omega

/-- The diagram whose chords join the endpoints 0 and 1, 2 and 4, 3 and 5. -/
def example₁ : LinearChordDiagram where
  degree := 3
  pair | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | n => n
  pair_pair | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
  pair_eq_self
    | 0 | 1 | 2 | 3 | 4 | 5 => by decide
    | n + 6 => ⟨fun _ => by omega, fun _ => rfl⟩

/-- The diagram whose chords join the endpoints 0 and 2, 1 and 3, 4 and 5. -/
def example₂ : LinearChordDiagram where
  degree := 3
  pair | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => 5 | 5 => 4 | n => n
  pair_pair | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
  pair_eq_self
    | 0 | 1 | 2 | 3 | 4 | 5 => by decide
    | n + 6 => ⟨fun _ => by omega, fun _ => rfl⟩

/-- A chord followed by two crossed chords has as its mirror image two crossed chords followed by a
chord. -/
theorem mirror_example : mirror example₁ = example₂ := by
  refine eq_of_pair rfl fun i hi => ?_
  change i < 6 at hi
  interval_cases i <;> rfl

/-- A diagram need not be its own mirror image. -/
theorem mirror_ne : mirror example₁ ≠ example₁ := fun h => by
  rw [mirror_example] at h
  exact absurd (congrArg (fun D => D.pair 0) h) (by decide)

/-- Mirror images are compatible with the four-term relations and with moving the point at which a
circle is cut: reversing the Wilson loop is a linear map on chord diagrams on a circle modulo
four-term relations. -/
theorem exists_linearMap (R : Type*) [CommRing R] :
    ∃ τ : ChordDiagramAlgebra R →ₗ[R] ChordDiagramAlgebra R, ∀ D : LinearChordDiagram,
      τ (RingQuot.mkAlgHom R (circleRel R) (.of R _ D)) =
        RingQuot.mkAlgHom R (circleRel R) (.of R _ (mirror D)) :=
  ⟨(ChordDiagramAlgebra.orientationReversal R).toLinearMap, fun D => by
    simp only [ChordDiagramAlgebra.orientationReversal, AlgHom.toLinearMap_apply,
      RingQuot.liftAlgHom_mkAlgHom_apply, liftMul_of, mirror]⟩

end Published2.LinearChord.MirrorTests
