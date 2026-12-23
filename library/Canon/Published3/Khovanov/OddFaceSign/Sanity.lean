/-
Tests of the signs prescribed for the faces of the odd Khovanov cube.
-/
import Canon.Khovanov.Odd.SignAssignment.Sanity
import Canon.Published3.Khovanov.OddFaceSign

/-!
# Tests of the prescribed signs

* The edge assignments of type `X` and of type `Y` are exactly those with the prescribed product
  around every face.
* Values on the diagrams with two crossings: the Hopf diagram, two overlapping circles and two
  curls.
* The two conventions differ exactly at the ladybug configurations.
* The product of the six prescribed signs of a cube of dimension three is `1`: a cube has an even
  number of faces of the types `A` and `X`, and of the types `A` and `Y`.
-/

namespace Published3.OddFaceSignSanity

open Diagram OddKhovanov OddKhovanov.SignAssignmentSanity

variable {D : PD} {a : Arrows D}

/-- A face of type `A` is even in both conventions. -/
theorem oddFaceSign_of_isTypeA {f : Face D} (h : IsTypeA a f) (y : Bool) :
    oddFaceSign a y f = 1 :=
  if_pos (Or.inl h)

/-- A face of type `C` is odd in both conventions. -/
theorem oddFaceSign_of_isTypeC {f : Face D} (h : IsTypeC a f) (y : Bool) :
    oddFaceSign a y f = -1 := by
  obtain ⟨-, hAC, hXY⟩ := face_types a f
  refine if_neg ?_
  rintro (hA | hy)
  · exact hAC ⟨hA, h⟩
  · cases y
    · exact (hXY (Or.inl hy)).2.2.2 h
    · exact (hXY (Or.inr hy)).2.2.2 h

/-- A face of type `X` is even for the assignments of type `X` and odd for those of type `Y`. -/
theorem oddFaceSign_of_isTypeX {f : Face D} (h : IsTypeX a f) :
    oddFaceSign a false f = 1 ∧ oddFaceSign a true f = -1 := by
  refine ⟨if_pos (Or.inr h), if_neg ?_⟩
  rintro (hA | hY)
  · exact ((face_types a f).2.2 (Or.inl h)).2.2.1 hA
  · exact (typeX_iff_not_typeY a f h.1).1 h hY

/-- A face of type `Y` is odd for the assignments of type `X` and even for those of type `Y`. -/
theorem oddFaceSign_of_isTypeY {f : Face D} (h : IsTypeY a f) :
    oddFaceSign a false f = -1 ∧ oddFaceSign a true f = 1 := by
  refine ⟨if_neg ?_, if_pos (Or.inr h)⟩
  rintro (hA | hX)
  · exact ((face_types a f).2.2 (Or.inr h)).2.2.1 hA
  · exact (typeX_iff_not_typeY a f h.1).1 hX h

/-- The edge assignments of type `X` are those with the prescribed sign around every face. -/
theorem isTypeXAssignment_iff (ε : Edge D → ℤˣ) :
    IsTypeXAssignment a ε ↔ ∀ f : Face D, f.sign ε = oddFaceSign a false f := by
  refine forall_congr' fun f => ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩
  · rcases (face_types a f).1 with hA | hC | hX | hY
    · rw [h.1 (Or.inl hA), oddFaceSign_of_isTypeA hA]
    · rw [h.2 (Or.inl hC), oddFaceSign_of_isTypeC hC]
    · rw [h.1 (Or.inr hX), (oddFaceSign_of_isTypeX hX).1]
    · rw [h.2 (Or.inr hY), (oddFaceSign_of_isTypeY hY).1]
  · rintro (hA | hX)
    · rw [h, oddFaceSign_of_isTypeA hA]
    · rw [h, (oddFaceSign_of_isTypeX hX).1]
  · rintro (hC | hY)
    · rw [h, oddFaceSign_of_isTypeC hC]
    · rw [h, (oddFaceSign_of_isTypeY hY).1]

/-- The edge assignments of type `Y` are those with the prescribed sign around every face. -/
theorem isTypeYAssignment_iff (ε : Edge D → ℤˣ) :
    IsTypeYAssignment a ε ↔ ∀ f : Face D, f.sign ε = oddFaceSign a true f := by
  refine forall_congr' fun f => ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩
  · rcases (face_types a f).1 with hA | hC | hX | hY
    · rw [h.1 (Or.inl hA), oddFaceSign_of_isTypeA hA]
    · rw [h.2 (Or.inl hC), oddFaceSign_of_isTypeC hC]
    · rw [h.2 (Or.inr hX), (oddFaceSign_of_isTypeX hX).2]
    · rw [h.1 (Or.inr hY), (oddFaceSign_of_isTypeY hY).2]
  · rintro (hA | hY)
    · rw [h, oddFaceSign_of_isTypeA hA]
    · rw [h, (oddFaceSign_of_isTypeY hY).2]
  · rintro (hC | hX)
    · rw [h, oddFaceSign_of_isTypeC hC]
    · rw [h, (oddFaceSign_of_isTypeX hX).2]

/-- On the Hopf diagram the face is odd when the two arrows have the same label and even when they
have different labels, in both conventions. -/
theorem oddFaceSign_hopf (a : Arrows Example.hopf) (y : Bool) :
    oddFaceSign a y hopfFace = if a (0 : Fin 2) = a (1 : Fin 2) then -1 else 1 := by
  split_ifs with h
  · exact oddFaceSign_of_isTypeC ((type_hopf a _).1.2 h) y
  · exact oddFaceSign_of_isTypeA ((type_hopf a _).2.1.2 h) y

/-- For two overlapping circles the face is a ladybug configuration: with equal labels of the two
arrows it is even for the assignments of type `X` and odd for those of type `Y`, with different
labels the opposite. -/
theorem oddFaceSign_overlap (a : Arrows overlap) :
    oddFaceSign a false overlapFace = (if a (0 : Fin 2) = a (1 : Fin 2) then 1 else -1) ∧
      oddFaceSign a true overlapFace = if a (0 : Fin 2) = a (1 : Fin 2) then -1 else 1 := by
  split_ifs with h
  · exact oddFaceSign_of_isTypeX ((type_overlap a _).1.2 h)
  · exact oddFaceSign_of_isTypeY ((type_overlap a _).2.2 h)

/-- Two curls that both split give an even face, and two that both merge an odd face. -/
theorem oddFaceSign_curls (a : Arrows curls) (b : Arrows curls.mirror) (y : Bool) :
    oddFaceSign a y curlsFace = 1 ∧ oddFaceSign b y mirrorCurlsFace = -1 :=
  ⟨oddFaceSign_of_isTypeA (type_curls a b).1 y, oddFaceSign_of_isTypeC (type_curls a b).2 y⟩

/-- The two conventions prescribe different signs exactly at the ladybug configurations. -/
theorem oddFaceSign_ne_iff (f : Face D) :
    oddFaceSign a false f ≠ oddFaceSign a true f ↔
      KhovanovB.IsLadybug D f.source f.fst f.snd := by
  have h1 : (1 : ℤˣ) ≠ -1 := by decide
  constructor
  · intro h
    rcases (face_types a f).1 with hA | hC | hX | hY
    · exact absurd ((oddFaceSign_of_isTypeA hA _).trans (oddFaceSign_of_isTypeA hA _).symm) h
    · exact absurd ((oddFaceSign_of_isTypeC hC _).trans (oddFaceSign_of_isTypeC hC _).symm) h
    · exact hX.1
    · exact hY.1
  · intro h
    by_cases hX : IsTypeX a f
    · rw [(oddFaceSign_of_isTypeX hX).1, (oddFaceSign_of_isTypeX hX).2]
      exact h1
    · have hY : IsTypeY a f := not_not.1 fun hY => hX ((typeX_iff_not_typeY a f h).2 hY)
      rw [(oddFaceSign_of_isTypeY hY).1, (oddFaceSign_of_isTypeY hY).2]
      exact h1.symm

/-- The face of a cube of dimension three at its first vertex `s`, or at the vertex opposite to it,
that leaves out one of three crossings: in the state `s` the crossing left out is given the
smoothing `b`. -/
def cubeFace (s : D.State) {c d : D.Crossing} (e : D.Crossing) (b : Bool) (hcd : c < d)
    (hce : c ≠ e) (hde : d ≠ e) (hc : s c = false) (hd : s d = false) : Face D :=
  ⟨Function.update s e b, c, d, hcd, (Function.update_of_ne hce b s).trans hc,
    (Function.update_of_ne hde b s).trans hd⟩

/-- **Each cube has an even number of faces of the types `A` and `X`, and of the types `A` and
`Y`**: the product of the six signs prescribed for the faces of a cube of dimension three is
`1`. -/
theorem prod_oddFaceSign_cube (y : Bool) (s : D.State) {c d e : D.Crossing} (hcd : c < d)
    (hde : d < e) (hc : s c = false) (hd : s d = false) (he : s e = false) :
    ∏ b : Bool,
      (oddFaceSign a y (cubeFace s e b hcd (hcd.trans hde).ne hde.ne hc hd) *
        oddFaceSign a y (cubeFace s d b (hcd.trans hde) hcd.ne hde.ne' hc he) *
        oddFaceSign a y (cubeFace s c b hde hcd.ne' (hcd.trans hde).ne' hd he)) = 1 := by
  obtain ⟨ε, hε⟩ : ∃ ε : Edge D → ℤˣ, ∀ f : Face D, f.sign ε = oddFaceSign a y f := by
    cases y
    · obtain ⟨ε, hε, -⟩ := (exists_assignments_anticommuting a).1
      exact ⟨ε, (isTypeXAssignment_iff ε).1 hε⟩
    · obtain ⟨ε, hε, -⟩ := (exists_assignments_anticommuting a).2
      exact ⟨ε, (isTypeYAssignment_iff ε).1 hε⟩
  have h0 : ∀ {x : D.Crossing}, s x = false → Function.update s x false = s := fun {x} h =>
    h ▸ Function.update_eq_self x s
  have comm : ∀ {x x' : D.Crossing}, x < x' →
      Function.update (Function.update s x' true) x true =
        Function.update (Function.update s x true) x' true := fun h =>
    Function.update_comm h.ne' true true s
  -- each of the twelve edges lies on two of the six faces
  have key : ∀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ : ℤˣ,
      x₁ * x₂ * (x₃ * x₄) * (x₅ * x₆ * (x₇ * x₄)) * (x₈ * x₆ * (x₉ * x₂)) *
        (x₁₀ * x₈ * (x₁₁ * x₅) * (x₁₀ * x₉ * (x₁₂ * x₁)) * (x₁₁ * x₇ * (x₁₂ * x₃))) = 1 := by
    intros x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂
    refine Eq.trans (b := (x₁ * x₁) * (x₂ * x₂) * (x₃ * x₃) * (x₄ * x₄) * (x₅ * x₅) * (x₆ * x₆) *
      (x₇ * x₇) * (x₈ * x₈) * (x₉ * x₉) * (x₁₀ * x₁₀) * (x₁₁ * x₁₁) * (x₁₂ * x₁₂)) (by ac_rfl) ?_
    simp only [Int.units_mul_self, mul_one]
  simp only [← hε, Fintype.prod_bool, Face.sign, Face.edge₁, Face.edge₂, Face.edge₃, Face.edge₄,
    cubeFace, h0 hc, h0 hd, h0 he, comm hcd, comm hde, comm (hcd.trans hde)]
  exact key _ _ _ _ _ _ _ _ _ _ _ _

end Published3.OddFaceSignSanity
