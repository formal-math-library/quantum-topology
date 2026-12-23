import Canon.Topology.Knot.Braid.BandGenerator
import Mathlib.Tactic.Group

namespace BandGeneratorExamples

open BraidGroup

/-- The Artin generator `σ₀ ∈ B_3` (the source's `σ_1`).
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§1, relations (1), (2), pdf p. 1.

Catalogue: qt-def-band-generator-birman-ko-lee-generator. -/
abbrev s₀ : BraidGroup 3 := sigma ⟨0, by decide⟩

/-- The Artin generator `σ₁ ∈ B_3` (the source's `σ_2`).
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§1, relations (1), (2), pdf p. 1.

Catalogue: qt-def-band-generator-birman-ko-lee-generator. -/
abbrev s₁ : BraidGroup 3 := sigma ⟨1, by decide⟩

/-- The band letter `(1, 0)` of `B_3` (the source's `a_{21}`).
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
Eq. (4), §1, pdf p. 3.

Catalogue: qt-def-band-generator-birman-ko-lee-generator. -/
abbrev l₁₀ : BandLetter 3 := ⟨((1 : Fin 3), 0), by decide⟩

/-- The band letter `(2, 1)` of `B_3` (the source's `a_{32}`).
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
Eq. (4), §1, pdf p. 3.

Catalogue: qt-def-band-generator-birman-ko-lee-generator. -/
abbrev l₂₁ : BandLetter 3 := ⟨((2 : Fin 3), 1), by decide⟩

/-- The band letter `(2, 0)` of `B_3` (the source's `a_{31}`), the one pair of strands of `B_3`
that are not adjacent.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
Eq. (4), §1, pdf p. 3.

Catalogue: qt-def-band-generator-birman-ko-lee-generator. -/
abbrev l₂₀ : BandLetter 3 := ⟨((2 : Fin 3), 0), by decide⟩

/-- The permutation of `σ₀` is the transposition `(0 1)`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§1, the map `Bn → Σn`, `σi ↦ (i, i + 1)`, pdf p. 1.

Catalogue: qt-def-band-generator-birman-ko-lee-generator. -/
theorem toPerm_s₀ : toPerm 3 s₀ = Equiv.swap 0 1 :=
  PresentedGroup.toGroup.of _

/-- The permutation of `σ₁` is the transposition `(1 2)`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§1, the map `Bn → Σn`, `σi ↦ (i, i + 1)`, pdf p. 1.

Catalogue: qt-def-band-generator-birman-ko-lee-generator. -/
theorem toPerm_s₁ : toPerm 3 s₁ = Equiv.swap 1 2 :=
  PresentedGroup.toGroup.of _

/-- The adjacent band generators of `B_3` are the Artin generators: `a_{10} = σ₀`, `a_{21} = σ₁`
(the source states the same fact in its own 1-based indexing).
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
Eq. (4), §1, pdf p. 3.
Catalogue: qt-def-band-generator-birman-ko-lee-generator. -/
theorem bandGenerator_adjacent : bandGenerator l₁₀ = s₀ ∧ bandGenerator l₂₁ = s₁ := by
  constructor <;> simp [bandGenerator, sigmaOfNat] <;> rfl

/-- Eq. (4) at the one non-adjacent pair of `B_3`: `a_{20} = σ₁ σ₀ σ₁⁻¹` (the source's
`a_{31} = σ_2 σ_1 σ_2⁻¹`: the conjugating word `σ_{t-1} ⋯ σ_{s+1}` is the single letter `σ₁`).
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
Eq. (4), §1, pdf p. 3.
Catalogue: qt-def-band-generator-birman-ko-lee-generator. -/
theorem bandGenerator_l₂₀ : bandGenerator l₂₀ = s₁ * s₀ * s₁⁻¹ := by
  simp [bandGenerator, sigmaOfNat]
  rfl

/-- The band generator `a_{20}` interchanges strands `2` and `0`: its permutation is the
transposition `(2 0)`, not an adjacent transposition (as in the source's description of the
band generators, there in 1-based indexing).
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
Eq. (4), §1, pdf p. 3.
Catalogue: qt-def-band-generator-birman-ko-lee-generator. -/
theorem toPerm_bandGenerator_l₂₀ : toPerm 3 (bandGenerator l₂₀) = Equiv.swap 2 0 := by
  rw [bandGenerator_l₂₀, map_mul, map_mul, map_inv, toPerm_s₀, toPerm_s₁]
  decide

/-- For `n = 3` the Artin generators are a proper subset of the band generators: `a_{20}` is
no `σ_i`, since its permutation `(2 0)` is neither `(0 1)` nor `(1 2)`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
Eq. (4), §1, pdf p. 3.
Catalogue: qt-def-band-generator-birman-ko-lee-generator. -/
theorem bandGenerator_l₂₀_not_mem_range_sigma :
    bandGenerator l₂₀ ∉ Set.range (sigma (n := 3)) := by
  rintro ⟨⟨i, hi⟩, h⟩
  have hp := congrArg (toPerm 3) h
  rw [toPerm_bandGenerator_l₂₀] at hp
  have hi' : i < 2 := hi
  interval_cases i
  · rw [show toPerm 3 (sigma ⟨0, hi⟩) = Equiv.swap 0 1 from toPerm_s₀] at hp
    exact absurd hp (by decide)
  · rw [show toPerm 3 (sigma ⟨1, hi⟩) = Equiv.swap 1 2 from toPerm_s₁] at hp
    exact absurd hp (by decide)

/-- The positive word `a_{21} a_{10}` (the source's `a_{32} a_{21}`), the word of `δ` in `B_3`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, Proposition 2.1, relation (8), pdf p. 6.
Catalogue: qt-def-positive-word-garside-band-generator-presentation. -/
abbrev wordA : List (BandLetter 3 × Bool) := [(l₂₁, true), (l₁₀, true)]

/-- The positive word `a_{20} a_{21}` (the source's `a_{31} a_{32}`), with the non-adjacent letter.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, Proposition 2.1, relation (8), pdf p. 6.
Catalogue: qt-def-positive-word-garside-band-generator-presentation. -/
abbrev wordB : List (BandLetter 3 × Bool) := [(l₂₀, true), (l₂₁, true)]

/-- The positive word `a_{10} a_{20}` (the source's `a_{21} a_{31}`).
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, Proposition 2.1, relation (8), pdf p. 6.
Catalogue: qt-def-positive-word-garside-band-generator-presentation. -/
abbrev wordC : List (BandLetter 3 × Bool) := [(l₁₀, true), (l₂₀, true)]

/-- The three words of relation (8) are positive: every letter of each is a positive power of a
band generator, checked letter by letter (two letters per word, not the empty word).
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, unnumbered, prose, pdf p. 7.
Catalogue: qt-def-positive-word-garside-band-generator-presentation. -/
theorem isPositiveBandWord_relation_eight :
    IsPositiveBandWord wordA ∧ IsPositiveBandWord wordB ∧ IsPositiveBandWord wordC := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl

/-- The near miss: `a_{21} a_{10}⁻¹`, the word `a_{21} a_{10}` with its second sign turned, is
not positive.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, unnumbered, prose, pdf p. 7.
Catalogue: qt-def-positive-word-garside-band-generator-presentation. -/
theorem not_isPositiveBandWord_turned :
    ¬ IsPositiveBandWord ([(l₂₁, true), (l₁₀, false)] : List (BandLetter 3 × Bool)) := by
  intro h
  exact absurd (h (l₁₀, false) (by simp)) (by decide)

/-- The three words of relation (8) are distinct words: positivity is a property of words.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, Proposition 2.1, relation (8), pdf p. 6.
Catalogue: qt-def-positive-word-garside-band-generator-presentation. -/
theorem words_distinct : wordA ≠ wordB ∧ wordB ≠ wordC ∧ wordA ≠ wordC := by
  decide

/-- The braid of the positive word `a_{21} a_{10}` is `σ₁ σ₀`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, Proposition 2.1, relation (8), pdf p. 6.
Catalogue: qt-def-positive-word-garside-band-generator-presentation. -/
theorem ofBandWord_wordA : ofBandWord 3 wordA = s₁ * s₀ := by
  obtain ⟨h₁₀, h₂₁⟩ := bandGenerator_adjacent
  simp only [ofBandWord, List.map_cons, List.map_nil, if_true, List.prod_cons, List.prod_nil,
    mul_one, h₁₀, h₂₁]

/-- Relation (8) of the source at `n = 3`, `t, s, r = 2, 1, 0`:
`a_{21} a_{10} = a_{20} a_{21} = a_{10} a_{20}` (the source's `a_{32}a_{21} = a_{31}a_{32} =
a_{21}a_{31}`): three distinct positive words, one braid `σ₁ σ₀`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, Proposition 2.1, relation (8), pdf p. 6.
Catalogue: qt-def-positive-word-garside-band-generator-presentation. -/
theorem ofBandWord_relation_eight :
    ofBandWord 3 wordB = s₁ * s₀ ∧ ofBandWord 3 wordC = s₁ * s₀ := by
  have braid : s₀ * s₁ * s₀ = s₁ * s₀ * s₁ := by
    have h := PresentedGroup.one_of_mem (rels := (CoxeterMatrix.A (3 - 1)).braidRelationsSet)
      (x := (CoxeterMatrix.A (3 - 1)).braidRelation ⟨0, by decide⟩ ⟨1, by decide⟩)
      ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), rfl⟩
    have h₁ : CoxeterMatrix.A (3 - 1) ⟨0, by decide⟩ ⟨1, by decide⟩ = 3 := by
      show (if (⟨0, by decide⟩ : Fin (3 - 1)) = ⟨1, by decide⟩ then 1 else _) = 3
      decide
    have h₂ : CoxeterMatrix.A (3 - 1) ⟨1, by decide⟩ ⟨0, by decide⟩ = 3 := by
      show (if (⟨1, by decide⟩ : Fin (3 - 1)) = ⟨0, by decide⟩ then 1 else _) = 3
      decide
    simp only [CoxeterMatrix.braidRelation, CoxeterSystem.braidWord, h₁, h₂,
      CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul, map_inv,
      mul_inv_eq_one] at h
    simp only [mul_assoc]
    first | exact h | exact h.symm
  obtain ⟨h₁₀, h₂₁⟩ := bandGenerator_adjacent
  simp only [ofBandWord, List.map_cons, List.map_nil, if_true, List.prod_cons, List.prod_nil,
    mul_one, h₁₀, h₂₁, bandGenerator_l₂₀]
  constructor
  · group
  · calc s₀ * (s₁ * s₀ * s₁⁻¹) = s₀ * s₁ * s₀ * s₁⁻¹ := by group
      _ = s₁ * s₀ * s₁ * s₁⁻¹ := by rw [braid]
      _ = s₁ * s₀ := by group

/-- The braid of the positive word `a_{21} a_{10}` is not `1`: its permutation is the
`3`-cycle `0 ↦ 2 ↦ 1 ↦ 0`, not the identity.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§2, Proposition 2.1, relation (8), pdf p. 6.
Catalogue: qt-def-positive-word-garside-band-generator-presentation. -/
theorem toPerm_ofBandWord_wordA :
    toPerm 3 (ofBandWord 3 wordA) = Equiv.swap 1 2 * Equiv.swap 0 1 ∧
      ofBandWord 3 wordA ≠ 1 := by
  have hp : toPerm 3 (ofBandWord 3 wordA) = Equiv.swap 1 2 * Equiv.swap 0 1 := by
    rw [ofBandWord_wordA, map_mul, toPerm_s₀, toPerm_s₁]
  refine ⟨hp, fun h => ?_⟩
  rw [h, map_one] at hp
  exact absurd hp (by decide)

end BandGeneratorExamples
