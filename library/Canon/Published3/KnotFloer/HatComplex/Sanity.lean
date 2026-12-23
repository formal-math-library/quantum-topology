/-
Tests for the complexes of the hat version of the surgery mapping cone of a knot.
-/
import Canon.Lemmas.FurtherTheory.KnotFloer.SmallKnots
import Canon.Lemmas.Links3.KnotFloer.HatRestriction
import Canon.Published2.KnotComplex.Column
import Canon.Published3.KnotFloer.HatComplex

/-!
# Tests for the complexes `Âₛ` and `B̂`

* They are the subcomplexes of `A⁺ₛ` and `B⁺` of the chains that `U` kills.
* The complex `B̂` is the one that the knot filters, `Published2.KnotComplex.column`, and `Âₛ` has
  the same basis for every `s` at least the largest Alexander grading.
* For the right-handed trefoil the class that generates the homology of `B̂` comes from the level
  one of the filtration by the knot, and every cycle of the level zero is a boundary, so that
  `τ = 1`.
-/

noncomputable section

namespace Published3.KnotFloer.HatComplexSanity

open _root_.KnotFloer FloerAnalysis Finsupp FurtherTheory.SurgeryCone

variable {G : Type} (C : KnotComplex G)

/-- The chains of `Âₛ` are those of `A⁺ₛ` that the variable kills. -/
theorem exists_hatAComplex_eq_iff (s : ℤ) (v : (aComplex C s).Chain) :
    (∃ w : (hatAComplex C s).Chain, projection LinearMap.id _ _ w = v) ↔
      (aComplex C s).U v = 0 := by
  refine ⟨?_, fun hv => ⟨_, (isHatRegion_hookRegion s).projection_projection
    (isUpperSet_aRegion s) v hv⟩⟩
  rintro ⟨w, rfl⟩
  exact (isHatRegion_hookRegion s).U_projection (isUpperSet_aRegion s) w

/-- The complex `Âₛ` is a subcomplex of `A⁺ₛ`. -/
theorem inclusion_comp_hatAComplex (s : ℤ) :
    projection LinearMap.id _ _ ∘ₗ (hatAComplex C s).differential =
      (aComplex C s).differential ∘ₗ projection LinearMap.id _ _ :=
  (isHatRegion_hookRegion s).projection_comp_differential (isUpperSet_aRegion s)

/-- The chains of `B̂` are those of `B⁺` that the variable kills. -/
theorem exists_hatBComplex_eq_iff (v : (bComplex C).Chain) :
    (∃ w : (hatBComplex C).Chain, projection LinearMap.id _ _ w = v) ↔ (bComplex C).U v = 0 := by
  refine ⟨?_, fun hv => ⟨_, isHatRegion_column.projection_projection isUpperSet_bRegion v hv⟩⟩
  rintro ⟨w, rfl⟩
  exact isHatRegion_column.U_projection isUpperSet_bRegion w

/-- The complex `B̂` is a subcomplex of `B⁺`. -/
theorem inclusion_comp_hatBComplex :
    projection LinearMap.id _ _ ∘ₗ (hatBComplex C).differential =
      (bComplex C).differential ∘ₗ projection LinearMap.id _ _ :=
  isHatRegion_column.projection_comp_differential isUpperSet_bRegion

/-- The complex `B̂` is the complex that the knot filters. -/
theorem column_eq : (Published2.KnotComplex.column C).Generator = (hatBComplex C).basis ∧
    (Published2.KnotComplex.column C).d = (hatBComplex C).differential ∧
    (Published2.KnotComplex.column C).maslov = (hatBComplex C).grading :=
  ⟨rfl, rfl, rfl⟩

/-- For `s` at least the largest Alexander grading the complexes `Âₛ` and `B̂` have the same
basis. -/
theorem basis_hatAComplex_of_le (s : ℤ) (h : ∀ x, C.alexander x ≤ s) :
    (hatAComplex C s).basis = (hatBComplex C).basis := by
  refine Set.ext fun ⟨x, a⟩ => ?_
  have := h x
  simp only [regionBasis, hookRegion, Set.mem_ofPred_eq]
  omega

/-- The homology of `Âₛ` is that of the hook of `C` at `s`. -/
theorem homology_hatAComplex (s : ℤ) :
    HeegaardFloer.differentialHomology (hatAComplex C s).differential = hatSurgeryHomology C s :=
  rfl

section Trefoil

/-- The coefficients of a boundary in `B̂` for the trefoil. -/
theorem hatBComplex_trefoil (v : (hatBComplex trefoilComplex).Chain)
    (p : (hatBComplex trefoilComplex).basis) :
    (hatBComplex trefoilComplex).differential v p = if p.1.1 = 2 then v ⟨(1, 0), rfl⟩ else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw =>
    rw [map_add, Finsupp.add_apply, hu, hw]
    split_ifs <;> simp
  | single q c =>
    rw [← smul_single_one, map_smul, Finsupp.smul_apply]
    obtain ⟨⟨x, a⟩, hq⟩ := q
    obtain ⟨⟨y, b⟩, hp⟩ := p
    obtain rfl : a = 0 := hq
    obtain rfl : b = 0 := hp
    rw [projection_apply_single, infinityDifferential_trefoil]
    fin_cases x <;> fin_cases y <;> simp [Subtype.ext_iff]

/-- The element `[x₀, 0]` is a cycle of `B̂` for the trefoil and no boundary. -/
theorem hatBComplex_trefoil_generator :
    (hatBComplex trefoilComplex).differential (single ⟨(0, 0), rfl⟩ 1) = 0 ∧
      ∀ v, (hatBComplex trefoilComplex).differential v ≠ single ⟨(0, 0), rfl⟩ 1 := by
  refine ⟨Finsupp.ext fun p => ?_, fun v hv => ?_⟩
  · rw [hatBComplex_trefoil]
    simp [Subtype.ext_iff]
  · have h := DFunLike.congr_fun hv ⟨(0, 0), rfl⟩
    rw [hatBComplex_trefoil, single_eq_same] at h
    simp at h

/-- Every cycle of `B̂` for the trefoil that lies in the level zero of the filtration by the knot is
a boundary. -/
theorem hatBComplex_trefoil_boundary (v : (hatBComplex trefoilComplex).Chain)
    (hv : (hatBComplex trefoilComplex).differential v = 0)
    (h : ∀ p ∈ v.support, (Published2.KnotComplex.column trefoilComplex).level p ≤ 0) :
    ∃ w, (hatBComplex trefoilComplex).differential w = v := by
  refine ⟨single ⟨(1, 0), rfl⟩ (v ⟨(2, 0), rfl⟩), Finsupp.ext fun p => ?_⟩
  rw [hatBComplex_trefoil, single_eq_same]
  obtain ⟨⟨x, a⟩, hp⟩ := p
  obtain rfl : a = 0 := hp
  fin_cases x
  · by_contra hne
    have := h ⟨(0, 0), rfl⟩ (mem_support_iff.2 fun h0 => hne (by simpa using h0.symm))
    simp [Published2.KnotComplex.column, trefoilComplex] at this
  · have h1 := DFunLike.congr_fun hv ⟨(2, 0), rfl⟩
    rw [hatBComplex_trefoil] at h1
    simpa using h1.symm
  · simp

end Trefoil

end Published3.KnotFloer.HatComplexSanity

end
