/-
The disjoint union on the spaces of chord diagrams on circles.
-/
import Canon.Published2.ChordUnion.Diagram
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# The disjoint union on the spaces of chord diagrams

The disjoint union of chord diagrams respects the four-term and the one-term relations, so that it
is a product of the spaces of chord diagrams.

## Main definitions

* `Published2.ChordUnion.union R a b`: the disjoint union on the spaces of chord diagrams, as a
  bilinear map.
* `Published2.ChordUnion.reducedUnion R a b`: the same on the spaces of unframed chord diagrams.
-/

noncomputable section

namespace Published2.ChordUnion

open ChordDiagram Finsupp

variable {a b : ℕ}

/-- A disjoint union has an isolated chord if the first diagram has one. -/
theorem hasIsolatedChord_left {D : OnCircles a} (h : D.HasIsolatedChord) (E : OnCircles b) :
    (diagram D E).HasIsolatedChord := by
  obtain ⟨w, hw, c, x, s, t, hc, hs⟩ := OnCircles.hasIsolatedChord_iff_exists.1 h
  obtain ⟨hwc, rfl⟩ := OnCircles.exists_mk_of_mem hw
  obtain ⟨v, hv, rfl⟩ := E.exists_mk
  rw [diagram_mk]
  refine OnCircles.hasIsolatedChord_mk (c := Fin.castAdd b c) (a := 2 * x)
    (s := s.map fun x => 2 * x) (v := t.map fun x => 2 * x) _ ?_ fun y hy => ?_
  · simp [hc]
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    rw [List.count_map_of_injective _ _ injective_two_mul, hs z hz]

/-- A disjoint union has an isolated chord if the second diagram has one. -/
theorem hasIsolatedChord_right (D : OnCircles a) {E : OnCircles b} (h : E.HasIsolatedChord) :
    (diagram D E).HasIsolatedChord := by
  obtain ⟨w, hw, c, x, s, t, hc, hs⟩ := OnCircles.hasIsolatedChord_iff_exists.1 h
  obtain ⟨hwc, rfl⟩ := OnCircles.exists_mk_of_mem hw
  obtain ⟨u, hu, rfl⟩ := D.exists_mk
  rw [diagram_mk]
  refine OnCircles.hasIsolatedChord_mk (c := Fin.natAdd a c) (a := 2 * x + 1)
    (s := s.map fun x => 2 * x + 1) (v := t.map fun x => 2 * x + 1) _ ?_ fun y hy => ?_
  · simp [hc]
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    rw [List.count_map_of_injective _ _ injective_two_mul_add_one, hs z hz]

section Relations

variable (R : Type*) [CommRing R]

/-- The disjoint union of combinations of chord diagrams, with values in a quotient of the space of
chord diagrams. -/
private abbrev freeUnion {P : Type*} [AddCommGroup P] [Module R P] (q : Space R (a + b) →ₗ[R] P) :
    (OnCircles a →₀ R) →ₗ[R] (OnCircles b →₀ R) →ₗ[R] P :=
  Finsupp.lift ((OnCircles b →₀ R) →ₗ[R] P) R (OnCircles a) fun D =>
    Finsupp.lift P R (OnCircles b) fun E => q (Space.of R (diagram D E))

/-- The disjoint union vanishes on the four-term relations in the first diagram. -/
private theorem fourTerm_le_ker {P : Type*} [AddCommGroup P] [Module R P]
    (q : Space R (a + b) →ₗ[R] P) : fourTerm R a ≤ LinearMap.ker (freeUnion (b := b) R q) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, x, y, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, hx₁, hx₂, hne, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  refine Finsupp.lhom_ext' fun E => LinearMap.ext_ring ?_
  obtain ⟨v, hv, rfl⟩ := E.exists_mk
  simp only [freeUnion, map_sub, map_add, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul,
    one_smul, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, Finsupp.lsingle_apply,
    LinearMap.zero_apply, diagram_mk, words_insertAt_left]
  rw [← map_sub, ← map_add, ← map_sub, Space.of_sub_of_add_of_sub_of R (words w v) (2 * x) (2 * y)
    (Fin.castAdd b c₁) (Fin.castAdd b c₂) i₁ i₂ _ _ _ _ ?_ ?_ fun h => hne ?_, map_zero]
  · rw [words_castAdd, List.getElem?_map, hx₁, Option.map_some]
  · rw [words_castAdd, List.getElem?_map, hx₂, Option.map_some]
  · rw [Prod.mk.injEq] at h ⊢
    exact ⟨Fin.castAdd_injective a b h.1, h.2⟩

/-- The disjoint union vanishes on the four-term relations in the second diagram. -/
private theorem fourTerm_le_ker_flip {P : Type*} [AddCommGroup P] [Module R P]
    (q : Space R (a + b) →ₗ[R] P) : fourTerm R b ≤ LinearMap.ker (freeUnion (a := a) R q).flip := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, x, y, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, hx₁, hx₂, hne, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
  obtain ⟨u, hu, rfl⟩ := D.exists_mk
  change freeUnion R q (single (OnCircles.mk u hu) 1) _ = 0
  simp only [freeUnion, map_sub, map_add, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul,
    one_smul, diagram_mk, words_insertAt_right]
  rw [← map_sub, ← map_add, ← map_sub, Space.of_sub_of_add_of_sub_of R (words u w) (2 * x + 1)
    (2 * y + 1) (Fin.natAdd a c₁) (Fin.natAdd a c₂) i₁ i₂ _ _ _ _ ?_ ?_ fun h => hne ?_, map_zero]
  · rw [words_natAdd, List.getElem?_map, hx₁, Option.map_some]
  · rw [words_natAdd, List.getElem?_map, hx₂, Option.map_some]
  · rw [Prod.mk.injEq] at h ⊢
    exact ⟨Fin.natAdd_injective b a h.1, h.2⟩

/-- The disjoint union vanishes on unframed chord diagrams when the first diagram has an isolated
chord. -/
private theorem oneTerm_le_ker :
    oneTerm R a ≤ LinearMap.ker (freeUnion (b := b) R (Space.toReduced R (a + b))) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  refine Finsupp.lhom_ext' fun E => LinearMap.ext_ring ?_
  simp only [freeUnion, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul,
    LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply, Space.toReduced_of]
  exact ReducedSpace.of_eq_zero_of_hasIsolatedChord R (hasIsolatedChord_left hD E)

/-- The disjoint union vanishes on unframed chord diagrams when the second diagram has an isolated
chord. -/
private theorem oneTerm_le_ker_flip :
    oneTerm R b ≤ LinearMap.ker (freeUnion (a := a) R (Space.toReduced R (a + b))).flip := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨E, hE, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
  change freeUnion R _ (single D 1) _ = 0
  simp only [freeUnion, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul,
    Space.toReduced_of]
  exact ReducedSpace.of_eq_zero_of_hasIsolatedChord R (hasIsolatedChord_right D hE)

end Relations

/-- The disjoint union on the spaces of chord diagrams modulo the four-term relations: the bilinear
map that sends the classes of a diagram `D` on `a` circles and a diagram `E` on `b` circles to the
class of `D ⊔ E`.

See more: le-murakami-ohtsuki p.10
Convention: diagrams of chords on numbered circles, without trivalent vertices; coefficients in any commutative ring, where the source takes the complex numbers. -/
def union (R : Type*) [CommRing R] (a b : ℕ) :
    Space R a →ₗ[R] Space R b →ₗ[R] Space R (a + b) :=
  (freeUnion R LinearMap.id).liftQ₂ (fourTerm R a) (fourTerm R b)
    (fourTerm_le_ker R LinearMap.id) (fourTerm_le_ker_flip R LinearMap.id)

/-- The disjoint union on the spaces of unframed chord diagrams, modulo the four-term and the
one-term relations: the bilinear map that sends the classes of a diagram `D` on `a` circles and a
diagram `E` on `b` circles to the class of `D ⊔ E`.

See more: le-murakami-ohtsuki p.10
Convention: diagrams with an isolated chord are zero, where the source keeps the framing; chords on numbered circles, without trivalent vertices; coefficients in any commutative ring, where the source takes the complex numbers. -/
def reducedUnion (R : Type*) [CommRing R] (a b : ℕ) :
    ReducedSpace R a →ₗ[R] ReducedSpace R b →ₗ[R] ReducedSpace R (a + b) :=
  (freeUnion R (Space.toReduced R (a + b))).liftQ₂ (fourTerm R a ⊔ oneTerm R a)
    (fourTerm R b ⊔ oneTerm R b) (sup_le (fourTerm_le_ker R _) (oneTerm_le_ker R))
    (sup_le (fourTerm_le_ker_flip R _) (oneTerm_le_ker_flip R))

end Published2.ChordUnion

end
