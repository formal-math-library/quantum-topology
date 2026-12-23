import Canon.Published3.CombinatorialMap.UnionOfTori
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Lemmas.CombinatorialMap.TwoSurfaces
import Canon.Lemmas.Links3.CombinatorialMap.UnionOfTori

/-!
# Tests for surfaces whose components are tori

* A connected surface passes when its genus is one, so the torus passes and the sphere does not.
* Two tori pass; a sphere together with a surface of genus two does not, although its Euler
  characteristic is zero.
* For a triangulated surface the condition is that each component has half as many vertices as
  triangles.
-/

namespace Published3.CombinatorialMap.UnionOfToriTest

open CombinatorialMapB

universe u

variable {D V E F : Type u} [Finite D]

/-- A connected surface is a union of tori exactly when its genus is one. -/
theorem isUnionOfTori_iff_genus_eq_one {M : CombinatorialMapB D V E F} {g : ℕ}
    (h : M.HasGenus g) : IsUnionOfTori M ↔ g = 1 :=
  isUnionOfTori_iff_of_hasGenus h

/-- The torus is a union of tori. -/
theorem isUnionOfTori_thetaTorus : IsUnionOfTori thetaTorus :=
  (isUnionOfTori_iff_of_hasGenus (g := 1)
    ⟨⟨0⟩, thetaTorus_connected, by simp [Nat.card_eq_fintype_card]⟩).2 rfl

/-- The sphere is not. -/
theorem not_isUnionOfTori_tetrahedron : ¬IsUnionOfTori tetrahedron := fun h =>
  absurd ((isUnionOfTori_iff_of_hasGenus (g := 0)
    ⟨⟨0⟩, tetrahedron_connected, by simp [Nat.card_eq_fintype_card]⟩).1 h) zero_ne_one

/-- Two tori are a union of tori. -/
theorem isUnionOfTori_twoSquareTori : IsUnionOfTori twoSquareTori := by
  intro c
  obtain ⟨d, rfl⟩ := Quotient.exists_rep c
  have hS : {x | twoSquareTori.component x = twoSquareTori.component d} = {x | x.1 = d.1} := by
    ext x
    refine ⟨eq_of_component_eq (M := twoSquareTori) Prod.fst (fun _ => rfl) fun _ => rfl,
      fun h => ?_⟩
    exact component_eq_of_vert_eq h
  have key : ∀ a : ZMod 2, (twoSquareTori.vert '' {x | x.1 = a}).toFinset.card = 1 ∧
      (twoSquareTori.edge '' {x | x.1 = a}).toFinset.card = 2 ∧
      (twoSquareTori.face '' {x | x.1 = a}).toFinset.card = 1 := by decide
  show twoSquareTori.componentEulerChar (twoSquareTori.component d) = 0
  rw [componentEulerChar, hS, Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card',
    Set.ncard_eq_toFinset_card', (key d.1).1, (key d.1).2.1, (key d.1).2.2]
  norm_num

/-- A sphere and a surface of genus two have Euler characteristic zero together, but they are not a
union of tori. -/
theorem not_isUnionOfTori_sphereAndDouble : ¬IsUnionOfTori sphereAndDouble := by
  intro h
  have hS : {x | sphereAndDouble.component x = sphereAndDouble.component (Sum.inr 0)} =
      {x | x.isLeft = false} := by
    ext x
    refine ⟨eq_of_component_eq (M := sphereAndDouble) Sum.isLeft (by decide) (by decide),
      fun h => ?_⟩
    obtain ⟨a | a, rfl⟩ : ∃ y, y = x := ⟨x, rfl⟩
    · simp at h
    · have key : ∀ a : ZMod 2, a = 0 ∨ sphereAndDouble.flip (Sum.inr 0) = Sum.inr a := by decide
      rcases key a with rfl | h1
      · rfl
      · rw [Set.mem_ofPred_eq, ← h1, component_flip]
  have key : (sphereAndDouble.vert '' {x | x.isLeft = false}).toFinset.card = 2 ∧
      (sphereAndDouble.edge '' {x | x.isLeft = false}).toFinset.card = 1 ∧
      (sphereAndDouble.face '' {x | x.isLeft = false}).toFinset.card = 1 := by decide
  have h1 := h (sphereAndDouble.component (Sum.inr 0))
  rw [componentEulerChar, hS, Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card',
    Set.ncard_eq_toFinset_card', key.1, key.2.1, key.2.2] at h1
  norm_num at h1

/-- For a triangulated surface each component has half as many vertices as triangles. -/
theorem isUnionOfTori_iff_triangles (M : CombinatorialMapB D V E F) (hM : M.dual.IsTrivalent) :
    IsUnionOfTori M ↔ ∀ c : M.Component, 2 * (M.vert '' {d | M.component d = c}).ncard =
      (M.face '' {d | M.component d = c}).ncard :=
  isUnionOfTori_iff_of_triangles M hM

end Published3.CombinatorialMap.UnionOfToriTest
