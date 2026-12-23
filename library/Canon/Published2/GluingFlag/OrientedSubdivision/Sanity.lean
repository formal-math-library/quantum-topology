import Canon.Published2.GluingFlag.OrientedSubdivision
import Canon.Published2.GluingOrientation.Sanity

/-!
# Tests for the second barycentric subdivision of an oriented gluing

* The sign of a small tetrahedron is the sign of its tetrahedron times those of the two orderings.
* The second subdivision has coherent signs exactly when the gluing can be oriented: it does for the
  complement of the figure-eight knot, and not for the Gieseking manifold.
* The opposite orientation gives the opposite signs.
-/

namespace Published2.GluingFlag.OrientedSubdivisionSanity

universe u

open Equiv GluingOrientation

open scoped Classical in
/-- Value. The sign of the tetrahedron that belongs to an ordering of the vertices of the
tetrahedron `t` and an ordering of the vertices of a tetrahedron of the first subdivision. -/
theorem sign_apply {τ : Type u} [Finite τ] {g : TetrahedralGluing τ} {s : τ → ℤˣ}
    (hs : IsOrientation g s) (t : τ) (σ π : Perm (Fin 4)) :
    (orientedSubdivision g hs).sign (secondFlagEquiv g ((t, σ), π)) =
      Perm.sign π * (Perm.sign σ * s t) :=
  congrArg (flagSign (flagSign s)) ((secondFlagEquiv g).symm_apply_apply _)

open scoped Classical in
/-- The opposite orientation gives the opposite signs. -/
theorem sign_neg {τ : Type u} [Finite τ] {g : TetrahedralGluing τ} {s : τ → ℤˣ}
    (hs : IsOrientation g s) (c : (secondComplex g).OrderedSimplex 3) :
    (orientedSubdivision g (Sanity.isOrientation_neg.2 hs)).sign c =
      -(orientedSubdivision g hs).sign c := by
  obtain ⟨⟨⟨t, σ⟩, π⟩, rfl⟩ := (secondFlagEquiv g).surjective c
  rw [sign_apply, sign_apply]
  simp

open scoped Classical in
/-- The second subdivision of a gluing is part of an oriented singular manifold exactly when the
gluing has an orientation. -/
theorem exists_iff {τ : Type u} [Finite τ] {g : TetrahedralGluing τ} :
    (∃ M : OrientedSingularManifold (simplices (barycentricSubdivision g)),
      M.toOrderedSimplicialComplex = secondComplex g) ↔ ∃ s, IsOrientation g s := by
  refine ⟨?_, fun ⟨s, hs⟩ => ⟨orientedSubdivision g hs, rfl⟩⟩
  rintro ⟨⟨K, hK, sign, hsign⟩, rfl⟩
  have h : ∀ j Φ, sign (secondFlagEquiv g (adjacent (barycentricSubdivision g) j Φ)) =
      -sign (secondFlagEquiv g Φ) := fun j Φ => by
    have := hsign (secondFlagEquiv g (adjacent (barycentricSubdivision g) j Φ))
      (secondFlagEquiv g Φ) j j ((secondFlagEquiv g).injective.ne (adjacent_ne j Φ))
      (Subtype.ext (funext fun k => secondVertex_adjacent (Fin.succAbove_ne j k) Φ))
    rwa [← neg_mul, mul_left_inj] at this
  obtain ⟨s, hs, -⟩ := exists_eq_flagSign (g := barycentricSubdivision g)
    (ε := fun Φ => sign (secondFlagEquiv g Φ)) h
  obtain ⟨s', hs', -⟩ := exists_eq_flagSign (g := g) (ε := s) fun j F => by
    simpa [barycentricSubdivision] using hs (F, j)
  exact ⟨s', hs'⟩

open scoped Classical in
/-- Example. The triangulation of the complement of the figure-eight knot by two tetrahedra gives an
oriented singular manifold with 1152 tetrahedra. -/
theorem card_figureEight : Nat.card ((orientedSubdivision TetrahedralGluing.Sanity.figureEightGluing
    Sanity.isOrientation_figureEight).OrderedSimplex 3) = 1152 := by
  refine (Nat.card_congr (secondFlagEquiv _).symm).trans ?_
  rw [Nat.card_eq_fintype_card]
  simp [Fintype.card_perm, Nat.factorial]

open scoped Classical in
/-- Non-example. The second subdivision of the Gieseking manifold has no coherent signs. -/
theorem not_exists_gieseking : ¬∃ M : OrientedSingularManifold
    (simplices (barycentricSubdivision TetrahedralGluing.Sanity.giesekingGluing)),
      M.toOrderedSimplicialComplex = secondComplex TetrahedralGluing.Sanity.giesekingGluing := by
  rw [exists_iff]
  exact fun ⟨s, hs⟩ => Sanity.not_isOrientation_gieseking s hs

end Published2.GluingFlag.OrientedSubdivisionSanity
