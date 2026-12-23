/-
Tests for admissible vectors of normal coordinates.
-/
import Canon.NormalSurfaces.Counting.Sanity
import Canon.Published3.NormalSurface.Admissible

/-!
# Tests for `Published3.NormalSurface.IsAdmissible`

* Haken's theorem: a vector is admissible exactly when it satisfies the matching equations and has
  at most one type of quadrilateral in each tetrahedron.
* One triangle at every corner of every tetrahedron is admissible in every triangulation; these
  triangles form the links of the vertices.
* Sums of admissible vectors are admissible when they have at most one type of quadrilateral in each
  tetrahedron.
* In a tetrahedron with two faces glued, triangles and quadrilaterals that are and are not
  admissible. -/

namespace Published3.NormalSurface.AdmissibleSanity

open NormalSurfaces

variable {n : ℕ} (G : PartialGluing n) (x y : Fin n × Fin 7 → ℕ)

/-- **Property of the source.** Haken's theorem: a vector is admissible exactly when it satisfies
the matching equations and the quadrilateral conditions. -/
theorem isAdmissible_iff : IsAdmissible G x ↔ SatisfiesMatching G x ∧ HasOneSquareType x :=
  CountingSanity.exists_hasNormalCoordinates_iff G x

/-- **Example.** One triangle at every corner of every tetrahedron is admissible: in every
triangulation these triangles form the links of the vertices. -/
theorem isAdmissible_vertexLinks : IsAdmissible G fun p => if p.2.val < 4 then 1 else 0 := by
  have h : ∀ t a b, arcsAt (n := n) (fun p => if p.2.val < 4 then 1 else 0) t a b = 1 := by
    intro t a b
    unfold arcsAt
    rw [Finset.sum_eq_zero fun k hk => if_neg (Nat.not_lt.2 (Finset.mem_filter.1 hk).2.1)]
    exact if_pos b.2
  rw [isAdmissible_iff]
  refine ⟨fun t a u σ _ b _ => by rw [h, h], fun t k l hk _ h => ?_⟩
  exact absurd (if_neg (Nat.not_lt.2 hk)) h

variable {G x y} in
/-- **Property of the source.** The sum of two admissible vectors is admissible when it has at most
one type of quadrilateral in each tetrahedron. -/
theorem isAdmissible_add (hx : IsAdmissible G x) (hy : IsAdmissible G y)
    (h : HasOneSquareType (x + y)) : IsAdmissible G (x + y) := by
  rw [isAdmissible_iff] at hx hy ⊢
  have ha : ∀ t a b, arcsAt (x + y) t a b = arcsAt x t a b + arcsAt y t a b := fun t a b => by
    simp only [arcsAt, Pi.add_apply, Finset.sum_add_distrib]
    omega
  exact ⟨fun t a u σ hp b hb => by rw [ha, ha, hx.1 t a u σ hp b hb, hy.1 t a u σ hp b hb], h⟩

/-- **Example.** Glue two faces of one tetrahedron so that the corners 0 and 1 are exchanged. The
triangle at the corner 0 alone is not admissible, and neither is one quadrilateral of the type 5. -/
theorem not_isAdmissible_folded (G : PartialGluing 1)
    (hG : G.pairing (0, 0) = some ((0, 1), Equiv.swap 0 1)) :
    ¬ IsAdmissible G (fun p => if p.2 = 0 then 1 else 0) ∧
      ¬ IsAdmissible G fun p => if p.2 = 5 then 1 else 0 := by
  rw [isAdmissible_iff, isAdmissible_iff]
  exact ⟨fun h => absurd (h.1 0 0 (0, 1) (Equiv.swap 0 1) hG 1 (by decide)) (by decide),
    fun h => absurd (h.1 0 0 (0, 1) (Equiv.swap 0 1) hG 2 (by decide)) (by decide)⟩

/-- **Example.** Two quadrilaterals of different types in one tetrahedron meet, so they are not
admissible. -/
theorem not_isAdmissible_two_squares (G : PartialGluing 1) :
    ¬ IsAdmissible G fun p => if p.2 = 4 ∨ p.2 = 6 then 1 else 0 := by
  rw [isAdmissible_iff]
  exact fun h => absurd (h.2 0 4 6 (by decide) (by decide) (by simp) (by simp)) (by decide)

end Published3.NormalSurface.AdmissibleSanity
