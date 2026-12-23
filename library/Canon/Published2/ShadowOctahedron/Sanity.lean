import Canon.Geometry.Hyperbolic.TruncatedTetrahedron.Volume.Sanity
import Canon.Lemmas.Links2.BentOctahedron
import Canon.Lemmas.Links2.TruncatedOctahedron
import Canon.Published2.ShadowOctahedron

/-!
# Tests for the truncated tetrahedron with dihedral angles zero

* Example: the regular ideal octahedron and the truncated tetrahedron, both in barycentric
  coordinates.
* Non-examples: a homeomorphism that bends the faces, and any homeomorphism of a compact truncated
  tetrahedron.
* Properties: up to an isometry the hyperbolic truncated tetrahedron is the regular ideal
  octahedron; it has no edges; its volume is `8 Λ(π/4)`.
-/

namespace Published2.ShadowOctahedronTest

open ShadowOctahedron ShadowBlock KleinOctahedron Published3
open Hyperbolic.IsBorromeanStructure
open UpperHalfSpace UpperHalfSpace.TruncatedTetrahedronSanity

/-- Example.  The homeomorphism in barycentric coordinates. -/
theorem isIdealStructure_exampleHomeomorph :
    IsIdealStructure octahedronExample exampleHomeomorph :=
  ⟨angles_octahedronExample, fun i x => ⟨exampleHomeomorph_mem_hexagon_iff x i,
    exampleHomeomorph_mem_triangle_iff x i⟩⟩

/-- Non-example.  A homeomorphism after which a truncation face is part of two faces of the
octahedron. -/
theorem not_isIdealStructure_bent :
    ¬ IsIdealStructure octahedronExample ((exampleCoord.trans octahedronCoord.symm).trans
      (bendOctahedron.trans octahedronHomeomorph)) := by
  intro h
  have v2 (a b c : ℝ) : ![a, b, c] 2 = c := rfl
  have hc (k : Fin 3 → ℝ) : ∑ j, ((corner 0 j : ℤ) : ℝ) * k j = k 0 + k 1 + k 2 := by
    rw [Fin.sum_univ_three]
    simp [corner]
  have hk : ![-1 / 5, 2 / 5, 2 / 5] ∈ kleinOctahedron :=
    ⟨by norm_num [Fin.sum_univ_three, v2, abs_of_pos, abs_of_neg],
      fun j => by fin_cases j <;> norm_num [v2, abs_of_pos, abs_of_neg]⟩
  obtain ⟨y, hy⟩ := kleinHomeomorph.surjective ⟨_, hk⟩
  have hy' : kleinCoord y = ![-1 / 5, 2 / 5, 2 / 5] := congrArg Subtype.val hy
  obtain ⟨x, rfl⟩ := (exampleCoord.trans octahedronCoord.symm).surjective y
  have h1 := (exampleCoord_eq_half_iff x 0).2 ((h.2 0 x).2.1
    ((octahedronHomeomorph_mem_triangle_iff _ 0).2 ⟨(bendOctahedron _).2, (hc _).trans ?_⟩))
  · rw [← octahedronCoord_exampleCoord] at h1
    have h2 := (hc _).symm.trans ((octahedronCoord_eq_half_iff _ 0).1 h1).2
    rw [hy', v2] at h2
    norm_num at h2
  · refine (congrArg (fun k : Fin 3 → ℝ => k 0 + k 1 + k 2)
      ((kleinCoord_bendOctahedron _).trans (congrArg (bend 1) hy'))).trans ?_
    norm_num [bend, shear, Fin.sum_univ_three, v2, abs_of_pos, abs_of_neg]

/-- Non-example.  The dihedral angles of a compact truncated tetrahedron are not zero. -/
theorem not_isIdealStructure_compactExample (φ : ↥compactExample.toSet ≃ₜ openPiece) :
    ¬ IsIdealStructure compactExample φ := fun h =>
  (Real.arccos_pos.2 (by norm_num : (41 / 59 : ℝ) < 1)).ne
    (congrFun (h.1.symm.trans compactExample_hasDihedralAngles) 0)

variable {T : TruncatedTetrahedron} {φ : ↥T.toSet ≃ₜ openPiece}

/-- Property.  Up to an isometry the truncated tetrahedron is the regular ideal octahedron. -/
theorem exists_image_eq_regularIdealOctahedron (h : IsIdealStructure T φ) :
    ∃ f : UpperHalfSpace ≃ UpperHalfSpace,
      (∀ p q, minkowskiPairing (toMinkowski (f p)) (toMinkowski (f q)) =
        minkowskiPairing (toMinkowski p) (toMinkowski q)) ∧
      f '' T.toSet = regularIdealOctahedron :=
  ideal_toSet ▸ isIsometric_of_hasDihedralAngles h.1 ideal_hasDihedralAngles

/-- Property.  No two faces meet in hyperbolic space. -/
theorem edge_eq_empty (h : IsIdealStructure T φ) {i j : Fin 4} (hij : i ≠ j) : T.edge i j = ∅ :=
  Set.eq_empty_of_forall_notMem fun p ⟨hi, hj⟩ =>
    hij ((φ ⟨p, hi.1⟩).2 i j ((h.2 i _).1.2 hi) ((h.2 j _).1.2 hj))

/-- Property.  The volume is that of the regular ideal octahedron. -/
theorem volume_eq (h : IsIdealStructure T φ) :
    T.volume = 8 * Hyperbolic.lobachevsky (Real.pi / 4) :=
  (volume_eq_of_hasDihedralAngles h.1 ideal_hasDihedralAngles).trans ideal_volume_eq_lobachevsky

end Published2.ShadowOctahedronTest
