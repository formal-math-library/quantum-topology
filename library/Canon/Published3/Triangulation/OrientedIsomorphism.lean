/-
Inverse and orientation-preserving isomorphisms of triangulations by glued tetrahedra.
-/
import Canon.Published3.Triangulation.Isomorphism

/-!
# Inverse and orientation-preserving isomorphisms of triangulations

## Main definitions

* `Published3.TriangulationIso.IsOrientationPreserving`: the isomorphisms that keep the orientations
  of the tetrahedra.
* `Published3.TriangulationIso.symm`: the inverse isomorphism.
-/

open TuraevViro

namespace Published3.TriangulationIso

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- A combinatorial isomorphism is **orientation-preserving** if the orientations that the tetrahedra
have by the numbering of their vertices correspond to each other: every map of vertices is an even
permutation.

See more: barrett-westbury-pl-invariants p.15
Convention: for tetrahedra, where the source has the triangles of an oriented surface. -/
def IsOrientationPreserving (φ : TriangulationIso T T') : Prop :=
  ∀ t, Equiv.Perm.sign (φ.vertex t) = 1

/-- The **inverse** of a combinatorial isomorphism: tetrahedra and vertices go back to those from
which they come.

See more: standard textbooks -/
@[simps]
def symm (φ : TriangulationIso T T') : TriangulationIso T' T where
  tet := φ.tet.symm
  vertex t := (φ.vertex (φ.tet.symm t))⁻¹
  ideal_iff t a := by
    rw [← φ.ideal_iff]
    simp
  facePairing_eq := by
    rintro ⟨t, a⟩
    obtain ⟨t, rfl⟩ := φ.tet.surjective t
    obtain ⟨a, rfl⟩ := (φ.vertex t).surjective a
    simp [φ.facePairing_eq (t, a)]
  gluingMap_eq := by
    rintro ⟨t, a⟩
    obtain ⟨t, rfl⟩ := φ.tet.surjective t
    obtain ⟨a, rfl⟩ := (φ.vertex t).surjective a
    simp [φ.facePairing_eq (t, a), φ.gluingMap_eq (t, a), mul_assoc]

end Published3.TriangulationIso
