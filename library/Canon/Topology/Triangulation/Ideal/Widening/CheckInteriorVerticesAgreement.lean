import Canon.Topology.Triangulation.Ideal
import Mathlib.Geometry.Manifold.Instances.Real

namespace PartiallyIdealTriangulation

open Set Topology
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  (τ : PartiallyIdealTriangulation M)

/-- The interior vertices of a partially ideal triangulation `τ` of `M` are exactly the vertices
of `τ` that do not lie on `∂M`: the images of the corners of the pieces, namely the corners `eₖ`
of the tetrahedra (present only where `k` is not truncated) and the corners
`(2/3) eₖ + (1/3) eₗ` (`k ≠ l`, `k` truncated) of the truncation triangles, less the boundary.
A truncation-triangle corner always lies on `∂M`; an untruncated corner never does, for no
coordinate of it is `2/3` and gluing only permutes coordinates.

See more: detcherry-kalfagianni-gromov-norm, pp. 7–8, §3.1, prose after Definition 3.1.
Catalogue: qt-con-ideal-triangulation. -/
theorem interiorVertices_eq_corners_diff_boundary :
    τ.interiorVertices = τ.pieceMap '' {p | (∃ k, p.2.1 = Pi.single k 1) ∨
      ∃ k l, k ≠ l ∧ τ.gluing.truncated p.1 k ∧
        p.2.1 = (2/3 : ℝ) • Pi.single k 1 + (1/3 : ℝ) • Pi.single l 1} \ (𝓡∂ 3).boundary M := by
  let φ : τ.gluing.Pieces → Prop := fun p => ∃ i, (p.2 : Fin 4 → ℝ) i = 2 / 3
  have hφ : ∀ p q, τ.gluing.rel p q → φ p = φ q := by
    rintro p q ⟨j, -, -, hq⟩
    apply propext
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, (hq i).trans hi⟩
    · rintro ⟨i', hi'⟩
      obtain ⟨i, rfl⟩ := (τ.gluing.toTetrahedralGluing.vertexMap (p.1, j)).surjective i'
      exact ⟨i, (hq i).symm.trans hi'⟩
  have hnb : ∀ p : τ.gluing.Pieces, ¬φ p → τ.pieceMap p ∉ (𝓡∂ 3).boundary M := by
    intro p hp hmem
    rw [← τ.image_truncationTriangles] at hmem
    obtain ⟨q, ⟨k, -, hk⟩, hqp⟩ := hmem
    have h : Quot.mk τ.gluing.rel q = Quot.mk τ.gluing.rel p := τ.homeo.injective hqp
    have h' := congrArg (Quot.lift φ hφ) h
    exact hp ((Iff.of_eq h').1 (show φ q from ⟨k, hk⟩))
  ext v
  constructor
  · rintro ⟨p, ⟨k, -, hpk⟩, rfl⟩
    refine ⟨⟨p, Or.inl ⟨k, hpk⟩, rfl⟩, hnb p ?_⟩
    rintro ⟨i, hi⟩
    rw [hpk] at hi
    by_cases hik : i = k
    · subst hik
      norm_num at hi
    · rw [Pi.single_eq_of_ne hik] at hi
      norm_num at hi
  · rintro ⟨⟨p, hp, rfl⟩, hv⟩
    rcases hp with ⟨k, hpk⟩ | ⟨k, l, hkl, hk, hpk⟩
    · refine ⟨p, ⟨k, fun hk => ?_, hpk⟩, rfl⟩
      have h := p.2.2.2 k hk
      rw [hpk] at h
      norm_num at h
    · refine absurd ?_ hv
      rw [← τ.image_truncationTriangles]
      refine ⟨p, ⟨k, hk, ?_⟩, rfl⟩
      rw [hpk]
      norm_num [Pi.single_eq_of_ne hkl]

end PartiallyIdealTriangulation
