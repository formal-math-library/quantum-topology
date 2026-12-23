import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube

/-!
# A smooth tube about the round unknot in the three-sphere

The explicit tube about the unit circle of space, carried into the sphere by inverse
stereographic projection.
-/

noncomputable section

open scoped Manifold ContDiff
open Topology

namespace Canon

/-- The tube about the image of the round circle in the sphere. -/
def sphereUnknotTube : Circle × ℂ → SphereThree := toSphereThree ∘ UnknotTube.tube

theorem isOpenEmbedding_sphereUnknotTube : IsOpenEmbedding sphereUnknotTube :=
  isOpenEmbedding_toSphereThree.comp UnknotTube.isOpenEmbedding_tube

theorem range_core_sphereUnknotTube :
    Set.range (fun z => sphereUnknotTube (z, 0)) = (Link.unlink 1).sphereImage := by
  rw [show (fun z => sphereUnknotTube (z, 0)) = toSphereThree ∘ fun z => UnknotTube.tube (z, 0)
    from rfl, Set.range_comp, UnknotTube.range_core, Link.sphereImage]
  congr 1
  ext p
  simp only [Link.image, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨hp2, hp⟩
    refine ⟨⟨0, Nat.zero_lt_one⟩, (Complex.arg (UnknotTube.horiz p)) / (2 * Real.pi), ?_⟩
    have hr : ‖UnknotTube.horiz p‖ = 1 := by
      have := UnknotTube.norm_sq p
      rw [hp2, hp] at this
      nlinarith [norm_nonneg (UnknotTube.horiz p)]
    have hne : UnknotTube.horiz p ≠ 0 := by
      rw [← norm_ne_zero_iff, hr]; exact one_ne_zero
    have hc : Real.cos (Complex.arg (UnknotTube.horiz p)) = p 0 := by
      rw [Complex.cos_arg hne, hr, div_one]; rfl
    have hs : Real.sin (Complex.arg (UnknotTube.horiz p)) = p 1 := by
      rw [Complex.sin_arg, hr, div_one]; rfl
    ext i
    fin_cases i <;>
      simp [Link.unlink, Link.unitCircleAt, mul_div_cancel₀ _ Real.two_pi_pos.ne', hc, hs, hp2]
  · rintro ⟨i, t, rfl⟩
    obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) _ _
    refine ⟨by simp [Link.unlink, Link.unitCircleAt], ?_⟩
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp [Link.unlink, Link.unitCircleAt]

end Canon
