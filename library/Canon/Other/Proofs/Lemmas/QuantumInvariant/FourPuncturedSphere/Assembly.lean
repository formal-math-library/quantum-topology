import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.PointedModel
import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Plane.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.Reduction
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# The four-punctured sphere: from twist functionals to the AMU property

A smooth surface of genus zero is diffeomorphic to the round sphere, so it has a plane chart for
any four marked points, and one preserving the orientations. Twist functionals in such charts at
the parameters of the SU(2) and SO(3) theories give the AMU property of every pseudo-Anosov
class: colour one is a colour of the SU(2) theory, and at odd `r` colour `r - 3`, which is even,
acts as colour one does.

## Main results

* `Canon.FourPuncturedSphere.exists_isPlaneChart_orientationPreserving`: the chart;
* `Canon.FourPuncturedSphere.satisfiesAMU_of_forall_isTwistFunctional`: the AMU property;
* `Canon.FourPuncturedSphere.satisfiesAMU_of_word`: the AMU property of a twist word.
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

namespace Canon.FourPuncturedSphere

open QuantumRep

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- A smooth oriented surface of genus zero is diffeomorphic to the round sphere. -/
theorem exists_diffeomorph_sphere (o : ManifoldOrientation (𝓡 2) M)
    (hM : IsSurfaceOfType 0 0 M) :
    Nonempty (M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have := hM.compactSpace
  obtain ⟨n, ι, -, hι, -⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := M)
  let Θ : M ≃ₜ range ι := hι.isEmbedding.toHomeomorph
  obtain ⟨e₁, he₁, hb₁, -⟩ :=
    exists_bijective_standardSurface o (hM.of_homeomorph Θ) Θ
  obtain ⟨e₂, he₂, hb₂, -⟩ := exists_bijective_standardSurface (ManifoldOrientation.sphere 2)
    isSurfaceOfType_sphere (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  exact ⟨(he₁.diffeomorphOfBijective hb₁).trans (he₂.diffeomorphOfBijective hb₂).symm⟩

omit [T2Space M] [IsManifold (𝓡 2) ∞ M] in
/-- A plane chart composed with complex conjugation is one. -/
theorem IsPlaneChart.comp_conj {ψ : ℂ → M} {P : Finset M} (hψ : IsPlaneChart ψ P) :
    IsPlaneChart (ψ ∘ Complex.conjCLE) P := by
  have hd : ∀ z, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Complex.conjCLE : ℂ → ℂ) z =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) := fun z => by
    rw [mfderiv_eq_fderiv]
    exact Complex.conjCLE.fderiv
  have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Complex.conjCLE : ℂ → ℂ) :=
    Complex.conjCLE.contDiff.contMDiff
  refine ⟨hψ.contMDiff.comp hs,
    hψ.isOpenEmbedding.comp Complex.conjCLE.toHomeomorph.isOpenEmbedding, fun z => ?_, ?_⟩
  · rw [mfderiv_comp z (hψ.contMDiff.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp)), hd]
    exact (hψ.bijective_mfderiv _).comp Complex.conjCLE.bijective
  · obtain ⟨p, hr, hP⟩ := hψ.exists_infinity
    refine ⟨p, by rw [Complex.conjCLE.surjective.range_comp, hr], ?_⟩
    have hfix : (Complex.conjCLE : ℂ → ℂ) '' (points : Set ℂ) = points := by
      ext x
      simp [points, eq_comm]
    rw [image_comp, hfix, hP]

/-- A smooth oriented surface of genus zero has, for any four marked points, a plane chart that
preserves the orientations. -/
theorem exists_isPlaneChart_orientationPreserving (o : ManifoldOrientation (𝓡 2) M)
    (hM : IsSurfaceOfType 0 0 M) {P : Finset M} (hP : P.card = 4) :
    ∃ ψ : ℂ → M, IsPlaneChart ψ P ∧ IsOrientationPreserving Manifold.planeOrientation o ψ := by
  obtain ⟨Φ⟩ := exists_diffeomorph_sphere o hM
  obtain ⟨ψ, hψ⟩ := exists_isPlaneChart Φ hP
  have key : ∀ {f : ℂ → M}, IsPlaneChart f P → ∀ {o' : ManifoldOrientation (𝓡 2) M},
      PreservesOrientationAt Manifold.planeOrientation o' f 0 →
        IsOrientationPreserving Manifold.planeOrientation o' f := fun hf _ h z =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hf.contMDiff.of_le (by simp)).contMDiffAt) (fun y _ => hf.bijective_mfderiv y)
      (mem_univ 0) h (mem_univ z)
  rcases preservesOrientationAt_or_neg (o := Manifold.planeOrientation) (o' := o)
    (hψ.bijective_mfderiv 0) with h | h
  · exact ⟨ψ, hψ, key hψ h⟩
  refine ⟨_, hψ.comp_conj, key hψ.comp_conj ?_⟩
  refine (preservesOrientationAt_or_neg (o := Manifold.planeOrientation) (o' := o)
    (hψ.comp_conj.bijective_mfderiv 0)).resolve_right fun hneg => ?_
  have hψ0 : PreservesOrientationAt Manifold.planeOrientation (-o) ψ (Complex.conjCLE 0) := by
    rwa [map_zero]
  have hc : PreservesOrientationAt Manifold.planeOrientation Manifold.planeOrientation
      (Complex.conjCLE : ℂ → ℂ) 0 :=
    PreservesOrientationAt.of_comp_left (g := ψ) (o'' := -o) hψ0 hneg
      (hψ.contMDiff.mdifferentiableAt (by simp))
      (Complex.conjCLE.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
  have hd : differential 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Complex.conjCLE : ℂ → ℂ) 0 =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    rw [differential, mfderiv_eq_fderiv]
    exact Complex.conjCLE.fderiv
  unfold PreservesOrientationAt at hc
  rw [hd, map_zero] at hc
  have hpos := (preservesOrientation_self_iff_det_pos _ _).1 hc
  norm_num [Complex.det_conjAe] at hpos

/-- At an odd `r`, colour `r - 3` acts at a primitive `2r`-th root as colour one does. -/
theorem meridianEigenvalue_sub_three {R : Type*} [CommRing R] {A : Rˣ} {r : ℕ} (hr : 3 ≤ r)
    (hA : A ^ (2 * r) = 1) : meridianEigenvalue A (r - 3) = meridianEigenvalue A 1 := by
  have h : A ^ (2 * (r - 3 + 1)) = (A ^ (2 * (1 + 1)))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by
      rw [← pow_add, show 2 * (r - 3 + 1) + 2 * (1 + 1) = 2 * r by omega, hA])
  rw [meridianEigenvalue, meridianEigenvalue, h, inv_inv]
  ring

/-- Images of infinite order at colours that act as colour one give both properties. -/
theorem satisfiesAMU_of_forall_colour {P : Finset M} {o : ManifoldOrientation (𝓡 2) M}
    {φ : MappingClassGroup o (P : Set M)}
    (h₀ : ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ (A : ℂˣ) (S : Finset ℕ) (c : ℕ), IsPrimitiveRoot (A ^ 4) r →
      c ∈ S → c ∈ suTwoColours r → meridianEigenvalue A c = meridianEigenvalue A 1 →
        HasInfiniteOrderColouring A S φ) :
    HasInfiniteOrderAtLargeSUTwoLevels φ ∧ HasInfiniteOrderAtLargeSOThreeLevels φ := by
  obtain ⟨r₀, hr₀⟩ := h₀
  constructor
  · refine ⟨max r₀ 3, fun r hr A hA => ?_⟩
    simp only [max_le_iff, ge_iff_le] at hr
    have h4 : IsPrimitiveRoot (A ^ 4) r := hA.pow (by omega) rfl
    have h1 : 1 ∈ suTwoColours r := Finset.mem_range.2 (by omega)
    exact hr₀ r hr.1 A _ 1 h4 h1 h1 rfl
  · refine ⟨max r₀ 3, fun r hr hodd A hA => ?_⟩
    simp only [max_le_iff, ge_iff_le] at hr
    have h4 : IsPrimitiveRoot (A ^ 4) r := by
      have h2 : IsPrimitiveRoot (A ^ 2) r := hA.pow (by omega) rfl
      rw [show A ^ 4 = (A ^ 2) ^ 2 by rw [← pow_mul]]
      exact h2.pow_of_coprime 2 (Nat.coprime_two_left.2 hodd)
    have hc : r - 3 ∈ suTwoColours r := Finset.mem_range.2 (by omega)
    have hS : r - 3 ∈ soThreeColours r :=
      Finset.mem_filter.2 ⟨hc, Nat.Odd.sub_odd hodd (by decide)⟩
    exact hr₀ r hr.1 A _ (r - 3) h4 hS hc
      (meridianEigenvalue_sub_three hr.2 hA.pow_eq_one)

/-- **The AMU property on the four-punctured sphere.** If twist functionals exist in all positive
plane charts at all parameters with `A ^ 4` of large order, every pseudo-Anosov class has the AMU
property. -/
theorem satisfiesAMU_of_forall_isTwistFunctional (o : ManifoldOrientation (𝓡 2) M)
    (hM : IsSurfaceOfType 0 0 M) (P : Finset M) (hP : P.card = 4)
    (φ : MappingClassGroup o (P : Set M)) (hφ : IsPseudoAnosov φ)
    (H : ∃ r₁ : ℕ, ∀ r ≥ r₁, ∀ A : ℂˣ, IsPrimitiveRoot (A ^ 4) r →
      ∀ (ψ : ℂ → M) (hψ : IsPlaneChart ψ P)
        (hor : IsOrientationPreserving Manifold.planeOrientation o ψ),
          ∃ Φ, IsTwistFunctional hψ hor A Φ) :
    HasInfiniteOrderAtLargeSUTwoLevels φ ∧ HasInfiniteOrderAtLargeSOThreeLevels φ := by
  obtain ⟨ψ, hψ, hor⟩ := exists_isPlaneChart_orientationPreserving o hM hP
  obtain ⟨r₀, hr₀⟩ := exists_forall_hasInfiniteOrderColouring hψ hor hφ
  obtain ⟨r₁, hr₁⟩ := H
  refine satisfiesAMU_of_forall_colour ⟨max r₀ r₁, fun r hr A S c hA hcS hc hev => ?_⟩
  simp only [max_le_iff, ge_iff_le] at hr
  exact hr₀ r hr.1 A S c hA hcS hc hev (hr₁ r hr.2 A hA ψ hψ hor)

/-- **A twist word gives the AMU property.** A class one of whose powers reads as a twist word
that is not parabolic has both properties if twist functionals exist in the chart. -/
theorem satisfiesAMU_of_word {P : Finset M} {o : ManifoldOrientation (𝓡 2) M} {ψ : ℂ → M}
    (hψ : IsPlaneChart ψ P) (hor : IsOrientationPreserving Manifold.planeOrientation o ψ)
    {φ : MappingClassGroup o (P : Set M)} {N : ℕ}
    {f : markedDiffeomorphismGroup o (P : Set M)} (hf : ∀ p ∈ P, (f : M ≃ₜ M) p = p)
    {w : FreeGroup Bool} (hfφ : MappingClassGroup.mk o _ f = φ ^ N)
    (hw : twistHom Manifold.planeOrientation w =
      MappingClassGroup.mk _ _ (hψ.readMarked hor f hf))
    (hpar : ¬ TwistMonodromy.IsParabolic w)
    (H : ∃ r₁ : ℕ, ∀ r ≥ r₁, ∀ A : ℂˣ, IsPrimitiveRoot (A ^ 4) r →
      ∃ Φ, IsTwistFunctional hψ hor A Φ) :
    HasInfiniteOrderAtLargeSUTwoLevels φ ∧ HasInfiniteOrderAtLargeSOThreeLevels φ := by
  obtain ⟨r₀, hr₀⟩ := exists_forall_hasInfiniteOrderColouring_of_word hψ hor hf hfφ hw hpar
  obtain ⟨r₁, hr₁⟩ := H
  refine satisfiesAMU_of_forall_colour ⟨max r₀ r₁, fun r hr A S c hA hcS hc hev => ?_⟩
  simp only [max_le_iff, ge_iff_le] at hr
  exact hr₀ r hr.1 A S c hA hcS hc hev (hr₁ r hr.2 A hA)

end Canon.FourPuncturedSphere

end
