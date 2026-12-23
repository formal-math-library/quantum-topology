import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.Algebra
import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.WavyAxes

/-!
# The quadratic commutation relation of two curves crossing once or twice

If `d` crosses `c` once then `c² d - (A² + A⁻²) c d c + d c²` is a multiple of `d`; if it crosses `c`
twice with opposite signs then `c² d - (A⁴ + A⁻⁴) c d c + d c²` is a multiple of `d` up to a
remainder that commutes with `c`. The neighbourhoods of the curves are given by an embedding of the
punctured torus, respectively by a pillow map.
-/

noncomputable section

open Real Set Function Module
open scoped Manifold ContDiff

namespace Canon.QuantumCommutation

open Skein Skein.Torus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F}

/-- The relation of two curves that are the axes of an embedded punctured torus. -/
theorem sq_mul_add_mul_sq_of_puncturedTorus (R : Type*) [CommRing R] (A : Rˣ)
    {j : punctured → F} (hj : ContMDiff ((𝓡 1).prod (𝓡 1)) I ∞ j) (hinj : Injective j)
    (ho : IsOrientationPreserving puncturedOrientation o j) (c d : SimpleClosedCurve I F)
    (hc : j '' x₁.range = c.range) (hd : j '' x₂.range = d.range) :
    let C := SkeinAlgebra.mk o R A c.flatLift
    let D := SkeinAlgebra.mk o R A d.flatLift
    C ^ 2 * D - ((A : R) * A + (↑A⁻¹ : R) * ↑A⁻¹) • (C * D * C) + D * C ^ 2 =
      -((A : R) * A - (↑A⁻¹ : R) * ↑A⁻¹) ^ 2 • D := by
  intro C D
  obtain ⟨h₁, h₂⟩ : puncturedClass A x₁ * puncturedClass A x₃ =
        (A : R) • cycleSymmetry A (cycleSymmetry A (puncturedClass A otherResolution)) +
          (↑A⁻¹ : R) • puncturedClass A x₂ ∧
      puncturedClass A x₃ * puncturedClass A x₁ = (A : R) • puncturedClass A x₂ +
        (↑A⁻¹ : R) • cycleSymmetry A (cycleSymmetry A (puncturedClass A otherResolution)) := by
    have e := congrArg (fun y => cycleSymmetry A (cycleSymmetry A y)) (x₁_mul_x₂ (R := R) A)
    have e' := congrArg (fun y => cycleSymmetry A (cycleSymmetry A y)) (x₂_mul_x₁ (R := R) A)
    simp only [map_mul, map_add, map_smul, cycleSymmetry_x₁, cycleSymmetry_x₂,
      cycleSymmetry_x₃] at e e'
    exact ⟨e', e⟩
  have h := congrArg (SkeinAlgebra.inducedMap R A hj hinj ho) (sq_mul_add_mul_sq_eq (A.mul_inv)
    (x₁_mul_x₂ (R := R) A) (x₂_mul_x₁ (R := R) A) h₁ h₂)
  simpa only [map_sub, map_add, map_mul, map_smul, map_pow,
    SkeinAlgebra.map_mk_flatLift_of_range_eq A hj hinj ho x₁ c hc,
    SkeinAlgebra.map_mk_flatLift_of_range_eq A hj hinj ho x₂ d hd] using h

namespace IsPillowMap

variable {P : ℝ × ℝ → F}

/-- A quarter turn exchanges the axes, and the two diagonals. -/
theorem range_quarterTurn (hP : IsPillowMap o P) :
    have hR : (0 : ℤ) * 0 - (-1) * 1 = 1 := by norm_num
    ((hP.comp_affine hR).axisCurve.range = hP.crossCurve.range) ∧
      ((hP.comp_affine hR).crossCurve.range = hP.axisCurve.range) ∧
      ((hP.comp_affine hR).curve isPillowPath_risingLine).range =
        (hP.curve isPillowPath_fallingLine).range ∧
      ((hP.comp_affine hR).curve isPillowPath_fallingLine).range =
        (hP.curve isPillowPath_risingLine).range := by
  intro hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hP.range_curve_eq hR isPillowPath_axisLine isPillowPath_crossLine
        (σ := fun t => 1 / 2 - t)
      (fun y => ⟨1 / 2 - y, by ring⟩) fun t => ⟨0, 0, .inr ⟨by simp [pillowAffine, linePath]; ring,
        by simp [pillowAffine, linePath]; ring⟩⟩
  · exact hP.range_curve_eq hR isPillowPath_crossLine isPillowPath_axisLine
        (σ := fun t => 1 / 2 - t)
      (fun y => ⟨1 / 2 - y, by ring⟩) fun t => ⟨0, 0, .inl ⟨by simp [pillowAffine, linePath]; ring,
        by simp [pillowAffine, linePath]⟩⟩
  · exact hP.range_curve_eq hR isPillowPath_risingLine isPillowPath_fallingLine
        (σ := fun t => 1 / 4 - t)
      (fun y => ⟨1 / 4 - y, by ring⟩) fun t => ⟨0, 0, .inr ⟨by simp [pillowAffine, linePath]; ring,
        by simp [pillowAffine, linePath]; ring⟩⟩
  · exact hP.range_curve_eq hR isPillowPath_fallingLine isPillowPath_risingLine
        (σ := fun t => 1 / 4 - t)
      (fun y => ⟨1 / 4 - y, by ring⟩) fun t => ⟨0, 0, .inl ⟨by simp [pillowAffine, linePath]; ring,
        by simp [pillowAffine, linePath]; ring⟩⟩

/-- The products of the two axes of a pillow map. -/
theorem axisCurve_mul_crossCurve (hP : IsPillowMap o P) (hE : finrank ℝ E = 2) (R : Type*)
    [CommRing R] (A : Rˣ) :
    ∃ z : SkeinAlgebra o R A,
      Commute (SkeinAlgebra.mk o R A hP.axisCurve.flatLift) z ∧
      Commute (SkeinAlgebra.mk o R A hP.crossCurve.flatLift) z ∧
      SkeinAlgebra.mk o R A hP.axisCurve.flatLift * SkeinAlgebra.mk o R A hP.crossCurve.flatLift =
        ((A : R) * A) • SkeinAlgebra.mk o R A (hP.curve isPillowPath_risingLine).flatLift +
          ((↑A⁻¹ : R) * ↑A⁻¹) •
            SkeinAlgebra.mk o R A (hP.curve isPillowPath_fallingLine).flatLift + z := by
  obtain ⟨LAA, LAB, LBA, LBB, h, hAA, hAB, hBA, hBB⟩ := hP.exists_smoothings hE R A
  rw [hP.mk_isSmoothed_AA R A hAA, hP.mk_isSmoothed_BB R A hBB] at h
  obtain ⟨a, a'⟩ := hP.commute_mixed R A (σ := 1) (.inl rfl)
    (by rwa [slopeModel_one, slopeModel_neg_one])
  obtain ⟨b, b'⟩ := hP.commute_mixed R A (σ := -1) (.inr rfl)
    (by rwa [neg_neg, slopeModel_one, slopeModel_neg_one])
  exact ⟨_, a.add_right b, a'.add_right b', h⟩

/-- The relation of two curves that are the axes of a pillow map. -/
theorem commute_sq_mul_add_mul_sq (hP : IsPillowMap o P) (hE : finrank ℝ E = 2) (R : Type*)
    [CommRing R] (A : Rˣ) (c d : SimpleClosedCurve I F) (hc : hP.axisCurve.range = c.range)
    (hd : hP.crossCurve.range = d.range) :
    let C := SkeinAlgebra.mk o R A c.flatLift
    let D := SkeinAlgebra.mk o R A d.flatLift
    Commute C (C ^ 2 * D - ((A : R) * A * ((A : R) * A) +
        (↑A⁻¹ : R) * ↑A⁻¹ * ((↑A⁻¹ : R) * ↑A⁻¹)) • (C * D * C) + D * C ^ 2 +
      ((A : R) * A * ((A : R) * A) - (↑A⁻¹ : R) * ↑A⁻¹ * ((↑A⁻¹ : R) * ↑A⁻¹)) ^ 2 • D) := by
  intro C D
  have hcls : ∀ {γ δ : SimpleClosedCurve I F}, γ.range = δ.range →
      SkeinAlgebra.mk o R A γ.flatLift = SkeinAlgebra.mk o R A δ.flatLift := fun h =>
    SkeinAlgebra.mk_eq_of_isIsotopic o R A (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq h)
  have hR : (0 : ℤ) * 0 - (-1) * 1 = 1 := by norm_num
  have hS : (1 : ℤ) * 1 - 1 * 0 = 1 := by norm_num
  have hQ := hP.comp_affine hR
  have hP' := hP.comp_affine hS
  have hQ' := hP'.comp_affine hR
  obtain ⟨z₀, a₀, -, e₀⟩ := hP.axisCurve_mul_crossCurve hE R A
  obtain ⟨z₁, -, a₁, e₁⟩ := hQ.axisCurve_mul_crossCurve hE R A
  obtain ⟨z₂, a₂, -, e₂⟩ := hP'.axisCurve_mul_crossCurve hE R A
  obtain ⟨z₃, -, a₃, e₃⟩ := hQ'.axisCurve_mul_crossCurve hE R A
  have turn : ∀ {P : ℝ × ℝ → F} (hP : IsPillowMap o P), _ := fun hP => hP.range_quarterTurn
  have shear :
      hP'.axisCurve.range = hP.axisCurve.range ∧
      hP'.crossCurve.range = (hP.curve isPillowPath_risingLine).range ∧
      (hP'.curve isPillowPath_fallingLine).range = hP.crossCurve.range := by
    refine ⟨?_, ?_, ?_⟩
    · exact hP.range_curve_eq hS isPillowPath_axisLine isPillowPath_axisLine
          (σ := fun t => t + 1 / 4)
        (fun y => ⟨y - 1 / 4,
            by ring⟩) fun t => ⟨0, 0, .inl ⟨by simp [pillowAffine, linePath]; ring,
          by simp [pillowAffine, linePath]⟩⟩
    · exact hP.range_curve_eq hS isPillowPath_crossLine isPillowPath_risingLine
          (σ := fun t => 1 / 2 - t)
        (fun y => ⟨1 / 2 - y,
            by ring⟩) fun t => ⟨0, 0, .inr ⟨by simp [pillowAffine, linePath]; ring,
          by simp [pillowAffine, linePath]; ring⟩⟩
    · exact hP.range_curve_eq hS isPillowPath_fallingLine isPillowPath_crossLine (σ := fun t => t)
        (fun y => ⟨y, rfl⟩) fun t => ⟨0, 0, .inl ⟨by simp [pillowAffine, linePath]; ring,
          by simp [pillowAffine, linePath]⟩⟩
  rw [show C = SkeinAlgebra.mk o R A hP.axisCurve.flatLift from hcls hc.symm,
    show D = SkeinAlgebra.mk o R A hP.crossCurve.flatLift from hcls hd.symm]
  rw [hcls (turn hP).1, hcls (turn hP).2.1, hcls (turn hP).2.2.1, hcls (turn hP).2.2.2] at e₁
  rw [hcls (turn hP).2.1] at a₁
  rw [hcls shear.1, hcls shear.2.1, hcls shear.2.2] at e₂
  rw [hcls (turn hP').1, hcls (turn hP').2.1, hcls (turn hP').2.2.1, hcls (turn hP').2.2.2,
    hcls shear.1, hcls shear.2.1, hcls shear.2.2] at e₃
  rw [hcls (turn hP').2.1, hcls shear.1] at a₃
  rw [hcls shear.1] at a₂
  exact QuantumCommutation.commute_sq_mul_add_mul_sq
    (by rw [mul_mul_mul_comm, A.mul_inv, mul_one]) e₀ e₁ e₂ e₃ a₀ a₁ a₂ a₃

end IsPillowMap

end Canon.QuantumCommutation
