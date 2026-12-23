/-
Tests for the reflection of the Kauffman bracket skein algebra of a surface.
-/
import Canon.Lemmas.Skein.FormalSkeinAlgebra
import Canon.Lemmas.Skein.HeightMirror
import Canon.Published2.SkeinAlgebra.Reflection
import Canon.Skein.FormalStackingBar

/-!
# Tests for `Published2.SkeinAlgebra.reflection`

* The class of a framed link goes to the class of its mirror image, and the reflection is the only
  semilinear map with these values.
* It is an involution when the change of coefficients is one, and it reverses the order of products.
* Over formal power series it is the bar involution of the library.
* On the torus it fixes the class of every slope curve. Over the complex numbers, at a parameter of
  absolute value one, it is not linear.
-/

namespace Published2

namespace SkeinAlgebra

namespace ReflectionSanity

open scoped Manifold ContDiff

open Skein Skein.SkeinAlgebra

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] (o : Manifold.Orientation I F) {R : Type*}
  [CommRing R] {A : Rˣ} (σ : R →+* R) (hσ : σ ((A⁻¹ : Rˣ) : R) = A)

/-- Value. The class of the framed link `γ` goes to the class of the framed link whose points are
the mirror images `(x, -h)` of the points `(x, h)` of `γ`. -/
theorem reflection_mk (γ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ((γ.map (Prod.map id Neg.neg) : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) =
        (fun p : F × ℝ => (p.1, -p.2)) '' (γ : Set (F × ℝ)) ∧
      reflection o σ hσ (SkeinModule.mk (thickenedOrientation o) R A γ) =
        SkeinModule.mk (thickenedOrientation o) R A (γ.map (Prod.map id Neg.neg)) := by
  refine ⟨coe_map_heightMirror o γ, ?_⟩
  have h1 : reflection o σ hσ (SkeinModule.mk (thickenedOrientation o) R A γ) =
      Submodule.mapQ _ _ _ (SkeinModule.skeinSubmodule_neg_le_comap_mapRange
        (thickenedOrientation o) σ hσ)
      (SkeinModule.map (thickenedOrientation o) (-thickenedOrientation o) R A (Prod.map id Neg.neg)
        (SkeinModule.mk (thickenedOrientation o) R A γ)) := rfl
  rw [h1, SkeinModule.map_mk (j := Prod.map id Neg.neg) contMDiff_heightMirror
    injective_heightMirror (preserves_heightMirror o)]
  exact (Submodule.mapQ_apply _ _ _ _).trans
    (congrArg Submodule.Quotient.mk (SkeinModule.mapRange_single_one _ _))

/-- Property. The reflection is the only semilinear map which sends the class of every framed link
to the class of its mirror image. -/
theorem eq_reflection (g : Skein.SkeinAlgebra o R A →ₛₗ[σ] Skein.SkeinAlgebra o R A)
    (h : ∀ γ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      g (SkeinModule.mk (thickenedOrientation o) R A γ) =
        SkeinModule.mk (thickenedOrientation o) R A (γ.map (Prod.map id Neg.neg))) :
    g = reflection o σ hσ := by
  ext x
  induction x using SkeinModule.induction_on with
  | hmk L => rw [h, (reflection_mk o σ hσ L).2]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smulₛₗ, map_smulₛₗ, hx]

/-- Property. When the change of coefficients is an involution, so is the reflection. -/
theorem reflection_reflection (hinv : ∀ r, σ (σ r) = r) (x : Skein.SkeinAlgebra o R A) :
    reflection o σ hσ (reflection o σ hσ x) = x := by
  induction x using SkeinModule.induction_on with
  | hmk L =>
    rw [(reflection_mk o σ hσ L).2, (reflection_mk o σ hσ _).2]
    refine congrArg _ (FramedLink.ext ?_)
    rw [(reflection_mk o σ hσ _).1, (reflection_mk o σ hσ _).1, Set.image_image]
    simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smulₛₗ, map_smulₛₗ, hx, hinv]

/-- Property. The reflection reverses the order of products. -/
theorem reflection_mul (x y : Skein.SkeinAlgebra o R A) :
    reflection o σ hσ (x * y) = reflection o σ hσ y * reflection o σ hσ x := by
  induction x using SkeinModule.induction_on with
  | hmk L₁ =>
    induction y using SkeinModule.induction_on with
    | hmk L₂ =>
      rw [mk_mul_mk, (reflection_mk o σ hσ _).2, (reflection_mk o σ hσ L₁).2,
        (reflection_mk o σ hσ L₂).2, mk_mul_mk]
      exact congrArg _ (map_heightMirror_stack o L₁ L₂)
    | hadd y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, add_mul, h₁, h₂]
    | hsmul r y h => rw [mul_smul_comm, map_smulₛₗ, map_smulₛₗ, smul_mul_assoc, h]
  | hadd x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, mul_add, h₁, h₂]
  | hsmul r x h => rw [smul_mul_assoc, map_smulₛₗ, map_smulₛₗ, mul_smul_comm, h]

/-- Property. The unit, the class of the empty link, is fixed. -/
theorem reflection_one : reflection o σ hσ (1 : Skein.SkeinAlgebra o R A) = 1 := by
  rw [one_def, (reflection_mk o σ hσ ∅).2, FramedLink.map_empty]

/-- Link. Over the complex power series, at the parameter `-exp (i ħ / 4)` and with the conjugation
of the coefficients, the reflection is the bar involution `Skein.SkeinAlgebra.formalStackingBar`. -/
theorem reflection_formalParameter :
    reflection o formalStackingBar.conj formalStackingBar.conj_formalParameter_inv =
      (formalStackingBar o).2 :=
  rfl

end General

section Torus

open Surface

/-- Value. On the torus the reflection fixes the class of the curve of every coprime slope `(p, q)`,
a band that is its own mirror image. -/
theorem reflection_curveClass_torus {R : Type*} [CommRing R] {A : Rˣ} (σ : R →+* R)
    (hσ : σ ((A⁻¹ : Rˣ) : R) = A) {p q : ℤ} (h : IsCoprime p q) :
    reflection torusOrientation σ hσ (curveClass torusOrientation R A (torusCurve p q)) =
      curveClass torusOrientation R A (torusCurve p q) := by
  rw [curveClass_of_boundaryless, (reflection_mk torusOrientation σ hσ _).2]
  refine congrArg _ (FramedLink.ext ?_)
  rw [(reflection_mk torusOrientation σ hσ _).1,
    coe_ofSet_torusCurve_prod_Icc h (by norm_num : (-1 : ℝ) < 1)]
  ext ⟨x, t⟩
  constructor
  · rintro ⟨⟨y, s⟩, ⟨hy, hs⟩, e⟩
    rw [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hy, ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
  · rintro ⟨hx, ht⟩
    exact ⟨(x, -t), ⟨hx, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩, by simp⟩

/-- Value. Over the complex numbers, at a parameter `A` of absolute value `1`, the reflection of the
skein algebra of the torus is antilinear and not linear: `i • 1` goes to `-i • 1`, which is not
`i • 1`. -/
theorem reflection_I_smul_one {A : ℂˣ} (hA : starRingEnd ℂ ((A⁻¹ : ℂˣ) : ℂ) = A) :
    reflection torusOrientation (starRingEnd ℂ) hA (Complex.I • 1) = -Complex.I • 1 ∧
      (-Complex.I • 1 : Skein.SkeinAlgebra torusOrientation ℂ A) ≠ Complex.I • 1 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [map_smulₛₗ, reflection_one, Complex.conj_I]
  · have h1 : (-Complex.I - Complex.I) • (1 : Skein.SkeinAlgebra torusOrientation ℂ A) = 0 := by
      rw [sub_smul, h, sub_self]
    have h2 := linearIndependent_iff.1 (linearIndependent_one_pow_curveClass_torusCurve ℂ A)
      (Finsupp.single none (-Complex.I - Complex.I))
      ((Finsupp.linearCombination_single _ _ _).trans h1)
    have h3 := Finsupp.single_eq_zero.1 h2
    have h4 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h3
    simp [Complex.I_ne_zero] at h4

/-- Example. The parameter `i` is a complex number of absolute value `1`. -/
theorem conj_I_inv : starRingEnd ℂ (((Units.mk0 Complex.I Complex.I_ne_zero)⁻¹ : ℂˣ) : ℂ) =
    (Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) := by
  simp

end Torus

end ReflectionSanity

end SkeinAlgebra

end Published2
