import Canon.Skein.SolidTorusStacking
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.AnnulusDisc
import Mathlib.Data.Complex.Basic

/-!
# Tests for the identification of the skein module of the solid torus with a polynomial ring

`Skein.annulusPolynomialEquiv R A` is the isomorphism of algebras from the skein algebra of the
annulus `S¹ × ℝ`, the skein module of the solid torus `(S¹ × ℝ) × ℝ` with the stacking product,
onto `R[X]` which takes the class `α` of the core (`Skein.annulusCoreClass`) to `X`.  The tests
check:

* the values: `α`, the class of the core knot of the thickened annulus, goes to `X`, the empty
  link to `1`, the class of `n` parallel copies of the core, which is `αⁿ`, to `Xⁿ`, and a
  polynomial in `α` to the polynomial;
* the product: the class of a framed link stacked above another goes to the product of the
  polynomials, and stacking is commutative in the solid torus;
* the powers `αⁿ`, `n ≥ 0`, are a basis of the skein module of the solid torus;
* there is only one isomorphism of algebras taking `α` to `X`, and `α` is not a scalar; the
  class of a curve which bounds a disc goes to the constant `-(A² + A⁻²)`, not to `X`;
* over `ℂ` at a nonzero `t`, the identification of the skein module with `ℂ[α]`.
-/

namespace Skein

open scoped Manifold ContDiff
open Set Function Polynomial

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The class `α` of the core is the class of every framed knot of the thickened annulus whose
underlying set is the vertical band `(S¹ × 0) × [-1, 1]` over the core circle. -/
theorem annulusCoreClass_eq_mk
    {K : FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ)}
    (hK : (K : Set ((Circle × ℝ) × ℝ)) = (range fun a : Circle => (a, (0 : ℝ))) ×ˢ Icc (-1) 1) :
    annulusCoreClass R A = SkeinModule.mk (thickenedOrientation annulusOrientation) R A K :=
  curveClass_eq_mk_of_coe_eq annulusOrientation R A hK

/-- The class `α` is the class of the core knot of the thickened annulus (`Skein.annulusCore`),
the framed knot `(S¹ × 0) × [-1, 1]` with core curve `z ↦ ((z, 0), 0)`
(`Skein.hasCores_annulusCore`), which runs once around the solid torus. -/
theorem annulusCoreClass_eq_mk_annulusCore :
    annulusCoreClass R A =
      SkeinModule.mk (thickenedOrientation annulusOrientation) R A annulusCore := by
  refine annulusCoreClass_eq_mk R A ?_
  change bandSet (fun _ : Fin 1 => verticalBand annulusCoreParam (fun _ => 0) 1) = _
  rw [bandSet_verticalBand_const_const (fun _ : Fin 1 => annulusCoreParam) 0 one_pos,
    iUnion_const, range_annulusCoreParam]
  norm_num

/-- The `n`-th power of `α` is the class of `n` parallel copies of the core: of every framed
link of the thickened annulus whose underlying set is the product of the core circle with the
`n` parallel strips of heights. -/
theorem annulusCoreClass_pow_eq_mk (n : ℕ)
    {L : FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ)}
    (hL : (L : Set ((Circle × ℝ) × ℝ)) =
      (range fun a : Circle => (a, (0 : ℝ))) ×ˢ parallelStrip n) :
    annulusCoreClass R A ^ n = SkeinModule.mk (thickenedOrientation annulusOrientation) R A L :=
  curveClass_annulus_core_pow R A n (by rw [hL, range_annulusCoreParam])

/-- The powers `αⁿ`, `n ≥ 0`, of the class of the core form a basis of the skein module of the
solid torus. -/
theorem exists_basis_annulusCoreClass_pow :
    ∃ b : Module.Basis ℕ R (SkeinAlgebra annulusOrientation R A), ∀ n : ℕ,
      b n = annulusCoreClass R A ^ n :=
  exists_basis_annulus_core_pow R A

/-- The class `α` of the core goes to `X`. -/
theorem annulusPolynomialEquiv_annulusCoreClass :
    annulusPolynomialEquiv R A (annulusCoreClass R A) = X := by
  exact (AlgEquiv.symm_apply_eq _).2 (aeval_X _).symm

/-- The class of the empty link goes to `1`. -/
theorem annulusPolynomialEquiv_mk_empty :
    annulusPolynomialEquiv R A
      (SkeinModule.mk (thickenedOrientation annulusOrientation) R A ∅) = 1 := by
  rw [← SkeinAlgebra.one_def, map_one]

/-- The class of `n` parallel copies of the core goes to `Xⁿ`. -/
theorem annulusPolynomialEquiv_mk_copies (n : ℕ)
    {L : FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ)}
    (hL : (L : Set ((Circle × ℝ) × ℝ)) =
      (range fun a : Circle => (a, (0 : ℝ))) ×ˢ parallelStrip n) :
    annulusPolynomialEquiv R A (SkeinModule.mk (thickenedOrientation annulusOrientation) R A L) =
      X ^ n := by
  rw [← annulusCoreClass_pow_eq_mk R A n hL, map_pow, annulusPolynomialEquiv_annulusCoreClass]

/-- A polynomial in `α` goes to the polynomial. -/
theorem annulusPolynomialEquiv_aeval (p : R[X]) :
    annulusPolynomialEquiv R A (aeval (annulusCoreClass R A) p) = p := by
  rw [← aeval_algHom_apply, annulusPolynomialEquiv_annulusCoreClass, aeval_X_left_apply]

/-- The class of a framed link stacked above another goes to the product of the polynomials. -/
theorem annulusPolynomialEquiv_mk_stack
    (L₁ L₂ : FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ)) :
    annulusPolynomialEquiv R A
        (SkeinModule.mk (thickenedOrientation annulusOrientation) R A (L₁.stack L₂)) =
      annulusPolynomialEquiv R A (SkeinModule.mk (thickenedOrientation annulusOrientation) R A L₁) *
        annulusPolynomialEquiv R A
          (SkeinModule.mk (thickenedOrientation annulusOrientation) R A L₂) := by
  rw [← SkeinAlgebra.mk_mul_mk, map_mul]

/-- Stacking is commutative in the solid torus. -/
theorem mk_stack_comm_annulus
    (L₁ L₂ : FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ)) :
    SkeinModule.mk (thickenedOrientation annulusOrientation) R A (L₁.stack L₂) =
      SkeinModule.mk (thickenedOrientation annulusOrientation) R A (L₂.stack L₁) := by
  apply (annulusPolynomialEquiv R A).injective
  rw [annulusPolynomialEquiv_mk_stack, annulusPolynomialEquiv_mk_stack, mul_comm]

/-- There is only one isomorphism of algebras which takes `α` to `X`. -/
theorem eq_annulusPolynomialEquiv_iff (Φ : SkeinAlgebra annulusOrientation R A ≃ₐ[R] R[X]) :
    Φ (annulusCoreClass R A) = X ↔ Φ = annulusPolynomialEquiv R A := by
  refine ⟨fun h => AlgEquiv.ext fun x => ?_, fun h => ?_⟩
  · obtain ⟨p, rfl⟩ := (bijective_aeval_annulus_core R A).surjective x
    change Φ (aeval (annulusCoreClass R A) p) =
      annulusPolynomialEquiv R A (aeval (annulusCoreClass R A) p)
    rw [annulusPolynomialEquiv_aeval, ← aeval_algHom_apply, h, aeval_X_left_apply]
  · rw [h, annulusPolynomialEquiv_annulusCoreClass]

/-- The class of a curve which bounds a disc goes to the constant `-(A² + A⁻²)`. -/
theorem annulusPolynomialEquiv_disc :
    annulusPolynomialEquiv R A (curveClass annulusOrientation R A
        (range (chartCircle annulusSquare contMDiff_annulusSquare.continuous))) =
      C (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) := by
  rw [curveClass_annulus_disc]
  simp [smul_eq_C_mul]

/-- The class of the core is not a multiple of the class of the empty link, over a non-trivial
ring. -/
theorem annulusCoreClass_ne_smul_one [Nontrivial R] (c : R) :
    annulusCoreClass R A ≠ c • 1 := by
  intro h
  have h2 := congrArg (fun x => (annulusPolynomialEquiv R A x).natDegree) h
  simp only [annulusPolynomialEquiv_annulusCoreClass, map_smul, map_one, natDegree_X] at h2
  rw [smul_eq_C_mul, mul_one, natDegree_C] at h2
  exact one_ne_zero h2

/-- The source's case: at a nonzero complex number `t` the skein module of the solid torus is
`ℂ[α]`, each element being a unique polynomial in `α`, and its powers are linearly
independent. -/
theorem annulusPolynomialEquiv_complex (t : ℂˣ) :
    (∀ x : SkeinAlgebra annulusOrientation ℂ t,
      aeval (annulusCoreClass ℂ t) (annulusPolynomialEquiv ℂ t x) = x) ∧
      LinearIndependent ℂ fun n : ℕ => annulusCoreClass ℂ t ^ n := by
  refine ⟨fun x => (annulusPolynomialEquiv ℂ t).injective (annulusPolynomialEquiv_aeval ℂ t _), ?_⟩
  obtain ⟨b, hb⟩ := exists_basis_annulusCoreClass_pow ℂ t
  rw [← funext hb]
  exact b.linearIndependent

end Skein
