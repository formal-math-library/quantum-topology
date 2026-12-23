/-
Tests of the localized skein module of a knot complement.
-/
import Canon.Published2.LocalizedSkein
import Canon.Skein.LocalizedSkein.Sanity

/-!
# Tests of the localized skein module of a knot complement

The localized skein module of a knot is pinned down by what it receives.  It is a module over the
local ring `D̄` with an additive map from the skein module of the complement that turns the addition
of a meridian into the multiplication by `-(M + M⁻¹)`, and every other such map factors through it
in exactly one way (`exists_universal`).

For the trivial knot it is free of rank one over `D̄` (`nonempty_linearEquiv_unknot`), although the
skein module of the complement is not finitely generated over `ℂ[t^±1]`
(`finite_unknot_and_not_finite`).  It is finitely generated exactly when the knot has a finitely
generated localized skein module in the sense of `Skein.HasFiniteLocalizedSkeinModule`
(`finite_iff`).
-/

namespace Published2.LocalizedSkein.Sanity

open scoped Manifold TensorProduct
open Metric LaurentPolynomial Skein

section Algebra

variable {A B M N : Type*} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module B N]

/-- An additive map from an `A`-module to a `B`-module that is linear over `A → B` extends in
exactly one way to the extension of scalars. -/
theorem existsUnique_tensor [Algebra A B] (g : M →+ N)
    (hg : ∀ (a : A) (m : M), g (a • m) = algebraMap A B a • g m) :
    ∃! G : B ⊗[A] M →ₗ[B] N, ∀ m, G (1 ⊗ₜ m) = g m := by
  let : Module A N := Module.compHom N (algebraMap A B)
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let g' : M →ₗ[A] N := { g with map_smul' := hg }
  refine ⟨LinearMap.liftBaseChange B g', fun m => by simp [g'], fun G hG => ?_⟩
  refine TensorProduct.AlgebraTensorModule.curry_injective ?_
  ext m
  simp [hG, g']

/-- An additive map that is linear over the constants of `f : A[x] → B` and turns the endomorphism
`φ` into the multiplication by `f x` turns `p(φ)` into the multiplication by `f p`. -/
theorem map_aeval (φ : Module.End A M) (f : Polynomial A →+* B) (g : M →+ N)
    (hC : ∀ c m, g (c • m) = f (Polynomial.C c) • g m) (hX : ∀ m, g (φ m) = f Polynomial.X • g m)
    (p : Polynomial A) (m : M) : g (Polynomial.aeval φ p m) = f p • g m := by
  induction p using Polynomial.induction_on' generalizing m with
  | add p q hp hq => simp [hp, hq, add_smul]
  | monomial n a =>
    have h : ∀ n m, g ((φ ^ n) m) = f (Polynomial.X ^ n) • g m := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro m
        rw [pow_succ, Module.End.mul_apply, ih, hX, pow_succ, map_mul, mul_smul]
    rw [Polynomial.aeval_monomial, Module.algebraMap_end_eq_smul_id]
    simp [hC, h, ← Polynomial.C_mul_X_pow_eq_monomial, mul_smul]

/-- The extension to `B` of the `A[x]`-module defined by an endomorphism `φ` of `M` receives a map
from `M` that turns `φ` into the multiplication by the image of `x`, and every such map to a
`B`-module factors through it in exactly one way. -/
theorem exists_universal_aeval [Algebra (Polynomial A) B] (φ : Module.End A M) :
    ∃ ι : M →+ B ⊗[Polynomial A] Module.AEval' φ,
      (∀ (c : A) m, ι (c • m) = algebraMap (Polynomial A) B (Polynomial.C c) • ι m) ∧
      (∀ m, ι (φ m) = algebraMap (Polynomial A) B Polynomial.X • ι m) ∧
      ∀ (P : Type*) [AddCommGroup P] [Module B P] (g : M →+ P),
        (∀ (c : A) m, g (c • m) = algebraMap (Polynomial A) B (Polynomial.C c) • g m) →
        (∀ m, g (φ m) = algebraMap (Polynomial A) B Polynomial.X • g m) →
        ∃! G : B ⊗[Polynomial A] Module.AEval' φ →ₗ[B] P, ∀ m, G (ι m) = g m := by
  have hι : ∀ (p : Polynomial A) (m : Module.AEval' φ), (1 : B) ⊗ₜ[Polynomial A] (p • m) =
      algebraMap (Polynomial A) B p • (1 : B) ⊗ₜ[Polynomial A] m := by
    intro p m
    rw [algebraMap_smul, TensorProduct.tmul_smul]
  refine ⟨(((TensorProduct.mk (Polynomial A) B (Module.AEval' φ)) 1).toAddMonoidHom).comp
    (Module.AEval'.of φ).toAddMonoidHom, fun c m => ?_, fun m => ?_, fun P _ _ g h1 h2 => ?_⟩
  · simpa [Module.AEval.C_smul] using hι (Polynomial.C c) (Module.AEval'.of φ m)
  · simpa [Module.AEval'.X_smul_of] using hι Polynomial.X (Module.AEval'.of φ m)
  · obtain ⟨G, hG, hu⟩ := existsUnique_tensor (A := Polynomial A) (B := B)
      (g.comp (Module.AEval'.of φ).symm.toAddMonoidHom) fun p m => by
        obtain ⟨m, rfl⟩ := (Module.AEval'.of φ).surjective m
        rw [← Module.AEval.of_aeval_smul]
        simpa using map_aeval φ (algebraMap (Polynomial A) B) g h1 h2 p m
    refine ⟨G, fun m => by simpa using hG (Module.AEval'.of φ m), fun G' hG' => hu G' fun m => ?_⟩
    obtain ⟨m, rfl⟩ := (Module.AEval'.of φ).surjective m
    simpa using hG' m

end Algebra

/-- **The universal property.**  Let `μ` be the endomorphism of the skein module `S` of the
complement that adds a meridian.  The localized skein module receives an additive map from `S` that
is linear over `ℂ[t^±1]` and turns `μ` into the multiplication by `-(M + M⁻¹)`, and every such map
from `S` to a module over the local ring `D̄` factors through it in exactly one way. -/
theorem exists_universal {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {μ : Module.End (LaurentPolynomial ℂ)
      (SkeinModule ((Manifold.sphereOrientation 3).restrictOpens K.complement)
        (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit)}
    (h : IsMeridianOperator K ((Manifold.sphereOrientation 3).restrictOpens K.complement)
      (isUnit_T (R := ℂ) 1).unit μ) :
    ∃ ι : SkeinModule ((Manifold.sphereOrientation 3).restrictOpens K.complement)
        (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit →+ LocalizedSkeinModule K,
      (∀ (c : LaurentPolynomial ℂ) s, ι (c • s) =
        algebraMap (LaurentPolynomial (LaurentPolynomial ℂ)) LocalCoefficientRing (C c) • ι s) ∧
      (∀ s, ι (μ s) = algebraMap (LaurentPolynomial (LaurentPolynomial ℂ)) LocalCoefficientRing
        (-(T 1 + T (-1))) • ι s) ∧
      ∀ (N : Type*) [AddCommGroup N] [Module LocalCoefficientRing N]
        (g : SkeinModule ((Manifold.sphereOrientation 3).restrictOpens K.complement)
          (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit →+ N),
        (∀ (c : LaurentPolynomial ℂ) s, g (c • s) =
          algebraMap (LaurentPolynomial (LaurentPolynomial ℂ)) LocalCoefficientRing (C c) • g s) →
        (∀ s, g (μ s) = algebraMap (LaurentPolynomial (LaurentPolynomial ℂ)) LocalCoefficientRing
          (-(T 1 + T (-1))) • g s) →
        ∃! G : LocalizedSkeinModule K →ₗ[LocalCoefficientRing] N, ∀ s, G (ι s) = g s := by
  obtain rfl := isMeridianOperator_iff.1 h
  let _ : Algebra (Polynomial (LaurentPolynomial ℂ)) LocalCoefficientRing := meridianHom.toAlgebra
  have hC : ∀ c, algebraMap (Polynomial (LaurentPolynomial ℂ)) LocalCoefficientRing
      (Polynomial.C c) =
        algebraMap (LaurentPolynomial (LaurentPolynomial ℂ)) LocalCoefficientRing (C c) :=
    fun c => by
    simp [RingHom.algebraMap_toAlgebra, meridianHom]
  have hX : algebraMap (Polynomial (LaurentPolynomial ℂ)) LocalCoefficientRing Polynomial.X =
      algebraMap (LaurentPolynomial (LaurentPolynomial ℂ)) LocalCoefficientRing
        (-(T 1 + T (-1))) := by
    simp [RingHom.algebraMap_toAlgebra, meridianHom]
  have key := exists_universal_aeval (B := LocalCoefficientRing)
    (meridianOperator K ((Manifold.sphereOrientation 3).restrictOpens K.complement)
      (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit)
  simp only [hC, hX] at key
  exact key

/-- The localized skein module is finitely generated if and only if the knot has a finitely
generated localized skein module. -/
theorem finite_iff (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Module.Finite LocalCoefficientRing (LocalizedSkeinModule K) ↔ HasFiniteLocalizedSkeinModule K :=
  Iff.rfl

/-- **The trivial knot.**  The localized skein module of the unknot is free of rank one over the
local ring. -/
theorem nonempty_linearEquiv_unknot :
    Nonempty (LocalCoefficientRing ≃ₗ[LocalCoefficientRing]
      LocalizedSkeinModule Knot.unknot.toSphere) := by
  obtain ⟨e, -⟩ := (LocalizedSkeinSanity.hasFiniteLocalizedSkeinModule_unknot_and_exists_basis.2 _ _
    (isMeridianOperator_meridianOperator
      ((Manifold.sphereOrientation 3).restrictOpens Knot.unknot.toSphere.complement) _ _)).2
  exact ⟨e⟩

/-- The localized skein module of the unknot is finitely generated over the local ring, although the
skein module of its complement is not finitely generated over `ℂ[t^±1]`. -/
theorem finite_unknot_and_not_finite :
    Module.Finite LocalCoefficientRing (LocalizedSkeinModule Knot.unknot.toSphere) ∧
      ¬ Module.Finite (LaurentPolynomial ℂ)
        (SkeinModule ((Manifold.sphereOrientation 3).restrictOpens Knot.unknot.toSphere.complement)
          (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit) :=
  ⟨LocalizedSkeinSanity.hasFiniteLocalizedSkeinModule_unknot_and_not_finite.1,
    LocalizedSkeinSanity.hasFiniteLocalizedSkeinModule_unknot_and_not_finite.2 _⟩

end Published2.LocalizedSkein.Sanity
