import Canon.Hecke.BraidQuotient
import Canon.Homfly.SkeinHecke
import Canon.Lemmas.Homfly.SkeinAlgebra
import Canon.Published.Hecke.BraidQuotientEquiv
import Canon.Published.Hecke.Normalisation
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Tests for the isomorphism between the two presentations of the Hecke algebra
-/

namespace Published.Hecke.BraidQuotientEquivSanity

open HeckeAlgebraB Homfly
open Braid (BraidGroup)

variable {R : Type*} [CommRing R] {t x a b : R} (ha : t * a = x) (hb : t ^ 2 * b = 1) {n : ℕ}

/-- The generators go to the classes of the Artin generators. -/
theorem apply_T (i : Fin (n - 1)) :
    braidQuotientEquiv ha hb n (T a b i) = SkeinAlgebra.ofBraid t x (BraidGroup.σ i) := by
  change toBraidQuotient ha hb n _ = _
  rw [toBraidQuotient, lift_T]

/-- The class of an Artin generator goes back to the generator. -/
theorem symm_σ (i : Fin (n - 1)) :
    (braidQuotientEquiv ha hb n).symm (SkeinAlgebra.ofBraid t x (BraidGroup.σ i)) = T a b i :=
  ofBraidQuotient_σ ha hb i

/-- The class of any braid goes to its image in the Hecke algebra. -/
theorem symm_ofBraid [Invertible b] (β : BraidGroup n) :
    (braidQuotientEquiv ha hb n).symm (SkeinAlgebra.ofBraid t x β) = braidHom a b n β := by
  refine congrArg (fun f : BraidGroup n →* HeckeAlgebraB R a b n => f β)
    (BraidGroup.monoidHom_ext (φ := ((braidQuotientEquiv ha hb n).symm : _ →* _).comp
      (SkeinAlgebra.ofBraid t x)) (ψ := braidHom a b n) fun i => (symm_σ ha hb i).trans ?_)
  simp only [braidHom, braidUnitHom, MonoidHom.comp_apply, BraidGroup.lift_σ]
  rfl

/-- The isomorphism is the only map of algebras with these values. -/
theorem eq_of_apply_T (φ : HeckeAlgebraB R a b n →ₐ[R] SkeinAlgebra R t x n)
    (h : ∀ i, φ (T a b i) = SkeinAlgebra.ofBraid t x (BraidGroup.σ i)) :
    φ = braidQuotientEquiv ha hb n :=
  algHom_ext a b fun i => (h i).trans (apply_T ha hb i).symm

/-- For a nonzero complex number `A`, the Hecke algebra with the quadratic relation
`T ^ 2 = (A - A⁻³) T + A⁻²` is the algebra of complex linear combinations of braids modulo the
relation `A σ i - A⁻¹ (σ i)⁻¹ = A ^ 2 - A⁻²`. -/
theorem exists_algEquiv_braidQuotient {A : ℂ} (hA : A ≠ 0) (n : ℕ) :
    ∃ e : HeckeAlgebraB ℂ (A - A⁻¹ ^ 3) (A⁻¹ ^ 2) n ≃ₐ[ℂ] _root_.Hecke.BraidQuotient A n,
      ∀ i, e (T _ _ i) = _root_.Hecke.BraidQuotient.ofBraid A (BraidGroup.σ i) :=
  ⟨braidQuotientEquiv (t := A) (by field_simp) (by field_simp) n, apply_T _ _⟩

/-- Followed by the change of normalisation, the isomorphism is the standard one between the algebra
of braids and the Hecke algebra with the quadratic relation `(T - v ^ 2) (T + 1) = 0`. -/
theorem isStandardIso {K : Type*} [Field K] (v : Kˣ) (n : ℕ) :
    IsStandardIso (1 : K) v ((braidQuotientEquiv (one_mul _) (by simp) n).symm.trans
      (normalisationEquiv v n)) := by
  refine ⟨by simp, rfl, fun i => ?_⟩
  rw [AlgEquiv.trans_apply, symm_σ, normalisationEquiv, AlgEquiv.ofAlgHom_apply]
  simp [scaleHom, lift_T]

/-- The parameters matter: the generator of the Hecke algebra on two strands with `T ^ 2 = -1` can not
go to the crossing of the algebra of braids with `σ = σ⁻¹`. -/
theorem not_exists_algHom : ¬ ∃ φ : HeckeAlgebraB ℚ 0 (-1) 2 →ₐ[ℚ] SkeinAlgebra ℚ 1 0 2,
    φ (T 0 (-1) 0) = SkeinAlgebra.ofBraid 1 0 (BraidGroup.σ 0) := by
  rintro ⟨φ, hφ⟩
  have h1 := congrArg φ (T_mul_self (0 : ℚ) (-1) (0 : Fin (2 - 1)))
  have h2 := ofBraid_σ_mul_self (R := ℚ) (t := 1) (a := 0) (b := 1) (mul_zero 1) (by norm_num)
    (0 : Fin (2 - 1))
  rw [map_mul, hφ, h2, map_add, map_smul, zero_smul, zero_smul, zero_add, zero_add,
    AlgHom.commutes] at h1
  have : Nontrivial (SkeinAlgebra ℚ 1 0 2) :=
    Module.nontrivial_of_finrank_pos (R := ℚ) (M := SkeinAlgebra ℚ 1 0 2) (by
      rw [SkeinAlgebra.finrank_eq_factorial 1 0 one_ne_zero]
      exact Nat.factorial_pos 2)
  have h3 := (algebraMap ℚ (SkeinAlgebra ℚ 1 0 2)).injective h1
  norm_num at h3

end Published.Hecke.BraidQuotientEquivSanity
