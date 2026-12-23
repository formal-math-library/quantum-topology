import Canon.RepresentationTheory.Hecke.TypeA
import Canon.Topology.Knot.Braid.SigmaRelations
import Canon.Hecke.Tower
import Canon.Lemmas.Hecke.Rank
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Matrix.Reflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for the Hecke algebra `H_n` of type A presented through the braid group

The three families of relations and the invertibility of the generators, the universal property
of the presentation, the comparison with the presentation `HeckeAlgebraB` by generators
`T i` with `T i ^ 2 = a T i + b` (at `a = x z`, `b = x ^ 2`), the rank `n !`, the characters
(one for each root of the quadratic relation), and a two-dimensional representation on three
strands in which the two generators do not commute.
-/

noncomputable section

namespace HeckeAlgebraSanity

open HeckeAlgebra

variable {Λ : Type*} [CommRing Λ] {x : Λˣ} {z : Λ} {n : ℕ}

section Relations

/-- Each generator `σᵢ` of the Hecke algebra is invertible: its inverse is the image of the
inverse braid generator. -/
theorem T_mul_inv (i : Fin (n - 1)) :
    (T i : HeckeAlgebra Λ x z n) * ofBraid (BraidGroup.sigma i)⁻¹ = 1 ∧
      ofBraid (BraidGroup.sigma i)⁻¹ * (T i : HeckeAlgebra Λ x z n) = 1 := by
  constructor <;> rw [← ofBraid_sigma, ← map_mul] <;> simp

/-- The quadratic relation `x⁻¹ σᵢ − x σᵢ⁻¹ = z` holds in the Hecke algebra. -/
theorem quadratic (i : Fin (n - 1)) :
    (↑x⁻¹ : Λ) • (T i : HeckeAlgebra Λ x z n) - (x : Λ) • ofBraid (BraidGroup.sigma i)⁻¹ =
      algebraMap Λ _ z := by
  have h := RingQuot.mkAlgHom_rel Λ (Rel.quadratic (Λ := Λ) (x := x) (z := z) i)
  rw [map_sub, map_smul, map_smul, AlgHom.commutes] at h
  exact h

/-- Far commutativity: `σᵢ σⱼ = σⱼ σᵢ` when `|i − j| > 1`. -/
theorem T_comm (i j : Fin (n - 1)) (h : i.val + 1 < j.val) :
    (T i : HeckeAlgebra Λ x z n) * T j = T j * T i := by
  simp only [T, ← map_mul, (BraidGroup.sigma_commute_of_lt i j h).eq]

/-- The braid relation `σᵢ σᵢ₊₁ σᵢ = σᵢ₊₁ σᵢ σᵢ₊₁`. -/
theorem T_braid (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    (T i : HeckeAlgebra Λ x z n) * T j * T i = T j * T i * T j := by
  simp only [T, ← map_mul, BraidGroup.sigma_braid_of_succ i j h]

/-- The quadratic relation in polynomial form: `σᵢ² = x z σᵢ + x²`. -/
theorem T_sq (i : Fin (n - 1)) :
    (T i : HeckeAlgebra Λ x z n) ^ 2 = ((x : Λ) * z) • T i + algebraMap Λ _ ((x : Λ) ^ 2) := by
  have hq := congrArg (fun y => (x : Λ) • (y * (T i : HeckeAlgebra Λ x z n))) (quadratic (z := z) i)
  simp only [sub_mul, smul_mul_assoc, (T_mul_inv i).2, smul_sub, smul_smul, Units.mul_inv,
    one_smul] at hq
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, ← pow_two,
    sub_eq_iff_eq_add] at hq
  rw [hq, Algebra.algebraMap_eq_smul_one, pow_two]

end Relations

section UniversalProperty

variable {A : Type*} [Ring A] [Algebra Λ A]

/-- Units `u i` of a group-like target that satisfy the far commutativity and the braid relation
define a map from the braid group sending `σᵢ` to `u i`. -/
def braidToUnits (u : Fin (n - 1) → Aˣ)
    (hc : ∀ i j : Fin (n - 1), i.val + 1 < j.val → u i * u j = u j * u i)
    (hb : ∀ i j : Fin (n - 1), i.val + 1 = j.val → u i * u j * u i = u j * u i * u j) :
    BraidGroup n →* Aˣ :=
  PresentedGroup.toGroup (f := u) (BraidGroup.lift_braidRelation_eq_one u hc hb)

theorem braidToUnits_sigma (u : Fin (n - 1) → Aˣ) (hc) (hb) (i : Fin (n - 1)) :
    braidToUnits u hc hb (BraidGroup.sigma i) = u i :=
  PresentedGroup.toGroup.of _

/-- The map out of the Hecke algebra given by invertible elements `u i` of a `Λ`-algebra that
satisfy the three relations of the presentation. -/
def lift (u : Fin (n - 1) → Aˣ)
    (hc : ∀ i j : Fin (n - 1), i.val + 1 < j.val → u i * u j = u j * u i)
    (hb : ∀ i j : Fin (n - 1), i.val + 1 = j.val → u i * u j * u i = u j * u i * u j)
    (hq : ∀ i, (↑x⁻¹ : Λ) • (u i : A) - (x : Λ) • ((u i)⁻¹ : Aˣ) = algebraMap Λ A z) :
    HeckeAlgebra Λ x z n →ₐ[Λ] A :=
  RingQuot.liftAlgHom Λ ⟨MonoidAlgebra.lift Λ A (BraidGroup n)
    ((Units.coeHom A).comp (braidToUnits u hc hb)), by
      rintro _ _ ⟨i⟩
      simp [braidToUnits_sigma, hq, Algebra.algebraMap_eq_smul_one]⟩

theorem lift_T (u : Fin (n - 1) → Aˣ) (hc) (hb)
    (hq : ∀ i, (↑x⁻¹ : Λ) • (u i : A) - (x : Λ) • ((u i)⁻¹ : Aˣ) = algebraMap Λ A z)
    (i : Fin (n - 1)) : lift u hc hb hq (T i : HeckeAlgebra Λ x z n) = u i := by
  refine (RingQuot.liftAlgHom_mkAlgHom_apply (S := Λ) (s := Rel Λ x z n) _ _
    (MonoidAlgebra.of Λ _ (BraidGroup.sigma i))).trans ?_
  simp [braidToUnits_sigma]

/-- The generators `σᵢ` generate the Hecke algebra: two algebra maps that agree on them are
equal. -/
theorem algHom_ext {φ ψ : HeckeAlgebra Λ x z n →ₐ[Λ] A} (h : ∀ i, φ (T i) = ψ (T i)) :
    φ = ψ := by
  apply RingQuot.ringQuot_ext'
  apply (MonoidAlgebra.lift Λ A (BraidGroup n)).symm.injective
  have key : ∀ f g : BraidGroup n →* A, (∀ i, f (BraidGroup.sigma i) = g (BraidGroup.sigma i)) →
      f = g := by
    intro f g hfg
    have hu : f.toHomUnits = g.toHomUnits :=
      PresentedGroup.ext fun i => Units.ext (hfg i)
    ext b
    simpa using congrArg (fun F : BraidGroup n →* Aˣ => (F b : A)) hu
  exact key _ _ h

/-- The universal property of the presentation: invertible elements `u i` of a `Λ`-algebra with
`u i u j = u j u i` for `|i − j| > 1`, `u i u (i+1) u i = u (i+1) u i u (i+1)` and
`x⁻¹ u i − x (u i)⁻¹ = z` are the images of the generators under exactly one algebra map. -/
theorem existsUnique_algHom (u : Fin (n - 1) → Aˣ)
    (hc : ∀ i j : Fin (n - 1), i.val + 1 < j.val → u i * u j = u j * u i)
    (hb : ∀ i j : Fin (n - 1), i.val + 1 = j.val → u i * u j * u i = u j * u i * u j)
    (hq : ∀ i, (↑x⁻¹ : Λ) • (u i : A) - (x : Λ) • ((u i)⁻¹ : Aˣ) = algebraMap Λ A z) :
    ∃! φ : HeckeAlgebra Λ x z n →ₐ[Λ] A, ∀ i, φ (T i) = u i :=
  ⟨lift u hc hb hq, lift_T u hc hb hq, fun φ hφ => algHom_ext fun i => by rw [hφ, lift_T]⟩

end UniversalProperty

section Comparison

/-- The generator `T i` of the presentation with quadratic relation `T ^ 2 = x z T + x ^ 2` is a
unit, with inverse `x⁻² (T i − x z)`. -/
def unitB (x : Λˣ) (z : Λ) (i : Fin (n - 1)) :
    (HeckeAlgebraB Λ ((x : Λ) * z) ((x : Λ) ^ 2) n)ˣ where
  val := HeckeAlgebraB.T _ _ i
  inv := ((↑x⁻¹ : Λ) ^ 2) • (HeckeAlgebraB.T _ _ i - ((x : Λ) * z) • 1)
  val_inv := by
    rw [mul_smul_comm, mul_sub, mul_smul_comm, mul_one, HeckeAlgebraB.T_mul_self,
      add_sub_cancel_left, Algebra.algebraMap_eq_smul_one, smul_smul, ← mul_pow, Units.inv_mul,
      one_pow, one_smul]
  inv_val := by
    rw [smul_mul_assoc, sub_mul, smul_mul_assoc, one_mul, HeckeAlgebraB.T_mul_self,
      add_sub_cancel_left, Algebra.algebraMap_eq_smul_one, smul_smul, ← mul_pow, Units.inv_mul,
      one_pow, one_smul]

/-- The map from the Hecke algebra presented through the braid group to the one presented by
generators `T i` with `T i ^ 2 = x z T i + x ^ 2`, sending `σᵢ` to `T i`. -/
def toB (x : Λˣ) (z : Λ) (n : ℕ) :
    HeckeAlgebra Λ x z n →ₐ[Λ] HeckeAlgebraB Λ ((x : Λ) * z) ((x : Λ) ^ 2) n :=
  lift (unitB x z)
    (fun i j h => Units.ext (HeckeAlgebraB.T_comm _ _ i j (by omega)))
    (fun i j h => Units.ext (HeckeAlgebraB.T_braid _ _ i j h.symm))
    (fun i => by
      have h1 : (x : Λ) * (↑x⁻¹ : Λ) ^ 2 = ↑x⁻¹ := by
        rw [pow_two, ← mul_assoc, Units.mul_inv, one_mul]
      have h2 : (↑x⁻¹ : Λ) * ((x : Λ) * z) = z := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      show (↑x⁻¹ : Λ) • HeckeAlgebraB.T _ _ i -
        (x : Λ) • (((↑x⁻¹ : Λ) ^ 2) • (HeckeAlgebraB.T _ _ i - ((x : Λ) * z) • 1)) = _
      rw [smul_smul, h1, smul_sub, sub_sub_cancel, smul_smul, h2,
        Algebra.algebraMap_eq_smul_one])

/-- The map back, sending `T i` to `σᵢ`. -/
def ofB (x : Λˣ) (z : Λ) (n : ℕ) :
    HeckeAlgebraB Λ ((x : Λ) * z) ((x : Λ) ^ 2) n →ₐ[Λ] HeckeAlgebra Λ x z n :=
  HeckeAlgebraB.lift _ _ (fun i => T i)
    (fun i => by rw [← pow_two, T_sq])
    (fun i j h => T_braid i j h.symm)
    (fun i j h => T_comm i j (by omega))

/-- The Hecke algebra with relation `x⁻¹ σᵢ − x σᵢ⁻¹ = z`, presented as a quotient of the group
algebra of the braid group, is the algebra presented by generators `T i` subject to the braid
relations and `T i ^ 2 = x z T i + x ^ 2`: the two are isomorphic, with `σᵢ` corresponding to
`T i`. -/
def equivB (x : Λˣ) (z : Λ) (n : ℕ) :
    HeckeAlgebra Λ x z n ≃ₐ[Λ] HeckeAlgebraB Λ ((x : Λ) * z) ((x : Λ) ^ 2) n :=
  AlgEquiv.ofAlgHom (toB x z n) (ofB x z n)
    (HeckeAlgebraB.algHom_ext _ _ fun i => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, ofB, HeckeAlgebraB.lift_T]
      exact lift_T _ _ _ _ i)
    (algHom_ext fun i => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, toB, lift_T]
      exact HeckeAlgebraB.lift_T _ _ _ _ _ _ i)

theorem equivB_T (i : Fin (n - 1)) :
    equivB x z n (T i) = HeckeAlgebraB.T ((x : Λ) * z) ((x : Λ) ^ 2) i :=
  lift_T _ _ _ _ i

/-- The Hecke algebra on `n` strands is free of finite rank over the ground ring. -/
theorem free_and_finite (x : Λˣ) (z : Λ) (n : ℕ) :
    Module.Free Λ (HeckeAlgebra Λ x z n) ∧ Module.Finite Λ (HeckeAlgebra Λ x z n) :=
  haveI := HeckeAlgebraB.free Λ ((x : Λ) * z) ((x : Λ) ^ 2) n
  haveI := HeckeAlgebraB.finite Λ ((x : Λ) * z) ((x : Λ) ^ 2) n
  ⟨Module.Free.of_equiv (equivB x z n).symm.toLinearEquiv,
    Module.Finite.equiv (equivB x z n).symm.toLinearEquiv⟩

/-- Over a nonzero ground ring the Hecke algebra on `n` strands has rank `n !`. -/
theorem finrank_eq_factorial [Nontrivial Λ] (x : Λˣ) (z : Λ) (n : ℕ) :
    Module.finrank Λ (HeckeAlgebra Λ x z n) = n.factorial :=
  ((equivB x z n).toLinearEquiv.finrank_eq).trans
    (HeckeAlgebraB.finrank_eq_factorial Λ ((x : Λ) * z) ((x : Λ) ^ 2) n)

/-- On one strand there is no generator and the Hecke algebra has rank one; on three strands it
has rank six. -/
theorem finrank_one_and_three_strands :
    Module.finrank ℚ (HeckeAlgebra ℚ (Units.mk0 2 two_ne_zero) (3 / 2) 1) = 1 ∧
      Module.finrank ℚ (HeckeAlgebra ℚ (Units.mk0 2 two_ne_zero) (3 / 2) 3) = 6 :=
  ⟨finrank_eq_factorial _ _ 1, finrank_eq_factorial _ _ 3⟩

end Comparison

section Characters

/-- A unit `r` of `Λ` with `x⁻¹ r − x r⁻¹ = z` gives a character of the Hecke algebra that sends
every generator `σᵢ` to `r`. -/
def character (n : ℕ) (r : Λˣ) (hr : (↑x⁻¹ : Λ) * r - x * ↑r⁻¹ = z) :
    HeckeAlgebra Λ x z n →ₐ[Λ] Λ :=
  lift (fun _ => r) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => by simpa using hr)

theorem character_T (r : Λˣ) (hr : (↑x⁻¹ : Λ) * r - x * ↑r⁻¹ = z) (i : Fin (n - 1)) :
    character n r hr (T i) = r :=
  lift_T _ _ _ _ i

/-- A value of a character on a generator is a root of the quadratic relation: if `φ(σᵢ) = r`
then `r² = x z r + x²`. -/
theorem character_T_sq (φ : HeckeAlgebra Λ x z n →ₐ[Λ] Λ) (i : Fin (n - 1)) :
    φ (T i) ^ 2 = (x : Λ) * z * φ (T i) + (x : Λ) ^ 2 := by
  have h := congrArg φ (T_sq (x := x) (z := z) i)
  simpa using h

/-- For `x = 2` and `z = 3/2` over `ℚ` the relation `σ/2 − 2σ⁻¹ = 3/2` has the roots `4` and
`−1`; the Hecke algebra on two strands has a character with `σ₁ ↦ 4`. -/
theorem exists_character_T_eq_four :
    ∃ φ : HeckeAlgebra ℚ (Units.mk0 2 two_ne_zero) (3 / 2) 2 →ₐ[ℚ] ℚ, φ (T 0) = 4 :=
  ⟨character 2 (Units.mk0 4 four_ne_zero) (by simp; norm_num), character_T _ _ _⟩

/-- The other root: a character with `σ₁ ↦ −1`. -/
theorem exists_character_T_eq_neg_one :
    ∃ φ : HeckeAlgebra ℚ (Units.mk0 2 two_ne_zero) (3 / 2) 2 →ₐ[ℚ] ℚ, φ (T 0) = -1 :=
  ⟨character 2 (-1) (by simp; norm_num), by rw [character_T]; simp⟩

/-- In the Hecke algebra on two strands with `x = 2`, `z = 3/2` over `ℚ` no character sends
`σ₁` to `2`, which is not a root of the quadratic relation. -/
theorem not_exists_character_T_eq_two :
    ¬ ∃ φ : HeckeAlgebra ℚ (Units.mk0 2 two_ne_zero) (3 / 2) 2 →ₐ[ℚ] ℚ, φ (T 0) = 2 := by
  rintro ⟨φ, h⟩
  have h2 := character_T_sq φ 0
  rw [h] at h2
  norm_num at h2

/-- The generator `σ₁` of the Hecke algebra on two strands with `x = 2`, `z = 3/2` over `ℚ` is
not a scalar: two characters take different values on it. -/
theorem T_ne_algebraMap (c : ℚ) :
    (T 0 : HeckeAlgebra ℚ (Units.mk0 2 two_ne_zero) (3 / 2) 2) ≠ algebraMap ℚ _ c := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_character_T_eq_four
  obtain ⟨ψ, hψ⟩ := exists_character_T_eq_neg_one
  have h1 := congrArg φ h
  have h2 := congrArg ψ h
  rw [hφ, AlgHom.commutes] at h1
  rw [hψ, AlgHom.commutes] at h2
  simp at h1 h2
  linarith

open LaurentPolynomial in
/-- The variable `s` of the Laurent polynomial ring as a unit. -/
def laurentUnit : (LaurentPolynomial ℤ)ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [← T_add]; simp
  inv_val := by rw [← T_add]; simp

/-- Generic parameters: over the Laurent polynomials in `s` with `x = 1` and `z = s − s⁻¹`, the
relation reads `σ − σ⁻¹ = s − s⁻¹`, and there are characters with `σᵢ ↦ s` and with
`σᵢ ↦ −s⁻¹`. -/
theorem exists_character_laurent (n : ℕ) :
    (∃ φ : HeckeAlgebra (LaurentPolynomial ℤ) 1 (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))
        n →ₐ[LaurentPolynomial ℤ] LaurentPolynomial ℤ, ∀ i, φ (T i) = LaurentPolynomial.T 1) ∧
      ∃ φ : HeckeAlgebra (LaurentPolynomial ℤ) 1
        (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) n →ₐ[LaurentPolynomial ℤ]
          LaurentPolynomial ℤ, ∀ i, φ (T i) = -LaurentPolynomial.T (-1) :=
  ⟨⟨character n laurentUnit (by simp [laurentUnit]), fun i => character_T _ _ i⟩,
    ⟨character n (-laurentUnit⁻¹) (by simp [laurentUnit]; ring), fun i => by
      rw [character_T]; simp [laurentUnit]⟩⟩

end Characters

section ThreeStrands

/-- A unit of the `2 × 2` rational matrices from a matrix and a two-sided inverse. -/
def matUnit (M N : Matrix (Fin 2) (Fin 2) ℚ) (h : M * N = 1) (h' : N * M = 1) :
    (Matrix (Fin 2) (Fin 2) ℚ)ˣ := ⟨M, N, h, h'⟩

/-- On three strands, with `x = 2` and `z = 3/2` over `ℚ`, the matrices
`[[4, −1], [0, −1]]` and `[[−1, 0], [−4, 4]]` (the reduced Burau matrices at `t = 4`, with the
sign changed) give a representation of the Hecke algebra. -/
theorem exists_representation_three_strands :
    ∃ φ : HeckeAlgebra ℚ (Units.mk0 2 two_ne_zero) (3 / 2) 3 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ,
      φ (T 0) = !![4, -1; 0, -1] ∧ φ (T 1) = !![-1, 0; -4, 4] := by
  let u : Fin (3 - 1) → (Matrix (Fin 2) (Fin 2) ℚ)ˣ := fun i =>
    if i = 0 then
      matUnit !![4, -1; 0, -1] !![1 / 4, -1 / 4; 0, -1]
        (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
        (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    else
      matUnit !![-1, 0; -4, 4] !![-1, 0; -1, 1 / 4]
        (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
        (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
  have hc : ∀ i j : Fin (3 - 1), i.val + 1 < j.val → u i * u j = u j * u i := by
    intro i j h; omega
  have hb : ∀ i j : Fin (3 - 1), i.val + 1 = j.val → u i * u j * u i = u j * u i * u j := by
    intro i j h
    have hi : i = 0 := Fin.ext (by have := j.isLt; show (i : ℕ) = 0; omega)
    subst hi
    have hj : j = 1 := Fin.ext (by show (j : ℕ) = 1; exact h.symm)
    subst hj
    apply Units.ext
    simp only [u, matUnit, Units.val_mul, if_true, Fin.isValue, one_ne_zero, if_false]
    ext a b; fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hq : ∀ i, (↑(Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ : ℚ) • (u i : Matrix (Fin 2) (Fin 2) ℚ) -
      ((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) • ((u i)⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) =
        algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) (3 / 2) := by
    intro i
    fin_cases i
    · simp only [u, matUnit, if_true, Fin.zero_eta, Fin.isValue, Units.inv_mk, Units.val_mk0]
      ext a b; fin_cases a <;> fin_cases b <;>
        norm_num [Matrix.algebraMap_matrix_apply]
    · simp only [u, matUnit, Fin.mk_one, Fin.isValue, one_ne_zero, if_false, Units.inv_mk,
        Units.val_mk0]
      ext a b; fin_cases a <;> fin_cases b <;>
        norm_num [Matrix.algebraMap_matrix_apply]
  refine ⟨lift u hc hb hq, ?_, ?_⟩
  · rw [lift_T]; simp [u, matUnit]
  · rw [lift_T]; simp [u, matUnit]

/-- On three strands the two generators do not commute (for `x = 2`, `z = 3/2` over `ℚ`). -/
theorem T_not_commute_three_strands :
    (T 0 : HeckeAlgebra ℚ (Units.mk0 2 two_ne_zero) (3 / 2) 3) * T 1 ≠ T 1 * T 0 := by
  obtain ⟨φ, h0, h1⟩ := exists_representation_three_strands
  intro h
  have h' := congrArg φ h
  rw [map_mul, map_mul, h0, h1] at h'
  have h00 := congrFun (congrFun h' 0) 0
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

end ThreeStrands

end HeckeAlgebraSanity

end
