import Canon.QHolonomic.LaurentQWeylAlgebra
import Canon.Lemmas.QHolonomic.Action
import Mathlib

/-!
# Tests for the `q`-Weyl algebra `A_r` over `ℤ[q, q⁻¹]`

* The generators satisfy the four families of relations, and the algebra is presented by them:
  families in an algebra over `ℤ[q, q⁻¹]` that satisfy the relations are the images of the
  generators under exactly one algebra map.
* The algebra acts on the discrete functions `ℕ ^ r → ℤ[q, q⁻¹]` by the multiplication and shift
  operators.
* The scalar in the relation between `E_i` and `Q_i` is `q` and no other Laurent polynomial; in
  particular `E_i` and `Q_i` do not commute.
* The ring `ℤ[q, q⁻¹]` embeds in the algebra, the generators `Q_i` are pairwise different, and
  the monomials `Q_i ^ a E_i ^ b` are linearly independent over `ℤ[q, q⁻¹]`.
* Without variables the algebra is `ℤ[q, q⁻¹]`.
-/

namespace QHolonomic.LaurentQWeylAlgebraTest

open LaurentPolynomial LaurentQWeylAlgebra

/-- The relations between the generators: `E_i Q_i = q Q_i E_i`, the `Q_i` commute, the `E_i`
commute, and `Q_i` commutes with `E_j` for `i ≠ j`. -/
theorem relations {r : ℕ} (i j : Fin r) :
    (E i * Q i : LaurentQWeylAlgebra r) = (T 1 : ℤ[T;T⁻¹]) • (Q i * E i) ∧
      (Q i * Q j : LaurentQWeylAlgebra r) = Q j * Q i ∧
      (E i * E j : LaurentQWeylAlgebra r) = E j * E i ∧
      (i ≠ j → (Q i * E j : LaurentQWeylAlgebra r) = E j * Q i) :=
  ⟨QWeylAlgebra.E_mul_Q i, QWeylAlgebra.Q_mul_Q i j, QWeylAlgebra.E_mul_E i j,
    fun h => QWeylAlgebra.Q_mul_E h⟩

/-- The algebra is presented by its generators and relations: two families in an algebra over
`ℤ[q, q⁻¹]` that satisfy the four families of relations are the images of the generators under
exactly one algebra map. -/
theorem existsUnique_algHom {r : ℕ} {B : Type*} [Ring B] [Algebra ℤ[T;T⁻¹] B] (fQ fE : Fin r → B)
    (hEQ : ∀ i, fE i * fQ i = (T 1 : ℤ[T;T⁻¹]) • (fQ i * fE i))
    (hQE : ∀ i j, i ≠ j → fQ i * fE j = fE j * fQ i)
    (hQQ : ∀ i j, fQ i * fQ j = fQ j * fQ i) (hEE : ∀ i j, fE i * fE j = fE j * fE i) :
    ∃! φ : LaurentQWeylAlgebra r →ₐ[ℤ[T;T⁻¹]] B,
      (∀ i, φ (Q i) = fQ i) ∧ ∀ i, φ (E i) = fE i := by
  have hv := QWeylAlgebra.lift_eq_of_rel fQ fE hEQ hQE hQQ hEE
  refine ⟨QWeylAlgebra.lift (Sum.elim fQ fE) hv,
    ⟨fun i => QWeylAlgebra.lift_Q _ hv i, fun i => QWeylAlgebra.lift_E _ hv i⟩, fun φ hφ => ?_⟩
  refine QWeylAlgebra.algHom_ext (fun i => ?_) (fun i => ?_)
  · exact (hφ.1 i).trans (QWeylAlgebra.lift_Q (Sum.elim fQ fE) hv i).symm
  · exact (hφ.2 i).trans (QWeylAlgebra.lift_E (Sum.elim fQ fE) hv i).symm

/-- The algebra acts on the discrete functions `ℕ ^ r → ℤ[q, q⁻¹]`: there is an algebra map to
the endomorphisms of these functions that sends `Q_i` to the multiplication by `q ^ n_i` and
`E_i` to the shift of the `i`-th variable by one. -/
theorem exists_action (r : ℕ) :
    ∃ ρ : LaurentQWeylAlgebra r →ₐ[ℤ[T;T⁻¹]]
        Module.End ℤ[T;T⁻¹] ((Fin r → ℕ) → ℤ[T;T⁻¹]),
      (∀ i f n, ρ (Q i) f n = T (n i : ℤ) * f n) ∧
        ∀ i f n, ρ (E i) f n = f (n + Pi.single i 1) := by
  refine ⟨QWeylAlgebra.toEnd ℤ[T;T⁻¹] (T 1), fun i f n => ?_,
    fun i f n => QWeylAlgebra.toEnd_E_apply i f n⟩
  refine (QWeylAlgebra.toEnd_Q_apply i f n).trans ?_
  rw [T_pow, mul_one]
  rfl

/-- The scalar in the relation between `E_i` and `Q_i` is `q` and no other Laurent polynomial:
`E_i Q_i = c Q_i E_i` holds exactly for `c = q`. -/
theorem E_mul_Q_eq_smul_iff {r : ℕ} (i : Fin r) (c : ℤ[T;T⁻¹]) :
    (E i * Q i : LaurentQWeylAlgebra r) = c • (Q i * E i) ↔ c = T 1 := by
  constructor
  · intro h
    obtain ⟨ρ, hQ, hE⟩ := exists_action r
    have h1 := congrArg (fun P : LaurentQWeylAlgebra r => ρ P (fun _ => 1) 0) h
    simp only [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply,
      hQ, hE, Pi.zero_apply, Pi.single_eq_same, zero_add, Nat.cast_one, Nat.cast_zero, T_zero,
      smul_eq_mul, mul_one] at h1
    exact h1.symm
  · rintro rfl
    exact (relations i i).1

/-- The generators `E_i` and `Q_i` of the same variable do not commute. -/
theorem E_mul_Q_ne {r : ℕ} (i : Fin r) :
    (E i * Q i : LaurentQWeylAlgebra r) ≠ Q i * E i := by
  intro h
  have h1 := (E_mul_Q_eq_smul_iff i 1).mp (by rw [one_smul]; exact h)
  have h2 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 1) h1
  rw [← T_zero] at h2
  simp only [T_apply] at h2
  norm_num at h2

/-- The ring `ℤ[q, q⁻¹]` embeds in the algebra. -/
theorem algebraMap_injective (r : ℕ) :
    Function.Injective (algebraMap ℤ[T;T⁻¹] (LaurentQWeylAlgebra r)) := by
  intro c c' h
  obtain ⟨ρ, -, -⟩ := exists_action r
  have h1 := congrArg (fun P : LaurentQWeylAlgebra r => ρ P (fun _ => 1) 0) h
  simpa using h1

/-- The generators `Q_i` of different variables are different. -/
theorem Q_injective (r : ℕ) :
    Function.Injective fun i : Fin r => (Q i : LaurentQWeylAlgebra r) := by
  intro i j h
  by_contra hij
  obtain ⟨ρ, hQ, -⟩ := exists_action r
  have h1 := congrArg (fun P : LaurentQWeylAlgebra r => ρ P (fun _ => 1) (Pi.single i 1)) h
  simp only [hQ, Pi.single_eq_same, Nat.cast_one, mul_one, Pi.single_eq_of_ne (Ne.symm hij),
    Nat.cast_zero, T_zero] at h1
  have h2 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 1) h1
  rw [← T_zero] at h2
  simp only [T_apply] at h2
  norm_num at h2

/-- The normally ordered monomials `Q_i ^ a E_i ^ b` in the generators of one variable are
linearly independent over `ℤ[q, q⁻¹]`. -/
theorem linearIndependent_monomials {r : ℕ} (i : Fin r) :
    LinearIndependent ℤ[T;T⁻¹]
      fun p : ℕ × ℕ => (Q i ^ p.1 * E i ^ p.2 : LaurentQWeylAlgebra r) :=
  QWeylAlgebra.linearIndependent_Q_pow_mul_E_pow (T 1) i

/-- Without variables the algebra is `ℤ[q, q⁻¹]`: the map from the scalars is bijective. -/
theorem algebraMap_bijective_zero :
    Function.Bijective (algebraMap ℤ[T;T⁻¹] (LaurentQWeylAlgebra 0)) := by
  refine ⟨algebraMap_injective 0, fun P => ?_⟩
  refine QWeylAlgebra.induction
    (C := fun P => ∃ c, algebraMap ℤ[T;T⁻¹] (LaurentQWeylAlgebra 0) c = P)
    (fun c => ⟨c, rfl⟩) (fun i => i.elim0) (fun i => i.elim0) ?_ ?_ P
  · rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ _ _⟩
  · rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, map_mul _ _ _⟩

end QHolonomic.LaurentQWeylAlgebraTest
