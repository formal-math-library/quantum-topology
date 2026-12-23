import Canon.QHolonomic.RecursionIdeal
import Canon.Lemmas.QHolonomic.Action
import Canon.QHolonomic.TorusAction
import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Tests for the action of the `q`-Weyl algebra on discrete functions and for recursion ideals

* The action `QHolonomic.QWeylAlgebra.toEnd`: the generators multiply by `q ^ n i` and shift the
  `i`-th variable, products act by composition and scalars by multiplication; the operators
  satisfy `E Q = q Q E` and the commutation relations of several variables; numerical values
  over `ℤ` with `q = 2` in one and in two variables; the action of one variable on the functions
  with values in a domain is faithful; the shift is not injective on functions on `ℕ`, so the
  generators cannot be inverted in this action.
* The recursion ideal `QHolonomic.recursionIdeal`: membership is vanishing at every point, and
  for a combination of monomials it is a linear recursion relation with coefficients polynomial
  in `q ^ n`; the recursions of the constant functions, of `q ^ n`, of `q ^ (n ^ 2)`, of the sums
  `1 + q + ⋯ + q ^ (n - 1)`, of `v ^ n - v ^ (-n)` for `q = v ^ 2` (the coloured Jones function
  of the unknot) and of the function supported at `0`; operators that do not kill
  these functions; the ideal is the whole algebra exactly for the zero function; it is a left
  ideal and not a right ideal, and Mathlib's torsion ideal of `f`; it does not change under
  injective maps of the values; the indicator function of the powers of two has no recursion at
  all.
* The cyclic module `A_r • f` is the quotient `A_r / I_f`. In one variable a recursion relation
  with leading coefficient one determines a function by finitely many of its values; in two
  variables one recursion relation does not.
* The link with the quantum torus acting on functions on `ℤ` and with the recurrence ideals
  `QHolonomic.recurrenceIdeal` there: the map `Q ↦ M`, `E ↦ L` for `q = t ^ 2` is compatible
  with the two actions.
-/

namespace QHolonomic.RecursionIdealTest

open QWeylAlgebra

section Action

variable {R : Type*} [CommRing R] (q : R) {ι : Type*} [DecidableEq ι] {M : Type*}
  [AddCommMonoid M] [Module R M]

/-- The generator `Q i` multiplies the value at `n` by `q ^ n i`. -/
theorem toEnd_Q_eq (i : ι) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    toEnd M q (Q q i) f n = q ^ n i • f n :=
  toEnd_Q_apply i f n

/-- The generator `E i` raises the `i`-th entry of the argument by one and leaves the other
entries alone. -/
theorem toEnd_E_eq (i : ι) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    toEnd M q (E q i) f n = f (Function.update n i (n i + 1)) := by
  rw [toEnd_E_apply]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- A product of operators acts by composition. -/
theorem toEnd_mul_eq (P P' : QWeylAlgebra R q ι) (f : (ι → ℕ) → M) :
    toEnd M q (P * P') f = toEnd M q P (toEnd M q P' f) := by
  rw [map_mul]
  rfl

/-- A scalar acts by scalar multiplication. -/
theorem toEnd_algebraMap_eq (c : R) (f : (ι → ℕ) → M) :
    toEnd M q (algebraMap R (QWeylAlgebra R q ι) c) f = c • f := by
  rw [AlgHom.commutes]
  rfl

/-- The operators of one variable satisfy `E Q = q Q E`: first multiplying by `q ^ n` and then
shifting gives `q` times the result of first shifting and then multiplying. -/
theorem toEnd_E_comp_toEnd_Q (i : ι) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    toEnd M q (E q i) (toEnd M q (Q q i) f) n = q • toEnd M q (Q q i) (toEnd M q (E q i) f) n := by
  simp only [toEnd_E_apply, toEnd_Q_apply, Pi.add_apply, Pi.single_eq_same, smul_smul,
    pow_succ']

/-- The operators of several variables satisfy the other relations: `Q i` commutes with `E j`
for `i ≠ j`, the operators `Q i` commute with each other, and so do the operators `E i`. -/
theorem toEnd_commutation {i j : ι} (hij : i ≠ j) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    toEnd M q (Q q i) (toEnd M q (E q j) f) n = toEnd M q (E q j) (toEnd M q (Q q i) f) n ∧
      toEnd M q (Q q i) (toEnd M q (Q q j) f) n = toEnd M q (Q q j) (toEnd M q (Q q i) f) n ∧
      toEnd M q (E q i) (toEnd M q (E q j) f) n = toEnd M q (E q j) (toEnd M q (E q i) f) n := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [toEnd_Q_apply, toEnd_E_apply, Pi.add_apply, Pi.single_eq_of_ne hij, add_zero]
  · simp only [toEnd_Q_apply, smul_smul, mul_comm]
  · simp only [toEnd_E_apply, add_right_comm]

/-- The normally ordered monomial `Q ^ a * E ^ b` sends `f` to `n ↦ q ^ (a * n) • f (n + b)`. -/
theorem toEnd_monomial_eq (i : ι) (a b : ℕ) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    toEnd M q (Q q i ^ a * E q i ^ b) f n = q ^ (a * n i) • f (n + Pi.single i b) := by
  rw [map_mul, Module.End.mul_apply, toEnd_Q_pow_apply, toEnd_E_pow_apply]

/-- The action commutes with linear maps of the module of values. -/
theorem toEnd_comp_eq {M' : Type*} [AddCommMonoid M'] [Module R M'] (ψ : M →ₗ[R] M')
    (P : QWeylAlgebra R q ι) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    toEnd M' q P (fun k => ψ (f k)) n = ψ (toEnd M q P f n) := by
  rw [toEnd_comp_linearMap]

/-- The action of the algebra of one variable on the functions with values in a domain is
faithful when the powers of `q` are pairwise distinct: the algebra is the algebra of operators
generated by the multiplication by `q ^ n` and the shift. -/
theorem toEnd_faithful [IsDomain R] (hq : Function.Injective fun n : ℕ => q ^ n) :
    Function.Injective (toEnd R q : QWeylAlgebra R q Unit →ₐ[R] Module.End R ((Unit → ℕ) → R)) :=
  toEnd_injective hq

/-- The shift is not injective on the functions on `ℕ` with values in a nontrivial ring: it
kills the function supported at `0`. So the shift has no inverse on these functions, and the
algebra in which the generators are inverted does not act on them. -/
theorem toEnd_E_not_injective [Nontrivial R] :
    ¬ Function.Injective (toEnd R q (E q ()) : ((Unit → ℕ) → R) → (Unit → ℕ) → R) := by
  intro h
  have h0 : (fun n : Unit → ℕ => if n () = 0 then (1 : R) else 0) = 0 := h (by
    rw [map_zero]
    funext n
    rw [toEnd_E_apply]
    simp)
  have h1 := congrFun h0 fun _ => 0
  simp at h1

end Action

section Values

/-- A value over `ℤ` with `q = 2`: the operator `Q * E` sends `n ↦ n ^ 2` to a function with
value `2 ^ 3 * 4 ^ 2 = 128` at `3`. -/
theorem toEnd_Q_mul_E_sq :
    toEnd ℤ (2 : ℤ) (Q 2 () * E 2 ()) (fun n : Unit → ℕ => (n () : ℤ) ^ 2) (fun _ => 3) = 128 := by
  rw [map_mul, Module.End.mul_apply, toEnd_Q_apply, toEnd_E_apply]
  norm_num

/-- A value over `ℤ` with `q = 2`: the operator `E * Q` sends `n ↦ n ^ 2` to a function with
value `2 ^ 4 * 4 ^ 2 = 256` at `3`. -/
theorem toEnd_E_mul_Q_sq :
    toEnd ℤ (2 : ℤ) (E 2 () * Q 2 ()) (fun n : Unit → ℕ => (n () : ℤ) ^ 2) (fun _ => 3) = 256 := by
  rw [map_mul, Module.End.mul_apply, toEnd_E_apply, toEnd_Q_apply]
  norm_num

/-- A value in two variables over `ℤ` with `q = 2`: the operator `E₀ * Q₁` sends
`n ↦ n₀ + 10 * n₁` to a function with value `2 ^ 2 * (4 + 20) = 96` at `(3, 2)`. -/
theorem toEnd_two_variables :
    toEnd ℤ (2 : ℤ) (E 2 (0 : Fin 2) * Q 2 (1 : Fin 2))
      (fun n : Fin 2 → ℕ => (n 0 : ℤ) + 10 * (n 1 : ℤ)) ![3, 2] = 96 := by
  rw [map_mul, Module.End.mul_apply, toEnd_E_apply, toEnd_Q_apply]
  norm_num

end Values

section RecursionIdeal

variable {R : Type*} [CommRing R] (q : R) {ι : Type*} [DecidableEq ι] {M : Type*}
  [AddCommMonoid M] [Module R M]

/-- An operator lies in the recursion ideal of `f` exactly when it sends `f` to a function that
vanishes at every point. -/
theorem mem_recursionIdeal_iff_forall (f : (ι → ℕ) → M) (P : QWeylAlgebra R q ι) :
    P ∈ recursionIdeal q f ↔ ∀ n, toEnd M q P f n = 0 := by
  rw [mem_recursionIdeal]
  exact funext_iff

/-- A constant function satisfies `f (n + 1) = f n`: the operator `E - 1` is in its recursion
ideal. -/
theorem E_sub_one_mem_const {N : Type*} [AddCommGroup N] [Module R N] (i : ι) (c : N) :
    E q i - 1 ∈ recursionIdeal q (fun _ : ι → ℕ => c) := by
  rw [mem_recursionIdeal_iff_forall]
  intro n
  rw [map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply, toEnd_E_apply]
  simp

/-- The function `q ^ n` satisfies `f (n + 1) = q * f n`: the operator `E - q` is in its
recursion ideal. -/
theorem E_sub_q_mem_geometric :
    E q () - algebraMap R (QWeylAlgebra R q Unit) q ∈
      recursionIdeal q (fun n : Unit → ℕ => q ^ n ()) := by
  rw [mem_recursionIdeal_iff_forall]
  intro n
  rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, Pi.sub_apply, toEnd_E_apply]
  simp [pow_succ, mul_comm]

/-- The function `q ^ (n ^ 2)` satisfies `f (n + 1) = q * (q ^ n) ^ 2 * f n`: the operator
`E - q • Q ^ 2` is in its recursion ideal. -/
theorem E_sub_q_smul_Q_sq_mem_gaussian :
    E q () - q • Q q () ^ 2 ∈ recursionIdeal q (fun n : Unit → ℕ => q ^ (n () ^ 2)) := by
  rw [mem_recursionIdeal_iff_forall]
  intro n
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply,
    toEnd_E_apply, toEnd_Q_pow_apply]
  simp only [Pi.add_apply, Pi.single_eq_same, smul_eq_mul]
  ring

/-- The sums `1 + q + ⋯ + q ^ (n - 1)` satisfy the first order recursion
`(q ^ n - 1) * f (n + 1) = (q ^ (n + 1) - 1) * f n`, whose coefficients are polynomials in
`q ^ n`: the operator `(Q - 1) * E - (q • Q - 1)` is in their recursion ideal. -/
theorem qInteger_recursion :
    (Q q () - 1) * E q () - (q • Q q () - 1) ∈
      recursionIdeal q (fun n : Unit → ℕ => ∑ k ∈ Finset.range (n ()), q ^ k) := by
  rw [mem_recursionIdeal_iff_forall]
  intro n
  simp only [map_sub, map_mul, map_one, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.mul_apply, Module.End.one_apply, Pi.sub_apply, Pi.smul_apply, toEnd_E_apply,
    toEnd_Q_apply, Pi.add_apply, Pi.single_eq_same, smul_eq_mul]
  have h1 := geom_sum_mul q (n ())
  have h2 := geom_sum_mul q (n () + 1)
  have h3 : (q ^ n () - 1) * ∑ k ∈ Finset.range (n () + 1), q ^ k =
      (q ^ (n () + 1) - 1) * ∑ k ∈ Finset.range (n ()), q ^ k := by
    rw [← h1, ← h2]
    ring
  rw [pow_succ] at h3
  linear_combination h3

/-- An element of the recursion ideal is a linear recursion relation with coefficients that are
polynomials in `q ^ n`: the combination of the monomials `Q ^ a * E ^ b` with coefficients
`c (a, b)` kills `f` exactly when `∑ c (a, b) * q ^ (a * n) • f (n + b) = 0` for all `n`. -/
theorem sum_monomials_mem_recursionIdeal_iff (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → R)
    (f : (Unit → ℕ) → M) :
    ∑ p ∈ s, c p • (Q q () ^ p.1 * E q () ^ p.2) ∈ recursionIdeal q f ↔
      ∀ N : ℕ, ∑ p ∈ s, (c p * q ^ (p.1 * N)) • f (fun _ => N + p.2) = 0 := by
  rw [mem_recursionIdeal]
  have key : ∀ n : Unit → ℕ, toEnd M q (∑ p ∈ s, c p • (Q q () ^ p.1 * E q () ^ p.2)) f n =
      ∑ p ∈ s, (c p * q ^ (p.1 * n ())) • f (fun _ => n () + p.2) := by
    intro n
    rw [toEnd_sum_monomials_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 2
  constructor
  · intro h N
    rw [← key fun _ => N, h]
    rfl
  · intro h
    funext n
    rw [key n]
    exact h (n ())

/-- The coloured Jones function of the unknot, up to the constant `v - v⁻¹`: for a unit `v` and
`q = v ^ 2` the function `f n = v ^ n - v ^ (-n)` satisfies the first order recursion
`v * (q ^ n - 1) * f (n + 1) = (q ^ (n + 1) - 1) * f n`. -/
theorem unknot_recursion (v : Rˣ) :
    (v : R) • ((Q ((v : R) ^ 2) () - 1) * E ((v : R) ^ 2) ()) -
        (((v : R) ^ 2) • Q ((v : R) ^ 2) () - 1) ∈
      recursionIdeal ((v : R) ^ 2)
        (fun n : Unit → ℕ => (v : R) ^ n () - ((v⁻¹ : Rˣ) : R) ^ n ()) := by
  rw [mem_recursionIdeal]
  funext n
  simp only [map_sub, map_mul, map_one, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.mul_apply, Module.End.one_apply, Pi.sub_apply, Pi.smul_apply, toEnd_E_apply,
    toEnd_Q_apply, Pi.add_apply, Pi.single_eq_same, smul_eq_mul, Pi.zero_apply]
  have hvw : (v : R) * ((v⁻¹ : Rˣ) : R) = 1 := Units.mul_inv v
  generalize ((v⁻¹ : Rˣ) : R) = w at hvw ⊢
  generalize (v : R) = x at hvw ⊢
  have h1 : x ^ (n ()) * w ^ (n ()) = 1 := by rw [← mul_pow, hvw, one_pow]
  linear_combination (-(x ^ n ()) ^ 2 * w ^ n () + w ^ n ()) * hvw +
    (x ^ 2 * x ^ n () - x ^ n ()) * h1

/-- The function supported at `0` with value `c` there is killed by the shift `E` and by
`Q - 1`. -/
theorem E_mem_delta_and_Q_sub_one_mem_delta {N : Type*} [AddCommGroup N] [Module R N] (c : N) :
    E q () ∈ recursionIdeal q (fun n : Unit → ℕ => if n () = 0 then c else 0) ∧
      Q q () - 1 ∈ recursionIdeal q (fun n : Unit → ℕ => if n () = 0 then c else 0) := by
  constructor
  · rw [mem_recursionIdeal_iff_forall]
    intro n
    rw [toEnd_E_apply]
    simp
  · rw [mem_recursionIdeal_iff_forall]
    intro n
    rw [map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply, toEnd_Q_apply]
    by_cases hn : n () = 0
    · simp [hn]
    · simp [hn]

/-- The recursion ideal of the zero function is the whole algebra. -/
theorem recursionIdeal_zero : recursionIdeal q (0 : (ι → ℕ) → M) = ⊤ := by
  rw [eq_top_iff]
  intro P _
  rw [mem_recursionIdeal, map_zero]

/-- The recursion ideal is the whole algebra only for the zero function. -/
theorem recursionIdeal_eq_top_iff (f : (ι → ℕ) → M) : recursionIdeal q f = ⊤ ↔ f = 0 := by
  constructor
  · intro h
    have h1 : (1 : QWeylAlgebra R q ι) ∈ recursionIdeal q f := by
      rw [h]
      exact Submodule.mem_top
    rw [mem_recursionIdeal, map_one] at h1
    exact h1
  · rintro rfl
    exact recursionIdeal_zero q

/-- The recursion ideal of `f` is Mathlib's torsion ideal of `f`, for the module structure on the
discrete functions that the action gives. -/
theorem recursionIdeal_eq_torsionOf (f : (ι → ℕ) → M) :
    letI := Module.compHom ((ι → ℕ) → M) (toEnd M q : QWeylAlgebra R q ι →ₐ[R] _).toRingHom
    recursionIdeal q f = Ideal.torsionOf (QWeylAlgebra R q ι) ((ι → ℕ) → M) f :=
  rfl

/-- The recursion ideal is a left ideal: an operator applied after a recursion of `f` is again a
recursion of `f`. -/
theorem mul_mem_recursionIdeal (f : (ι → ℕ) → M) (P P' : QWeylAlgebra R q ι)
    (hP : P ∈ recursionIdeal q f) : P' * P ∈ recursionIdeal q f :=
  (recursionIdeal q f).mul_mem_left P' hP

/-- The recursion ideal does not change when the values are pushed along an injective linear
map. -/
theorem recursionIdeal_comp_injective {M' : Type*} [AddCommMonoid M'] [Module R M']
    (ψ : M →ₗ[R] M') (hψ : Function.Injective ψ) (f : (ι → ℕ) → M) :
    recursionIdeal q (fun n => ψ (f n)) = recursionIdeal q f :=
  recursionIdeal_comp_of_injective ψ hψ f

/-- A function without any recursion: over a domain in which the powers of `q` are pairwise
distinct, the recursion ideal of the indicator function of the powers of two is zero. -/
theorem recursionIdeal_indicator_pow_two_eq_bot [IsDomain R]
    (hq : Function.Injective fun n : ℕ => q ^ n) :
    recursionIdeal q
      (Set.indicator {n : Unit → ℕ | ∃ k : ℕ, n () = 2 ^ k} fun _ => (1 : R)) = ⊥ :=
  recursionIdeal_indicator_pow_two hq

end RecursionIdeal

section Integers

/-- Over `ℤ` with `q = 2` the constant function `1` satisfies the recursion `E - 1`. -/
theorem E_sub_one_mem_const_one :
    E (2 : ℤ) () - 1 ∈ recursionIdeal (2 : ℤ) (fun _ : Unit → ℕ => (1 : ℤ)) :=
  E_sub_one_mem_const 2 () 1

/-- Over `ℤ` with `q = 2` the operator `Q - 1` does not kill the constant function `1`: its
value at `1` is `2 - 1`. -/
theorem Q_sub_one_not_mem_const_one :
    Q (2 : ℤ) () - 1 ∉ recursionIdeal (2 : ℤ) (fun _ : Unit → ℕ => (1 : ℤ)) := by
  rw [mem_recursionIdeal_iff_forall]
  intro h
  have h1 := h (fun _ => 1)
  rw [map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply, toEnd_Q_apply] at h1
  norm_num at h1

/-- The recursion ideal is not a right ideal: over `ℤ` with `q = 2` the operator `E - 1` kills
the constant function `1`, but `(E - 1) * Q` does not. -/
theorem mul_right_not_mem_recursionIdeal :
    (E (2 : ℤ) () - 1) * Q (2 : ℤ) () ∉ recursionIdeal (2 : ℤ) (fun _ : Unit → ℕ => (1 : ℤ)) := by
  rw [mem_recursionIdeal_iff_forall]
  intro h
  have h1 := h (fun _ => 0)
  rw [map_mul, Module.End.mul_apply, map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply,
    toEnd_E_apply, toEnd_Q_apply, Module.End.one_apply, toEnd_Q_apply] at h1
  norm_num at h1

/-- Over `ℤ` with `q = 2` the sums `1 + 2 + ⋯ + 2 ^ (n - 1)` are not constant: `E - 1` is not
in their recursion ideal. -/
theorem E_sub_one_not_mem_qInteger :
    E (2 : ℤ) () - 1 ∉
      recursionIdeal (2 : ℤ) (fun n : Unit → ℕ => ∑ k ∈ Finset.range (n ()), (2 : ℤ) ^ k) := by
  rw [mem_recursionIdeal_iff_forall]
  intro h
  have h1 := h (fun _ => 0)
  rw [map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply, toEnd_E_apply] at h1
  norm_num at h1

/-- The recursion ideal of a nonzero constant function over `ℤ` is neither zero nor the whole
algebra. -/
theorem recursionIdeal_const_one_ne :
    recursionIdeal (2 : ℤ) (fun _ : Unit → ℕ => (1 : ℤ)) ≠ ⊥ ∧
      recursionIdeal (2 : ℤ) (fun _ : Unit → ℕ => (1 : ℤ)) ≠ ⊤ := by
  constructor
  · intro h
    have h1 := E_sub_one_mem_const_one
    rw [h, Submodule.mem_bot] at h1
    have h2 := congrArg (fun P => toEnd ℤ (2 : ℤ) P (fun n : Unit → ℕ => (n () : ℤ)) 0) h1
    simp only [map_sub, map_one, map_zero, LinearMap.sub_apply, LinearMap.zero_apply,
      Pi.sub_apply, Pi.zero_apply, toEnd_E_apply, Module.End.one_apply] at h2
    norm_num at h2
  · intro h
    have h1 := (recursionIdeal_eq_top_iff (2 : ℤ) (fun _ : Unit → ℕ => (1 : ℤ))).1 h
    have h2 := congrFun h1 0
    norm_num at h2

/-- Over `ℤ` with `q = 2` the indicator function of the powers of two has no recursion. -/
theorem recursionIdeal_indicator_pow_two_int :
    recursionIdeal (2 : ℤ)
      (Set.indicator {n : Unit → ℕ | ∃ k : ℕ, n () = 2 ^ k} fun _ => (1 : ℤ)) = ⊥ :=
  recursionIdeal_indicator_pow_two (pow_right_injective₀ (by norm_num) (by norm_num))

end Integers

section Determination

variable {R : Type*} [CommRing R] (q : R)

/-- The cyclic module generated by `f` is the quotient by the recursion ideal: there is a linear
isomorphism of `A_r / I_f` with the space `A_r • f` of the functions `P • f` that sends the
class of `P` to `P • f`. -/
theorem exists_quotient_recursionIdeal_linearEquiv {ι : Type*} [DecidableEq ι] {N : Type*}
    [AddCommGroup N] [Module R N] (f : (ι → ℕ) → N) :
    ∃ Φ : (QWeylAlgebra R q ι ⧸ (recursionIdeal q f).restrictScalars R) ≃ₗ[R]
        ↥(LinearMap.range ((LinearMap.applyₗ f).comp (toEnd N q).toLinearMap)),
      ∀ P : QWeylAlgebra R q ι, (Φ (Submodule.Quotient.mk P) : (ι → ℕ) → N) = toEnd N q P f :=
  ⟨(Submodule.quotEquivOfEq _ _ (ker_evalAt f).symm).trans (evalAt q f).quotKerEquivRange,
    fun _ => rfl⟩

/-- In one variable a recursion relation with leading coefficient one determines a function by
finitely many of its values: if the operator `E ^ d - ∑ j < d, p_j(Q) E ^ j`, with polynomials
`p_j`, kills `f` and `g`, and `f` and `g` agree at `0, …, d - 1`, then `f = g`. -/
theorem eq_of_monic_recursion {N : Type*} [AddCommGroup N] [Module R N] (d : ℕ)
    (p : Fin d → Polynomial R) (f g : (Unit → ℕ) → N)
    (hf : E q () ^ d - ∑ j : Fin d, Polynomial.aeval (Q q ()) (p j) * E q () ^ (j : ℕ) ∈
      recursionIdeal q f)
    (hg : E q () ^ d - ∑ j : Fin d, Polynomial.aeval (Q q ()) (p j) * E q () ^ (j : ℕ) ∈
      recursionIdeal q g)
    (h : ∀ n : Unit → ℕ, n () < d → f n = g n) : f = g := by
  have key : ∀ u : (Unit → ℕ) → N,
      E q () ^ d - ∑ j : Fin d, Polynomial.aeval (Q q ()) (p j) * E q () ^ (j : ℕ) ∈
        recursionIdeal q u → ∀ n : Unit → ℕ,
          u (n + Pi.single () d) =
            ∑ j : Fin d, (p j).eval (q ^ n ()) • u (n + Pi.single () (j : ℕ)) := by
    intro u hu n
    rw [mem_recursionIdeal] at hu
    have h1 := congrFun hu n
    simp only [map_sub, map_sum, map_mul, LinearMap.sub_apply, LinearMap.sum_apply,
      Module.End.mul_apply, Pi.sub_apply, Finset.sum_apply, toEnd_aeval_Q_apply,
      toEnd_E_pow_apply, Pi.zero_apply] at h1
    exact sub_eq_zero.1 h1
  have hind : ∀ k : ℕ, ∀ n : Unit → ℕ, n () = k → f n = g n := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro n hn
      by_cases hk : k < d
      · exact h n (hn ▸ hk)
      · have hn' : n = (fun _ => k - d) + Pi.single () d := by
          funext x
          cases x
          simp only [Pi.add_apply, Pi.single_eq_same]
          have hn2 : n PUnit.unit = k := hn
          omega
        rw [hn', key f hf, key g hg]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ih (k - d + j) (by have := j.2; omega) _ (by simp)]
  funext n
  exact hind (n ()) n rfl

/-- In two variables one recursion relation does not determine a function by finitely many of
its values: the operator `E₀ - 1` is not zero and kills every function that does not depend on
the first variable, and for every finite set of points two different such functions agree on
it. -/
theorem exists_ne_of_one_recursion [Nontrivial R] :
    E q (0 : Fin 2) - 1 ≠ 0 ∧ ∀ F : Finset (Fin 2 → ℕ), ∃ f g : (Fin 2 → ℕ) → R,
      E q 0 - 1 ∈ recursionIdeal q f ∧ E q 0 - 1 ∈ recursionIdeal q g ∧
        (∀ n ∈ F, f n = g n) ∧ f ≠ g := by
  refine ⟨fun h0 => ?_, fun F => ?_⟩
  · have h1 := congrFun (congrArg (fun P => toEnd R q P (fun n : Fin 2 → ℕ =>
      if n 0 = 0 then (1 : R) else 0)) h0) 0
    simp [toEnd_E_apply] at h1
  · have hmem : ∀ c : ℕ → R,
        E q (0 : Fin 2) - 1 ∈ recursionIdeal q (fun n : Fin 2 → ℕ => c (n 1)) := by
      intro c
      rw [mem_recursionIdeal]
      funext n
      simp [toEnd_E_apply]
    refine ⟨fun _ => 0, fun n => if n 1 = F.sup (fun n => n 1) + 1 then 1 else 0,
      hmem fun _ => 0, hmem fun k => if k = F.sup (fun n => n 1) + 1 then 1 else 0,
      fun n hn => ?_, fun hfg => ?_⟩
    · have hle : n 1 ≤ F.sup (fun n => n 1) := Finset.le_sup (f := fun n : Fin 2 → ℕ => n 1) hn
      have hne : n 1 ≠ F.sup (fun n => n 1) + 1 := by omega
      simp [hne]
    · have h1 := congrFun hfg (fun _ => F.sup (fun n => n 1) + 1)
      simp at h1

end Determination

section Torus

variable {R : Type*} [CommRing R]

/-- Link with the quantum torus and its recurrence ideals: for a unit `t` the `q`-Weyl algebra
of one variable with `q = t ^ 2` maps to the quantum torus `R⟨M^±1, L^±1⟩/(LM = t²ML)` by
`Q ↦ M`, `E ↦ L`; acting with the image of `P` on a function on `ℤ` and restricting to `ℕ` is
acting with `P` on the restriction, so an operator whose image lies in the recurrence ideal of
`f` lies in the recursion ideal of the restriction of `f`. -/
theorem exists_algHom_quantumTorus (t : Rˣ) :
    ∃ φ : QWeylAlgebra R ((t : R) ^ 2) Unit →ₐ[R] Skein.QuantumTorus R t Skein.detForm,
      φ (Q ((t : R) ^ 2) ()) = Skein.QuantumTorus.e t Skein.detForm (0, 1) ∧
      φ (E ((t : R) ^ 2) ()) = Skein.QuantumTorus.e t Skein.detForm (1, 0) ∧
      (∀ (P : QWeylAlgebra R ((t : R) ^ 2) Unit) (f : ℤ → R) (n : Unit → ℕ),
        torusAction t (φ P) f (n ()) = toEnd R ((t : R) ^ 2) P (fun k => f (k ())) n) ∧
      ∀ (P : QWeylAlgebra R ((t : R) ^ 2) Unit) (f : ℤ → R), φ P ∈ recurrenceIdeal t f →
        P ∈ recursionIdeal ((t : R) ^ 2) (fun k : Unit → ℕ => f (k ())) := by
  have hEQ : Skein.QuantumTorus.e t Skein.detForm (1, 0) *
      Skein.QuantumTorus.e t Skein.detForm (0, 1) =
        (t : R) ^ 2 • (Skein.QuantumTorus.e t Skein.detForm (0, 1) *
          Skein.QuantumTorus.e t Skein.detForm (1, 0)) := by
    rw [Skein.QuantumTorus.e_mul_e, Skein.QuantumTorus.e_mul_e, smul_smul]
    have h1 : Skein.detForm (1, 0) (0, 1) = 1 := by simp [Skein.detForm]
    have h2 : Skein.detForm (0, 1) (1, 0) = -1 := by simp [Skein.detForm]
    rw [h1, h2, zpow_one, zpow_neg_one, pow_two, mul_assoc, Units.mul_inv, mul_one]
    rfl
  set φ := lift (Sum.elim (fun _ : Unit => Skein.QuantumTorus.e t Skein.detForm (0, 1))
    (fun _ : Unit => Skein.QuantumTorus.e t Skein.detForm (1, 0)))
    (lift_eq_of_rel _ _ (fun _ => hEQ) (fun i j hij => absurd rfl hij) (fun _ _ => rfl)
      (fun _ _ => rfl)) with hφ
  have hQ : φ (Q ((t : R) ^ 2) ()) = Skein.QuantumTorus.e t Skein.detForm (0, 1) := by
    rw [hφ, lift_Q]
    rfl
  have hE : φ (E ((t : R) ^ 2) ()) = Skein.QuantumTorus.e t Skein.detForm (1, 0) := by
    rw [hφ, lift_E]
    rfl
  have key : ∀ (P : QWeylAlgebra R ((t : R) ^ 2) Unit) (f : ℤ → R) (n : Unit → ℕ),
      torusAction t (φ P) f (n ()) = toEnd R ((t : R) ^ 2) P (fun k => f (k ())) n := by
    intro P
    induction P using QWeylAlgebra.induction with
    | h_alg r =>
      intro f n
      simp [Algebra.algebraMap_eq_smul_one]
    | hQ i =>
      intro f n
      rw [hQ, toEnd_Q_apply, torusAction, Skein.QuantumTorus.lift_e]
      simp only [shiftScale, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, add_zero, mul_one]
      have h2 : ((t ^ (2 * (n () : ℤ)) : Rˣ) : R) = ((t : R) ^ 2) ^ n () := by
        rw [← pow_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
        push_cast
        rfl
      rw [← h2]
    | hE i =>
      intro f n
      rw [hE, toEnd_E_apply, torusAction, Skein.QuantumTorus.lift_e]
      simp [shiftScale]
    | h_add x y hx hy =>
      intro f n
      simp [hx, hy]
    | h_mul x y hx hy =>
      intro f n
      have hfun : (fun k : Unit → ℕ => torusAction t (φ y) f (k ())) =
          toEnd R ((t : R) ^ 2) y (fun k => f (k ())) := funext fun k => hy f k
      rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hx, hfun]
  refine ⟨φ, hQ, hE, key, fun P f hP => ?_⟩
  rw [mem_recursionIdeal]
  funext n
  rw [← key]
  have h : torusAction t (φ P) f = 0 := hP
  rw [h]
  rfl

end Torus

end QHolonomic.RecursionIdealTest
