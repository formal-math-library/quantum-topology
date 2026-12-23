/-
Tests for the quasi-R-matrix of two objects of `Rep_q(G)`.
-/
import Canon.QuantumGroup.LusztigRepQuasiR
import Canon.Lemmas.QuantumGroup.LusztigRep.VectorBraid
import Canon.Lemmas.QuantumGroup.LusztigRep.VectorBraidElt
import Canon.Lemmas.QuantumGroup.LusztigRep.Sl3VectorBraid
import Canon.Lemmas.QuantumGroup.LusztigRep.Sl3DualQuasiR
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.Lemmas.QuantumGroup.LusztigRep.WeylBasis
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorSl2
import Mathlib.Tactic.Module
import Canon.QuantumGroup.LusztigRepBraiding.Sanity

/-!
# Tests for the quasi-R-matrix `Θ` on `V ⊗ W`

## The coefficients

* `curlyQFactorial_zero`, `curlyQFactorial_succ`, `curlyQFactorial_one`, `curlyQFactorial_two`:
  the products `{n}_v`; `curlyQFactorial_eq_mul_qFactorial`: `{n}_v = (v - v⁻¹)^n [n]_v!`;
  `curlyQFactorial_one_unit`: they vanish at `v = 1` for `n ≥ 1`.
* `quasiR_coeff_zero`, `quasiR_coeff_one`, `quasiR_coeff_two`: the coefficients of the terms
  `n = 0, 1, 2` of the factor of a root are `1`, `-(v - v⁻¹)`, `v⁻¹ (v - v⁻¹) (v² - v⁻²)`.
* `quasiRFormula_nil`, `quasiRFormula_singleton`: the product formula along the empty word and
  along a word of one letter.

## Values of `Θ`

* `LusztigRep.quasiR_of_not_isLongestWord`: the value `0` off the reduced words of the longest
  element.
* `LusztigRep.quasiR_singleton_apply_tmul`: in rank one,
  `Θ (v ⊗ w) = ∑_n (-1)^n q_d^(-n(n-1)/2) {n} F^(n) v ⊗ E^(n) w`.
* On the Weyl modules of a group of rank one (`SL₂`, `PGL₂`, `GL₂`):
  `LusztigRep.quasiR_weyl_tmul_single_zero` and `LusztigRep.quasiR_weyl_single_last_tmul`
  (`Θ` fixes `v ⊗ e_0` and `e_n ⊗ w`), `LusztigRep.quasiR_weyl_single_zero_tmul_single_one`
  (the first correction, `-(q_d - q_d⁻¹) [m + 1] e_1 ⊗ e_0`),
  `LusztigRep.quasiR_weyl_two_single_zero_tmul_single_two` (the term `n = 2`).
* `LusztigRep.quasiR_sl2Vector`: the four values on the tensor square of the vector
  representation of `SL₂`; `LusztigRep.quasiR_sl2Vector_eq_one_iff`: there `Θ` is the identity
  only for `q = q⁻¹`.
* `LusztigRep.quasiR_sl3Vector`: in rank two, on the tensor square of the vector
  representation of `SL₃`, along both reduced words `0, 1, 0` and `1, 0, 1` of the longest
  element: `Θ (e_a ⊗ e_b) = e_a ⊗ e_b - (q - q⁻¹) e_b ⊗ e_a` for `a < b`, and
  `Θ (e_a ⊗ e_b) = e_a ⊗ e_b` otherwise.  The root vectors of the non-simple root are
  `T₀(F₁) = E₂₀`, `T₀(E₁) = E₀₂`, and the last root vectors are `T₀ T₁(F₀) = F₁`,
  `T₀ T₁(E₀) = E₁`.
* `LusztigRep.quasiR_sl3Vector_dual`: in rank two, on the tensor product of the vector
  representation of `SL₃` and its dual, along both reduced words: here the scalars of the root
  vectors do not cancel, and they tell the operators `T''_{i,1}` from `T''_{i,-1}`.

## Properties

* `LusztigRep.comul_E_comp_quasiR_sl2Vector`, `LusztigRep.comul_F_comp_quasiR_sl2Vector`: the
  defining property `Δ(u) Θ = Θ Δbar(u)` for Lusztig's coproduct, at `u = E` and `u = F`.
* `LusztigRep.comul_comp_smul_quasiR_comm_sl2Vector`: `q^(-(x, y)) Θ` after the exchange of the
  factors commutes with `E` and `F` for Lusztig's coproduct, so it braids that tensor product.
* `LusztigRep.vectorBraid_comm_quasiR_sl2Vector`,
  `LusztigRep.isBraidingAt_comm_quasiR_sl2Vector`: the relation
  `R (v ⊗ w) = q^(-(x, y)) Θ (v ⊗ w)` with the braiding, on the tensor square of the vector
  representation of `SL₂`; for the tensor product of `Rep_q(G)`, which is that of the coproduct
  opposite to Lusztig's, `R` is the inverse of the braiding after the exchange of the factors.
  `LusztigRep.inverse_vectorBraid_comm_eq_smul_quasiR_sl2Vector`: this inverse sends `v ⊗ w` to
  `q^(-(x, y)) Θ (v ⊗ w)`.

## The order of the factors and the root vectors

* `LusztigRep.quasiRFormula_sl2Vector_pair`: the product formula along the word `0, 0` on the
  tensor square of the vector representation of `SL₂` is `(1 - (q - q⁻¹) E ⊗ F) ∘ Θ`: the
  factor of the second letter is made with the braid operator, which carries `F ⊗ E` to
  `E ⊗ F`, and is applied after the factor `Θ` of the first letter.

The word `0, 0` is not reduced, and there the test is one of the product formula
`quasiRFormula` of the definition.  The objects of `Rep_q(G)` at hand with non-zero `E_i`,
`F_i` are the Weyl modules of the groups of rank one and the vector representation of `SL₃` with
its dual;
all their parameters `q ^ d i` are `q`.
-/

namespace QuantumGroup

universe u

open TensorProduct

section Coefficient

variable {k : Type*} [CommRing k] (v : kˣ)

/-- `{0}_v = 1`: the empty product. -/
theorem curlyQFactorial_zero : curlyQFactorial v 0 = 1 :=
  Finset.prod_range_zero _

/-- `{n + 1}_v = {n}_v (v^(n+1) - v^(-(n+1)))`. -/
theorem curlyQFactorial_succ (n : ℕ) :
    curlyQFactorial v (n + 1) =
      curlyQFactorial v n * (((v ^ (n + 1) : kˣ) : k) - (((v ^ (n + 1))⁻¹ : kˣ) : k)) :=
  Finset.prod_range_succ _ n

/-- `{1}_v = v - v⁻¹`. -/
theorem curlyQFactorial_one : curlyQFactorial v 1 = (v : k) - ((v⁻¹ : kˣ) : k) := by
  rw [curlyQFactorial_succ, curlyQFactorial_zero, one_mul, zero_add, pow_one]

/-- `{2}_v = (v - v⁻¹) (v² - v⁻²)`. -/
theorem curlyQFactorial_two :
    curlyQFactorial v 2 =
      ((v : k) - ((v⁻¹ : kˣ) : k)) * (((v ^ 2 : kˣ) : k) - (((v ^ 2)⁻¹ : kˣ) : k)) := by
  rw [curlyQFactorial_succ, curlyQFactorial_one]

/-- The product `{n}_v` is `(v - v⁻¹)^n` times the quantum factorial `[n]_v!`: no division is
needed to form it. -/
theorem curlyQFactorial_eq_mul_qFactorial (n : ℕ) :
    curlyQFactorial v n = ((v : k) - ((v⁻¹ : kˣ) : k)) ^ n * qFactorial v n := by
  induction n with
  | zero => rw [curlyQFactorial_zero, pow_zero, qFactorial_zero, mul_one]
  | succ n ih =>
    rw [curlyQFactorial_succ, ih, qFactorial_succ]
    have h := sub_inv_mul_qInt v ((n : ℤ) + 1)
    have h1 : ((v ^ ((n : ℤ) + 1) : kˣ) : k) = ((v ^ (n + 1) : kˣ) : k) := by
      rw [← zpow_natCast]; push_cast; rfl
    have h2 : ((v ^ (-((n : ℤ) + 1)) : kˣ) : k) = (((v ^ (n + 1))⁻¹ : kˣ) : k) := by
      rw [zpow_neg, ← zpow_natCast]; push_cast; rfl
    rw [h1, h2] at h
    rw [← h]
    ring

/-- The coefficient of the term `n = 0` of the factor of a root is `1`. -/
theorem quasiR_coeff_zero :
    (-1 : k) ^ 0 * ((v ^ (-((0 : ℕ).choose 2 : ℤ)) : kˣ) : k) * curlyQFactorial v 0 = 1 := by
  simp [curlyQFactorial_zero]

/-- The coefficient of the term `n = 1` of the factor of a root is `-(v - v⁻¹)`. -/
theorem quasiR_coeff_one :
    (-1 : k) ^ 1 * ((v ^ (-((1 : ℕ).choose 2 : ℤ)) : kˣ) : k) * curlyQFactorial v 1 =
      -((v : k) - ((v⁻¹ : kˣ) : k)) := by
  simp [curlyQFactorial_one]

/-- The coefficient of the term `n = 2` of the factor of a root is
`v⁻¹ (v - v⁻¹) (v² - v⁻²)`. -/
theorem quasiR_coeff_two :
    (-1 : k) ^ 2 * ((v ^ (-((2 : ℕ).choose 2 : ℤ)) : kˣ) : k) * curlyQFactorial v 2 =
      ((v⁻¹ : kˣ) : k) *
        (((v : k) - ((v⁻¹ : kˣ) : k)) * (((v ^ 2 : kˣ) : k) - (((v ^ 2)⁻¹ : kˣ) : k))) := by
  simp [curlyQFactorial_two]

/-- At `v = 1` the products `{n}_v` with `n ≥ 1` vanish. -/
theorem curlyQFactorial_one_unit (n : ℕ) : curlyQFactorial (1 : kˣ) (n + 1) = 0 := by
  rw [curlyQFactorial_eq_mul_qFactorial]
  simp

end Coefficient

section Formula

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable {I : Type*} (v : I → kˣ) (e f : I → ℕ → A) (P : (I → ℤ) → A) (e' f' : I → ℕ → B)
  (P' : (I → ℤ) → B)

/-- Along the empty word the product formula is the empty product `1`. -/
theorem quasiRFormula_nil : quasiRFormula v e f P e' f' P' [] = 1 :=
  rfl

/-- Along a word of one letter `i` the product formula is the factor of the simple root `α_i`,
`∑_n (-1)^n v_i^(-n(n-1)/2) {n}_{v_i} • F_i^(n) ⊗ E_i^(n)`, with the divided powers of the
generators themselves: no braid element is applied. -/
theorem quasiRFormula_singleton (i : I) :
    quasiRFormula v e f P e' f' P' [i] =
      ∑ᶠ n : ℕ, ((-1) ^ n * ((v i ^ (-(n.choose 2 : ℤ)) : kˣ) : k) * curlyQFactorial (v i) n) •
        (f i n ⊗ₜ[k] e' i n) := by
  simp [quasiRFormula, braidConj]

end Formula

namespace LusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (V W : LusztigRep G k q)

/-- For a list that is not a reduced word of the longest element of the Weyl group the value is
`0`. -/
theorem quasiR_of_not_isLongestWord {w : List I} (h : ¬ G.cartan.IsLongestWord w) :
    quasiR V W w = 0 :=
  if_neg h

/-- In rank one there is one positive root, and on a finitely generated object `V` the
quasi-R-matrix is `Θ (v ⊗ w) = ∑_n (-1)^n q_d^(-n(n-1)/2) {n} • F^(n) v ⊗ E^(n) w` with
`q_d = q ^ d`. -/
theorem quasiR_singleton_apply_tmul [Unique I] [Module.Finite k V.V] (v : V.V) (w : W.V) :
    quasiR V W [default] (v ⊗ₜ[k] w) =
      ∑ᶠ n : ℕ, ((-1) ^ n * (((q ^ G.cartan.d default) ^ (-(n.choose 2 : ℤ)) : kˣ) : k) *
          curlyQFactorial (q ^ G.cartan.d default) n) •
        (V.ρ (RestrictedUq.F G.latticeDatum k q default n) v ⊗ₜ[k]
          W.ρ (RestrictedUq.E G.latticeDatum k q default n) w) := by
  rw [quasiR, if_pos (CartanDatum.isLongestWord_singleton G.cartan default),
    quasiRFormula_singleton]
  exact endTensorEnd_finsum_smul_tmul_apply _ _ _ (V.finite_rho_F default) v w

section Weyl

variable [Unique I] (G) (k) (q) (lam lam' : Λ)

/-- **Highest weight vectors in the second factor.**  On a tensor `v ⊗ e_0`, where `e_0` is
the highest weight vector of a Weyl module of rank one, `Θ` is the identity: the terms with
`n ≥ 1` apply `E^(n)` to `e_0`. -/
theorem quasiR_weyl_tmul_single_zero (n m : ℕ) (hn : G.coroot default lam = (n : ℤ))
    (hm : G.coroot default lam' = (m : ℤ)) (v : Fin (n + 1) → k) :
    quasiR (weyl G k q lam n hn) (weyl G k q lam' m hm) [default]
        (v ⊗ₜ[k] (Pi.single 0 1 : Fin (m + 1) → k)) =
      v ⊗ₜ[k] (Pi.single 0 1 : Fin (m + 1) → k) := by
  have : Module.Finite k (weyl G k q lam n hn).V :=
    inferInstanceAs (Module.Finite k (Fin (n + 1) → k))
  rw [quasiR_singleton_apply_tmul, WeightData.finsum_nat_eq_sum_range _ 1 fun r hr => by
    rw [weyl_E_single_eq_zero G k q lam' m hm default r 0 (by rw [Fin.val_zero]; omega),
      TensorProduct.tmul_zero, smul_zero], Finset.sum_range_one]
  simp [RestrictedUq.E_zero, RestrictedUq.F_zero, curlyQFactorial_zero]

/-- **Lowest weight vectors in the first factor.**  On a tensor `e_n ⊗ w`, where `e_n` is the
lowest weight vector of a Weyl module of rank one, `Θ` is the identity: the terms with `n ≥ 1`
apply `F^(n)` to it. -/
theorem quasiR_weyl_single_last_tmul (n m : ℕ) (hn : G.coroot default lam = (n : ℤ))
    (hm : G.coroot default lam' = (m : ℤ)) (w : Fin (m + 1) → k) :
    quasiR (weyl G k q lam n hn) (weyl G k q lam' m hm) [default]
        ((Pi.single (Fin.last n) 1 : Fin (n + 1) → k) ⊗ₜ[k] w) =
      (Pi.single (Fin.last n) 1 : Fin (n + 1) → k) ⊗ₜ[k] w := by
  have : Module.Finite k (weyl G k q lam n hn).V :=
    inferInstanceAs (Module.Finite k (Fin (n + 1) → k))
  rw [quasiR_singleton_apply_tmul, WeightData.finsum_nat_eq_sum_range _ 1 fun r hr => by
    rw [weyl_F_single_eq_zero G k q lam n hn default r (Fin.last n)
      (by rw [Fin.val_last]; omega), TensorProduct.zero_tmul, smul_zero], Finset.sum_range_one]
  simp [RestrictedUq.E_zero, RestrictedUq.F_zero, curlyQFactorial_zero]

/-- **The first value with a correction.**  For the Weyl modules of rank one with highest
weights `n + 1` and `m + 1` on the coroot,
`Θ (e_0 ⊗ e_1) = e_0 ⊗ e_1 - (q_d - q_d⁻¹) [m + 1] • e_1 ⊗ e_0`, where `q_d = q ^ d`: the term
`n = 1` of the sum is `-(q_d - q_d⁻¹) F e_0 ⊗ E e_1`, and `F e_0 = e_1`,
`E e_1 = [m + 1] e_0`. -/
theorem quasiR_weyl_single_zero_tmul_single_one (n m : ℕ)
    (hn : G.coroot default lam = ((n + 1 : ℕ) : ℤ))
    (hm : G.coroot default lam' = ((m + 1 : ℕ) : ℤ)) :
    quasiR (weyl G k q lam (n + 1) hn) (weyl G k q lam' (m + 1) hm) [default]
        ((Pi.single 0 1 : Fin (n + 2) → k) ⊗ₜ[k] (Pi.single 1 1 : Fin (m + 2) → k)) =
      (Pi.single 0 1 : Fin (n + 2) → k) ⊗ₜ[k] (Pi.single 1 1 : Fin (m + 2) → k) -
        ((((q ^ G.cartan.d default : kˣ) : k) - (((q ^ G.cartan.d default)⁻¹ : kˣ) : k)) *
            qInt (q ^ G.cartan.d default) ((m + 1 : ℕ) : ℤ)) •
          ((Pi.single 1 1 : Fin (n + 2) → k) ⊗ₜ[k] (Pi.single 0 1 : Fin (m + 2) → k)) := by
  have : Module.Finite k (weyl G k q lam (n + 1) hn).V :=
    inferInstanceAs (Module.Finite k (Fin (n + 2) → k))
  rw [quasiR_singleton_apply_tmul, WeightData.finsum_nat_eq_sum_range _ 2 fun r hr => by
    rw [weyl_E_single_eq_zero G k q lam' (m + 1) hm default r 1 (by rw [Fin.val_one]; omega),
      TensorProduct.tmul_zero, smul_zero], Finset.sum_range_succ, Finset.sum_range_one,
    weyl_F_single G k q lam (n + 1) hn default 1 1 0 rfl,
    weyl_E_single G k q lam' (m + 1) hm default 1 0 1 rfl, quasiR_coeff_zero, quasiR_coeff_one]
  simp only [RestrictedUq.E_zero, RestrictedUq.F_zero, map_one, Module.End.one_apply, one_smul,
    Fin.val_one, Fin.val_zero, qBinomial_self, Nat.sub_zero, qBinomial_one_right,
    TensorProduct.tmul_smul, smul_smul, neg_mul, neg_smul]
  rw [← sub_eq_add_neg]

/-- **The value with the term `n = 2`.**  On the tensor square of the Weyl module of rank one
with highest weight `2` on the coroot,
`Θ (e_0 ⊗ e_2) = e_0 ⊗ e_2 - (q_d - q_d⁻¹) • e_1 ⊗ e_1 +
  q_d⁻¹ (q_d - q_d⁻¹) (q_d² - q_d⁻²) • e_2 ⊗ e_0`: the coefficient of the term `n = 2` is
`(-1)² q_d^(-1) {2}`. -/
theorem quasiR_weyl_two_single_zero_tmul_single_two
    (hn : G.coroot default lam = ((2 : ℕ) : ℤ)) :
    quasiR (weyl G k q lam 2 hn) (weyl G k q lam 2 hn) [default]
        ((Pi.single 0 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single 2 1 : Fin 3 → k)) =
      (Pi.single 0 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single 2 1 : Fin 3 → k) -
        (((q ^ G.cartan.d default : kˣ) : k) - (((q ^ G.cartan.d default)⁻¹ : kˣ) : k)) •
          ((Pi.single 1 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 3 → k)) +
        ((((q ^ G.cartan.d default)⁻¹ : kˣ) : k) *
            ((((q ^ G.cartan.d default : kˣ) : k) - (((q ^ G.cartan.d default)⁻¹ : kˣ) : k)) *
              ((((q ^ G.cartan.d default) ^ 2 : kˣ) : k) -
                ((((q ^ G.cartan.d default) ^ 2)⁻¹ : kˣ) : k)))) •
          ((Pi.single 2 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 3 → k)) := by
  have : Module.Finite k (weyl G k q lam 2 hn).V :=
    inferInstanceAs (Module.Finite k (Fin 3 → k))
  rw [quasiR_singleton_apply_tmul, WeightData.finsum_nat_eq_sum_range _ 3 fun r hr => by
    rw [weyl_E_single_eq_zero G k q lam 2 hn default r 2 (by rw [Fin.val_two]; omega),
      TensorProduct.tmul_zero, smul_zero], Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one,
    weyl_F_single G k q lam 2 hn default 1 1 0 rfl,
    weyl_E_single G k q lam 2 hn default 1 1 2 rfl,
    weyl_F_single G k q lam 2 hn default 2 2 0 rfl,
    weyl_E_single G k q lam 2 hn default 2 0 2 rfl, quasiR_coeff_zero, quasiR_coeff_one,
    quasiR_coeff_two]
  simp only [RestrictedUq.E_zero, RestrictedUq.F_zero, map_one, Module.End.one_apply, one_smul,
    Fin.val_one, Fin.val_zero, Fin.val_two, qBinomial_self, Nat.sub_zero, neg_smul]
  rw [← sub_eq_add_neg]

end Weyl

section Vector

open ReductiveDatum

variable (k) (q)

/-- On the tensor square of the vector representation `V(1)` of `SL₂`, with the basis `e_0` of
degree `1` and `e_1` of degree `-1`, the quasi-R-matrix is `1 - (q - q⁻¹) F ⊗ E`:
`Θ (e_0 ⊗ e_1) = e_0 ⊗ e_1 - (q - q⁻¹) • e_1 ⊗ e_0`, and `Θ` fixes the three other basis
tensors. -/
theorem quasiR_sl2Vector :
    quasiR (sl2Vector k q) (sl2Vector k q) [0]
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k) ∧
    quasiR (sl2Vector k q) (sl2Vector k q) [0]
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      (Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k) -
        ((q : k) - ((q⁻¹ : kˣ) : k)) •
          ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) ∧
    quasiR (sl2Vector k q) (sl2Vector k q) [0]
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k) ∧
    quasiR (sl2Vector k q) (sl2Vector k q) [0]
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k) := by
  refine ⟨quasiR_weyl_tmul_single_zero sl2 k q 1 1 1 1 _ _ _, ?_,
    quasiR_weyl_tmul_single_zero sl2 k q 1 1 1 1 _ _ _,
    quasiR_weyl_single_last_tmul sl2 k q 1 1 1 1 _ _ _⟩
  have h := quasiR_weyl_single_zero_tmul_single_one sl2 k q 1 1 0 0 sl2_coroot_default_one
    sl2_coroot_default_one
  have hd : sl2.cartan.d default = 1 := rfl
  rw [hd, pow_one, show ((0 + 1 : ℕ) : ℤ) = 1 from rfl, qInt_one, mul_one] at h
  exact h

/-- **The relation with the braiding.**  Let `σ` be a square root of `q`.  On the tensor
square of the vector representation of `SL₂`, the quasi-R-matrix, then the exchange of the
factors, then the braiding `LusztigRep.vectorBraid k σ` of `Rep_q(SL₂)` multiply `e_a ⊗ e_b` by
`σ ^ (x y)`, where `x = 1 - 2 a` and `y = 1 - 2 b` are the degrees of `e_a` and `e_b`: with
`R = braiding ∘ exchange` this reads `R (q^(-(x, y)) Θ (v ⊗ w)) = v ⊗ w`, for
`q^((x, y)) = σ ^ (x y)`.  The braiding here is the one of the coproduct
`Δ E = E ⊗ K + 1 ⊗ E` of the tensor product of `Rep_q(G)`, the opposite of Lusztig's coproduct,
for which `q^(-(x, y)) Θ` is `R` itself; so for this tensor product it is the inverse of
`R`. -/
theorem vectorBraid_comm_quasiR_sl2Vector (σ : kˣ) (hσ : σ ^ 2 = q) (a b : Fin 2) :
    vectorBraid k σ ((TensorProduct.comm k (Fin 2 → k) (Fin 2 → k))
        (quasiR (sl2Vector k q) (sl2Vector k q) [0]
          ((Pi.single a 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single b 1 : Fin 2 → k)))) =
      ((σ ^ ((1 - 2 * ((a : ℕ) : ℤ)) * (1 - 2 * ((b : ℕ) : ℤ))) : kˣ) : k) •
        ((Pi.single a 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single b 1 : Fin 2 → k)) := by
  obtain ⟨h00, h01, h10, h11⟩ := quasiR_sl2Vector k q
  revert a b
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rw [h00, TensorProduct.comm_tmul, vectorBraid_zero_zero]
    simp
  · rw [h01, map_sub, map_smul, TensorProduct.comm_tmul, TensorProduct.comm_tmul, map_sub,
      map_smul, vectorBraid_one_zero, vectorBraid_zero_one, hσ, smul_add, smul_smul, smul_smul,
      add_sub_assoc, mul_comm, sub_self, add_zero]
    simp
  · rw [h10, TensorProduct.comm_tmul, vectorBraid_zero_one]
    simp
  · rw [h11, TensorProduct.comm_tmul, vectorBraid_one_one]
    simp

/-- **The relation with the braiding, in the shape `R (v ⊗ w) = t^(-(μ, ν)) Θ (v ⊗ w)`.**  Let
`σ` be a square root of `q`, and let `d` be an inverse of the exchange of the factors followed
by the braiding `LusztigRep.vectorBraid k σ` of `Rep_q(SL₂)`.  Then `d` sends `e_a ⊗ e_b` to
`q^(-(x, y)) Θ (e_a ⊗ e_b)`, where `x = 1 - 2 a` and `y = 1 - 2 b` are the degrees of `e_a` and
`e_b` and `q^((x, y)) = σ ^ (x y)`: the operator `R` of the relation is the inverse of the
exchange followed by the braiding of the tensor product of `Rep_q(G)`, which is built on the
coproduct opposite to Lusztig's. -/
theorem inverse_vectorBraid_comm_eq_smul_quasiR_sl2Vector (σ : kˣ) (hσ : σ ^ 2 = q)
    (d : Module.End k ((Fin 2 → k) ⊗[k] (Fin 2 → k)))
    (hd : ∀ x, d (vectorBraid k σ ((TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)) x)) = x)
    (a b : Fin 2) :
    d ((Pi.single a 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single b 1 : Fin 2 → k)) =
      ((σ ^ (-((1 - 2 * ((a : ℕ) : ℤ)) * (1 - 2 * ((b : ℕ) : ℤ)))) : kˣ) : k) •
        quasiR (sl2Vector k q) (sl2Vector k q) [0]
          ((Pi.single a 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single b 1 : Fin 2 → k)) := by
  have h := congrArg d (vectorBraid_comm_quasiR_sl2Vector k q σ hσ a b)
  rw [hd, map_smul] at h
  rw [h, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
    one_smul]

/-- In the vector representation of `SL₂`, `K e_0 = q e_0` and `K e_1 = q⁻¹ e_1` for the element
`K = K_(α^∨)` of the commutator of `E` and `F`. -/
theorem sl2Vector_K_root_single :
    (sl2Vector k q).ρ (RestrictedUq.K sl2.latticeDatum k q (sl2.latticeDatum.root 0))
        (Pi.single 0 1 : Fin 2 → k) = (q : k) • (Pi.single 0 1 : Fin 2 → k) ∧
    (sl2Vector k q).ρ (RestrictedUq.K sl2.latticeDatum k q (sl2.latticeDatum.root 0))
        (Pi.single 1 1 : Fin 2 → k) = ((q⁻¹ : kˣ) : k) • (Pi.single 1 1 : Fin 2 → k) := by
  refine ⟨(sl2Vect_K_single_zero k q (sl2.latticeDatum.root 0)).trans ?_,
    (sl2Vect_K_single_one k q (sl2.latticeDatum.root 0)).trans ?_⟩
  · rw [show sl2.latticeDatum.root 0 (1 : ℤ) = 1 from rfl, zpow_one]
  · rw [show sl2.latticeDatum.root 0 (-1 : ℤ) = -1 from rfl, zpow_neg_one]

/-- In the vector representation of `SL₂`, `K⁻¹ e_0 = q⁻¹ e_0` and `K⁻¹ e_1 = q e_1`. -/
theorem sl2Vector_K_neg_root_single :
    (sl2Vector k q).ρ (RestrictedUq.K sl2.latticeDatum k q (-sl2.latticeDatum.root 0))
        (Pi.single 0 1 : Fin 2 → k) = ((q⁻¹ : kˣ) : k) • (Pi.single 0 1 : Fin 2 → k) ∧
    (sl2Vector k q).ρ (RestrictedUq.K sl2.latticeDatum k q (-sl2.latticeDatum.root 0))
        (Pi.single 1 1 : Fin 2 → k) = (q : k) • (Pi.single 1 1 : Fin 2 → k) := by
  refine ⟨(sl2Vect_K_single_zero k q (-sl2.latticeDatum.root 0)).trans ?_,
    (sl2Vect_K_single_one k q (-sl2.latticeDatum.root 0)).trans ?_⟩
  · rw [show (-sl2.latticeDatum.root 0) (1 : ℤ) = -1 from rfl, zpow_neg_one]
  · rw [show (-sl2.latticeDatum.root 0) (-1 : ℤ) = 1 from rfl, zpow_one]

/-- **The quasi-R-matrix intertwines the coproduct with its conjugate.**  On the tensor square
of the vector representation of `SL₂`, `(E ⊗ 1 + K ⊗ E) Θ = Θ (E ⊗ 1 + K⁻¹ ⊗ E)`: the defining
property `Δ(u) Θ = Θ Δbar(u)` of the quasi-R-matrix for Lusztig's coproduct
`Δ E = E ⊗ 1 + K ⊗ E`, at `u = E`. -/
theorem comul_E_comp_quasiR_sl2Vector :
    (TensorProduct.map ((sl2Vector k q).ρ (RestrictedUq.E sl2.latticeDatum k q 0 1)) 1 +
        TensorProduct.map
          ((sl2Vector k q).ρ (RestrictedUq.K sl2.latticeDatum k q (sl2.latticeDatum.root 0)))
          ((sl2Vector k q).ρ (RestrictedUq.E sl2.latticeDatum k q 0 1))) ∘ₗ
        quasiR (sl2Vector k q) (sl2Vector k q) [0] =
      quasiR (sl2Vector k q) (sl2Vector k q) [0] ∘ₗ
        (TensorProduct.map ((sl2Vector k q).ρ (RestrictedUq.E sl2.latticeDatum k q 0 1)) 1 +
          TensorProduct.map
            ((sl2Vector k q).ρ (RestrictedUq.K sl2.latticeDatum k q (-sl2.latticeDatum.root 0)))
            ((sl2Vector k q).ρ (RestrictedUq.E sl2.latticeDatum k q 0 1))) := by
  obtain ⟨h00, h01, h10, h11⟩ := quasiR_sl2Vector k q
  have hE0 := sl2Vector_E_single_zero k q 0 one_ne_zero
  have hE1 := sl2Vector_E_single_one k q 0
  obtain ⟨hK0, hK1⟩ := sl2Vector_K_root_single k q
  obtain ⟨hK0', hK1'⟩ := sl2Vector_K_neg_root_single k q
  refine (Module.Basis.tensorProduct (Pi.basisFun k (Fin 2)) (Pi.basisFun k (Fin 2))).ext ?_
  rintro ⟨a, b⟩
  rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply]
  revert a b
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  all_goals
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul, h00, h01,
      h10, h11, hE0, hE1, hK0, hK1, hK0', hK1', map_sub, map_add, map_smul, map_zero,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, ← TensorProduct.smul_tmul',
      Module.End.one_apply, add_zero, zero_add]
  · rw [← sub_smul, sub_sub_cancel]
  · rw [sub_add, ← sub_smul, sub_sub_cancel_left, neg_smul, sub_neg_eq_add]

/-- The same property at `u = F`: on the tensor square of the vector representation of `SL₂`,
`(F ⊗ K⁻¹ + 1 ⊗ F) Θ = Θ (F ⊗ K + 1 ⊗ F)`, for Lusztig's coproduct
`Δ F = F ⊗ K⁻¹ + 1 ⊗ F`. -/
theorem comul_F_comp_quasiR_sl2Vector :
    (TensorProduct.map ((sl2Vector k q).ρ (RestrictedUq.F sl2.latticeDatum k q 0 1))
          ((sl2Vector k q).ρ (RestrictedUq.K sl2.latticeDatum k q (-sl2.latticeDatum.root 0))) +
        TensorProduct.map 1 ((sl2Vector k q).ρ (RestrictedUq.F sl2.latticeDatum k q 0 1))) ∘ₗ
        quasiR (sl2Vector k q) (sl2Vector k q) [0] =
      quasiR (sl2Vector k q) (sl2Vector k q) [0] ∘ₗ
        (TensorProduct.map ((sl2Vector k q).ρ (RestrictedUq.F sl2.latticeDatum k q 0 1))
            ((sl2Vector k q).ρ (RestrictedUq.K sl2.latticeDatum k q (sl2.latticeDatum.root 0))) +
          TensorProduct.map 1 ((sl2Vector k q).ρ (RestrictedUq.F sl2.latticeDatum k q 0 1))) := by
  obtain ⟨h00, h01, h10, h11⟩ := quasiR_sl2Vector k q
  have hF0 := sl2Vector_F_single_zero k q 0
  have hF1 := sl2Vector_F_single_one k q 0
  obtain ⟨hK0, hK1⟩ := sl2Vector_K_root_single k q
  obtain ⟨hK0', hK1'⟩ := sl2Vector_K_neg_root_single k q
  refine (Module.Basis.tensorProduct (Pi.basisFun k (Fin 2)) (Pi.basisFun k (Fin 2))).ext ?_
  rintro ⟨a, b⟩
  rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply]
  revert a b
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  all_goals
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul, h00, h01,
      h10, h11, hF0, hF1, hK0, hK1, hK0', hK1', map_sub, map_add, map_smul, map_zero,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.tmul_smul,
      Module.End.one_apply, add_zero, zero_add, smul_zero]
  · module
  · rw [← sub_smul, sub_sub_cancel]

/-- **`q^(-(x, y)) Θ` after the exchange is a braiding for Lusztig's coproduct.**  With `σ` a
square root of `q`, a linear map with `c (e_b ⊗ e_a) = σ^(-x y) Θ (e_a ⊗ e_b)`, `x = 1 - 2 a`,
`y = 1 - 2 b`, commutes with the actions of `E` and `F` through
`Δ E = E ⊗ 1 + K ⊗ E` and `Δ F = F ⊗ K⁻¹ + 1 ⊗ F`: it is a morphism of modules
`W ⊗ V → V ⊗ W` for that tensor product, the direction and the sign of the exponent being those
of `R (v ⊗ w) = t^(-(μ, ν)) Θ (v ⊗ w)`. -/
theorem comul_comp_smul_quasiR_comm_sl2Vector (σ : kˣ) (hσ : σ ^ 2 = q)
    (c : Module.End k ((Fin 2 → k) ⊗[k] (Fin 2 → k)))
    (hc : ∀ a b : Fin 2, c ((Pi.single b 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single a 1 : Fin 2 → k)) =
      ((σ ^ (-((1 - 2 * ((a : ℕ) : ℤ)) * (1 - 2 * ((b : ℕ) : ℤ)))) : kˣ) : k) •
        quasiR (sl2Vector k q) (sl2Vector k q) [0]
          ((Pi.single a 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single b 1 : Fin 2 → k))) :
    (let ΔE : Module.End k ((Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
      TensorProduct.map ((sl2Vector k q).ρ (RestrictedUq.E sl2.latticeDatum k q 0 1)) 1 +
        TensorProduct.map
          ((sl2Vector k q).ρ (RestrictedUq.K sl2.latticeDatum k q (sl2.latticeDatum.root 0)))
          ((sl2Vector k q).ρ (RestrictedUq.E sl2.latticeDatum k q 0 1))
    ΔE ∘ₗ c = c ∘ₗ ΔE) ∧
    (let ΔF : Module.End k ((Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
      TensorProduct.map ((sl2Vector k q).ρ (RestrictedUq.F sl2.latticeDatum k q 0 1))
          ((sl2Vector k q).ρ (RestrictedUq.K sl2.latticeDatum k q (-sl2.latticeDatum.root 0))) +
        TensorProduct.map 1 ((sl2Vector k q).ρ (RestrictedUq.F sl2.latticeDatum k q 0 1))
    ΔF ∘ₗ c = c ∘ₗ ΔF) := by
  obtain ⟨h00, h01, h10, h11⟩ := quasiR_sl2Vector k q
  have hE0 := sl2Vector_E_single_zero k q 0 one_ne_zero
  have hE1 := sl2Vector_E_single_one k q 0
  have hF0 := sl2Vector_F_single_zero k q 0
  have hF1 := sl2Vector_F_single_one k q 0
  obtain ⟨hK0, hK1⟩ := sl2Vector_K_root_single k q
  obtain ⟨hK0', hK1'⟩ := sl2Vector_K_neg_root_single k q
  have c00 := hc 0 0
  have c01 := hc 0 1
  have c10 := hc 1 0
  have c11 := hc 1 1
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, h00, h01, h10, h11]
    at c00 c01 c10 c11
  norm_num at c00 c01 c10 c11
  have hσ1 : (q : k) = (σ : k) * σ := by rw [← hσ, pow_two, Units.val_mul]
  have hσ2 : ((q⁻¹ : kˣ) : k) = ((σ⁻¹ : kˣ) : k) * ((σ⁻¹ : kˣ) : k) := by
    rw [← hσ, pow_two, mul_inv, Units.val_mul]
  have hσ3 : (σ : k) * ((σ⁻¹ : kˣ) : k) = 1 := σ.mul_inv
  refine ⟨?_, ?_⟩ <;>
    (refine (Module.Basis.tensorProduct (Pi.basisFun k (Fin 2)) (Pi.basisFun k (Fin 2))).ext ?_
     rintro ⟨a, b⟩
     rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply]
     revert a b
     refine Fin.forall_fin_two.2
       ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) <;>
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul, c00, c01, c10,
      c11, hE0, hE1, hF0, hF1, hK0, hK1, hK0', hK1', map_sub, map_add, map_smul, map_zero,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, Module.End.one_apply, add_zero, zero_add, smul_zero]
  all_goals simp only [smul_sub, smul_add, smul_smul, hσ1, hσ2]
  all_goals match_scalars
  all_goals (clear * - hσ3; grind)

/-- **The quasi-R-matrix is not the identity.**  On the tensor square of the vector
representation of `SL₂` it is the identity exactly when `q = q⁻¹`. -/
theorem quasiR_sl2Vector_eq_one_iff :
    quasiR (sl2Vector k q) (sl2Vector k q) [0] = 1 ↔ (q : k) = ((q⁻¹ : kˣ) : k) := by
  obtain ⟨h00, h01, h10, h11⟩ := quasiR_sl2Vector k q
  constructor
  · intro h
    rw [h, Module.End.one_apply, eq_comm, sub_eq_self] at h01
    have hb := congrArg
      (fun t => ((Pi.basisFun k (Fin 2)).tensorProduct (Pi.basisFun k (Fin 2))).repr t (1, 0)) h01
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at hb
    rw [repr_tmul_single, if_pos rfl, mul_one] at hb
    exact sub_eq_zero.mp hb
  · intro h
    rw [h, sub_self, zero_smul, sub_zero] at h01
    refine (Module.Basis.tensorProduct (Pi.basisFun k (Fin 2)) (Pi.basisFun k (Fin 2))).ext ?_
    rintro ⟨a, b⟩
    rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply]
    revert a b
    exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨h00, h01⟩, Fin.forall_fin_two.2 ⟨h10, h11⟩⟩

end Vector

section Pair

open ReductiveDatum

variable (k) (q)

/-- **The order of the factors and the root vector of the second letter.**  The product
formula of the quasi-R-matrix along the word `0, 0` on the tensor square of the vector
representation of `SL₂` (not a reduced word: `quasiR` itself is `0` there): the factor of the
second letter is made with the braid operator, `T(F) ⊗ T(E) = (-q⁻¹ E) ⊗ (-q F) = E ⊗ F`, and
stands on the left, so that the formula gives `(1 - (q - q⁻¹) E ⊗ F) ∘ Θ`, the factor
`1 - (q - q⁻¹) E ⊗ F` applied after the quasi-R-matrix `Θ = 1 - (q - q⁻¹) F ⊗ E` of the
first letter. -/
theorem quasiRFormula_sl2Vector_pair :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := (sl2Vector k q).V)
        (N := (sl2Vector k q).V)
        (quasiRFormula (fun i => q ^ sl2.cartan.d i)
          (fun i n => (sl2Vector k q).ρ (RestrictedUq.E sl2.latticeDatum k q i n))
          (fun i n => (sl2Vector k q).ρ (RestrictedUq.F sl2.latticeDatum k q i n))
          (sl2Vector k q).corootProj
          (fun i n => (sl2Vector k q).ρ (RestrictedUq.E sl2.latticeDatum k q i n))
          (fun i n => (sl2Vector k q).ρ (RestrictedUq.F sl2.latticeDatum k q i n))
          (sl2Vector k q).corootProj [0, 0]) =
      (1 - ((q : k) - ((q⁻¹ : kˣ) : k)) •
          TensorProduct.map ((sl2Vector k q).ρ (RestrictedUq.E sl2.latticeDatum k q 0 1))
            ((sl2Vector k q).ρ (RestrictedUq.F sl2.latticeDatum k q 0 1))) ∘ₗ
        quasiR (sl2Vector k q) (sl2Vector k q) [0] := by
  have hP : coordProj (sl2Vector k q).corootProj 0 = fun n => (sl2Vector k q).proj n :=
    funext fun n => coordProj_coroot_sl2Vector k q id n
  rw [quasiR, if_pos (CartanDatum.isLongestWord_singleton sl2.cartan 0)]
  simp only [quasiRFormula, braidConj, List.length_cons, List.length_nil, List.ofFn_succ,
    List.ofFn_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.prod_cons, List.prod_nil, mul_one, Fin.val_zero, Fin.succ_zero_eq_one, Fin.val_one,
    List.take_zero, List.take_succ_cons, List.foldr_cons, List.foldr_nil, List.get_eq_getElem,
    List.getElem_cons_zero, List.getElem_cons_succ, hP]
  rw [finsum_smul_braid_F_tmul_braid_E_sl2Vector k q (q ^ sl2.cartan.d 0), map_mul,
    Module.End.mul_eq_comp]
  congr 1
  have hd : sl2.cartan.d 0 = 1 := rfl
  rw [map_add, map_smul, map_smul, ← Algebra.TensorProduct.one_def, map_one,
    Module.endTensorEndAlgHom_apply, quasiR_coeff_zero, quasiR_coeff_one, hd, pow_one, one_smul]
  have h : ∀ (c : k) (x : Module.End k ((sl2Vector k q).V ⊗[k] (sl2Vector k q).V)),
      1 + -c • x = 1 - c • x := fun c x => by module
  exact h _ _

end Pair

section Sl3

open ReductiveDatum WeightData

variable (k) (q)

/-- **Rank two.**  On the tensor square of the vector representation of `SL₃`, with basis
`e_0, e_1, e_2`, the quasi-R-matrix along either reduced word `0, 1, 0` or `1, 0, 1` of the
longest element of the Weyl group is
`Θ (e_a ⊗ e_b) = e_a ⊗ e_b - (q - q⁻¹) e_b ⊗ e_a` for `a < b` and `Θ (e_a ⊗ e_b) = e_a ⊗ e_b`
otherwise: `Θ = 1 - (q - q⁻¹) (E₁₀ ⊗ E₀₁ + E₂₀ ⊗ E₀₂ + E₂₁ ⊗ E₁₂)`, one term for each positive
root, with the root vectors `T₀(F₁) = E₂₀`, `T₀(E₁) = E₀₂` of the non-simple root along
`0, 1, 0` and `T₀ T₁(F₀) = F₁`, `T₀ T₁(E₀) = E₁` of its last letter. -/
theorem quasiR_sl3Vector {w : List (Fin 2)} (hw : sl3.cartan.IsLongestWord w) (a b : Fin 3) :
    quasiR (sl3Vector k q) (sl3Vector k q) w
        ((Pi.single a 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single b 1 : Fin 3 → k)) =
      (Pi.single a 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single b 1 : Fin 3 → k) -
        (if a < b then (q : k) - ((q⁻¹ : kˣ) : k) else 0) •
          ((Pi.single b 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single a 1 : Fin 3 → k)) := by
  have hP : (sl3Vector k q).corootProj = fun μ =>
      (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k))
        (nat3W k μ) := sl3Vector_finsum_proj_eq k q
  have hnil : ∀ x, braidConj (fun _ => q) (nat3E k) (nat3F k) (nat3W k) [] x = x := fun _ => rfl
  rw [quasiR, if_pos hw, sl3Vector_rho_E_eq, sl3Vector_rho_F_eq, hP, sl3_pow_d_eq]
  have h10 : (Matrix.single 1 0 1 ⊗ₜ[k] Matrix.single 0 1 1 :
      Matrix (Fin 3) (Fin 3) k ⊗[k] Matrix (Fin 3) (Fin 3) k) *
      (Matrix.single 2 0 1 ⊗ₜ[k] Matrix.single 0 2 1) = 0 :=
    single_tmul_single_mul_of_ne k (Or.inl (by decide))
  have h11 : (Matrix.single 1 0 1 ⊗ₜ[k] Matrix.single 0 1 1 :
      Matrix (Fin 3) (Fin 3) k ⊗[k] Matrix (Fin 3) (Fin 3) k) *
      (Matrix.single 2 1 1 ⊗ₜ[k] Matrix.single 1 2 1) = 0 :=
    single_tmul_single_mul_of_ne k (Or.inl (by decide))
  have h12 : (Matrix.single 2 0 1 ⊗ₜ[k] Matrix.single 0 2 1 :
      Matrix (Fin 3) (Fin 3) k ⊗[k] Matrix (Fin 3) (Fin 3) k) *
      (Matrix.single 2 1 1 ⊗ₜ[k] Matrix.single 1 2 1) = 0 :=
    single_tmul_single_mul_of_ne k (Or.inl (by decide))
  have h21 : (Matrix.single 2 1 1 ⊗ₜ[k] Matrix.single 1 2 1 :
      Matrix (Fin 3) (Fin 3) k ⊗[k] Matrix (Fin 3) (Fin 3) k) *
      (Matrix.single 2 0 1 ⊗ₜ[k] Matrix.single 0 2 1) = 0 :=
    single_tmul_single_mul_of_ne k (Or.inl (by decide))
  have h20 : (Matrix.single 2 1 1 ⊗ₜ[k] Matrix.single 1 2 1 :
      Matrix (Fin 3) (Fin 3) k ⊗[k] Matrix (Fin 3) (Fin 3) k) *
      (Matrix.single 1 0 1 ⊗ₜ[k] Matrix.single 0 1 1) = 0 :=
    single_tmul_single_mul_of_ne k (Or.inr (by decide))
  have h00 : (Matrix.single 2 0 1 ⊗ₜ[k] Matrix.single 0 2 1 :
      Matrix (Fin 3) (Fin 3) k ⊗[k] Matrix (Fin 3) (Fin 3) k) *
      (Matrix.single 1 0 1 ⊗ₜ[k] Matrix.single 0 1 1) = 0 :=
    single_tmul_single_mul_of_ne k (Or.inl (by decide))
  have hval : (Pi.single a 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single b 1 : Fin 3 → k) +
      (if a < b then -((q : k) - ((q⁻¹ : kˣ) : k)) else 0) •
        ((Pi.single b 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single a 1 : Fin 3 → k)) =
      (Pi.single a 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single b 1 : Fin 3 → k) -
        (if a < b then (q : k) - ((q⁻¹ : kˣ) : k) else 0) •
          ((Pi.single b 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single a 1 : Fin 3 → k)) := by
    split_ifs <;> module
  rcases (CartanDatum.isLongestWord_typeA_two_iff w).mp hw with rfl | rfl
  · simp only [quasiRFormula, List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons,
      List.prod_nil, mul_one, Fin.val_zero, Fin.val_succ, List.take_zero, List.take_succ_cons,
      List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ, Nat.reduceAdd,
      finsum_smul_braidConj_tmul_braidConj_nat3, hnil, braidConj_nat3_zero_E,
      braidConj_nat3_zero_F, braidConj_nat3_zero_one_E, braidConj_nat3_zero_one_F,
      quasiR_coeff_zero, quasiR_coeff_one]
    rw [one_smul, ← Algebra.TensorProduct.one_def, ← map_mul, ← map_mul,
      show nat3F k 0 1 = Matrix.single 1 0 1 from rfl,
      show nat3E k 0 1 = Matrix.single 0 1 1 from rfl,
      one_add_smul_mul_three k _ _ _ _ h21 h20 h00,
      endTensorEnd_congr_one_add_smul_nat3_single, hval]
  · simp only [quasiRFormula, List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons,
      List.prod_nil, mul_one, Fin.val_zero, Fin.val_succ, List.take_zero, List.take_succ_cons,
      List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ, Nat.reduceAdd,
      finsum_smul_braidConj_tmul_braidConj_nat3, hnil, braidConj_nat3_one_E,
      braidConj_nat3_one_F, braidConj_nat3_one_zero_E, braidConj_nat3_one_zero_F,
      quasiR_coeff_zero, quasiR_coeff_one]
    rw [one_smul, ← Algebra.TensorProduct.one_def, ← map_mul, ← map_mul,
      show nat3F k 1 1 = Matrix.single 2 1 1 from rfl,
      show nat3E k 1 1 = Matrix.single 1 2 1 from rfl, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg, neg_neg, TensorProduct.smul_tmul_smul, Units.mul_inv, one_smul,
      one_add_smul_mul_three k _ _ _ _ h10 h11 h12,
      show (Matrix.single 2 1 1 ⊗ₜ[k] Matrix.single 1 2 1 +
          Matrix.single 2 0 1 ⊗ₜ[k] Matrix.single 0 2 1 +
          Matrix.single 1 0 1 ⊗ₜ[k] Matrix.single 0 1 1 :
          Matrix (Fin 3) (Fin 3) k ⊗[k] Matrix (Fin 3) (Fin 3) k) =
        Matrix.single 1 0 1 ⊗ₜ[k] Matrix.single 0 1 1 +
          Matrix.single 2 0 1 ⊗ₜ[k] Matrix.single 0 2 1 +
          Matrix.single 2 1 1 ⊗ₜ[k] Matrix.single 1 2 1 from by abel,
      endTensorEnd_congr_one_add_smul_nat3_single, hval]

/-- **The convention of the braid operators.**  On the tensor product of the vector representation
of `SL₃` and its dual, with the coordinate forms `ε_0, ε_1, ε_2`, the quasi-R-matrix along either
reduced word of the longest element is
`Θ (e_0 ⊗ ε_0) = e_0 ⊗ ε_0 + (q - q⁻¹) (q • e_1 ⊗ ε_1 + q³ • e_2 ⊗ ε_2)`,
`Θ (e_1 ⊗ ε_1) = e_1 ⊗ ε_1 + (q - q⁻¹) q • e_2 ⊗ ε_2`, and the identity on the other tensors of
basis vectors.  The root vectors of the non-simple root act here by scalars whose product is
`-q⁻¹` along `0, 1, 0` and `-q` along `1, 0, 1`, as the operators `T''_{i,1}` make them
(`T₀(E₁) = E₀ E₁ - q⁻¹ E₁ E₀`); with the operators `T''_{i,-1}`, where `q` and `q⁻¹` change
places in them, the coefficient of `e_2 ⊗ ε_2` in `Θ (e_0 ⊗ ε_0)` would be another one, and
would depend on the word. -/
theorem quasiR_sl3Vector_dual {w : List (Fin 2)} (hw : sl3.cartan.IsLongestWord w) :
    quasiR (sl3Vector k q) (sl3Vector k q).dual w
        ((Pi.single 0 1 : Fin 3 → k) ⊗ₜ[k] (LinearMap.proj 0 : Module.Dual k (Fin 3 → k))) =
      (Pi.single 0 1 : Fin 3 → k) ⊗ₜ[k] (LinearMap.proj 0 : Module.Dual k (Fin 3 → k)) +
        ((q : k) - ((q⁻¹ : kˣ) : k)) •
          ((q : k) • ((Pi.single 1 1 : Fin 3 → k) ⊗ₜ[k]
              (LinearMap.proj 1 : Module.Dual k (Fin 3 → k))) +
            (q : k) ^ 3 • ((Pi.single 2 1 : Fin 3 → k) ⊗ₜ[k]
              (LinearMap.proj 2 : Module.Dual k (Fin 3 → k)))) ∧
    quasiR (sl3Vector k q) (sl3Vector k q).dual w
        ((Pi.single 1 1 : Fin 3 → k) ⊗ₜ[k] (LinearMap.proj 1 : Module.Dual k (Fin 3 → k))) =
      (Pi.single 1 1 : Fin 3 → k) ⊗ₜ[k] (LinearMap.proj 1 : Module.Dual k (Fin 3 → k)) +
        (((q : k) - ((q⁻¹ : kˣ) : k)) * (q : k)) • ((Pi.single 2 1 : Fin 3 → k) ⊗ₜ[k]
          (LinearMap.proj 2 : Module.Dual k (Fin 3 → k))) ∧
    ∀ a b : Fin 3, a ≠ b ∨ a = 2 →
      quasiR (sl3Vector k q) (sl3Vector k q).dual w
          ((Pi.single a 1 : Fin 3 → k) ⊗ₜ[k] (LinearMap.proj b : Module.Dual k (Fin 3 → k))) =
        (Pi.single a 1 : Fin 3 → k) ⊗ₜ[k] (LinearMap.proj b : Module.Dual k (Fin 3 → k)) := by
  have hP : (sl3Vector k q).corootProj = fun μ =>
      (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k))
        (nat3W k μ) := sl3Vector_finsum_proj_eq k q
  have hP' : (sl3Vector k q).dual.corootProj = fun μ => sl3DualAlgEquiv k q (dual3W k μ) :=
    sl3VectorDual_finsum_proj_eq k q
  have key : quasiR (sl3Vector k q) (sl3Vector k q).dual w =
      (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := Fin 3 → k)
        (N := Module.Dual k (Fin 3 → k))
        (Algebra.TensorProduct.congr
          (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k))
          (sl3DualAlgEquiv k q)
          (1 - ((q : k) - ((q⁻¹ : kˣ) : k)) •
            (Matrix.single 1 0 1 ⊗ₜ[k] Matrix.single 1 2 1 +
              Matrix.single 2 1 1 ⊗ₜ[k] Matrix.single 0 1 1 -
              (q : k) • (Matrix.single 2 0 1 ⊗ₜ[k] Matrix.single 0 2 1)))) :
        Module.End k ((Fin 3 → k) ⊗[k] Module.Dual k (Fin 3 → k))) := by
    rw [← quasiRFormula_nat3_dual3 q ((CartanDatum.isLongestWord_typeA_two_iff w).mp hw)]
    exact quasiR_eq_map_quasiRFormula (sl3Vector k q) (sl3Vector k q).dual
      (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] Module.End k (Fin 3 → k))
      (sl3DualAlgEquiv k q) (sl3_pow_d_eq k q) (sl3Vector_rho_E_eq k q) (sl3Vector_rho_F_eq k q)
      hP (funext fun i => funext fun n => sl3VectorDual_rho_E k q i n)
      (funext fun i => funext fun n => sl3VectorDual_rho_F k q i n) hP' hw
  have y0 : sl3DualEquiv k q (Pi.single 2 1) = LinearMap.proj 0 :=
    LinearMap.ext fun v => by simp [sl3DualEquiv_apply]
  have y1 : sl3DualEquiv k q (Pi.single 1 (-((q⁻¹ : kˣ) : k))) = LinearMap.proj 1 :=
    LinearMap.ext fun v => by simp [sl3DualEquiv_apply]
  have y2 : sl3DualEquiv k q (Pi.single 0 (((q⁻¹ : kˣ) : k) ^ 2)) = LinearMap.proj 2 :=
    LinearMap.ext fun v => by
      simp [sl3DualEquiv_apply, ← mul_pow]
  have z1 : sl3DualEquiv k q (Pi.single 1 1) =
      -((q : k) • (LinearMap.proj 1 : Module.Dual k (Fin 3 → k))) :=
    LinearMap.ext fun v => by simp [sl3DualEquiv_apply]
  have z2 : sl3DualEquiv k q (Pi.single 0 1) =
      (q : k) ^ 2 • (LinearMap.proj 2 : Module.Dual k (Fin 3 → k)) :=
    LinearMap.ext fun v => by simp [sl3DualEquiv_apply]
  have val : ∀ x y : Fin 3 → k, Eq (α := (Fin 3 → k) ⊗[k] Module.Dual k (Fin 3 → k))
      (quasiR (sl3Vector k q) (sl3Vector k q).dual w (x ⊗ₜ[k] sl3DualEquiv k q y))
        (x ⊗ₜ[k] sl3DualEquiv k q y - ((q : k) - ((q⁻¹ : kˣ) : k)) •
          ((Matrix.single 1 0 (1 : k)).mulVec x ⊗ₜ[k]
              sl3DualEquiv k q ((Matrix.single 1 2 (1 : k)).mulVec y) +
            (Matrix.single 2 1 (1 : k)).mulVec x ⊗ₜ[k]
              sl3DualEquiv k q ((Matrix.single 0 1 (1 : k)).mulVec y) -
            (q : k) • ((Matrix.single 2 0 (1 : k)).mulVec x ⊗ₜ[k]
              sl3DualEquiv k q ((Matrix.single 0 2 (1 : k)).mulVec y)))) := by
    intro x y
    rw [key]
    exact endTensorEnd_congr_sl3DualAlgEquiv_one_sub k q _ _ x y
  refine ⟨?_, ?_, ?_⟩
  · rw [← y0]
    refine Eq.trans (α := (Fin 3 → k) ⊗[k] Module.Dual k (Fin 3 → k)) (val _ _) ?_
    simp only [Matrix.single_mulVec_eq]
    simp [z1, z2, TensorProduct.tmul_smul, TensorProduct.tmul_neg]
    module
  · rw [← y1]
    refine Eq.trans (α := (Fin 3 → k) ⊗[k] Module.Dual k (Fin 3 → k)) (val _ _) ?_
    simp only [Matrix.single_mulVec_eq]
    simp [y1, z2, TensorProduct.tmul_smul, TensorProduct.tmul_neg]
    match_scalars
    linear_combination ((q : k) - ((q⁻¹ : kˣ) : k)) * (q : k) * q.mul_inv
  · intro a b hab
    obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
    · rw [← y0]
      refine Eq.trans (α := (Fin 3 → k) ⊗[k] Module.Dual k (Fin 3 → k)) (val _ _) ?_
      simp only [Matrix.single_mulVec_eq]
      fin_cases a <;> simp at hab ⊢
    · rw [← y1]
      refine Eq.trans (α := (Fin 3 → k) ⊗[k] Module.Dual k (Fin 3 → k)) (val _ _) ?_
      simp only [Matrix.single_mulVec_eq]
      fin_cases a <;> simp at hab ⊢
    · rw [← y2]
      refine Eq.trans (α := (Fin 3 → k) ⊗[k] Module.Dual k (Fin 3 → k)) (val _ _) ?_
      simp only [Matrix.single_mulVec_eq]
      fin_cases a <;> simp at hab ⊢

end Sl3

section Braiding

open ReductiveDatum CategoryTheory MonoidalCategory

variable (k) (q)

/-- **The relation with the braiding of `Rep_q(G)`.**  Let `c` be an endomorphism of the tensor
square of the vector representation of `SL₂` with the values of the braiding of the form `B`:
`c (v ⊗ w) = q^(B(x, y)) • w ⊗ v` for `v` of degree `x` killed by the `E^(n)` and `w` of degree
`y`.  Then the quasi-R-matrix, the exchange of the factors and `c`, in this order, multiply
`e_a ⊗ e_b` by `q^(B(x, y))`, where `x = 1 - 2 a` and `y = 1 - 2 b` are the degrees of `e_a`
and `e_b`: with `R = c ∘ exchange` this reads `R (q^(-B(x, y)) Θ (v ⊗ w)) = v ⊗ w` on vectors
of degrees `x`, `y`.  The tensor product of `Rep_q(G)` is that of the coproduct
`Δ E = E ⊗ K + 1 ⊗ E`, the opposite of Lusztig's, for which `q^(-B(x, y)) Θ` is `R` itself; so
for this tensor product it is the inverse of `R`. -/
theorem isBraidingAt_comm_quasiR_sl2Vector (D : RibbonDatum sl2 k q)
    (c : sl2Vector k q ⊗ sl2Vector k q ⟶ sl2Vector k q ⊗ sl2Vector k q)
    (h : D.IsBraidingAt (sl2Vector k q) (sl2Vector k q) c.1) (a b : Fin 2) :
    c.1 ((TensorProduct.comm k (Fin 2 → k) (Fin 2 → k))
        (quasiR (sl2Vector k q) (sl2Vector k q) [0]
          ((Pi.single a 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single b 1 : Fin 2 → k)))) =
      ((D.bicharacter (1 - 2 * ((a : ℕ) : ℤ)) (1 - 2 * ((b : ℕ) : ℤ)) : kˣ) : k) •
        ((Pi.single a 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single b 1 : Fin 2 → k)) := by
  rw [D.eq_vectorBraid_of_isBraidingAt c h,
    D.bicharacter_sl2 (1 - 2 * ((a : ℕ) : ℤ)) (1 - 2 * ((b : ℕ) : ℤ))]
  exact vectorBraid_comm_quasiR_sl2Vector k q _ D.bicharacter_one_one_sq a b

end Braiding

end LusztigRep

end QuantumGroup
