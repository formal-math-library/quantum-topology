/-
Tests for the h-adic quantum group.
-/
import Canon.QuantumGroup.Uh
import Canon.QuantumGroup.UhLift
import Canon.QuantumGroup.UhHopf
import Canon.Lemmas.QuantumGroup.UhRelations
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.SerreTwisted
import Canon.Lemmas.QuantumGroup.PBW.Rescaling
import Canon.Lemmas.QuantumGroup.UhExp
import Canon.Lemmas.QuantumGroup.UhMirror
import Canon.Hadic.Exp
import Mathlib.Data.Complex.Basic

/-!
# Tests for `U_h(𝔤)`

* The series: `sinhc` is `sinh(X) / X`, with its first coefficients; the unit `q = e^{t h}` to
  first order, its values at `t = 0` and `t = 1`, and its behaviour under multiples and signs.
* The defining relations in their usual form, among them
  `(q_i - q_i⁻¹) [E_i, F_i] = K_i - K_i⁻¹` and `K_i E_j = q_i^{a_ij} E_j K_i`; the quantum Serre
  relation written out for `a_ij = -1`, and in type `B₂` at the long root, where `q_i = q ^ 2`;
  the commutator relation at the parameter `-t`, in terms of the inverses of `q` and `K_i`;
  completeness; the universal property of the topological presentation.
* The classical limit `t = 0`, where `[E_i, F_i] = H_i` and `K_i = 1`, and the expansion
  `K_i = 1 + d_i t h H_i + O(h ^ 2)`.
* Rank one: the vector representation `E ↦ e₁₂`, `F ↦ e₂₁`, `H ↦ diag(1, -1)`, in which `K`
  acts by `diag(q, q⁻¹)`; the adjoint representation, with `H ↦ diag(2, 0, -2)` and the quantum
  integer `[2] = q + q⁻¹` in the matrices of `E` and `F`; hence the generators are nonzero, do
  not commute, and `K ≠ 1` at `q = e^h`.  The scalars `k⟦X⟧` embed in `U_h(𝔤)` for every Cartan
  datum.
* The Hopf algebra structure on the generators: `Δ(E_i) = E_i ⊗̂ 1 + K_i ⊗̂ E_i`,
  `S(E_i) = -K_i⁻¹ E_i` and their companions, `ε(E_i) = ε(F_i) = ε(H_i) = 0`; the `K_i` are
  group-like; `S²(E_i) = q_i⁻² E_i`.
* Symmetries: the involution `ω` exchanging `E_i` and `F_i`, the anti-automorphism `τ`, both
  inverting the `K_i`, and the torus action `E_i ↦ c_i E_i`, `F_i ↦ c_i⁻¹ F_i` that encodes the
  grading by the root lattice.  The parameters `t` and `-t` give the same relations: the
  generators at `-t` satisfy the relations at `t`, with the roles of `K_i` and `K_i⁻¹` exchanged.
  The bar involution, semilinear over `h ↦ -h`, which fixes the generators, inverts `q` and the
  `K_i`, and is unique.
* The relations in the notation of the sources: (49)–(53) of Habiro and Lê for
  `H_α = d_i • H_i`, with `v = e^{h/2}` and `K_α = exp (h H_α / 2)` at `t = 1/2`; the
  `K_i = e^{h d_i H_i}` of Lyubashenko at `t = 1`, and as the inverse of `K_i` at `t = -1`; over
  `ℂ` and at `t = 1/2`, the universal property of the algebra presented by (49)–(53).
-/

namespace QuantumGroup

namespace UhB

open PowerSeries

section Series

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- The series `sinhc` is `sinh(X) / X`: twice `X * sinhc` is `e^X - e^{-X}`. -/
theorem two_mul_X_mul_sinhc_eq : 2 * (X * sinhc A) = exp A - evalNegHom (exp A) :=
  two_mul_X_mul_sinhc

/-- The first coefficients of `sinhc` over `ℚ` are `1`, `0`, `1/6`. -/
theorem coeff_sinhc_rat :
    coeff 0 (sinhc ℚ) = 1 ∧ coeff 1 (sinhc ℚ) = 0 ∧ coeff 2 (sinhc ℚ) = 1 / 6 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [sinhc]
  · simp [sinhc]
  · rw [sinhc, coeff_mk, if_pos (by decide)]
    norm_num [Nat.factorial]

variable (k : Type*) [CommRing k] [Algebra ℚ k]

/-- The unit `q = e^{t h}` starts with `1 + t₀ h`: its constant coefficient is `1`. -/
theorem coeff_zero_q (t : k⟦X⟧) : coeff 0 (q k t : k⟦X⟧) = 1 := by
  obtain ⟨u, hu⟩ := exists_exp_eq_one_add_X_add k
  have hs : HasSubst (X * t : k⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [q_val, hu, subst_add hs, subst_add hs, subst_mul hs, subst_pow hs, subst_X hs,
    ← coe_substAlgHom hs, map_one, coe_substAlgHom hs]
  simp [mul_pow, mul_assoc]

/-- The unit `q = e^{t h}` starts with `1 + t₀ h`: the coefficient of `h` is the constant
coefficient of `t`. -/
theorem coeff_one_q (t : k⟦X⟧) : coeff 1 (q k t : k⟦X⟧) = constantCoeff t := by
  obtain ⟨u, hu⟩ := exists_exp_eq_one_add_X_add k
  have hs : HasSubst (X * t : k⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [q_val, hu, subst_add hs, subst_add hs, subst_mul hs, subst_pow hs, subst_X hs,
    ← coe_substAlgHom hs, map_one, coe_substAlgHom hs]
  have h2 : (X * t : k⟦X⟧) ^ 2 * subst (X * t) u = X ^ 2 * (t ^ 2 * subst (X * t) u) := by ring
  rw [h2, map_add, map_add, coeff_X_pow_mul', if_neg (by decide), coeff_one, if_neg (by decide),
    show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul]
  simp

/-- For `t = 1` the unit `q` is `e^h`: its coefficients are `1 / n!`. -/
theorem coeff_q_one (n : ℕ) : coeff n (q ℚ 1 : ℚ⟦X⟧) = ((n.factorial : ℚ))⁻¹ := by
  have h := rescale_eq_subst (1 : ℚ) (exp ℚ)
  rw [rescale_one, RingHom.id_apply, one_smul] at h
  rw [q_val, mul_one, ← h, coeff_exp]
  simp

/-- For `t = 0` the unit `q` is `1`. -/
theorem q_zero : q k 0 = 1 := by
  ext1
  rw [q_val, mul_zero, exp_subst_zero, Units.val_one]

/-- `e^{(n t) h} = (e^{t h})^n`. -/
theorem q_nsmul (t : k⟦X⟧) (n : ℕ) : q k (n • t) = q k t ^ n := by
  ext1
  rw [q_pow_val, q_val]

/-- `e^{(-t) h} = (e^{t h})⁻¹`. -/
theorem q_neg (t : k⟦X⟧) : q k (-t) = (q k t)⁻¹ := by
  ext1
  rw [q_inv_val, q_val, mul_neg]

/-- `e^h` is the square of `e^{h/2}`: Habiro and Lê's `q = v ^ 2`, for their `v = e^{h/2}`. -/
theorem q_one_eq_sq : q k 1 = q k (PowerSeries.C (algebraMap ℚ k (1 / 2))) ^ 2 := by
  rw [← q_nsmul]
  congr 1
  symm
  rw [nsmul_eq_mul, Nat.cast_ofNat, ← map_ofNat (PowerSeries.C (R := k)) 2, ← map_mul,
    ← map_ofNat (algebraMap ℚ k) 2, ← map_mul]
  norm_num

/-- Over `ℚ`, the unit `q = e^h` is not `1`. -/
theorem q_one_ne_one : q ℚ 1 ≠ 1 := by
  intro h
  have h1 := coeff_one_q ℚ 1
  rw [h] at h1
  simp at h1

/-- `ι_bar(q) = q⁻¹`: the substitution `h ↦ -h` inverts `q = e^{t h}` for every parameter `t`
that is even in `h`. -/
theorem evalNegHom_q_eq {t : A⟦X⟧} (ht : evalNegHom t = t) :
    evalNegHom (q A t : A⟦X⟧) = (((q A t)⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧) :=
  evalNegHom_q ht

/-- For a constant parameter `c`, the substitution `h ↦ -h` inverts `q = e^{c h}`; at `c = 1/2`
this is `ι_bar(v) = v⁻¹` for the source's `v = e^{h/2}`. -/
theorem evalNegHom_q_C (c : A) :
    evalNegHom (q A (PowerSeries.C c) : A⟦X⟧) =
      (((q A (PowerSeries.C c))⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧) :=
  evalNegHom_q (evalNegHom_C c)

end Series

section Relations

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- The Cartan generators commute. -/
theorem H_mul_H_comm (i j : I) : H k C t i * H k C t j = H k C t j * H k C t i :=
  H_mul_H k C t i j

/-- `[H_i, E_j] = a_ij E_j`. -/
theorem commutator_H_E (i j : I) :
    H k C t i * E k C t j - E k C t j * H k C t i = C.cartan i j • E k C t j :=
  H_mul_E_sub k C t i j

/-- `[H_i, F_j] = -a_ij F_j`. -/
theorem commutator_H_F (i j : I) :
    H k C t i * F k C t j - F k C t j * H k C t i = -(C.cartan i j • F k C t j) :=
  H_mul_F_sub k C t i j

/-- `[E_i, F_j] = 0` for `i ≠ j`. -/
theorem commutator_E_F_of_ne {i j : I} (hij : i ≠ j) :
    E k C t i * F k C t j - F k C t j * E k C t i = 0 := by
  rw [E_mul_F_of_ne k C t hij, sub_self]

/-- `(q_i - q_i⁻¹) [E_i, F_i] = K_i - K_i⁻¹`, with `q_i = q ^ d_i`. -/
theorem smul_commutator_E_F (i : I) :
    (((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
        (E k C t i * F k C t i - F k C t i * E k C t i) =
      (K k C t i : UhB k C t) - (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) :=
  smul_E_mul_F_sub k C t i

/-- The quantum Serre relations between the `E_i`, at `q_i = q ^ d_i`. -/
theorem serre_E {i j : I} (hij : i ≠ j) :
    qSerre k⟦X⟧ (q k t ^ C.d i) (C.serreExp i j) (E k C t i) (E k C t j) = 0 :=
  qSerre_E k C t hij

/-- The quantum Serre relations between the `F_i`, at `q_i = q ^ d_i`. -/
theorem serre_F {i j : I} (hij : i ≠ j) :
    qSerre k⟦X⟧ (q k t ^ C.d i) (C.serreExp i j) (F k C t i) (F k C t j) = 0 :=
  qSerre_F k C t hij

/-- The quantum Serre element of exponent `2` of two elements of `U_h(𝔤)` is
`x² y - (v + v⁻¹) x y x + y x²`. -/
theorem qSerre_two_eq (v : (k⟦X⟧)ˣ) (x y : UhB k C t) :
    qSerre k⟦X⟧ v 2 x y =
      x ^ 2 * y - ((v : k⟦X⟧) + ((v⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) • (x * y * x) + y * x ^ 2 := by
  have h1 : qBinomial v 2 1 = (v : k⟦X⟧) + ((v⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) := by
    rw [qBinomial_one_right]
    exact qInt_two v
  simp only [qSerre, Finset.sum_range_succ, Finset.sum_range_zero, qBinomial_zero_right,
    qBinomial_self, h1]
  simp only [pow_zero, pow_one, mul_one, one_mul, one_smul, zero_add, neg_mul, neg_smul,
    Nat.sub_zero, Nat.sub_self, Nat.reduceSub, even_two, Even.neg_pow, one_pow]
  abel

/-- The quantum Serre relation written out for `a_ij = -1`:
`E_i² E_j - (q_i + q_i⁻¹) E_i E_j E_i + E_j E_i² = 0`, with `q_i = q ^ d_i`. -/
theorem serre_E_of_cartan_eq_neg_one {i j : I} (hij : i ≠ j) (h : C.cartan i j = -1) :
    E k C t i ^ 2 * E k C t j -
        (((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) + (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          (E k C t i * E k C t j * E k C t i) +
      E k C t j * E k C t i ^ 2 = 0 := by
  have hn : C.serreExp i j = 2 := by
    rw [CartanDatum.serreExp, h]
    rfl
  rw [← qSerre_two_eq, ← hn]
  exact qSerre_E k C t hij

/-- The quantum Serre relation written out for `a_ij = -1`:
`F_i² F_j - (q_i + q_i⁻¹) F_i F_j F_i + F_j F_i² = 0`, with `q_i = q ^ d_i`. -/
theorem serre_F_of_cartan_eq_neg_one {i j : I} (hij : i ≠ j) (h : C.cartan i j = -1) :
    F k C t i ^ 2 * F k C t j -
        (((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) + (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          (F k C t i * F k C t j * F k C t i) +
      F k C t j * F k C t i ^ 2 = 0 := by
  have hn : C.serreExp i j = 2 := by
    rw [CartanDatum.serreExp, h]
    rfl
  rw [← qSerre_two_eq, ← hn]
  exact qSerre_F k C t hij

/-- In type `B₂` the long simple root `i = 1` has `d_i = 2` and `a_10 = -1`, so the relation is
at `q ^ 2`: `E_1² E_0 - (q² + q⁻²) E_1 E_0 E_1 + E_0 E_1² = 0`. -/
theorem serre_E_typeB2 :
    E k CartanDatum.typeB2 t 1 ^ 2 * E k CartanDatum.typeB2 t 0 -
        (((q k t ^ 2 : (k⟦X⟧)ˣ) : k⟦X⟧) + (((q k t ^ 2)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          (E k CartanDatum.typeB2 t 1 * E k CartanDatum.typeB2 t 0 *
            E k CartanDatum.typeB2 t 1) +
      E k CartanDatum.typeB2 t 0 * E k CartanDatum.typeB2 t 1 ^ 2 = 0 :=
  serre_E_of_cartan_eq_neg_one k CartanDatum.typeB2 t (by decide) (by decide)

/-- `K_i E_j = q_i^{a_ij} E_j K_i`. -/
theorem K_mul_E_eq (i j : I) : (K k C t i : UhB k C t) * E k C t j =
    (((q k t ^ C.d i) ^ C.cartan i j : (k⟦X⟧)ˣ) : k⟦X⟧) • (E k C t j * K k C t i) :=
  K_mul_E k C t i j

/-- `K_i F_j = q_i^{-a_ij} F_j K_i`. -/
theorem K_mul_F_eq (i j : I) : (K k C t i : UhB k C t) * F k C t j =
    (((q k t ^ C.d i) ^ (-C.cartan i j) : (k⟦X⟧)ˣ) : k⟦X⟧) • (F k C t j * K k C t i) :=
  K_mul_F k C t i j

/-- `K_i` commutes with `H_j`. -/
theorem K_mul_H_comm (i j : I) :
    (K k C t i : UhB k C t) * H k C t j = H k C t j * K k C t i :=
  (K_commute_H k C t i j).eq

/-- In the normalisation with symmetrised Cartan generators `H_α = d_i • H_i` the relation
between the `H`s and the `E`s reads `[H_α, E_β] = (α, β) E_β`, with `(α, β) = d_i a_ij`. -/
theorem commutator_nsmul_H_E (i j : I) :
    (C.d i • H k C t i) * E k C t j - E k C t j * (C.d i • H k C t i) =
      C.pairing i j • E k C t j := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, commutator_H_E, CartanDatum.pairing,
    mul_smul, natCast_zsmul]

/-- The convention with `q` and `K_i` inverted: in the algebra at the parameter `-t` the inverse
of `K_i` is the exponential `e^{d_i t h H_i}`, the value at `H_i` of the exponential series of
`d_i t h T`. -/
theorem K_neg_inv_eq (i : I) : (((K k C (-t) i)⁻¹ : (UhB k C (-t))ˣ) : UhB k C (-t)) =
    cartanEval k (H k C (-t) i) ((exp (Polynomial k)).subst (cartanArg k (C.d i • t))) :=
  K_neg_inv_eq_cartanEval k C t i

/-- The convention with `q` and `K_i` inverted: the algebra at the parameter `-t` satisfies
`(q_i - q_i⁻¹) [E_i, F_i] = K_i - K_i⁻¹` for `q_i = e^{d_i t h}` and `K_i = e^{d_i t h H_i}`,
the inverses of its own `q ^ d_i` and `K_i`. -/
theorem smul_commutator_E_F_neg (i : I) :
    (((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
        (E k C (-t) i * F k C (-t) i - F k C (-t) i * E k C (-t) i) =
      (((K k C (-t) i)⁻¹ : (UhB k C (-t))ˣ) : UhB k C (-t)) - (K k C (-t) i : UhB k C (-t)) := by
  have h := smul_E_mul_F_sub k C (-t) i
  rw [q_neg_eq, inv_pow, inv_inv] at h
  rw [← neg_sub (K k C (-t) i : UhB k C (-t)), ← h, ← neg_smul, neg_sub]

/-- The `h`-adic quantum group is separated and complete for the `h`-adic topology. -/
theorem isAdicComplete : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (UhB k C t) :=
  inferInstance

/-- The universal property: elements `e i`, `f i`, `h i` of a separated complete
`k⟦X⟧`-algebra that satisfy the defining relations are the images of the generators under a
unique homomorphism of `k⟦X⟧`-algebras. -/
theorem existsUnique_algHom {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] (e f h : I → B)
    (hhh : ∀ i j, h i * h j = h j * h i)
    (hhe : ∀ i j, h i * e j - e j * h i = C.cartan i j • e j)
    (hhf : ∀ i j, h i * f j - f j * h i = -(C.cartan i j • f j))
    (hef : ∀ i, e i * f i - f i * e i = cartanEval k (h i) (cartanSeries k (C.d i • t)))
    (hef' : ∀ i j, i ≠ j → e i * f j = f j * e i)
    (hse : ∀ i j, i ≠ j → qSerre k⟦X⟧ (q k t ^ C.d i) (C.serreExp i j) (e i) (e j) = 0)
    (hsf : ∀ i j, i ≠ j → qSerre k⟦X⟧ (q k t ^ C.d i) (C.serreExp i j) (f i) (f j) = 0) :
    ∃! φ : UhB k C t →ₐ[k⟦X⟧] B,
      (∀ i, φ (E k C t i) = e i) ∧ (∀ i, φ (F k C t i) = f i) ∧ ∀ i, φ (H k C t i) = h i := by
  have hrel := preEval_eq_zero_of_relations (k := k) (C := C) (t := t) e f h hhh hhe hhf hef
    hef' hse hsf
  refine ⟨lift k C t e f h hrel, ⟨lift_E e f h hrel, lift_F e f h hrel, lift_H e f h hrel⟩,
    fun ψ hψ => hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_⟩
  · rw [hψ.1, lift_E]
  · rw [hψ.2.1, lift_F]
  · rw [hψ.2.2, lift_H]

/-- When `a_ij = 0` the quantum Serre element of `x` and `y` in the ambient ring is the
commutator `x y - y x`. -/
theorem preSerre_of_cartan_eq_zero {i j : I} (h : C.cartan i j = 0) (x y : Pre k I) :
    preSerre k t C i j x y = x * y - y * x := by
  have hn : C.serreExp i j = 1 := by
    rw [CartanDatum.serreExp, h]
    rfl
  rw [preSerre, hn, Finset.sum_range_succ, Finset.sum_range_one]
  simp [qBinomial_zero_right, qBinomial_self, sub_eq_add_neg]

/-- When `a_ij = -1` the quantum Serre element of `x` and `y` in the ambient ring is
`x² y - (q_i + q_i⁻¹) x y x + y x²`, with `q_i = q ^ d_i`. -/
theorem preSerre_of_cartan_eq_neg_one {i j : I} (h : C.cartan i j = -1) (x y : Pre k I) :
    preSerre k t C i j x y = x ^ 2 * y -
      preScalar k (((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) + (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) *
        (x * y * x) + y * x ^ 2 := by
  have hn : C.serreExp i j = 2 := by
    rw [CartanDatum.serreExp, h]
    rfl
  have h1 : qBinomial (q k t ^ C.d i) 2 1 =
      ((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) + (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) := by
    rw [qBinomial_one_right]
    exact qInt_two _
  rw [preSerre, hn, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [qBinomial_zero_right, qBinomial_self, h1, pow_zero, pow_one, mul_one, one_mul,
    map_one, neg_mul, map_neg, Nat.sub_zero, Nat.sub_self, Nat.reduceSub, even_two,
    Even.neg_pow, one_pow]
  abel

end Relations

section Classical

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- For `s = 0` the series `sinh(X T s) / sinh(X s)` is `T`. -/
theorem cartanSeries_zero : cartanSeries k 0 = PowerSeries.C Polynomial.X := by
  have h1 : invOfUnit (1 : k⟦X⟧) 1 = 1 := by
    have h := mul_invOfUnit (1 : k⟦X⟧) 1 (by simp)
    rwa [one_mul] at h
  rw [cartanSeries, cartanArg, map_zero, mul_zero, mul_zero, sinhc_subst_zero, sinhc_subst_zero,
    h1, map_one, mul_one, mul_one]

/-- At `t = 0`, that is `q = 1`, the relation between `E_i` and `F_i` is the classical one:
`[E_i, F_i] = H_i`. -/
theorem commutator_E_F_zero (i : I) :
    E k C 0 i * F k C 0 i - F k C 0 i * E k C 0 i = H k C 0 i := by
  rw [E_mul_F_sub, cartan_eq_cartanEval, smul_zero, cartanSeries_zero, cartanEval,
    Hadic.seriesEval_C, polyHom_X]

/-- At `t = 0` the elements `K_i` are `1`. -/
theorem K_zero (i : I) : (K k C 0 i : UhB k C 0) = 1 := by
  rw [K_eq_cartanEval, smul_zero, cartanArg, map_zero, mul_zero, exp_subst_zero, map_one]

/-- The element `K_i = e^{d_i t h H_i}` to first order in `h`: it is
`1 + d_i t h H_i` up to a multiple of `h ^ 2`. -/
theorem exists_K_eq (i : I) : ∃ y : UhB k C t, (K k C t i : UhB k C t) =
    1 + (X * (C.d i • t) : k⟦X⟧) • H k C t i + (X ^ 2 : k⟦X⟧) • y := by
  obtain ⟨u, hu⟩ := exists_exp_eq_one_add_X_add (Polynomial k)
  have hs : HasSubst (cartanArg k (C.d i • t)) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_cartanArg k _)
  have ha : cartanEval k (H k C t i) (cartanArg k (C.d i • t)) =
      (X * (C.d i • t) : k⟦X⟧) • H k C t i := by
    rw [cartanArg, map_mul, map_mul, cartanEval_map_C, cartanEval, Hadic.seriesEval_X,
      Hadic.seriesEval_C, polyHom_X, smul_one_mul, ← Algebra.commutes, ← Algebra.smul_def,
      smul_smul, mul_comm]
  refine ⟨(C.d i • t) ^ 2 • (H k C t i * H k C t i *
    cartanEval k (H k C t i) (u.subst (cartanArg k (C.d i • t)))), ?_⟩
  rw [K_eq_cartanEval, hu, subst_add hs, subst_add hs, subst_mul hs, subst_pow hs, subst_X hs,
    ← coe_substAlgHom hs, map_one, coe_substAlgHom hs, map_add, map_add, map_one, map_mul,
    map_pow, ha, smul_pow, smul_mul_assoc, smul_smul, mul_pow, pow_two (H k C t i)]

end Classical

section RankOne

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum (Fin 1)) (t : k⟦X⟧)

/-- The vector representation of `U_h(𝔰𝔩₂)`, and of `U_h` for every Cartan datum of rank one:
there is a homomorphism of `k⟦X⟧`-algebras to the `2 × 2` matrices over `k⟦X⟧` that sends `E`,
`F`, `H` to the matrices `e₁₂`, `e₂₁`, `diag(1, -1)`. -/
theorem exists_algHom_matrix :
    ∃ ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧,
      ρ (E k C t 0) = !![0, 1; 0, 0] ∧ ρ (F k C t 0) = !![0, 0; 1, 0] ∧
        ρ (H k C t 0) = !![1, 0; 0, -1] :=
  ⟨rankOneRep k C t, rankOneRep_E k C t 0, rankOneRep_F k C t 0, rankOneRep_H k C t 0⟩

/-- In a representation on `k⟦X⟧²` in which `H` acts by `diag(1, -1)`, the element
`K = e^{d t h H}` acts by `diag(q_0, q_0⁻¹)` with `q_0 = q ^ d`. -/
theorem algHom_K_of_matrix (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hH : ρ (H k C t 0) = !![1, 0; 0, -1]) :
    ρ (K k C t 0 : UhB k C t) =
      !![((q k t ^ C.d 0 : (k⟦X⟧)ˣ) : k⟦X⟧), 0; 0, (((q k t ^ C.d 0)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)] := by
  have h1 : (Polynomial.evalRingHom (1 : k)).comp Polynomial.C = RingHom.id k := by
    ext c
    simp
  have h2 : (Polynomial.evalRingHom (-1 : k)).comp Polynomial.C = RingHom.id k := by
    ext c
    simp
  rw [K_eq_cartanEval, map_cartanEval, hH, rankOneH_eq, cartanEval_diagonal, q_pow_val,
    q_pow_inv_val]
  ext a b : 1
  fin_cases a <;> fin_cases b <;>
    simp [map_exp_subst_cartanArg, h1, h2]

/-- The vector representation sends `K` to `diag(q_0, q_0⁻¹)`, with `q_0 = q ^ d`: the series
`K = e^{d t h H}` is the exponential of `d t h H`, not of `-d t h H`. -/
theorem exists_algHom_matrix_K :
    ∃ ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧,
      ρ (E k C t 0) = !![0, 1; 0, 0] ∧ ρ (F k C t 0) = !![0, 0; 1, 0] ∧
        ρ (H k C t 0) = !![1, 0; 0, -1] ∧
          ρ (K k C t 0 : UhB k C t) =
            !![((q k t ^ C.d 0 : (k⟦X⟧)ˣ) : k⟦X⟧), 0;
              0, (((q k t ^ C.d 0)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)] := by
  obtain ⟨ρ, hE, hF, hH⟩ := exists_algHom_matrix k C t
  exact ⟨ρ, hE, hF, hH, algHom_K_of_matrix k C t ρ hH⟩

/-- The value at `T = 2` of the series `sinh(h T s) / sinh(h s)` is `e^{h s} + e^{-h s}`, the
quantum integer `[2]` at `e^{h s}`. -/
theorem map_eval_two_cartanSeries (s : k⟦X⟧) :
    PowerSeries.map (Polynomial.evalRingHom (2 : k)) (cartanSeries k s) =
      (exp k).subst (X * s) + (exp k).subst (-(X * s)) := by
  have h1 : (Polynomial.evalRingHom (1 : k)).comp Polynomial.C =
      (Polynomial.evalRingHom (2 : k)).comp Polynomial.C := by
    ext c
    simp
  have hid : (Polynomial.evalRingHom (1 : k)).comp Polynomial.C = RingHom.id k := by
    ext c
    simp
  have hX : (Polynomial.evalRingHom (2 : k)) Polynomial.X =
      (Polynomial.evalRingHom (1 : k)) Polynomial.X +
        (Polynomial.evalRingHom (1 : k)) Polynomial.X := by
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X]
    norm_num
  rw [map_cartanSeries_add _ _ _ s h1 h1 hX, map_eval_one_cartanSeries, one_mul, mul_one,
    map_exp_subst_cartanArg, map_exp_subst_neg_cartanArg, hid, PowerSeries.map_id]
  simp [add_comm]

/-- The adjoint representation of `U_h(𝔰𝔩₂)`, and its analogue for every Cartan datum of rank
one: there is a homomorphism of `k⟦X⟧`-algebras to the `3 × 3` matrices over `k⟦X⟧` that sends
`H` to `diag(2, 0, -2)`, `E` to `e₁₂ + [2] e₂₃` and `F` to `[2] e₂₁ + e₃₂`, where
`[2] = q_0 + q_0⁻¹` is the quantum integer at `q_0 = q ^ d`: in it
`[E, F] = diag([2], 0, -[2])`, which is `diag(2, 0, -2)` only for `q_0 + q_0⁻¹ = 2`. -/
theorem exists_algHom_matrix_three :
    ∃ ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧,
      ρ (E k C t 0) = !![0, 1, 0;
        0, 0, ((q k t ^ C.d 0 : (k⟦X⟧)ˣ) : k⟦X⟧) + (((q k t ^ C.d 0)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧);
        0, 0, 0] ∧
      ρ (F k C t 0) = !![0, 0, 0;
        ((q k t ^ C.d 0 : (k⟦X⟧)ˣ) : k⟦X⟧) + (((q k t ^ C.d 0)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧), 0, 0;
        0, 1, 0] ∧
      ρ (H k C t 0) = !![2, 0, 0; 0, 0, 0; 0, 0, -2] := by
  have hH : (!![2, 0, 0; 0, 0, 0; 0, 0, -2] : Matrix (Fin 3) (Fin 3) k⟦X⟧) =
      Matrix.diagonal fun i => (PowerSeries.C (![2, 0, -2] i : k) : k⟦X⟧) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp <;> exact (map_ofNat (PowerSeries.C (R := k)) 2).symm
  have h0 : ∀ s : k⟦X⟧,
      PowerSeries.map (Polynomial.evalRingHom (0 : k)) (cartanSeries k s) = 0 := fun s => by
    rw [map_cartanSeries]
    simp
  have hneg : ∀ s : k⟦X⟧,
      PowerSeries.map (Polynomial.evalRingHom (-2 : k)) (cartanSeries k s) =
        -((exp k).subst (X * s) + (exp k).subst (-(X * s))) := fun s => by
    rw [← map_eval_two_cartanSeries]
    refine map_cartanSeries_neg _ _ s ?_ ?_
    · ext c
      simp
    · simp
  have hrel : ∀ r ∈ relators k t C,
      preEval k (fun _ : Fin 1 => (!![0, 1, 0;
          0, 0, ((q k t ^ C.d 0 : (k⟦X⟧)ˣ) : k⟦X⟧) + (((q k t ^ C.d 0)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧);
          0, 0, 0] : Matrix (Fin 3) (Fin 3) k⟦X⟧))
        (fun _ => !![0, 0, 0;
          ((q k t ^ C.d 0 : (k⟦X⟧)ˣ) : k⟦X⟧) + (((q k t ^ C.d 0)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧), 0, 0;
          0, 1, 0])
        (fun _ => !![2, 0, 0; 0, 0, 0; 0, 0, -2]) r = 0 := by
    refine preEval_eq_zero_of_relations _ _ _ (fun _ _ => rfl) (fun i j => ?_) (fun i j => ?_)
      (fun i => ?_) (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
    · rw [Subsingleton.elim j i, C.cartan_diag]
      ext a b : 1
      fin_cases a <;> fin_cases b <;> first | (simp; done) | (simp; ring)
    · rw [Subsingleton.elim j i, C.cartan_diag]
      ext a b : 1
      fin_cases a <;> fin_cases b <;> first | (simp; done) | (simp; ring)
    · rw [hH, cartanEval_diagonal, Subsingleton.elim i 0, q_pow_val, q_pow_inv_val]
      ext a b : 1
      fin_cases a <;> fin_cases b <;>
        simp [map_eval_two_cartanSeries, h0, hneg]
  exact ⟨lift k C t _ _ _ hrel, lift_E _ _ _ hrel 0, lift_F _ _ _ hrel 0, lift_H _ _ _ hrel 0⟩

/-- The generators of `U_h(𝔰𝔩₂)` are not zero. -/
theorem generators_ne_zero [Nontrivial k] :
    E k C t 0 ≠ 0 ∧ F k C t 0 ≠ 0 ∧ H k C t 0 ≠ 0 := by
  obtain ⟨ρ, hE, hF, hH⟩ := exists_algHom_matrix k C t
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, map_zero] at hE
    simpa using congrFun (congrFun hE 0) 1
  · rw [h, map_zero] at hF
    simpa using congrFun (congrFun hF 1) 0
  · rw [h, map_zero] at hH
    simpa using congrFun (congrFun hH 0) 0

/-- The algebra `U_h(𝔰𝔩₂)` is not commutative. -/
theorem E_mul_F_ne [Nontrivial k] : E k C t 0 * F k C t 0 ≠ F k C t 0 * E k C t 0 := by
  obtain ⟨ρ, hE, hF, hH⟩ := exists_algHom_matrix k C t
  intro h
  have h1 := congrArg ρ h
  rw [map_mul, map_mul, hE, hF] at h1
  simpa using congrFun (congrFun h1 0) 0

/-- At `q = e^h` over `ℚ` the element `K` of `U_h(𝔰𝔩₂)` is not `1`. -/
theorem K_ne_one : (K ℚ (CartanDatum.typeA 1) 1 0 : UhB ℚ (CartanDatum.typeA 1) 1) ≠ 1 := by
  obtain ⟨ρ, -, -, hH⟩ := exists_algHom_matrix ℚ (CartanDatum.typeA 1) 1
  intro h
  have h1 := algHom_K_of_matrix ℚ (CartanDatum.typeA 1) 1 ρ hH
  rw [h, map_one] at h1
  have h2 := congrArg (coeff 1) (congrFun (congrFun h1 0) 0)
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [hd, pow_one] at h2
  simp [coeff_one_q] at h2

end RankOne

section Hopf

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- The coproduct of the Hopf algebra structure of `U_h(𝔤)` on the generators:
`Δ(E_i) = E_i ⊗̂ 1 + K_i ⊗̂ E_i`, `Δ(F_i) = F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i` and
`Δ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`. -/
theorem comul_generators (i : I) :
    comul k C t (E k C t i) =
        Hadic.tmul k (E k C t i) 1 + Hadic.tmul k (K k C t i : UhB k C t) (E k C t i) ∧
      comul k C t (F k C t i) =
        Hadic.tmul k (F k C t i) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) +
          Hadic.tmul k 1 (F k C t i) ∧
      comul k C t (H k C t i) = Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i) :=
  ⟨comul_E k C t i, comul_F k C t i, comul_H k C t i⟩

/-- The antipode of the Hopf algebra structure of `U_h(𝔤)` on the generators:
`S(E_i) = -K_i⁻¹ E_i`, `S(F_i) = -F_i K_i` and `S(H_i) = -H_i`. -/
theorem antipode_generators (i : I) :
    antipode k C t (E k C t i) = -((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i) ∧
      antipode k C t (F k C t i) = -(F k C t i * (K k C t i : UhB k C t)) ∧
      antipode k C t (H k C t i) = -H k C t i :=
  ⟨antipode_E k C t i, antipode_F k C t i, antipode_H k C t i⟩

/-- The counit of the Hopf algebra structure of `U_h(𝔤)` on the generators:
`ε(E_i) = ε(F_i) = ε(H_i) = 0`. -/
theorem counit_generators_eq_zero (i : I) :
    counit k C t (E k C t i) = 0 ∧ counit k C t (F k C t i) = 0 ∧
      counit k C t (H k C t i) = 0 :=
  ⟨counit_E k C t i, counit_F k C t i, counit_H k C t i⟩

/-- The elements `K_i` are group-like: `Δ(K_i) = K_i ⊗̂ K_i`, `ε(K_i) = 1` and
`S(K_i) = K_i⁻¹`. -/
theorem K_groupLike (i : I) :
    comul k C t (K k C t i : UhB k C t) =
        Hadic.tmul k (K k C t i : UhB k C t) (K k C t i : UhB k C t) ∧
      counit k C t (K k C t i : UhB k C t) = 1 ∧
      antipode k C t (K k C t i : UhB k C t) = (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) :=
  ⟨comul_K k C t i, counit_K k C t i, antipode_K k C t i⟩

/-- The square of the antipode on `E_i` is conjugation by `K_i⁻¹`, that is multiplication by
`q_i⁻²`: `S²(E_i) = K_i⁻¹ E_i K_i = q_i⁻² E_i`, with `q_i = q ^ d_i`. -/
theorem antipode_antipode_E_eq_smul (i : I) :
    antipode k C t (antipode k C t (E k C t i)) =
        (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i * (K k C t i : UhB k C t) ∧
      antipode k C t (antipode k C t (E k C t i)) =
        (((q k t ^ C.d i) ^ (-2 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) • E k C t i := by
  refine ⟨antipode_antipode_E k C t i, ?_⟩
  rw [antipode_antipode_E, K_inv_mul_E, smul_mul_assoc, mul_assoc, Units.inv_mul, mul_one,
    C.cartan_diag]

end Hopf

section Automorphisms

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- The Cartan involution: there is a homomorphism of `k⟦X⟧`-algebras `ω` of `U_h(𝔤)` with
`ω(E_i) = F_i`, `ω(F_i) = E_i` and `ω(H_i) = -H_i`; it is an involution and inverts the
elements `K_i`. -/
theorem exists_algHom_omega :
    ∃ ω : UhB k C t →ₐ[k⟦X⟧] UhB k C t,
      (∀ i, ω (E k C t i) = F k C t i) ∧ (∀ i, ω (F k C t i) = E k C t i) ∧
        (∀ i, ω (H k C t i) = -H k C t i) ∧ ω.comp ω = AlgHom.id k⟦X⟧ (UhB k C t) ∧
          ∀ i, ω (K k C t i : UhB k C t) = (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) :=
  ⟨omegaHom k C t, omegaHom_E k C t, omegaHom_F k C t, omegaHom_H k C t,
    omegaHom_comp_omegaHom k C t, omegaHom_K k C t⟩

/-- The anti-automorphism `τ`: there is a homomorphism of `k⟦X⟧`-algebras from `U_h(𝔤)` to its
opposite algebra that fixes the `E_i` and the `F_i` and sends `H_i` to `-H_i`; it inverts the
elements `K_i`. -/
theorem exists_algHom_op_tau :
    ∃ τ : UhB k C t →ₐ[k⟦X⟧] (UhB k C t)ᵐᵒᵖ,
      (∀ i, τ (E k C t i) = MulOpposite.op (E k C t i)) ∧
        (∀ i, τ (F k C t i) = MulOpposite.op (F k C t i)) ∧
          (∀ i, τ (H k C t i) = MulOpposite.op (-H k C t i)) ∧
            ∀ i, τ (K k C t i : UhB k C t) =
              MulOpposite.op (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) :=
  ⟨tauHom k C t, tauHom_E k C t, tauHom_F k C t, tauHom_H k C t, tauHom_K k C t⟩

/-- The grading by the root lattice, with `E_i` of degree `α_i`, `F_i` of degree `-α_i` and
`H_i` of degree `0`, in the form of the torus action: for units `c_i` of `k⟦X⟧` there is a
homomorphism of `k⟦X⟧`-algebras of `U_h(𝔤)` with `E_i ↦ c_i E_i`, `F_i ↦ c_i⁻¹ F_i` and
`H_i ↦ H_i`; it fixes the elements `K_i`. -/
theorem exists_algHom_torus (c : I → (k⟦X⟧)ˣ) :
    ∃ θ : UhB k C t →ₐ[k⟦X⟧] UhB k C t,
      (∀ i, θ (E k C t i) = (c i : k⟦X⟧) • E k C t i) ∧
        (∀ i, θ (F k C t i) = (((c i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) • F k C t i) ∧
          (∀ i, θ (H k C t i) = H k C t i) ∧
            ∀ i, θ (K k C t i : UhB k C t) = (K k C t i : UhB k C t) := by
  have hrel : ∀ r ∈ relators k t C,
      preEval k (fun i => (c i : k⟦X⟧) • E k C t i)
        (fun i => (((c i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) • F k C t i) (H k C t) r = 0 := by
    refine preEval_eq_zero_of_relations _ _ _ (fun i j => H_mul_H k C t i j) (fun i j => ?_)
      (fun i j => ?_) (fun i => ?_) (fun i j hij => ?_) (fun i j hij => ?_) (fun i j hij => ?_)
    · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, H_mul_E_sub, smul_comm]
    · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, H_mul_F_sub, smul_neg, smul_comm]
    · rw [smul_mul_smul_comm, smul_mul_smul_comm, Units.mul_inv, Units.inv_mul, one_smul,
        one_smul, E_mul_F_sub, cartan_eq_cartanEval]
    · rw [smul_mul_smul_comm, smul_mul_smul_comm, E_mul_F_of_ne k C t hij, mul_comm]
    · rw [qSerre_smul_smul, qSerre_E k C t hij, smul_zero]
    · rw [qSerre_smul_smul, qSerre_F k C t hij, smul_zero]
  refine ⟨lift k C t _ _ _ hrel, fun i => lift_E _ _ _ hrel i, fun i => lift_F _ _ _ hrel i,
    fun i => lift_H _ _ _ hrel i, fun i => ?_⟩
  rw [K_eq_cartanEval, map_cartanEval, lift_H]

/-- The parameters `t` and `-t` give the same relations: the generators of the algebra at `-t`
satisfy the relations at `t`, so that there is a homomorphism of `k⟦X⟧`-algebras from
`U_h(𝔤)` at `t` to `U_h(𝔤)` at `-t` that preserves the generators `E_i`, `F_i`, `H_i`; it sends
`K_i` to the inverse of the `K_i` of the algebra at `-t`, and it is bijective. -/
theorem exists_algHom_neg :
    ∃ φ : UhB k C t →ₐ[k⟦X⟧] UhB k C (-t),
      (∀ i, φ (E k C t i) = E k C (-t) i) ∧ (∀ i, φ (F k C t i) = F k C (-t) i) ∧
        (∀ i, φ (H k C t i) = H k C (-t) i) ∧
          (∀ i, φ (K k C t i : UhB k C t) =
            (((K k C (-t) i)⁻¹ : (UhB k C (-t))ˣ) : UhB k C (-t))) ∧ Function.Bijective φ :=
  ⟨negHom k C t, negHom_E k C t, negHom_F k C t, negHom_H k C t, negHom_K k C t,
    negHom_bijective k C t⟩

variable {t}

/-- The bar involution `ι_bar`: for a parameter `t` that is even in `h`, for example a constant,
there is a ring homomorphism `ι` of `U_h(𝔤)` that is semilinear over the substitution `h ↦ -h`
of `k⟦X⟧` and fixes `E_i`, `F_i` and `H_i`; it inverts the `K_i` and it is an involution. -/
theorem exists_ringHom_bar (ht : evalNegHom t = t) :
    ∃ ι : UhB k C t →+* UhB k C t,
      (∀ (r : k⟦X⟧) (u : UhB k C t), ι (r • u) = evalNegHom r • ι u) ∧
        (∀ i, ι (E k C t i) = E k C t i) ∧ (∀ i, ι (F k C t i) = F k C t i) ∧
          (∀ i, ι (H k C t i) = H k C t i) ∧
            (∀ i, ι (K k C t i : UhB k C t) = (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) ∧
              ∀ u, ι (ι u) = u :=
  exists_barHom k C ht

/-- A ring homomorphism of `U_h(𝔤)` that is semilinear over the substitution `h ↦ -h` is
determined by its values on `E_i`, `F_i` and `H_i`; in particular the bar involution is
unique. -/
theorem ringHom_ext_evalNegHom {ψ₁ ψ₂ : UhB k C t →+* UhB k C t}
    (h₁ : ∀ (r : k⟦X⟧) (u : UhB k C t), ψ₁ (r • u) = evalNegHom r • ψ₁ u)
    (h₂ : ∀ (r : k⟦X⟧) (u : UhB k C t), ψ₂ (r • u) = evalNegHom r • ψ₂ u)
    (hE : ∀ i, ψ₁ (E k C t i) = ψ₂ (E k C t i)) (hF : ∀ i, ψ₁ (F k C t i) = ψ₂ (F k C t i))
    (hH : ∀ i, ψ₁ (H k C t i) = ψ₂ (H k C t i)) : ψ₁ = ψ₂ :=
  ringHom_ext_of_evalNegHom k C h₁ h₂ hE hF hH

end Automorphisms

section Sources

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- Relation (49) of Habiro and Lê in their notation: the elements `H_α = d_i • H_i` commute. -/
theorem nsmul_H_mul_nsmul_H_comm (i j : I) :
    (C.d i • H k C t i) * (C.d j • H k C t j) = (C.d j • H k C t j) * (C.d i • H k C t i) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, H_mul_H k C t i j, mul_comm]

/-- The second half of relation (50) of Habiro and Lê in their notation:
`[H_α, F_β] = -(α, β) F_β` for `H_α = d_i • H_i` and `(α, β) = d_i a_ij`. -/
theorem commutator_nsmul_H_F (i j : I) :
    (C.d i • H k C t i) * F k C t j - F k C t j * (C.d i • H k C t i) =
      -(C.pairing i j • F k C t j) := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, H_mul_F_sub k C t i j, CartanDatum.pairing,
    mul_smul, natCast_zsmul, smul_neg]

/-- The `v = e^{h/2}` of Habiro and Lê is `q` at `t = 1/2`: its coefficients are
`(1/2)^n / n!`. -/
theorem coeff_q_half (n : ℕ) :
    coeff n (q ℚ (PowerSeries.C (1 / 2 : ℚ)) : ℚ⟦X⟧) = (1 / 2 : ℚ) ^ n / n.factorial := by
  have h := rescale_eq_subst (1 / 2 : ℚ) (exp ℚ)
  rw [smul_eq_C_mul, mul_comm] at h
  rw [q_val, ← h, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

/-- At `t = 1/2` the element `K_i` is the `K_α = exp (h H_α / 2)` of Habiro and Lê, for
`H_α = d_i • H_i`. -/
theorem K_half_eq_exp (i : I) :
    (K k C (PowerSeries.C (algebraMap ℚ k (1 / 2))) i :
        UhB k C (PowerSeries.C (algebraMap ℚ k (1 / 2)))) =
      Hadic.exp k ((X * PowerSeries.C (algebraMap ℚ k (1 / 2)) : k⟦X⟧) •
        (C.d i • H k C (PowerSeries.C (algebraMap ℚ k (1 / 2))) i)) := by
  rw [K_eq_exp]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul k⟦X⟧ (C.d i) (H k C _ i), smul_smul, nsmul_eq_mul]
  congr 1
  ring

/-- Relation (51) of Habiro and Lê at `t = 1/2`, in their notation:
`(v_α - v_α⁻¹) (E_α F_β - F_β E_α) = δ_αβ (K_α - K_α⁻¹)` for `v = e^{h/2}` and
`v_α = v ^ d_α`. -/
theorem smul_commutator_E_F_half [DecidableEq I] (i j : I) :
    (((q k (PowerSeries.C (algebraMap ℚ k (1 / 2))) ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) -
        (((q k (PowerSeries.C (algebraMap ℚ k (1 / 2))) ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
        (E k C (PowerSeries.C (algebraMap ℚ k (1 / 2))) i *
            F k C (PowerSeries.C (algebraMap ℚ k (1 / 2))) j -
          F k C (PowerSeries.C (algebraMap ℚ k (1 / 2))) j *
            E k C (PowerSeries.C (algebraMap ℚ k (1 / 2))) i) =
      if i = j then (K k C (PowerSeries.C (algebraMap ℚ k (1 / 2))) i :
          UhB k C (PowerSeries.C (algebraMap ℚ k (1 / 2)))) -
        (((K k C (PowerSeries.C (algebraMap ℚ k (1 / 2))) i)⁻¹ :
          (UhB k C (PowerSeries.C (algebraMap ℚ k (1 / 2))))ˣ) :
            UhB k C (PowerSeries.C (algebraMap ℚ k (1 / 2)))) else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    exact smul_E_mul_F_sub k C _ i
  · rw [if_neg hij, E_mul_F_of_ne k C _ hij, sub_self, smul_zero]

/-- Relation (52) of Habiro and Lê in their notation, the sum written out:
`∑_{s=0}^{r} (-1)^s [r choose s]_α E_α^{r-s} E_β E_α^s = 0` with `r = 1 - a_αβ`, the Gaussian
binomial coefficients being taken at `v_α = v ^ d_α`. -/
theorem sum_serre_E {i j : I} (hij : i ≠ j) :
    ∑ s ∈ Finset.range (C.serreExp i j + 1),
      ((-1 : k⟦X⟧) ^ s * qBinomial (q k t ^ C.d i) (C.serreExp i j) s) •
        (E k C t i ^ (C.serreExp i j - s) * E k C t j * E k C t i ^ s) = 0 :=
  qSerre_E k C t hij

/-- Relation (53) of Habiro and Lê in their notation, the sum written out: the same sum in the
`F`s. -/
theorem sum_serre_F {i j : I} (hij : i ≠ j) :
    ∑ s ∈ Finset.range (C.serreExp i j + 1),
      ((-1 : k⟦X⟧) ^ s * qBinomial (q k t ^ C.d i) (C.serreExp i j) s) •
        (F k C t i ^ (C.serreExp i j - s) * F k C t j * F k C t i ^ s) = 0 :=
  qSerre_F k C t hij

/-- At `t = 1` the element `K_i` is the `K_i = e^{h d_i H_i}` of Lyubashenko. -/
theorem K_one_eq_exp (i : I) :
    (K k C 1 i : UhB k C 1) = Hadic.exp k ((X : k⟦X⟧) • (C.d i • H k C 1 i)) := by
  rw [K_eq_exp]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul k⟦X⟧ (C.d i) (H k C _ i), smul_smul, nsmul_eq_mul, mul_one]

/-- At `t = -1` the inverse of `K_i` is the `K_i = e^{h d_i H_i}` of Lyubashenko. -/
theorem K_neg_one_inv_eq_exp (i : I) :
    (((K k C (-1) i)⁻¹ : (UhB k C (-1))ˣ) : UhB k C (-1)) =
      Hadic.exp k ((X : k⟦X⟧) • (C.d i • H k C (-1) i)) := by
  rw [K_inv_eq_exp]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul k⟦X⟧ (C.d i) (H k C _ i), smul_smul, nsmul_eq_mul]
  congr 1
  ring

end Sources

section BaseRing

/-- Habiro and Lê's algebra is given back at `k = ℂ`, `t = 1/2`: elements `e`, `f`, `hα` of a
complete `ℂ⟦X⟧`-algebra without `X`-torsion that satisfy (49)–(53) in their notation, with
`v = e^{h/2}`, `v_α = v ^ d_α`, `(α, β) = d_α a_αβ` and `K_α = exp (h H_α / 2)`, come from exactly
one homomorphism out of `UhB ℂ C (1/2)` that sends `d_α • H` to `hα`. -/
theorem existsUnique_algHom_source {I : Type*} [DecidableEq I] (C : CartanDatum I) {B : Type*}
    [Ring B] [Algebra ℂ⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : ℂ⟦X⟧)}) B]
    (hB : ∀ b : B, (X : ℂ⟦X⟧) • b = 0 → b = 0) (e f hα : I → B)
    (h49 : ∀ i j, hα i * hα j = hα j * hα i)
    (h50E : ∀ i j, hα i * e j - e j * hα i = C.pairing i j • e j)
    (h50F : ∀ i j, hα i * f j - f j * hα i = -(C.pairing i j • f j))
    (h51 : ∀ i j,
      (((q ℂ (PowerSeries.C (1 / 2)) ^ C.d i : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) -
          (((q ℂ (PowerSeries.C (1 / 2)) ^ C.d i)⁻¹ : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧)) •
          (e i * f j - f j * e i) =
        if i = j then Hadic.exp ℂ ((X * PowerSeries.C (1 / 2) : ℂ⟦X⟧) • hα i) -
          Hadic.exp ℂ ((X * -PowerSeries.C (1 / 2) : ℂ⟦X⟧) • hα i) else 0)
    (h52 : ∀ i j, i ≠ j →
      qSerre ℂ⟦X⟧ (q ℂ (PowerSeries.C (1 / 2)) ^ C.d i) (C.serreExp i j) (e i) (e j) = 0)
    (h53 : ∀ i j, i ≠ j →
      qSerre ℂ⟦X⟧ (q ℂ (PowerSeries.C (1 / 2)) ^ C.d i) (C.serreExp i j) (f i) (f j) = 0) :
    ∃! φ : UhB ℂ C (PowerSeries.C (1 / 2)) →ₐ[ℂ⟦X⟧] B,
      (∀ i, φ (E ℂ C _ i) = e i) ∧ (∀ i, φ (F ℂ C _ i) = f i) ∧
        ∀ i, φ (C.d i • H ℂ C _ i) = hα i := by
  set t : ℂ⟦X⟧ := PowerSeries.C (1 / 2) with ht
  set c : I → ℂ⟦X⟧ := fun i => PowerSeries.C ((C.d i : ℂ)⁻¹) with hc
  set h : I → B := fun i => c i • hα i with hh
  have hd : ∀ i, (C.d i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hcd : ∀ i, c i * (C.d i : ℂ⟦X⟧) = 1 := fun i => by
    rw [hc, ← map_natCast (PowerSeries.C (R := ℂ)), ← map_mul, inv_mul_cancel₀ (hd i), map_one]
  have hback : ∀ i, C.d i • h i = hα i := fun i => by
    rw [hh, ← Nat.cast_smul_eq_nsmul ℂ⟦X⟧, smul_smul, mul_comm, hcd, one_smul]
  have hpair : ∀ (i j : I) (x : B), c i • (C.pairing i j • x) = C.cartan i j • x := fun i j x => by
    rw [CartanDatum.pairing, ← Int.cast_smul_eq_zsmul ℂ⟦X⟧ ((C.d i : ℤ) * C.cartan i j) x, smul_smul, Int.cast_mul,
      Int.cast_natCast, ← mul_assoc, hcd, one_mul, Int.cast_smul_eq_zsmul]
  have hcancel : ∀ (r : ℂ⟦X⟧) (b : B), r ≠ 0 → r • b = 0 → b = 0 := by
    intro r b hr hrb
    obtain ⟨n, u, hu⟩ : ∃ n : ℕ, ∃ u : (ℂ⟦X⟧)ˣ, r = X ^ n * (u : ℂ⟦X⟧) := by
      refine ⟨r.order.toNat, Unit_of_divided_by_X_pow_order r, ?_⟩
      rw [Unit_of_divided_by_X_pow_order_nonzero hr]
      exact X_pow_order_mul_divXPowOrder.symm
    have hun : (u : ℂ⟦X⟧) • b = 0 := by
      revert hrb
      rw [hu, mul_smul]
      generalize (u : ℂ⟦X⟧) • b = y
      clear hu
      induction n with
      | zero => simp
      | succ n ih => exact fun hy => ih (hB _ (by rwa [smul_smul, ← pow_succ']))
    simpa [smul_smul] using congrArg (fun y => (↑u⁻¹ : ℂ⟦X⟧) • y) hun
  have hs : ∀ i, ((q ℂ t ^ C.d i : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) -
      (((q ℂ t ^ C.d i)⁻¹ : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) ≠ 0 := fun i h0 => by
    have h1 := congrArg (coeff 1) h0
    rw [← q_nsmul_eq, ← q_neg_eq, map_sub, q_coeff_one, q_coeff_one, map_zero] at h1
    simp [ht] at h1
    exact hd i (by exact_mod_cast h1)
  have hexp : ∀ i (ε : ℂ⟦X⟧), (X * (C.d i • ε) : ℂ⟦X⟧) • h i = (X * ε) • hα i := fun i ε => by
    rw [hh, smul_smul, nsmul_eq_mul]
    congr 1
    linear_combination (X * ε) * hcd i
  have hef : ∀ i, e i * f i - f i * e i = cartanEval ℂ (h i) (cartanSeries ℂ (C.d i • t)) := by
    intro i
    refine sub_eq_zero.1 (hcancel _ _ (hs i) ?_)
    have e1 : -cartanArg ℂ (C.d i • t) = cartanArg ℂ (C.d i • -t) := by simp [cartanArg]
    rw [smul_sub, h51 i i, if_pos rfl, q_pow_val, q_pow_inv_val, smul_cartanEval_cartanSeries,
      e1, cartanEval_exp_eq_exp, cartanEval_exp_eq_exp, hexp, hexp, sub_self]
  have hef' : ∀ i j, i ≠ j → e i * f j = f j * e i := fun i j hij => by
    have := h51 i j
    rw [if_neg hij] at this
    exact sub_eq_zero.1 (hcancel _ _ (hs i) this)
  have hrel := preEval_eq_zero_of_relations (k := ℂ) (C := C) (t := t) e f h
    (fun i j => by simp only [hh, smul_mul_smul_comm, mul_comm (c i), h49 i j])
    (fun i j => by
      simp only [hh, smul_mul_assoc, mul_smul_comm, ← smul_sub, h50E i j, hpair])
    (fun i j => by
      simp only [hh, smul_mul_assoc, mul_smul_comm, ← smul_sub, h50F i j, smul_neg, hpair])
    hef hef' h52 h53
  refine ⟨lift ℂ C t e f h hrel, ⟨lift_E e f h hrel, lift_F e f h hrel, fun i => by
    rw [map_nsmul, lift_H, hback]⟩, fun ψ hψ => hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_⟩
  · rw [hψ.1, lift_E]
  · rw [hψ.2.1, lift_F]
  · have h1 := hψ.2.2 i
    rw [map_nsmul, ← hback i, ← Nat.cast_smul_eq_nsmul ℂ⟦X⟧, ← Nat.cast_smul_eq_nsmul ℂ⟦X⟧] at h1
    have h2 := congrArg (fun y => c i • y) h1
    simpa [smul_smul, hcd, lift_H] using h2

end BaseRing

section Scalars

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- The ring of scalars `k⟦X⟧` embeds in `U_h(𝔤)`: the algebra is not trivial and has no
relation between scalars. -/
theorem algebraMap_injective : Function.Injective (algebraMap k⟦X⟧ (UhB k C t)) := by
  intro r s h
  have h1 := congrArg (counit k C t) h
  rwa [AlgHom.commutes, AlgHom.commutes] at h1

end Scalars

end UhB

end QuantumGroup
