import Canon.RepresentationTheory.QuantumGroup.HabiroLe.HAdicRMatrix
import Mathlib.RingTheory.Nilpotent.Exp

noncomputable section

open PowerSeries TensorProduct
open RingQuot (mkAlgHom mkAlgHom_rel)

namespace QuantumGroup

section TruncatedExp

variable {T : Type*} [Ring T] [Algebra ℂ⟦X⟧ T]

theorem truncExp_eq_exp (n : ℕ) (hX : (X ^ n : ℂ⟦X⟧) • (1 : T) = 0) (y : T) :
    letI : Module ℚ T := Module.compHom T ((C : ℂ →+* ℂ⟦X⟧).comp (Rat.castHom ℂ))
    ∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) • y ^ m =
      IsNilpotent.exp ((X : ℂ⟦X⟧) • y) := by
  let : Module ℚ T := Module.compHom T ((C : ℂ →+* ℂ⟦X⟧).comp (Rat.castHom ℂ))
  have hpow : ((X : ℂ⟦X⟧) • y) ^ n = 0 := by
    rw [smul_pow, ← mul_one (y ^ n), ← mul_smul_comm, hX, mul_zero]
  rw [IsNilpotent.exp_eq_sum hpow]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_pow]
  show _ = (C (((m.factorial : ℚ)⁻¹ : ℚ) : ℂ)) • ((X : ℂ⟦X⟧) ^ m • y ^ m)
  rw [smul_smul]
  push_cast
  rfl

theorem truncExp_add (n : ℕ) (hX : (X ^ n : ℂ⟦X⟧) • (1 : T) = 0) {Ω c : T}
    (hc : Commute Ω c) :
    ∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) • (Ω + c) ^ m =
      (∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) • c ^ m) *
        ∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) • Ω ^ m := by
  let : Module ℚ T := Module.compHom T ((C : ℂ →+* ℂ⟦X⟧).comp (Rat.castHom ℂ))
  have hnil : ∀ y : T, IsNilpotent ((X : ℂ⟦X⟧) • y) := fun y => ⟨n, by
    rw [smul_pow, ← mul_one (y ^ n), ← mul_smul_comm, hX, mul_zero]⟩
  rw [truncExp_eq_exp n hX, truncExp_eq_exp n hX, truncExp_eq_exp n hX, smul_add, add_comm,
    IsNilpotent.exp_add_of_commute _ (hnil c) (hnil Ω)]
  exact ((hc.symm.smul_left _).smul_right _)

theorem truncExp_zero (n : ℕ) (hX : (X ^ n : ℂ⟦X⟧) • (1 : T) = 0) :
    ∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) • (0 : T) ^ m = 1 := by
  cases n with
  | zero =>
    rw [pow_zero, one_smul] at hX
    rw [Finset.sum_range_zero, hX]
  | succ n =>
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun m _ => by rw [zero_pow m.succ_ne_zero,
      smul_zero], zero_add, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
      map_one, one_mul, one_smul]

theorem isUnit_truncExp (n : ℕ) (hX : (X ^ n : ℂ⟦X⟧) • (1 : T) = 0) (y : T) :
    IsUnit (∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) • y ^ m) := by
  have h1 := truncExp_add n hX (Ω := -y) (c := y) (Commute.refl y).neg_left
  have h2 := truncExp_add n hX (Ω := y) (c := -y) (Commute.refl y).neg_right
  rw [neg_add_cancel, truncExp_zero n hX] at h1
  rw [add_neg_cancel, truncExp_zero n hX] at h2
  exact ⟨⟨_, _, h1.symm, h2.symm⟩, rfl⟩

theorem truncExp_mul_of_mul_eq (n : ℕ) (hX : (X ^ n : ℂ⟦X⟧) • (1 : T) = 0) {Ω c x : T}
    (hc : Commute Ω c) (hx : Ω * x = x * (Ω + c)) :
    (∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) • Ω ^ m) * x =
      x * ((∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) • c ^ m) *
        ∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) • Ω ^ m) := by
  have hpow : ∀ m : ℕ, Ω ^ m * x = x * (Ω + c) ^ m := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
    | succ m ih => rw [pow_succ, mul_assoc, hx, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  rw [← truncExp_add n hX hc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_mul_assoc, hpow, mul_smul_comm]

theorem mul_truncExp_of_mul_eq (n : ℕ) (hX : (X ^ n : ℂ⟦X⟧) • (1 : T) = 0) {Ω c x : T}
    (hc : Commute Ω c) (hx : x * Ω = (Ω + c) * x) :
    x * ∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) • Ω ^ m =
      (∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) • c ^ m) *
        (∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) • Ω ^ m) * x := by
  have hpow : ∀ m : ℕ, x * Ω ^ m = (Ω + c) ^ m * x := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hx, ← mul_assoc, ← pow_succ]
  rw [← truncExp_add n hX hc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_smul_comm, hpow, smul_mul_assoc]

end TruncatedExp

namespace Uh

variable {I : Type} (A : Matrix I I ℤ) (d : I → ℕ)

def levelCartanFactor [Fintype I] [DecidableEq I] (n : ℕ) : Level A d n ⊗[ℂ⟦X⟧] Level A d n :=
  ∑ m ∈ Finset.range n,
    Algebra.TensorProduct.map
      ((Pi.evalAlgHom ℂ⟦X⟧ (fun n => Level A d n) n).comp (Uh A d).val)
      ((Pi.evalAlgHom ℂ⟦X⟧ (fun n => Level A d n) n).comp (Uh A d).val)
      (coeff m (cartanSeries A d))

section Generators

variable (n : ℕ)

theorem level_X_pow_smul_one : (X ^ n : ℂ⟦X⟧) • (1 : Level A d n ⊗[ℂ⟦X⟧] Level A d n) = 0 := by
  have h : (X ^ n : ℂ⟦X⟧) • (1 : Level A d n) = 0 := by
    have := mkAlgHom_rel ℂ⟦X⟧ (Rel.hPow (A := A) (d := d) (n := n))
    rwa [map_smul, map_one, map_zero] at this
  rw [Algebra.TensorProduct.one_def, smul_tmul', h, zero_tmul]

theorem level_X_pow_smul_one_base : (X ^ n : ℂ⟦X⟧) • (1 : Level A d n) = 0 := by
  have := mkAlgHom_rel ℂ⟦X⟧ (Rel.hPow (A := A) (d := d) (n := n))
  rwa [map_smul, map_one, map_zero] at this

theorem isUnit_level_K (j : I) : IsUnit ((K A d j).1 n) :=
  isUnit_truncExp n (level_X_pow_smul_one_base A d n) ((d j : ℂ⟦X⟧) • (H A d j).1 n)

theorem level_H_commute (a b : I) : Commute ((H A d a).1 n) ((H A d b).1 n) := by
  have := mkAlgHom_rel ℂ⟦X⟧ (Rel.H_H (A := A) (d := d) (n := n) a b)
  rwa [map_mul, map_mul] at this

theorem level_H_mul_E (i j : I) :
    (H A d i).1 n * (E A d j).1 n =
      (E A d j).1 n * (H A d i).1 n + (A i j : ℂ⟦X⟧) • (E A d j).1 n := by
  have := mkAlgHom_rel ℂ⟦X⟧ (Rel.H_E (A := A) (d := d) (n := n) i j)
  rw [map_sub, map_mul, map_mul, map_smul] at this
  exact sub_eq_iff_eq_add'.mp this

theorem level_F_mul_H (i j : I) :
    (F A d j).1 n * (H A d i).1 n =
      (H A d i).1 n * (F A d j).1 n + (A i j : ℂ⟦X⟧) • (F A d j).1 n := by
  have := mkAlgHom_rel ℂ⟦X⟧ (Rel.H_F (A := A) (d := d) (n := n) i j)
  rw [map_sub, map_mul, map_mul, map_smul] at this
  have key : ∀ {M : Type} [Ring M] [Module ℂ⟦X⟧ M] (a b c : M) (r : ℂ⟦X⟧),
      a - b = (-r) • c → b = a + r • c := by
    intro M _ _ a b c r hr
    have hrc : r • c = -(a - b) := by rw [hr, neg_smul, neg_neg]
    rw [hrc]
    abel
  exact key _ _ _ _ this

theorem level_truncExp_one_tmul_H (j : I) :
    ∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) •
      ((d j : ℂ⟦X⟧) • ((1 : Level A d n) ⊗ₜ[ℂ⟦X⟧] (H A d j).1 n)) ^ m =
      1 ⊗ₜ[ℂ⟦X⟧] (K A d j).1 n := by
  rw [show (K A d j).1 n = ∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) •
    ((d j : ℂ⟦X⟧) • (H A d j).1 n) ^ m from rfl, tmul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← tmul_smul, Algebra.TensorProduct.tmul_pow, one_pow]
  exact (tmul_smul (R := ℂ⟦X⟧) (C ((m.factorial : ℂ)⁻¹) * X ^ m) (1 : Level A d n)
    (((d j : ℂ⟦X⟧) • (H A d j).1 n) ^ m)).symm

theorem level_truncExp_H_tmul_one (j : I) :
    ∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) •
      ((d j : ℂ⟦X⟧) • ((H A d j).1 n ⊗ₜ[ℂ⟦X⟧] (1 : Level A d n))) ^ m =
      (K A d j).1 n ⊗ₜ[ℂ⟦X⟧] 1 := by
  rw [show (K A d j).1 n = ∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) •
    ((d j : ℂ⟦X⟧) • (H A d j).1 n) ^ m from rfl, sum_tmul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_tmul', Algebra.TensorProduct.tmul_pow, one_pow, smul_tmul']

end Generators

section Level

variable [Fintype I] [DecidableEq I] (n : ℕ)

theorem levelCartanFactor_eq :
    levelCartanFactor A d n = ∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) •
      (∑ i, ∑ k, C (cartanCoefficient A d i k) •
        ((H A d i).1 n ⊗ₜ[ℂ⟦X⟧] (H A d k).1 n)) ^ m := by
  simp only [levelCartanFactor, cartanSeries, coeff_mk, map_smul, map_pow, map_sum,
    Algebra.TensorProduct.map_tmul]
  rfl

theorem cartanCoefficient_mul_map (hA : IsUnit (A.map (Int.cast : ℤ → ℂ)).det) :
    cartanCoefficient A d * A.map (Int.cast : ℤ → ℂ) = Matrix.diagonal fun i => (d i : ℂ) := by
  rw [cartanCoefficient, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.mul_one]

theorem transpose_map_mul_cartanCoefficient (hA : IsUnit (A.map (Int.cast : ℤ → ℂ)).det)
    (hsym : ∀ i j, d i * A i j = d j * A j i) :
    (A.map (Int.cast : ℤ → ℂ)).transpose * cartanCoefficient A d =
      Matrix.diagonal fun i => (d i : ℂ) := by
  have hDA : (A.map (Int.cast : ℤ → ℂ)).transpose * Matrix.diagonal (fun i => (d i : ℂ)) =
      Matrix.diagonal (fun i => (d i : ℂ)) * A.map (Int.cast : ℤ → ℂ) := by
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.map_apply, mul_comm]
    exact_mod_cast hsym b a
  rw [cartanCoefficient, ← Matrix.mul_assoc, hDA, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA,
    Matrix.mul_one]

theorem level_commute_one_tmul_H (j : I) :
    Commute (∑ i, ∑ k, C (cartanCoefficient A d i k) •
        ((H A d i).1 n ⊗ₜ[ℂ⟦X⟧] (H A d k).1 n))
      ((1 : Level A d n) ⊗ₜ[ℂ⟦X⟧] (H A d j).1 n) := by
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun k _ =>
    Commute.smul_left ?_ _
  show _ * _ = _ * _
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul, (level_H_commute A d n k j).eq]

theorem level_commute_H_tmul_one (j : I) :
    Commute (∑ i, ∑ k, C (cartanCoefficient A d i k) •
        ((H A d i).1 n ⊗ₜ[ℂ⟦X⟧] (H A d k).1 n))
      ((H A d j).1 n ⊗ₜ[ℂ⟦X⟧] (1 : Level A d n)) := by
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun k _ =>
    Commute.smul_left ?_ _
  show _ * _ = _ * _
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul, (level_H_commute A d n i j).eq]

theorem levelCartanFactor_mul_E_tmul_one (hA : IsUnit (A.map (Int.cast : ℤ → ℂ)).det)
    (hsym : ∀ i j, d i * A i j = d j * A j i) (j : I) :
    levelCartanFactor A d n * ((E A d j).1 n ⊗ₜ[ℂ⟦X⟧] 1) =
      ((E A d j).1 n ⊗ₜ[ℂ⟦X⟧] (K A d j).1 n) * levelCartanFactor A d n := by
  let : Ring (Level A d n ⊗[ℂ⟦X⟧] Level A d n) := Algebra.semiringToRing ℂ⟦X⟧
  have hκ := congrFun (congrFun (transpose_map_mul_cartanCoefficient A d hA hsym) j)
  set h : I → Level A d n := fun i => (H A d i).1 n with h_def
  set e := (E A d j).1 n with e_def
  set Ω := ∑ i, ∑ k, C (cartanCoefficient A d i k) • (h i ⊗ₜ[ℂ⟦X⟧] h k) with Ω_def
  set c := (d j : ℂ⟦X⟧) • ((1 : Level A d n) ⊗ₜ[ℂ⟦X⟧] h j) with c_def
  have hc : Commute Ω c := (level_commute_one_tmul_H A d n j).smul_right _
  have hterm : ∀ i k, (h i ⊗ₜ[ℂ⟦X⟧] h k) * (e ⊗ₜ[ℂ⟦X⟧] 1) =
      (e ⊗ₜ[ℂ⟦X⟧] 1) * (h i ⊗ₜ[ℂ⟦X⟧] h k) + (A i j : ℂ⟦X⟧) • (e ⊗ₜ[ℂ⟦X⟧] h k) := by
    intro i k
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, h_def, e_def, level_H_mul_E, add_tmul, ← smul_tmul']
  have hcoef : ∀ k, ∑ i, C (cartanCoefficient A d i k) * (A i j : ℂ⟦X⟧) =
      C (Matrix.diagonal (fun i => (d i : ℂ)) j k) := by
    intro k
    rw [← hκ k, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.transpose_apply, Matrix.map_apply, map_mul, mul_comm, map_intCast]
  have hsum : ∑ i, ∑ k, C (cartanCoefficient A d i k) • ((A i j : ℂ⟦X⟧) • (e ⊗ₜ[ℂ⟦X⟧] h k)) =
      (e ⊗ₜ[ℂ⟦X⟧] 1) * c := by
    rw [Finset.sum_comm]
    simp_rw [smul_smul, ← Finset.sum_smul, hcoef, Matrix.diagonal_apply, apply_ite C, ite_smul,
      map_zero, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [c_def, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      map_natCast]
  have hx : Ω * (e ⊗ₜ[ℂ⟦X⟧] 1) = (e ⊗ₜ[ℂ⟦X⟧] 1) * (Ω + c) := by
    rw [mul_add, ← hsum, Ω_def]
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hterm, smul_add,
      Finset.sum_add_distrib]
  have hK : (∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) • c ^ m) =
      1 ⊗ₜ[ℂ⟦X⟧] (K A d j).1 n := level_truncExp_one_tmul_H A d n j
  rw [levelCartanFactor_eq, truncExp_mul_of_mul_eq n (level_X_pow_smul_one A d n) hc hx, hK,
    ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem levelCartanFactor_mul_one_tmul_E (hA : IsUnit (A.map (Int.cast : ℤ → ℂ)).det) (j : I) :
    levelCartanFactor A d n * (1 ⊗ₜ[ℂ⟦X⟧] (E A d j).1 n) =
      ((K A d j).1 n ⊗ₜ[ℂ⟦X⟧] (E A d j).1 n) * levelCartanFactor A d n := by
  let : Ring (Level A d n ⊗[ℂ⟦X⟧] Level A d n) := Algebra.semiringToRing ℂ⟦X⟧
  have hκ := congrFun (cartanCoefficient_mul_map A d hA)
  set h : I → Level A d n := fun i => (H A d i).1 n with h_def
  set e := (E A d j).1 n with e_def
  set Ω := ∑ i, ∑ k, C (cartanCoefficient A d i k) • (h i ⊗ₜ[ℂ⟦X⟧] h k) with Ω_def
  set c := (d j : ℂ⟦X⟧) • (h j ⊗ₜ[ℂ⟦X⟧] (1 : Level A d n)) with c_def
  have hc : Commute Ω c := (level_commute_H_tmul_one A d n j).smul_right _
  have hterm : ∀ i k, (h i ⊗ₜ[ℂ⟦X⟧] h k) * (1 ⊗ₜ[ℂ⟦X⟧] e) =
      (1 ⊗ₜ[ℂ⟦X⟧] e) * (h i ⊗ₜ[ℂ⟦X⟧] h k) + (A k j : ℂ⟦X⟧) • (h i ⊗ₜ[ℂ⟦X⟧] e) := by
    intro i k
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, h_def, e_def, level_H_mul_E, tmul_add, tmul_smul]
  have hcoef : ∀ i, ∑ k, C (cartanCoefficient A d i k) * (A k j : ℂ⟦X⟧) =
      C (Matrix.diagonal (fun i => (d i : ℂ)) i j) := by
    intro i
    rw [← congrFun (hκ i) j, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.map_apply, map_mul, map_intCast]
  have hsum : ∑ i, ∑ k, C (cartanCoefficient A d i k) • ((A k j : ℂ⟦X⟧) • (h i ⊗ₜ[ℂ⟦X⟧] e)) =
      (1 ⊗ₜ[ℂ⟦X⟧] e) * c := by
    simp_rw [smul_smul, ← Finset.sum_smul, hcoef, Matrix.diagonal_apply, apply_ite C, ite_smul,
      map_zero, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [c_def, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      map_natCast]
  have hx : Ω * (1 ⊗ₜ[ℂ⟦X⟧] e) = (1 ⊗ₜ[ℂ⟦X⟧] e) * (Ω + c) := by
    rw [mul_add, ← hsum, Ω_def]
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hterm, smul_add,
      Finset.sum_add_distrib]
  have hK : (∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) • c ^ m) =
      (K A d j).1 n ⊗ₜ[ℂ⟦X⟧] 1 := level_truncExp_H_tmul_one A d n j
  rw [levelCartanFactor_eq, truncExp_mul_of_mul_eq n (level_X_pow_smul_one A d n) hc hx, hK,
    ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem F_tmul_one_mul_levelCartanFactor (hA : IsUnit (A.map (Int.cast : ℤ → ℂ)).det)
    (hsym : ∀ i j, d i * A i j = d j * A j i) (j : I) :
    ((F A d j).1 n ⊗ₜ[ℂ⟦X⟧] 1) * levelCartanFactor A d n =
      (1 ⊗ₜ[ℂ⟦X⟧] (K A d j).1 n) * levelCartanFactor A d n * ((F A d j).1 n ⊗ₜ[ℂ⟦X⟧] 1) := by
  let : Ring (Level A d n ⊗[ℂ⟦X⟧] Level A d n) := Algebra.semiringToRing ℂ⟦X⟧
  have hκ := congrFun (congrFun (transpose_map_mul_cartanCoefficient A d hA hsym) j)
  set h : I → Level A d n := fun i => (H A d i).1 n with h_def
  set f := (F A d j).1 n with f_def
  set Ω := ∑ i, ∑ k, C (cartanCoefficient A d i k) • (h i ⊗ₜ[ℂ⟦X⟧] h k) with Ω_def
  set c := (d j : ℂ⟦X⟧) • ((1 : Level A d n) ⊗ₜ[ℂ⟦X⟧] h j) with c_def
  have hc : Commute Ω c := (level_commute_one_tmul_H A d n j).smul_right _
  have hterm : ∀ i k, (f ⊗ₜ[ℂ⟦X⟧] 1) * (h i ⊗ₜ[ℂ⟦X⟧] h k) =
      (h i ⊗ₜ[ℂ⟦X⟧] h k) * (f ⊗ₜ[ℂ⟦X⟧] 1) + (A i j : ℂ⟦X⟧) • (f ⊗ₜ[ℂ⟦X⟧] h k) := by
    intro i k
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, h_def, f_def, level_F_mul_H, add_tmul, ← smul_tmul']
  have hcoef : ∀ k, ∑ i, C (cartanCoefficient A d i k) * (A i j : ℂ⟦X⟧) =
      C (Matrix.diagonal (fun i => (d i : ℂ)) j k) := by
    intro k
    rw [← hκ k, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.transpose_apply, Matrix.map_apply, map_mul, mul_comm, map_intCast]
  have hsum : ∑ i, ∑ k, C (cartanCoefficient A d i k) • ((A i j : ℂ⟦X⟧) • (f ⊗ₜ[ℂ⟦X⟧] h k)) =
      c * (f ⊗ₜ[ℂ⟦X⟧] 1) := by
    rw [Finset.sum_comm]
    simp_rw [smul_smul, ← Finset.sum_smul, hcoef, Matrix.diagonal_apply, apply_ite C, ite_smul,
      map_zero, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [c_def, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      map_natCast]
  have hx : (f ⊗ₜ[ℂ⟦X⟧] 1) * Ω = (Ω + c) * (f ⊗ₜ[ℂ⟦X⟧] 1) := by
    rw [add_mul, ← hsum, Ω_def]
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hterm, smul_add,
      Finset.sum_add_distrib]
  have hK : (∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) • c ^ m) =
      1 ⊗ₜ[ℂ⟦X⟧] (K A d j).1 n := level_truncExp_one_tmul_H A d n j
  rw [levelCartanFactor_eq, mul_truncExp_of_mul_eq n (level_X_pow_smul_one A d n) hc hx, hK]

theorem one_tmul_F_mul_levelCartanFactor (hA : IsUnit (A.map (Int.cast : ℤ → ℂ)).det) (j : I) :
    (1 ⊗ₜ[ℂ⟦X⟧] (F A d j).1 n) * levelCartanFactor A d n =
      ((K A d j).1 n ⊗ₜ[ℂ⟦X⟧] 1) * levelCartanFactor A d n * (1 ⊗ₜ[ℂ⟦X⟧] (F A d j).1 n) := by
  let : Ring (Level A d n ⊗[ℂ⟦X⟧] Level A d n) := Algebra.semiringToRing ℂ⟦X⟧
  have hκ := congrFun (cartanCoefficient_mul_map A d hA)
  set h : I → Level A d n := fun i => (H A d i).1 n with h_def
  set f := (F A d j).1 n with f_def
  set Ω := ∑ i, ∑ k, C (cartanCoefficient A d i k) • (h i ⊗ₜ[ℂ⟦X⟧] h k) with Ω_def
  set c := (d j : ℂ⟦X⟧) • (h j ⊗ₜ[ℂ⟦X⟧] (1 : Level A d n)) with c_def
  have hc : Commute Ω c := (level_commute_H_tmul_one A d n j).smul_right _
  have hterm : ∀ i k, (1 ⊗ₜ[ℂ⟦X⟧] f) * (h i ⊗ₜ[ℂ⟦X⟧] h k) =
      (h i ⊗ₜ[ℂ⟦X⟧] h k) * (1 ⊗ₜ[ℂ⟦X⟧] f) + (A k j : ℂ⟦X⟧) • (h i ⊗ₜ[ℂ⟦X⟧] f) := by
    intro i k
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, h_def, f_def, level_F_mul_H, tmul_add, tmul_smul]
  have hcoef : ∀ i, ∑ k, C (cartanCoefficient A d i k) * (A k j : ℂ⟦X⟧) =
      C (Matrix.diagonal (fun i => (d i : ℂ)) i j) := by
    intro i
    rw [← congrFun (hκ i) j, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.map_apply, map_mul, map_intCast]
  have hsum : ∑ i, ∑ k, C (cartanCoefficient A d i k) • ((A k j : ℂ⟦X⟧) • (h i ⊗ₜ[ℂ⟦X⟧] f)) =
      c * (1 ⊗ₜ[ℂ⟦X⟧] f) := by
    simp_rw [smul_smul, ← Finset.sum_smul, hcoef, Matrix.diagonal_apply, apply_ite C, ite_smul,
      map_zero, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [c_def, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      map_natCast]
  have hx : (1 ⊗ₜ[ℂ⟦X⟧] f) * Ω = (Ω + c) * (1 ⊗ₜ[ℂ⟦X⟧] f) := by
    rw [add_mul, ← hsum, Ω_def]
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hterm, smul_add,
      Finset.sum_add_distrib]
  have hK : (∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) • c ^ m) =
      (K A d j).1 n ⊗ₜ[ℂ⟦X⟧] 1 := level_truncExp_H_tmul_one A d n j
  rw [levelCartanFactor_eq, mul_truncExp_of_mul_eq n (level_X_pow_smul_one A d n) hc hx, hK]

theorem levelCartanFactor_commute_H_tmul_one (j : I) :
    Commute (levelCartanFactor A d n) ((H A d j).1 n ⊗ₜ[ℂ⟦X⟧] (1 : Level A d n)) := by
  rw [levelCartanFactor_eq]
  exact Commute.sum_left _ _ _ fun m _ =>
    ((level_commute_H_tmul_one A d n j).pow_left m).smul_left _

theorem levelCartanFactor_commute_one_tmul_H (j : I) :
    Commute (levelCartanFactor A d n) ((1 : Level A d n) ⊗ₜ[ℂ⟦X⟧] (H A d j).1 n) := by
  rw [levelCartanFactor_eq]
  exact Commute.sum_left _ _ _ fun m _ =>
    ((level_commute_one_tmul_H A d n j).pow_left m).smul_left _

theorem isUnit_levelCartanFactor : IsUnit (levelCartanFactor A d n) := by
  let : Ring (Level A d n ⊗[ℂ⟦X⟧] Level A d n) := Algebra.semiringToRing ℂ⟦X⟧
  rw [levelCartanFactor_eq]
  exact isUnit_truncExp n (level_X_pow_smul_one A d n) _

theorem levelCartanFactor_conj_E_tmul_one (hA : IsUnit (A.map (Int.cast : ℤ → ℂ)).det)
    (hsym : ∀ i j, d i * A i j = d j * A j i) (j : I) :
    levelCartanFactor A d n * ((E A d j).1 n ⊗ₜ[ℂ⟦X⟧] 1) *
        Ring.inverse (levelCartanFactor A d n) =
      (E A d j).1 n ⊗ₜ[ℂ⟦X⟧] (K A d j).1 n := by
  rw [levelCartanFactor_mul_E_tmul_one A d n hA hsym j, mul_assoc,
    Ring.mul_inverse_cancel _ (isUnit_levelCartanFactor A d n), mul_one]

theorem levelCartanFactor_conj_one_tmul_E (hA : IsUnit (A.map (Int.cast : ℤ → ℂ)).det)
    (j : I) :
    levelCartanFactor A d n * (1 ⊗ₜ[ℂ⟦X⟧] (E A d j).1 n) *
        Ring.inverse (levelCartanFactor A d n) =
      (K A d j).1 n ⊗ₜ[ℂ⟦X⟧] (E A d j).1 n := by
  rw [levelCartanFactor_mul_one_tmul_E A d n hA j, mul_assoc,
    Ring.mul_inverse_cancel _ (isUnit_levelCartanFactor A d n), mul_one]

theorem levelCartanFactor_conj_F_tmul_one (hA : IsUnit (A.map (Int.cast : ℤ → ℂ)).det)
    (hsym : ∀ i j, d i * A i j = d j * A j i) (j : I) :
    levelCartanFactor A d n * ((F A d j).1 n ⊗ₜ[ℂ⟦X⟧] 1) *
        Ring.inverse (levelCartanFactor A d n) =
      (F A d j).1 n ⊗ₜ[ℂ⟦X⟧] Ring.inverse ((K A d j).1 n) := by
  have hF := F_tmul_one_mul_levelCartanFactor A d n hA hsym j
  have key : ((F A d j).1 n ⊗ₜ[ℂ⟦X⟧] Ring.inverse ((K A d j).1 n)) * levelCartanFactor A d n =
      levelCartanFactor A d n * ((F A d j).1 n ⊗ₜ[ℂ⟦X⟧] 1) := by
    have h1 : (1 ⊗ₜ[ℂ⟦X⟧] Ring.inverse ((K A d j).1 n)) *
        (((F A d j).1 n ⊗ₜ[ℂ⟦X⟧] 1) * levelCartanFactor A d n) =
        (1 ⊗ₜ[ℂ⟦X⟧] Ring.inverse ((K A d j).1 n)) * ((1 ⊗ₜ[ℂ⟦X⟧] (K A d j).1 n) *
          levelCartanFactor A d n * ((F A d j).1 n ⊗ₜ[ℂ⟦X⟧] 1)) := by
      rw [hF]
    rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at h1
    rw [h1, ← mul_assoc, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      Ring.inverse_mul_cancel _ (isUnit_level_K A d n j), ← Algebra.TensorProduct.one_def,
      one_mul]
  rw [← key, mul_assoc, Ring.mul_inverse_cancel _ (isUnit_levelCartanFactor A d n), mul_one]

theorem levelCartanFactor_conj_one_tmul_F (hA : IsUnit (A.map (Int.cast : ℤ → ℂ)).det)
    (j : I) :
    levelCartanFactor A d n * (1 ⊗ₜ[ℂ⟦X⟧] (F A d j).1 n) *
        Ring.inverse (levelCartanFactor A d n) =
      Ring.inverse ((K A d j).1 n) ⊗ₜ[ℂ⟦X⟧] (F A d j).1 n := by
  have hF := one_tmul_F_mul_levelCartanFactor A d n hA j
  have key : (Ring.inverse ((K A d j).1 n) ⊗ₜ[ℂ⟦X⟧] (F A d j).1 n) * levelCartanFactor A d n =
      levelCartanFactor A d n * (1 ⊗ₜ[ℂ⟦X⟧] (F A d j).1 n) := by
    have h1 : (Ring.inverse ((K A d j).1 n) ⊗ₜ[ℂ⟦X⟧] 1) *
        ((1 ⊗ₜ[ℂ⟦X⟧] (F A d j).1 n) * levelCartanFactor A d n) =
        (Ring.inverse ((K A d j).1 n) ⊗ₜ[ℂ⟦X⟧] 1) * (((K A d j).1 n ⊗ₜ[ℂ⟦X⟧] 1) *
          levelCartanFactor A d n * (1 ⊗ₜ[ℂ⟦X⟧] (F A d j).1 n)) := by
      rw [hF]
    rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at h1
    rw [h1, ← mul_assoc, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      Ring.inverse_mul_cancel _ (isUnit_level_K A d n j), ← Algebra.TensorProduct.one_def,
      one_mul]
  rw [← key, mul_assoc, Ring.mul_inverse_cancel _ (isUnit_levelCartanFactor A d n), mul_one]

end Level

end Uh

end QuantumGroup
