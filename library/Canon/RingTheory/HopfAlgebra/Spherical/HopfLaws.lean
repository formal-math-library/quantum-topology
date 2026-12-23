/-
The Hopf algebra structure of the restricted unrolled quantum group of `sl(2)` at a root of unity.
-/
import Canon.RingTheory.HopfAlgebra.Spherical
import Canon.Lemmas.QuantumSl2Unrolled.RestrictedHopf
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The Hopf algebra structure of the restricted unrolled quantum group of `sl(2)`

For an integer `r ≥ 2` and a primitive `2r`-th root of unity `q` of a field `k`, the algebra
`QuantumSl2.Restricted k q r` carries the Hopf algebra structure of Costantino, Geer and
Patureau-Mirand. The coproduct `Δ E = 1 ⊗ E + E ⊗ K` respects the relation `E ^ r = 0` because
`(E ⊗ K) (1 ⊗ E) = q² (1 ⊗ E) (E ⊗ K)` and the Gaussian binomial coefficients `[r choose i]` at
the primitive `r`-th root of unity `q²` vanish for `0 < i < r`.

## Main definitions

* `QuantumSl2.Restricted.hopfStructure hr hq`: the Hopf structure, for `2 ≤ r` and `q` a primitive
  `2r`-th root of unity.
* `QuantumSl2.Restricted.hopfStructureExpPi r hr`: the same over `ℂ` at `q = exp (π i / r)`.
* `QuantumSl2.Restricted.HopfStructure.toBialgebra`, `QuantumSl2.Restricted.HopfStructure.toHopfAlgebra`:
  a Hopf structure as a `Bialgebra` and a `HopfAlgebra` of Mathlib.
-/

universe u

open scoped TensorProduct

namespace QuantumSl2

namespace Restricted


section Gaussian

variable {k : Type u} [Field k]

theorem qBinomialNat_zero_right (p : kˣ) (n : ℕ) : qBinomialNat p n 0 = 1 := by
  cases n <;> simp [qBinomialNat]

theorem qBinomialNat_succ_succ (p : kˣ) (n i : ℕ) :
    qBinomialNat p (n + 1) (i + 1) =
      qBinomialNat p n i + (p : k) ^ (i + 1) * qBinomialNat p n (i + 1) := by
  simp [qBinomialNat]

theorem qBinomialNat_eq_zero_of_lt (p : kˣ) {n i : ℕ} (h : n < i) : qBinomialNat p n i = 0 := by
  induction n generalizing i with
  | zero =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp [qBinomialNat]
  | succ n ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [qBinomialNat_succ_succ, ih (by omega), ih (by omega), mul_zero, add_zero]

theorem qBinomialNat_self (p : kˣ) (n : ℕ) : qBinomialNat p n n = 1 := by
  induction n with
  | zero => exact qBinomialNat_zero_right p 0
  | succ n ih =>
    rw [qBinomialNat_succ_succ, ih, qBinomialNat_eq_zero_of_lt p (by omega), mul_zero, add_zero]

theorem qInt_natCast (p : kˣ) (m : ℕ) :
    qInt p (m : ℤ) = ∑ j ∈ Finset.range m, (p : k) ^ j := by
  simp [qInt]

theorem qInt_natCast_add (p : kˣ) (a b : ℕ) :
    qInt p ((a + b : ℕ) : ℤ) = qInt p (a : ℤ) + (p : k) ^ a * qInt p (b : ℤ) := by
  simp only [qInt_natCast]
  simp [Finset.sum_range_add, pow_add, Finset.mul_sum]

theorem qFactorial_succ (p : kˣ) (m : ℕ) :
    qFactorial p (m + 1) = qFactorial p m * qInt p ((m + 1 : ℕ) : ℤ) := by
  rw [qFactorial, qFactorial, Finset.prod_range_succ, Nat.cast_succ]

theorem qBinomialNat_mul_qFactorial (p : kˣ) {n i : ℕ} (h : i ≤ n) :
    qBinomialNat p n i * qFactorial p i * qFactorial p (n - i) = qFactorial p n := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [qFactorial, qBinomialNat_zero_right]
  | succ n ih =>
    rcases i with _ | i
    · simp [qFactorial, qBinomialNat_zero_right]
    rw [qBinomialNat_succ_succ, Nat.succ_sub_succ, qFactorial_succ, qFactorial_succ]
    rcases Nat.lt_or_ge n (i + 1) with hn | hn
    · obtain rfl : i = n := by omega
      have h1 := ih (i := i) le_rfl
      rw [qBinomialNat_eq_zero_of_lt p (n := i) (i := i + 1) (by omega), Nat.sub_self] at *
      linear_combination qInt p ((i + 1 : ℕ) : ℤ) * h1
    · obtain ⟨m, rfl⟩ : ∃ m, n = i + 1 + m := ⟨n - (i + 1), by omega⟩
      have h1 := ih (i := i) (by omega)
      have h2 := ih (i := i + 1) (by omega)
      rw [show i + 1 + m - i = m + 1 by omega, qFactorial_succ] at h1
      have e3 := qInt_natCast_add p (i + 1) (m + 1)
      rw [show i + 1 + (m + 1) = i + 1 + m + 1 by omega] at e3
      rw [show i + 1 + m - i = m + 1 by omega, qFactorial_succ, e3]
      rw [show i + 1 + m - (i + 1) = m by omega, qFactorial_succ p i] at h2
      linear_combination qInt p ((i + 1 : ℕ) : ℤ) * h1 +
        (p : k) ^ (i + 1) * qInt p ((m + 1 : ℕ) : ℤ) * h2

theorem qInt_natCast_ne_zero {p : kˣ} {ℓ m : ℕ} (hp : IsPrimitiveRoot (p : k) ℓ) (h0 : 0 < m)
    (hm : m < ℓ) : qInt p (m : ℤ) ≠ 0 := by
  intro h
  have := geom_sum_mul (p : k) m
  rw [← qInt_natCast, h, zero_mul, eq_comm, sub_eq_zero] at this
  exact hp.pow_ne_one_of_pos_of_lt h0.ne' hm this

theorem qFactorial_ne_zero {p : kˣ} {ℓ m : ℕ} (hp : IsPrimitiveRoot (p : k) ℓ) (hm : m < ℓ) :
    qFactorial p m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j hj => by
    have := qInt_natCast_ne_zero hp j.succ_pos (by have := Finset.mem_range.mp hj; omega)
    rwa [Nat.cast_succ] at this

theorem qBinomialNat_eq_zero {p : kˣ} {ℓ i : ℕ} (hp : IsPrimitiveRoot (p : k) ℓ) (h0 : 0 < i)
    (hi : i < ℓ) : qBinomialNat p ℓ i = 0 := by
  have h := qBinomialNat_mul_qFactorial p hi.le
  have hℓ : qFactorial p ℓ = 0 := by
    obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
    rw [qFactorial_succ, qInt_natCast, hp.geom_sum_eq_zero (by omega), mul_zero]
  rw [hℓ, mul_assoc] at h
  exact (mul_eq_zero.mp h).resolve_right
    (mul_ne_zero (qFactorial_ne_zero hp hi) (qFactorial_ne_zero hp (by omega)))

variable {A : Type*} [Semiring A] [Algebra k A]

theorem mul_pow_comm {p : k} {x y : A} (h : y * x = p • (x * y)) (i : ℕ) :
    y * x ^ i = p ^ i • (x ^ i * y) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← mul_assoc, pow_succ]

theorem pow_mul_comm {p : k} {x y : A} (h : y * x = p • (x * y)) (i : ℕ) :
    y ^ i * x = p ^ i • (x * y ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ', pow_succ, ← pow_succ p i]

theorem exists_mul_pow_eq_smul {p : k} {x y : A} (h : y * x = p • (x * y)) (n : ℕ) :
    ∃ c : k, (x * y) ^ n = c • (x ^ n * y ^ n) := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * p ^ n, ?_⟩
    rw [pow_succ, hc, smul_mul_assoc, mul_assoc, ← mul_assoc (y ^ n), pow_mul_comm h,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, ← mul_assoc, ← pow_succ,
      mul_assoc, ← pow_succ]

theorem add_pow_eq_sum {p : kˣ} {x y : A} (h : y * x = (p : k) • (x * y)) (n : ℕ) :
    (x + y) ^ n =
      ∑ i ∈ Finset.range (n + 1), qBinomialNat p n i • (x ^ i * y ^ (n - i)) := by
  induction n with
  | zero => simp [qBinomialNat_zero_right]
  | succ n ih =>
    rw [pow_succ', ih, Finset.mul_sum, Finset.sum_range_succ' _ (n + 1)]
    simp only [qBinomialNat_succ_succ, add_smul, Finset.sum_add_distrib, add_mul,
      mul_smul_comm, ← mul_assoc, mul_pow_comm h, ← pow_succ', smul_mul_assoc]
    simp only [smul_add, Finset.sum_add_distrib, smul_smul, Nat.succ_sub_succ, mul_assoc,
      ← pow_succ']
    rw [add_assoc]
    congr 1
    rw [Finset.sum_range_succ' (fun i => (qBinomialNat p n i * (p : k) ^ i) • _),
      Finset.sum_range_succ (fun i => ((p : k) ^ (i + 1) * qBinomialNat p n (i + 1)) • _),
      qBinomialNat_eq_zero_of_lt p (Nat.lt_succ_self n), mul_zero, zero_smul, add_zero]
    simp only [qBinomialNat_zero_right, pow_zero, mul_one, one_smul, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [mul_comm, show n - (i + 1) + 1 = n - i by omega]

theorem add_pow_of_isPrimitiveRoot {p : kˣ} {x y : A} (h : y * x = (p : k) • (x * y)) {ℓ : ℕ}
    (hp : IsPrimitiveRoot (p : k) ℓ) (hℓ : 0 < ℓ) : (x + y) ^ ℓ = x ^ ℓ + y ^ ℓ := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  rw [add_pow_eq_sum h, Finset.sum_range_succ, Finset.sum_range_succ',
    Finset.sum_eq_zero fun i hi => by
      rw [qBinomialNat_eq_zero hp i.succ_pos (by have := Finset.mem_range.mp hi; omega),
        zero_smul]]
  simp [qBinomialNat_self, qBinomialNat_zero_right, add_comm]

end Gaussian


section Maps

variable {k : Type u} [Field k]

noncomputable def comulGen (q : kˣ) (r : ℕ) :
    GeneratorH → Restricted k q r ⊗[k] Restricted k q r
  | .E => 1 ⊗ₜ gen .E + gen .E ⊗ₜ gen .K
  | .F => gen .Kinv ⊗ₜ gen .F + gen .F ⊗ₜ 1
  | .K => gen .K ⊗ₜ gen .K
  | .Kinv => gen .Kinv ⊗ₜ gen .Kinv
  | .H => gen .H ⊗ₜ 1 + 1 ⊗ₜ gen .H

noncomputable def antipodeGen (q : kˣ) (r : ℕ) : GeneratorH → (Restricted k q r)ᵐᵒᵖ
  | .E => .op (-(gen .E * gen .Kinv))
  | .F => .op (-(gen .K * gen .F))
  | .K => .op (gen .Kinv)
  | .Kinv => .op (gen .K)
  | .H => .op (-gen .H)

section LiftSub

variable {q : kˣ} {r : ℕ}
  (f : FreeAlgebra k GeneratorH →ₐ[k] Restricted k q r ⊗[k] Restricted k q r)

theorem lift_sub_eq {a b c : FreeAlgebra k GeneratorH} (h : f a = f c + f b) :
    f (a - b) = f c :=
  (map_sub f a b).trans (sub_eq_iff_eq_add.mpr h)

theorem lift_sub_eq_neg {x y z : FreeAlgebra k GeneratorH} (h : f x + f z = f y) :
    f (x - y) = f (-z) :=
  (map_sub f x y).trans <| (sub_eq_iff_eq_add.mpr ((eq_sub_of_add_eq h).trans
    (sub_eq_neg_add (f y) (f z)))).trans (map_neg f z).symm

theorem lift_sub_eq_smul_sub {a b u v : FreeAlgebra k GeneratorH} {s : k}
    (h : f a = (s • f u + (-s) • f v) + f b) : f (a - b) = f (s • (u - v)) :=
  (map_sub f a b).trans <| (congrArg (fun y => y - f b) h).trans <|
    (add_sub_cancel_right _ _).trans <|
      (congrArg (fun y => s • f u + y) (neg_smul s (f v))).trans <|
        (sub_eq_add_neg _ _).symm.trans <| (smul_sub s (f u) (f v)).symm.trans <|
          (congrArg (fun y => s • y) (map_sub f u v).symm).trans (map_smul f s (u - v)).symm

end LiftSub

variable {q : kˣ} {r : ℕ}

theorem isPrimitiveRoot_sq (hr : 0 < r) (hq : IsPrimitiveRoot (q : k) (2 * r)) :
    IsPrimitiveRoot (((q ^ 2 : kˣ)) : k) r := by
  rw [Units.val_pow_eq_pow_val]
  exact hq.pow (by omega) rfl

theorem comulGen_E_pow (hr : 0 < r) (hq : IsPrimitiveRoot (q : k) (2 * r)) :
    (comulGen q r .E) ^ r = 0 := by
  have hyx : (gen .E ⊗ₜ[k] gen .K : Restricted k q r ⊗[k] Restricted k q r) *
      (1 ⊗ₜ gen .E) = ((q ^ 2 : kˣ) : k) • ((1 ⊗ₜ gen .E) * (gen .E ⊗ₜ gen .K)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, KE, TensorProduct.tmul_smul, Units.val_pow_eq_pow_val]
  change ((1 : Restricted k q r) ⊗ₜ[k] gen .E + gen .E ⊗ₜ gen .K) ^ r = 0
  rw [add_pow_of_isPrimitiveRoot hyx (isPrimitiveRoot_sq hr hq) hr,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, E_pow,
    TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]

theorem comulGen_F_pow (hr : 0 < r) (hq : IsPrimitiveRoot (q : k) (2 * r)) :
    (comulGen q r .F) ^ r = 0 := by
  have hyx : (gen .Kinv ⊗ₜ[k] gen .F : Restricted k q r ⊗[k] Restricted k q r) *
      (gen .F ⊗ₜ 1) = ((q ^ 2 : kˣ) : k) • ((gen .F ⊗ₜ 1) * (gen .Kinv ⊗ₜ gen .F)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, KinvF, ← TensorProduct.smul_tmul', Units.val_pow_eq_pow_val]
  change (gen .Kinv ⊗ₜ[k] gen .F + gen .F ⊗ₜ (1 : Restricted k q r)) ^ r = 0
  rw [add_comm, add_pow_of_isPrimitiveRoot hyx (isPrimitiveRoot_sq hr hq) hr,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, F_pow,
    TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]

theorem comulGen_rel (hr : 0 < r) (hq : IsPrimitiveRoot (q : k) (2 * r)) {a b}
    (h : RestrictedRel k q r a b) :
    FreeAlgebra.lift k (comulGen q r) a = FreeAlgebra.lift k (comulGen q r) b := by
  cases h
  case ePow =>
    rw [map_pow, FreeAlgebra.lift_ι_apply, map_zero]
    exact comulGen_E_pow hr hq
  case fPow =>
    rw [map_pow, FreeAlgebra.lift_ι_apply, map_zero]
    exact comulGen_F_pow hr hq
  all_goals
    try refine lift_sub_eq_neg _ ?_
    try refine lift_sub_eq_smul_sub _ ?_
    try refine lift_sub_eq _ ?_
    try simp only [map_mul, map_smul, map_one, FreeAlgebra.lift_ι_apply,
      comulGen, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.one_def, mul_assoc, one_mul, mul_one,
      HK, HKinv, HE, HF, KKinv, KinvK, KF, KinvE, EF, KKinv_mul, KE_mul, KF_mul,
      TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul']
    all_goals first | rfl | module

theorem antipodeGen_rel {a b} (h : RestrictedRel k q r a b) :
    FreeAlgebra.lift k (antipodeGen q r) a = FreeAlgebra.lift k (antipodeGen q r) b := by
  cases h
  case ePow =>
    rw [map_pow, FreeAlgebra.lift_ι_apply, map_zero]
    change (MulOpposite.op (-(gen .E * gen .Kinv)) : (Restricted k q r)ᵐᵒᵖ) ^ r = 0
    obtain ⟨c, hc⟩ := exists_mul_pow_eq_smul (KinvE (q := q) (r := r)) r
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_pow, MulOpposite.unop_op, MulOpposite.unop_zero]
    rw [neg_eq_smul, smul_pow, hc, E_pow, zero_mul, smul_zero, smul_zero]
  case fPow =>
    rw [map_pow, FreeAlgebra.lift_ι_apply, map_zero]
    change (MulOpposite.op (-(gen .K * gen .F)) : (Restricted k q r)ᵐᵒᵖ) ^ r = 0
    obtain ⟨c, hc⟩ := exists_mul_pow_eq_smul (FK (q := q) (r := r)) r
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_pow, MulOpposite.unop_op, MulOpposite.unop_zero]
    rw [neg_eq_smul, smul_pow, hc, F_pow, mul_zero, smul_zero, smul_zero]
  all_goals
    (apply MulOpposite.unop_injective
     simp only [map_mul, map_sub, map_smul, map_neg, map_one,
      FreeAlgebra.lift_ι_apply, antipodeGen, MulOpposite.unop_mul,
      MulOpposite.unop_sub, MulOpposite.unop_neg, MulOpposite.unop_smul, MulOpposite.unop_one,
      MulOpposite.unop_op]
     first
      | change (gen .Kinv * (-gen .H) : Restricted k q r) = (-gen .H) * gen .Kinv
      | change (gen .K * (-gen .H) : Restricted k q r) = (-gen .H) * gen .K
      | change ((-(gen .E * gen .Kinv)) * (-gen .H) - (-gen .H) * (-(gen .E * gen .Kinv)) :
          Restricted k q r) = (2 : k) • (-(gen .E * gen .Kinv))
      | change ((-(gen .K * gen .F)) * (-gen .H) - (-gen .H) * (-(gen .K * gen .F)) :
          Restricted k q r) = -((2 : k) • (-(gen .K * gen .F)))
      | change (gen .K * gen .Kinv : Restricted k q r) = 1
      | change (gen .Kinv * gen .K : Restricted k q r) = 1
      | change (gen .K * ((-(gen .E * gen .Kinv)) * gen .Kinv) : Restricted k q r) =
          ((q : k) ^ 2) • (-(gen .E * gen .Kinv))
      | change (gen .K * ((-(gen .K * gen .F)) * gen .Kinv) : Restricted k q r) =
          (((q⁻¹ : kˣ) : k) ^ 2) • (-(gen .K * gen .F))
      | change ((-(gen .K * gen .F)) * (-(gen .E * gen .Kinv)) -
          (-(gen .E * gen .Kinv)) * (-(gen .K * gen .F)) : Restricted k q r) =
          ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (gen .Kinv - gen .K)
     simp only [neg_eq_smul, sub_eq_add_smul, smul_mul_assoc, mul_smul_comm, mul_assoc,
      mul_one, HK, HKinv, KKinv, KinvK, KF, EF, HE_mul, HF_mul, KKinv_mul, KE_mul,
      KinvF_mul, inv_sq_smul_sq_smul] <;>
     first
      | rfl
      | module
      | (match_scalars <;> field_simp; ring))

noncomputable def comulHom (hr : 0 < r) (hq : IsPrimitiveRoot (q : k) (2 * r)) :
    Restricted k q r →ₐ[k] Restricted k q r ⊗[k] Restricted k q r :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (comulGen q r), fun _ _ h => comulGen_rel hr hq h⟩

noncomputable def counitHom (q : kˣ) (hr : 0 < r) : Restricted k q r →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
    | .E => 0
    | .F => 0
    | .K => 1
    | .Kinv => 1
    | .H => 0, fun a b h => by
    cases h <;> simp [zero_pow hr.ne']⟩

noncomputable def antipodeHom (q : kˣ) (r : ℕ) : Restricted k q r →ₐ[k] (Restricted k q r)ᵐᵒᵖ :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (antipodeGen q r), fun _ _ h => antipodeGen_rel h⟩

end Maps


section Term

variable {k : Type u} [Field k]

/-- The Hopf algebra structure of the restricted unrolled quantum group `Restricted k q r`, for
an integer `r ≥ 2` and a primitive `2r`-th root of unity `q`: the coproduct, counit and antipode
are the algebra maps with

* `Δ E = 1 ⊗ E + E ⊗ K`, `ε E = 0`, `S E = -E K⁻¹`;
* `Δ F = K⁻¹ ⊗ F + F ⊗ 1`, `ε F = 0`, `S F = -K F`;
* `Δ K = K ⊗ K`, `ε K = 1`, `S K = K⁻¹`;
* `Δ K⁻¹ = K⁻¹ ⊗ K⁻¹`, `ε K⁻¹ = 1`, `S K⁻¹ = K`;
* `Δ H = H ⊗ 1 + 1 ⊗ H`, `ε H = 0`, `S H = -H`,

the antipode reversing products.

See more: costantino-geer-patureau-surgery-non-semisimple p.37
See more: costantino-geer-patureau-surgery-non-semisimple p.38
Convention: any field `k` with a primitive `2r`-th root of unity `q` is allowed; the sources take `ℂ` and `q = exp (π i / r)`. -/
noncomputable def hopfStructure {q : kˣ} {r : ℕ} (hr : 2 ≤ r)
    (hq : IsPrimitiveRoot (q : k) (2 * r)) : HopfStructure k q r :=
  HopfStructure.ofGenerators (comulHom (Nat.lt_of_lt_of_le Nat.zero_lt_two hr) hq)
    (counitHom q (Nat.lt_of_lt_of_le Nat.zero_lt_two hr)) (antipodeHom q r)
    (by simp [comulHom, comulGen, gen]) (by simp [comulHom, comulGen, gen])
    (by simp [comulHom, comulGen, gen]) (by simp [comulHom, comulGen, gen])
    (by simp [comulHom, comulGen, gen]) (by simp [counitHom, gen]) (by simp [counitHom, gen])
    (by simp [counitHom, gen]) (by simp [counitHom, gen]) (by simp [counitHom, gen])
    (by simp [antipodeHom, antipodeGen, gen]) (by simp [antipodeHom, antipodeGen, gen])
    (by simp [antipodeHom, antipodeGen, gen]) (by simp [antipodeHom, antipodeGen, gen])
    (by simp [antipodeHom, antipodeGen, gen])

/-- The Hopf algebra structure of the restricted unrolled quantum group of `sl(2)` over `ℂ` at
`q = exp (π i / r)`, for an integer `r ≥ 2`: the structure `hopfStructure` at this primitive
`2r`-th root of unity.

See more: costantino-geer-patureau-surgery-non-semisimple p.37
See more: costantino-geer-patureau-surgery-non-semisimple p.38 -/
noncomputable def hopfStructureExpPi (r : ℕ) (hr : 2 ≤ r) : HopfStructure ℂ (qRootUnit r) r :=
  hopfStructure hr (isPrimitiveRoot_qRootUnit (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two hr)))

variable {q : kˣ} {r : ℕ}

/-- A Hopf structure on the restricted unrolled quantum group as a bialgebra of Mathlib: the
coalgebra with coproduct `S.comul` and counit `S.counit`.

See more: costantino-geer-patureau-surgery-non-semisimple p.37
See more: costantino-geer-patureau-surgery-non-semisimple p.38 -/
noncomputable abbrev HopfStructure.toBialgebra (S : HopfStructure k q r) :
    Bialgebra k (Restricted k q r) :=
  Bialgebra.ofAlgHom S.comul S.counit S.comul_coassoc
    (S.counit_comul_left.trans (algHom_ext_gen fun _ => by simp))
    (S.counit_comul_right.trans (algHom_ext_gen fun _ => by simp))

/-- A Hopf structure on the restricted unrolled quantum group as a Hopf algebra of Mathlib: the
bialgebra `S.toBialgebra` with the antipode `S.antipode`, read as a linear map of the algebra to
itself.

See more: costantino-geer-patureau-surgery-non-semisimple p.37
See more: costantino-geer-patureau-surgery-non-semisimple p.38 -/
noncomputable abbrev HopfStructure.toHopfAlgebra (S : HopfStructure k q r) :
    HopfAlgebra k (Restricted k q r) :=
  letI := S.toBialgebra
  { antipode := (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.antipode.toLinearMap
    mul_antipode_rTensor_comul := S.antipode_left
    mul_antipode_lTensor_comul := S.antipode_right }

end Term

end Restricted

end QuantumSl2
