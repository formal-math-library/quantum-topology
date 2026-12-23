import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.KRatio
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup
import Mathlib.RingTheory.LaurentSeries

/-!
# The parameter of the quantum group over formal power series as a Laurent series

For scalings `d i = c * n i` the parameters `q_i` of the quantum group over formal power series are
the powers `q ^ n i` of the Laurent series `q = exp (c ℏ / 2)`, which is not a root of unity when
`c ≠ 0`; the series `(K_i - K_i⁻¹) / (q_i - q_i⁻¹)` at an integer `m` in the place of `H_i` is
`(q_i ^ m - q_i ^ -m) / (q_i - q_i⁻¹)`.
-/

noncomputable section

open PowerSeries

namespace Canon

namespace QuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k]

/-- The exponentials of a sum of coefficients is the product of the exponentials. -/
lemma formalExp_add (x y : k) : formalExp (x + y) = formalExp x * formalExp y :=
  Units.ext (exp_mul_exp_eq_exp_add x y).symm

variable (k) in
/-- `c ↦ exp (c ℏ)` as a homomorphism. -/
def formalExpHom : Multiplicative k →* (PowerSeries k)ˣ where
  toFun c := formalExp c.toAdd
  map_one' := Units.ext (by simp [formalExp])
  map_mul' x y := formalExp_add x.toAdd y.toAdd

/-- An integer multiple of a coefficient gives the integer power. -/
lemma formalExp_intCast_mul (m : ℤ) (x : k) : formalExp ((m : k) * x) = formalExp x ^ m := by
  rw [← zsmul_eq_mul]
  exact map_zpow (formalExpHom k) (Multiplicative.ofAdd x) m

end QuantumGroup

namespace FormalQuantumGroup

section Natural

variable {k : Type*} [CommRing k] [Algebra ℚ k]

/-- The exponential series of a scalar is the formal exponential. -/
lemma expSeries_scalar (x : k) :
    expSeries (k := k) x = (QuantumGroup.formalExp x : PowerSeries k) := by
  ext n
  simp [expSeries, QuantumGroup.formalExp, coeff_rescale, mul_comm]

end Natural

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k]

/-- The parameter `q = exp (c ℏ / 2)` in the Laurent series. -/
def laurentParam (c : k) : (LaurentSeries k)ˣ :=
  Units.map (algebraMap (PowerSeries k) (LaurentSeries k)).toMonoidHom
    (QuantumGroup.formalExp (algebraMap ℚ k (1 / 2) * c))

/-- The parameter `exp (c ℏ / 2)` is not a root of unity for `c ≠ 0`. -/
lemma laurentParam_pow_ne_one {c : k} (hc : c ≠ 0) (n : ℕ) (hn : 0 < n) :
    laurentParam c ^ n ≠ 1 := by
  intro h
  rw [laurentParam, ← map_pow] at h
  have h1 := Units.map_injective (IsFractionRing.injective (PowerSeries k) (LaurentSeries k))
    (h.trans (map_one _).symm)
  rw [← zpow_natCast, ← QuantumGroup.formalExp_intCast_mul] at h1
  have h2 := congrArg (fun u : (PowerSeries k)ˣ => coeff 1 (u : PowerSeries k)) h1
  have : CharZero k := algebraRat.charZero k
  simp [QuantumGroup.formalExp, coeff_rescale, coeff_one, hc, hn.ne'] at h2

variable {c : k} {d : I → kˣ} {i : I} {n : ℕ}

/-- With `d i = c * n` the parameter `q_i` is the `n`-th power of `exp (c ℏ / 2)`. -/
lemma q_eq_pow (hd : (d i : k) = c * n) :
    q d i = QuantumGroup.formalExp (algebraMap ℚ k (1 / 2) * c) ^ n := by
  rw [← zpow_natCast, ← QuantumGroup.formalExp_intCast_mul, q, half, hd]
  push_cast
  ring_nf

/-- With `d i = c * n` the image of `q_i` in the Laurent series is `q ^ n`. -/
lemma map_q_eq_laurentParam_pow (hd : (d i : k) = c * n) :
    Units.map (algebraMap (PowerSeries k) (LaurentSeries k)).toMonoidHom (q d i) =
      laurentParam c ^ n := by
  rw [q_eq_pow hd, map_pow, laurentParam]

variable (d i)

/-- At an integer `m` the series `(K_i - K_i⁻¹) / (q_i - q_i⁻¹)` times `q_i - q_i⁻¹` is
`q_i ^ m - q_i ^ -m`. -/
lemma sub_mul_kRatio_intCast (m : ℤ) :
    ((q d i : PowerSeries k) - ((q d i)⁻¹ : (PowerSeries k)ˣ)) * kRatio d i ((m : ℤ) : k) =
      ((q d i ^ m : (PowerSeries k)ˣ) : PowerSeries k) -
        ((q d i ^ (-m) : (PowerSeries k)ˣ) : PowerSeries k) := by
  have hq : ∀ j : ℤ, kSeries d i ((j : ℤ) : k) = ((q d i ^ j : (PowerSeries k)ˣ) : PowerSeries k) :=
    fun j => by
      rw [kSeries, expSeries_scalar, smul_eq_mul, q, ← QuantumGroup.formalExp_intCast_mul,
        mul_comm]
  have h := qDiff_mul_kRatio d i ((m : ℤ) : k)
  rw [show scalarSeries (A := k) (qDiff d i) = qDiff d i by ext j; simp [scalarSeries],
    ← Int.cast_neg, hq, hq] at h
  exact h

variable {d i}

/-- In the Laurent series the value at an integer `m` is `(q_i ^ m - q_i ^ -m) / (q_i - q_i⁻¹)`. -/
lemma map_kRatio_intCast (hc : c ≠ 0) (hn : 0 < n) (hd : (d i : k) = c * n) (m : ℤ) :
    algebraMap (PowerSeries k) (LaurentSeries k) (kRatio d i ((m : ℤ) : k)) =
      (((laurentParam c ^ n : (LaurentSeries k)ˣ) : LaurentSeries k) -
          ((laurentParam c ^ n)⁻¹ : (LaurentSeries k)ˣ))⁻¹ *
        ((((laurentParam c ^ n) ^ m : (LaurentSeries k)ˣ) : LaurentSeries k) -
          (((laurentParam c ^ n) ^ (-m) : (LaurentSeries k)ˣ) : LaurentSeries k)) := by
  have e := congrArg (algebraMap (PowerSeries k) (LaurentSeries k)) (sub_mul_kRatio_intCast d i m)
  simp only [map_mul, map_sub] at e
  have hne : ((laurentParam c ^ n : (LaurentSeries k)ˣ) : LaurentSeries k) -
      ((laurentParam c ^ n)⁻¹ : (LaurentSeries k)ˣ) ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    apply laurentParam_pow_ne_one hc (n + n) (by omega)
    nth_rw 1 [pow_add, Units.ext h, inv_mul_cancel]
  rw [eq_inv_mul_iff_mul_eq₀ hne, ← map_q_eq_laurentParam_pow hd]
  simpa [← map_zpow, ← map_inv] using e

end FormalQuantumGroup

end Canon

end
