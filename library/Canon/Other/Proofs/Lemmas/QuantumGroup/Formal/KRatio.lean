import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Series
import Mathlib.Tactic.NoncommRing

/-!
# The series `(K - K⁻¹) / (q - q⁻¹)`

The exponential `K i` of a sum of commuting elements, and `(K - K⁻¹) / (q - q⁻¹)` of such a sum
and under maps and continuous extensions.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {A B : Type*} [Ring A] [Algebra k A] [Ring B]
  [Algebra k B]

omit [Algebra ℚ k] in
/-- A multiple of a constant series is constant. -/
theorem smul_constant (c : k) (x : A) : c • PowerSeries.C x = PowerSeries.C (c • x) :=
  (map_smul (constSeries k A) c x).symm

variable {I : Type*} (d : I → kˣ)

/-- The series `K i` of a sum of commuting elements is the product. -/
theorem kSeries_add (i : I) {x y : A} (h : Commute x y) :
    kSeries (k := k) d i (x + y) = kSeries (k := k) d i x * kSeries (k := k) d i y := by
  simp only [kSeries, smul_add]
  exact expSeries_add_of_commute ((h.smul_left _).smul_right _)

/-- The series `q i - (q i)⁻¹`. -/
def qDiff (i : I) : PowerSeries k := (q d i : PowerSeries k) - (↑(q d i)⁻¹ : PowerSeries k)

/-- `(q i - (q i)⁻¹) / ℏ` has constant term `d i`. -/
theorem constantCoeff_divX_qDiff (i : I) : constantCoeff (divX (qDiff d i)) = (d i : k) := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  have : algebraMap ℚ k 2⁻¹ + algebraMap ℚ k 2⁻¹ = 1 := by
    rw [← map_add]; norm_num
  simp [divX, qDiff, q, QuantumGroup.formalExp, coeff_rescale, half, ← add_mul, this,
    -coeff_zero_eq_constantCoeff]

/-- A series without constant term is `ℏ` times its quotient by `ℏ`. -/
theorem X_mul_divX {u : PowerSeries A} (h : coeff 0 u = 0) : X * divX u = u := by
  ext i
  rcases i with _ | i
  · rw [coeff_zero_X_mul, h]
  · simp [coeff_succ_X_mul, divX]

/-- `(q i - (q i)⁻¹) ((K - K⁻¹) / (q i - (q i)⁻¹)) = K - K⁻¹`. -/
theorem qDiff_mul_kRatio (i : I) (h : A) :
    scalarSeries (qDiff d i) * kRatio (k := k) d i h =
      kSeries (k := k) d i h - kSeries (k := k) d i (-h) := by
  have hδ : qDiff d i = X * divX (qDiff d i) := (X_mul_divX (by
    simp [qDiff, q, QuantumGroup.formalExp, -coeff_zero_eq_constantCoeff, coeff_rescale])).symm
  conv_lhs => rw [hδ]
  rw [kRatio, ← qDiff, map_mul, mul_assoc, ← mul_assoc (scalarSeries (divX (qDiff d i))),
    ← map_mul, PowerSeries.mul_invOfUnit _ _ (constantCoeff_divX_qDiff d i), map_one, one_mul,
    scalarSeries, PowerSeries.map_X, X_mul_divX]
  simp [-coeff_zero_eq_constantCoeff, kSeries, expSeries]

/-- The series `q i - (q i)⁻¹` is no zero divisor in series over an algebra. -/
theorem qDiff_mul_left_cancel (i : I) {u v : PowerSeries A}
    (h : scalarSeries (qDiff d i) * u = scalarSeries (qDiff d i) * v) : u = v := by
  have hδ : qDiff d i = X * divX (qDiff d i) := (X_mul_divX (by
    simp [qDiff, q, QuantumGroup.formalExp, -coeff_zero_eq_constantCoeff, coeff_rescale])).symm
  rw [hδ, map_mul, scalarSeries, PowerSeries.map_X, mul_assoc, mul_assoc] at h
  have h' := PowerSeries.ext fun n ↦ by simpa [coeff_succ_X_mul] using congrArg (coeff (n + 1)) h
  have e : scalarSeries (A := A) (invOfUnit (divX (qDiff d i)) (d i)) *
      scalarSeries (divX (qDiff d i)) = 1 := by
    rw [← map_mul, mul_comm, PowerSeries.mul_invOfUnit _ _ (constantCoeff_divX_qDiff d i), map_one]
  rw [← one_mul u, ← e, mul_assoc, ← one_mul v, ← e, mul_assoc]
  exact congrArg _ h'

/-- The commutator `(K - K⁻¹) / (q - q⁻¹)` of a sum of commuting elements. -/
theorem kRatio_add (i : I) {x y : A} (h : Commute x y) :
    kRatio (k := k) d i (x + y) =
      kRatio (k := k) d i x * kSeries (k := k) d i (-y) +
        kSeries (k := k) d i x * kRatio (k := k) d i y := by
  refine qDiff_mul_left_cancel d i ?_
  rw [qDiff_mul_kRatio, mul_add, ← mul_assoc, qDiff_mul_kRatio, ← mul_assoc,
    (scalarSeries_commute _ (kSeries (k := k) d i x)).eq, mul_assoc _ (scalarSeries (qDiff d i)),
    qDiff_mul_kRatio, neg_add, kSeries_add d i h, kSeries_add d i h.neg_left.neg_right]
  noncomm_ring

/-- A continuous extension with a constant value at `x` commutes with `kRatio` at `x`. -/
theorem extend_kRatio (φ : A →ₐ[k] PowerSeries B) (i : I) {x : A} {y : B}
    (h : φ x = PowerSeries.C y) :
    HAdic.extend φ (kRatio (k := k) d i x) = kRatio (k := k) d i y := by
  refine qDiff_mul_left_cancel d i ?_
  rw [qDiff_mul_kRatio]
  conv_lhs => rw [← HAdic.extend_scalarSeries φ (qDiff d i), ← map_mul, qDiff_mul_kRatio, map_sub]
  rw [kSeries, kSeries, kSeries, kSeries,
    extend_expSeries_of_apply φ (y := half d i • y) (by rw [map_smul, h, smul_constant]),
    extend_expSeries_of_apply φ (y := half d i • -y) (by rw [map_smul, map_neg, h, ← map_neg,
        smul_constant])]

/-- A map applied to coefficients commutes with `kRatio`. -/
theorem mapAlgHom_kRatio (g : A →ₐ[k] B) (i : I) (x : A) :
    mapAlgHom g (kRatio (k := k) d i x) = kRatio (k := k) d i (g x) := by
  refine qDiff_mul_left_cancel d i ?_
  rw [qDiff_mul_kRatio]
  conv_lhs => rw [← mapAlgHom_scalarSeries g (qDiff d i), ← map_mul, qDiff_mul_kRatio, map_sub]
  simp [kSeries, mapAlgHom_expSeries_apply]

end Canon.FormalQuantumGroup

end
