import Canon.Lemmas.Links3.Nichols.SkewDerivation
import Canon.Lemmas.Links3.Nichols.SerreElement
import Canon.Published3.Nichols.BraidedAdjoint
import Canon.Published3.Nichols.Operators
import Canon.RingTheory.HopfAlgebra.Nichols.CartanType

/-!
# Tests for the braided adjoint action on the free algebra

The braided adjoint action of a generator is a skew derivation and gives the Lie bracket for the
trivial braiding. Its powers give the quantum Serre elements, as for `sl₃`, and it is the braided
commutator of the library with a generator. It keeps the kernel of the skew derivation at the
generator, and it induces the braided adjoint action on the Nichols algebra.
-/

namespace Published3.Nichols

open FreeAlgebra Published3.QuantumGroup Published3.Links.SerreElement

variable {k I : Type*} [Field k] (q : I → I → kˣ) (i : I)

/-- The braided commutator of two generators. -/
theorem braidedAdjoint_ι (j : I) :
    braidedAdjoint q i (ι k j) = ι k i * ι k j - (q i j : k) • (ι k j * ι k i) := by
  simp [braidedAdjoint]

/-- The braided adjoint action is a skew derivation for the automorphism `σ i`. -/
theorem braidedAdjoint_mul (a b : FreeAlgebra k I) : braidedAdjoint q i (a * b) =
    braidedAdjoint q i a * b + rescale (q i) a * braidedAdjoint q i b := by
  simp [braidedAdjoint, sub_mul, mul_sub, mul_assoc]

/-- For the trivial braiding the braided adjoint action is the commutator. -/
theorem braidedAdjoint_one (y : FreeAlgebra k I) : braidedAdjoint 1 i y = ⁅ι k i, y⁆ := by
  have h : rescale (1 : I → kˣ) = AlgHom.id k (FreeAlgebra k I) := by ext j; simp
  simp [braidedAdjoint, h, Ring.lie_def]

/-- The powers of the braided adjoint action are the iterated braided commutators
`(ad_c x i) ^ n (x j)`. -/
theorem braidedAdjoint_pow_ι (j : I) (n : ℕ) : (braidedAdjoint q i ^ n) (ι k j) =
    iteratedQCommutator (q i i : k) (q i j) (ι k i) (ι k j) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : rescale (q i) (serreElement q i j n) =
        ((q i j : k) * (q i i : k) ^ n) • serreElement q i j n := by
      rw [rescale_serreElement, mul_comm]
    rw [pow_succ', Module.End.mul_apply, ih]
    change ι k i * serreElement q i j n - rescale (q i) (serreElement q i j n) * ι k i = _
    rw [h, smul_mul_assoc]
    rfl

/-- Example: for `q i i = v ^ 2` and `q i j = v⁻¹` the second power gives the quantum Serre element
of `sl₃`. -/
theorem braidedAdjoint_sq (v : kˣ) (j : I) (hi : q i i = v ^ 2) (hj : q i j = v⁻¹) :
    (braidedAdjoint q i ^ 2) (ι k j) = ι k i ^ 2 * ι k j -
      ((v : k) + (v⁻¹ : kˣ)) • (ι k i * ι k j * ι k i) + ι k j * ι k i ^ 2 := by
  have hv : (v⁻¹ : kˣ) * (v : k) ^ 2 = v := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, pow_two, inv_mul_cancel_left]
  have h1 : (v : k) * (v⁻¹ : kˣ) = 1 := v.mul_inv
  rw [braidedAdjoint_pow_ι]
  change serreElement q i j 2 = _
  rw [serreElement_succ, serreElement_succ, hi, hj, Units.val_pow_eq_pow_val, pow_zero, mul_one,
    pow_one, hv]
  change ι k i * (ι k i * ι k j - _ • (ι k j * ι k i)) -
    (v : k) • ((ι k i * ι k j - _ • (ι k j * ι k i)) * ι k i) = _
  rw [mul_sub, sub_mul, smul_sub, smul_mul_assoc, smul_smul, h1, mul_smul_comm, add_smul, one_smul]
  noncomm_ring

/-- A generator commutes with itself in the braided sense only if its braiding is trivial. -/
theorem braidedAdjoint_ι_self_eq_zero_iff : braidedAdjoint q i (ι k i) = 0 ↔ q i i = 1 := by
  have h : braidedAdjoint q i (ι k i) = (1 - (q i i : k)) • (ι k i * ι k i) := by
    rw [braidedAdjoint_ι, sub_smul, one_smul]
  have h0 : ι k i * ι k i ≠ 0 := fun h0 => by
    simpa using congrArg (FreeAlgebra.lift k fun _ => (1 : k)) h0
  rw [h, smul_eq_zero, or_iff_left h0, sub_eq_zero, eq_comm, Units.val_eq_one]

/-- The braided adjoint action keeps the kernel of the skew derivation at the generator. -/
theorem rightDerivation_braidedAdjoint_eq_zero [DecidableEq I] {y : FreeAlgebra k I}
    (h : rightDerivation q i y = 0) : rightDerivation q i (braidedAdjoint q i y) = 0 := by
  change rightDerivation q i (ι k i * y - rescale (q i) y * ι k i) = 0
  rw [map_sub, rightDerivation_mul, rightDerivation_mul, rightDerivation_rescale, h]
  simp

/-- The projection to the Nichols algebra is compatible with the braided adjoint actions. -/
theorem mk_braidedAdjoint [DecidableEq I] (y : FreeAlgebra k I) :
    Ideal.Quotient.mkₐ k (nicholsIdeal q) (braidedAdjoint q i y) =
      NicholsAlgebra.braidedAdjoint q i (Ideal.Quotient.mkₐ k (nicholsIdeal q) y) :=
  map_sub (Ideal.Quotient.mkₐ k (nicholsIdeal q)) _ _

/-- The braided adjoint action is the braided commutator with a generator in the iterated braided
commutators of the library. -/
theorem braidedAdjoint_braidedBracket [Fintype I] [DecidableEq I] (w : FreeMagma I) :
    braidedAdjoint q i (w.braidedBracket (.of fun i j => (q i j : k)) (ι k)) =
      (FreeMagma.of i * w).braidedBracket (.of fun i j => (q i j : k)) (ι k) := by
  have hc (γ : I → ℕ) : Matrix.diagonalChar (.of fun i j => (q i j : k)) (FreeMagma.of i).degree γ =
      ∏ j, (q i j : k) ^ γ j := by
    rw [Matrix.diagonalChar, Finset.prod_eq_single i]
    · simp [FreeMagma.degree]
    · intro l _ hl
      simp [FreeMagma.degree, Pi.single_eq_of_ne hl]
    · simp
  have h (u : FreeMagma I) : rescale (q i) (u.braidedBracket (.of fun i j => (q i j : k)) (ι k)) =
      (∏ j, (q i j : k) ^ u.degree j) • u.braidedBracket (.of fun i j => (q i j : k)) (ι k) := by
    induction u with
    | ih1 j =>
      rw [Finset.prod_eq_single j]
      · simp [FreeMagma.braidedBracket, FreeMagma.degree]
      · intro l _ hl
        simp [FreeMagma.degree, Pi.single_eq_of_ne hl]
      · simp
    | ih2 u w hu hw =>
      have hd (j : I) : (u * w).degree j = u.degree j + w.degree j := rfl
      change rescale (q i) (_ * _ - _ • (_ * _)) = _ • (_ * _ - _ • (_ * _))
      simp only [map_sub, map_smul, map_mul, hu, hw, hd, pow_add, Finset.prod_mul_distrib,
        smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
      congr 2 <;> ring
  change ι k i * _ - rescale (q i) _ * ι k i = ι k i * _ - _ • (_ * ι k i)
  rw [h, hc, smul_mul_assoc]

end Published3.Nichols
