import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Universal

/-!
# Divided powers and weights

At every parameter and in every rank the divided powers of `E i` and `F i` shift weights by
multiples of the simple root of `i`.

## Main statements

* `Canon.LusztigSpecialisation.dividedF_smul_mem_weightSpace_sub`
* `Canon.LusztigSpecialisation.dividedE_smul_mem_weightSpace_add`
-/

noncomputable section

open Finsupp

namespace Canon

variable {I : Type*} {D : CartanDatum I}

namespace QuantumGroup

/-- The binomial elements of an index move past every generator `F i`. -/
lemma kBinom_mul_F_of_index (j i : I) (c : ℤ) : ∀ t : ℕ,
    (kBinom j c t : GenericQuantumGroup D) * F i = F i * kBinom j (c - D.a j i) t
  | 0 => by simp [kBinom]
  | t + 1 => by
    have hd := D.symmetrizable i j
    have hK : ∀ s : ℤ, (K (s • D.rootLattice.root j) : GenericQuantumGroup D) * F i =
        (((qVar ^ D.d j) ^ (-(s * D.a j i)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          (F i * K (s • D.rootLattice.root j)) := by
      intro s
      rw [K_mul_F, ← zpow_natCast qVar, ← zpow_mul]
      congr 3
      simp [CartanDatum.rootLattice]
      linear_combination s * hd
    have h₁ := hK 1
    have h₂ := hK (-1)
    rw [one_smul] at h₁
    rw [neg_one_smul] at h₂
    rw [kBinom_succ, kBinom_succ, mul_assoc]
    simp only [smul_mul_assoc, sub_mul, Ki_eq, h₁, h₂, smul_smul, ← Units.val_mul, ← zpow_add]
    rw [← mul_assoc (F i), ← kBinom_mul_F_of_index j i c t, mul_assoc]
    congr 1
    simp only [mul_smul_comm, mul_sub]
    congr 5 <;> ring

/-- The binomial elements of an index move past every divided power of an `F i`. -/
lemma kBinom_mul_dividedF_of_index (j i : I) (c : ℤ) (r t : ℕ) :
    (kBinom j c t : GenericQuantumGroup D) * dividedF i r =
      dividedF i r * kBinom j (c - r * D.a j i) t := by
  simp only [dividedF, mul_smul_comm, smul_mul_assoc]
  congr 1
  induction r generalizing c with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', ← mul_assoc, kBinom_mul_F_of_index, mul_assoc, ih, ← mul_assoc]
    congr 2
    push_cast
    ring

/-- The binomial elements of an index move past every divided power of an `E i`. -/
lemma dividedE_mul_kBinom_of_index (j i : I) (c : ℤ) (r t : ℕ) :
    (dividedE i r : GenericQuantumGroup D) * kBinom j c t =
      kBinom j (c - r * D.a j i) t * dividedE i r := by
  have h := congrArg exchange
    (kBinom_mul_dividedF_of_index (D := D) j i ((t : ℤ) - 1 - (c - r * D.a j i)) r t)
  simp only [map_mul, exchange_kBinom, exchange_dividedF, smul_mul_assoc, mul_smul_comm] at h
  have h' := smul_right_injective (GenericQuantumGroup D)
    (pow_ne_zero t (neg_ne_zero.2 (one_ne_zero : (1 : RatFunc ℚ) ≠ 0))) h
  rw [show (t : ℤ) - 1 - ((t : ℤ) - 1 - (c - r * D.a j i)) = c - r * D.a j i by ring,
    show (t : ℤ) - 1 - ((t : ℤ) - 1 - (c - r * D.a j i) - r * D.a j i) = c by ring] at h'
  exact h'.symm

end QuantumGroup

namespace LusztigSpecialisation

open lusztigForm

variable {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  {M : Type*} [AddCommGroup M] [Module k M] [Module (LusztigSpecialisation D ζ) M]
  [IsScalarTower k (LusztigSpecialisation D ζ) M] {μ : I → ℤ} {v : M}

/-- The value of a simple coroot on a simple root, as the exponent of `q` with which `K` moves
past a divided power. -/
lemma d_mul_coroot_single (i j : I) :
    (D.d i : ℤ) * D.rootLattice.coroot i (single j 1) = D.d j * D.a j i := by
  simp [CartanDatum.rootLattice, D.symmetrizable i j]

/-- A divided power of `F i` lowers the weight by a multiple of the simple root. -/
lemma dividedF_smul_mem_weightSpace_sub (i : I) (hv : v ∈ weightSpace D ζ M μ) (r : ℕ) :
    ofForm D ζ (dividedF D i r) • v ∈ weightSpace D ζ M fun j => μ j - r * D.a j i := by
  refine mem_weightSpace.2 ⟨fun j => ?_, fun j t => ?_⟩
  · rw [← mul_smul, ← map_mul, lusztigForm.K_mul_dividedF, ofForm_smul,
      smul_assoc, map_mul, mul_smul, (mem_weightSpace.1 hv).1 j, smul_comm (ofForm D ζ _),
      evalLaurent_T, smul_smul, ← Units.val_mul, ← zpow_natCast ζ (D.d j), ← zpow_mul,
      ← zpow_mul, ← zpow_add]
    congr 3
    linear_combination (-(r : ℤ)) * d_mul_coroot_single (D := D) i j
  · have e : kBinom D j 0 t * dividedF D i r = dividedF D i r * kBinom D j (0 - r * D.a j i) t :=
      Subtype.ext (QuantumGroup.kBinom_mul_dividedF_of_index j i 0 r t)
    rw [← mul_smul, ← map_mul, e, map_mul, mul_smul, kBinom_smul_of_mem hv, smul_comm]
    congr 2; ring

/-- A divided power of `E i` raises the weight by a multiple of the simple root. -/
lemma dividedE_smul_mem_weightSpace_add (i : I) (hv : v ∈ weightSpace D ζ M μ) (r : ℕ) :
    ofForm D ζ (dividedE D i r) • v ∈ weightSpace D ζ M fun j => μ j + r * D.a j i := by
  refine mem_weightSpace.2 ⟨fun j => ?_, fun j t => ?_⟩
  · rw [← mul_smul, ← map_mul, lusztigForm.K_mul_dividedE, ofForm_smul,
      smul_assoc, map_mul, mul_smul, (mem_weightSpace.1 hv).1 j, smul_comm (ofForm D ζ _),
      evalLaurent_T, smul_smul, ← Units.val_mul, ← zpow_natCast ζ (D.d j), ← zpow_mul,
      ← zpow_mul, ← zpow_add]
    congr 3
    linear_combination (r : ℤ) * d_mul_coroot_single (D := D) i j
  · have e : dividedE D i r * kBinom D j (r * D.a j i) t = kBinom D j 0 t * dividedE D i r := by
      refine Subtype.ext ((QuantumGroup.dividedE_mul_kBinom_of_index j i _ r t).trans ?_)
      rw [sub_self]; rfl
    rw [← mul_smul, ← map_mul, ← e, map_mul, mul_smul, kBinom_smul_of_mem hv, smul_comm]

end LusztigSpecialisation

end Canon

end
