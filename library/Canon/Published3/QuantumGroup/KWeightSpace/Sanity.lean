/-
Tests of the weight spaces for the elements `K_i`.
-/
import Canon.Published3.QuantumGroup.KWeightSpace
import Canon.Lemmas.QuantumGroup.RestrictedCartanPower
import Canon.Lemmas.QuantumGroup.SquareSwitch
import Canon.Lemmas.Tilting.WeylModule
import Canon.QuantumGroup.RestrictedWeight.Sanity

/-!
# Weight spaces for the elements `K_i`, tested

Away from the roots of unity they are the weight spaces of the library, in which Lusztig's binomial
elements act through the weight as well.  At every value of the parameter they contain these, the
highest weight vectors of the Weyl modules among them, and the divided powers `E_i^(n)` and
`F_i^(n)` shift them by multiples of the simple roots.  At a root of unity they may be larger.
-/

namespace Published3.QuantumGroup.KWeightSpaceSanity

open _root_.QuantumGroup _root_.QuantumGroup.RestrictedUq

section General

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ} {V : Type*}
  [AddCommGroup V] [Module B V]
  (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V)

/-- A vector has weight `x` when each `K_i` multiplies it by `ζ_i ^ x i`. -/
theorem mem_iff (x : I → ℤ) (v : V) : v ∈ kWeightSpace ρ x ↔
    ∀ i, ρ (K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root i)) v =
      (((ζ ^ C.d i) ^ x i : Bˣ) : B) • v := by
  simp only [kWeightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

/-- The weight vectors of the library, on which the binomial elements act through the weight too,
are weight vectors. -/
theorem weightSpace_le (x : I → ℤ) : RestrictedUq.weightSpace ρ x ≤ kWeightSpace ρ x :=
  fun v hv => (mem_iff ρ x v).mpr fun i => (hv i).1

/-- `E_i^(n)` adds `n` times the simple root of `i` to the weight. -/
theorem E_apply_mem {x : I → ℤ} {v : V} (hv : v ∈ kWeightSpace ρ x) (i : I) (n : ℕ) :
    ρ (E (RootDatum.rootLattice C) B ζ i n) v ∈ kWeightSpace ρ fun j => x j + n * C.cartan j i := by
  rw [mem_iff] at hv ⊢
  intro j
  rw [← Module.End.mul_apply, ← map_mul, K_mul_E, map_smul, LinearMap.smul_apply, map_mul,
    Module.End.mul_apply, hv j, map_smul, smul_smul, LatticeDatum.pairing_root,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 2
  rw [← zpow_natCast ζ, ← zpow_mul, ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 1
  ring

/-- `F_i^(n)` subtracts `n` times the simple root of `i` from the weight. -/
theorem F_apply_mem {x : I → ℤ} {v : V} (hv : v ∈ kWeightSpace ρ x) (i : I) (n : ℕ) :
    ρ (F (RootDatum.rootLattice C) B ζ i n) v ∈ kWeightSpace ρ fun j => x j - n * C.cartan j i := by
  rw [mem_iff] at hv ⊢
  intro j
  rw [← Module.End.mul_apply, ← map_mul, K_mul_F, map_smul, LinearMap.smul_apply, map_mul,
    Module.End.mul_apply, hv j, map_smul, smul_smul, LatticeDatum.pairing_root,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 2
  rw [← zpow_natCast ζ, ← zpow_mul, ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 1
  ring

end General

/-- The highest weight vector of the Weyl module of highest weight `x` has weight `x`. -/
theorem highestWeightVector_mem {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
    (x : I → ℤ) : Tilting.WeylModule.highestWeightVector C B ζ x ∈
      kWeightSpace (Tilting.WeylModule.action C B ζ x) x :=
  weightSpace_le _ x (Tilting.WeylModule.highestWeightVector_mem_weightSpace C B ζ x)

/-- Over a field, if the parameter is not a root of unity, then the weight spaces are those of the
library. -/
theorem eq_weightSpace {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ} {V : Type*}
    [AddCommGroup V] [Module k V] (hζ : ∀ n : ℤ, ζ ^ n = 1 → n = 0)
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) (x : I → ℤ) :
    kWeightSpace ρ x = RestrictedUq.weightSpace ρ x := by
  refine le_antisymm (fun v hv i => ?_) (weightSpace_le ρ x)
  have hi := (mem_iff ρ x v).mp hv i
  refine ⟨hi, fun t => ?_⟩
  have hp := pow_zpow_eq_one ζ hζ (C.d_pos i).ne'
  have hi' : ρ (K (RootDatum.rootLattice C) k ζ (-(RootDatum.rootLattice C).root i)) v =
      (((ζ ^ C.d i) ^ (-x i) : kˣ) : k) • v := by
    have h := LinearMap.congr_fun (congrArg ρ (K_neg_root_mul_K_root (RootDatum.rootLattice C) k ζ i))
      v
    rw [map_mul, Module.End.mul_apply, hi, map_smul, map_one, Module.End.one_apply] at h
    rw [← one_smul k (ρ _ v), ← Units.val_one, ← zpow_zero (ζ ^ C.d i), ← neg_add_cancel (x i),
      zpow_add, Units.val_mul, mul_smul, h]
  induction t with
  | zero => rw [kBinomial_zero, map_one, qBinomialInt_zero_right, one_smul, Module.End.one_apply]
  | succ t ih =>
    have h := LinearMap.congr_fun (congrArg ρ
      (sub_inv_smul_kBinomial_succ (RootDatum.rootLattice C) k ζ i 0 t)) v
    rw [map_smul, map_mul, map_sub, map_smul, map_smul, LinearMap.smul_apply, Module.End.mul_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, hi, hi', smul_smul,
      smul_smul, ← sub_smul, map_smul, ih, smul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_add,
      ← zpow_add, show 0 - (t : ℤ) + x i = x i - t by ring,
      show -(0 - (t : ℤ)) + -x i = -(x i - t) by ring, ← sub_inv_mul_qInt, ← sub_inv_mul_qInt,
      mul_assoc, ← qInt_mul_qBinomialInt_succ, ← mul_assoc, mul_smul _ (qBinomialInt _ _ _)] at h
    exact smul_right_injective V (mul_ne_zero (val_sub_val_inv_ne_zero _ hp)
      (qInt_ne_zero _ hp (by omega))) h

/-- At a root of unity the weight spaces may be larger: in the Weyl module of highest weight two of
quantum `sl₂` at `ζ = -1` all vectors have weight `0`. -/
theorem ne_weightSpace : ∃ ρ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ (-1) →ₐ[ℚ]
    Module.End ℚ (Fin 3 → ℚ), kWeightSpace ρ 0 = ⊤ ∧ RestrictedUq.weightSpace ρ 0 ≠ ⊤ := by
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6⟩ := RestrictedWeightSanity.exists_weyl_two_neg_one
  refine ⟨ρ, eq_top_iff.mpr fun v _ => (mem_iff ρ 0 v).mpr fun i => ?_, fun h => ?_⟩
  · rw [Subsingleton.elim i 0, h1]
    simp
  · exact h5 0 (h ▸ Submodule.mem_top)

end Published3.QuantumGroup.KWeightSpaceSanity
