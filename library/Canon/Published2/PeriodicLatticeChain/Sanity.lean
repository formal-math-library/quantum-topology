import Canon.Published2.PeriodicLatticeChain
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Order.SuccPred.LinearLocallyFinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests of periodic lattice chains

* The chain continues the given lattices and is periodic up to the automorphism, and it is the only
  such family.
* It increases when the given lattices do and the last of them lies in the image of the first.
* The standard chain in the plane at the prime `2`.
* The standard chain over a local field.
-/

namespace Published2.PeriodicLatticeChainSanity

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {n : ℕ} [NeZero n]

/-- The chain continues the given lattices. -/
theorem chain_natCast (g : V ≃ₗ[R] V) (Λ : Fin n → Submodule R V) (i : Fin n) :
    periodicLatticeChain g Λ i = Λ i := by
  have hi := i.isLt
  rw [periodicLatticeChain, Int.ediv_eq_zero_of_lt (by lia) (by lia),
    Int.emod_eq_of_lt (by lia) (by lia), zpow_zero, Int.toNat_natCast, Fin.ofNat_val_eq_self]
  exact Submodule.map_id _

private theorem chain_add_mul (g : V ≃ₗ[R] V) (Λ : Fin n → Submodule R V) (i q : ℤ) :
    periodicLatticeChain g Λ (i + q * n) =
      (periodicLatticeChain g Λ i).map ((g ^ q : V ≃ₗ[R] V) : V →ₗ[R] V) := by
  have hn : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne n)
  rw [periodicLatticeChain, periodicLatticeChain, Int.add_mul_emod_self_right,
    Int.add_mul_ediv_right _ _ hn, add_comm, zpow_add, ← Submodule.map_comp]
  rfl

/-- A step by `n` applies the automorphism. -/
theorem chain_add (g : V ≃ₗ[R] V) (Λ : Fin n → Submodule R V) (i : ℤ) :
    periodicLatticeChain g Λ (i + n) = (periodicLatticeChain g Λ i).map (g : V →ₗ[R] V) := by
  have h := chain_add_mul g Λ i 1
  rwa [one_mul, zpow_one] at h

/-- These two properties determine the chain. -/
theorem eq_chain (g : V ≃ₗ[R] V) (Λ : Fin n → Submodule R V) (M : ℤ → Submodule R V)
    (h0 : ∀ i : Fin n, M i = Λ i) (h : ∀ i, M (i + n) = (M i).map (g : V →ₗ[R] V)) :
    M = periodicLatticeChain g Λ := by
  have hq : ∀ i q : ℤ, M (i + q * n) = (M i).map ((g ^ q : V ≃ₗ[R] V) : V →ₗ[R] V) := by
    intro i q
    induction q with
    | zero => rw [zero_mul, add_zero, zpow_zero]; exact (Submodule.map_id _).symm
    | succ q ih =>
      rw [add_mul, one_mul, ← add_assoc, h, ih, add_comm, zpow_add, zpow_one, ← Submodule.map_comp]
      rfl
    | pred q ih =>
      have h1 := h (i + (-q - 1) * n)
      rw [show i + (-(q : ℤ) - 1) * n + n = i + -(q : ℤ) * n by ring, ih] at h1
      refine Submodule.map_injective_of_injective (f := (g : V →ₗ[R] V)) g.injective ?_
      have e : g ^ (-(q : ℤ)) = g * g ^ (-(q : ℤ) - 1) := by
        rw [← zpow_one_add]
        congr 1
        ring
      rw [← h1, e, ← Submodule.map_comp]
      rfl
  funext i
  have hn : (0 : ℤ) < n := Int.natCast_pos.2 (NeZero.pos n)
  have hr := Int.emod_nonneg i hn.ne'
  have hr' := Int.emod_lt_of_pos i hn
  have hi : ((Fin.ofNat n (i % n).toNat : Fin n) : ℤ) = i % n := by
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by lia), Int.toNat_of_nonneg hr]
  have h1 := hq (i % n) (i / n)
  rw [mul_comm, Int.emod_add_mul_ediv, ← hi, h0] at h1
  exact h1

/-- The chain is increasing when the given lattices are, and the last lies in the image of the
first. -/
theorem monotone_chain (g : V ≃ₗ[R] V) (Λ : Fin n → Submodule R V) (hΛ : Monotone Λ)
    (h : ∀ i, Λ i ≤ (Λ 0).map (g : V →ₗ[R] V)) : Monotone (periodicLatticeChain g Λ) := by
  have hn : (0 : ℤ) < n := Int.natCast_pos.2 (NeZero.pos n)
  have key : ∀ i : Fin n, periodicLatticeChain g Λ i ≤ periodicLatticeChain g Λ (i + 1) := by
    intro i
    rw [chain_natCast]
    rcases eq_or_ne ((i : ℕ) + 1) n with hi | hi
    · have h1 := chain_add g Λ ((0 : Fin n) : ℕ)
      rw [chain_natCast, Fin.val_zero, Nat.cast_zero, zero_add] at h1
      rw [show ((i : ℕ) : ℤ) + 1 = n by lia, h1]
      exact h i
    · have h1 := chain_natCast g Λ ⟨i + 1, by lia⟩
      rw [Nat.cast_add, Nat.cast_one] at h1
      rw [h1]
      exact hΛ (Nat.le_succ _)
  refine monotone_int_of_le_succ fun i => ?_
  have hr := Int.emod_nonneg i hn.ne'
  have hr' := Int.emod_lt_of_pos i hn
  have h1 := key ⟨(i % n).toNat, by lia⟩
  rw [Int.toNat_of_nonneg hr] at h1
  have h2 := Submodule.map_mono (f := ((g ^ (i / n) : V ≃ₗ[R] V) : V →ₗ[R] V)) h1
  rw [← chain_add_mul, ← chain_add_mul, add_right_comm, mul_comm, Int.emod_add_mul_ediv] at h2
  exact h2

/-- The standard chain in the plane at the prime `2`: the lattices `ℤ ^ 2` and `(1 / 2) ℤ × ℤ` are
followed by their halves and preceded by their doubles. -/
theorem standard_chain :
    let L : ℚ → ℚ → Submodule ℤ (ℚ × ℚ) := fun a b =>
      (Submodule.span ℤ {a}).prod (Submodule.span ℤ {b})
    let g := (LinearEquiv.smulOfNeZero ℚ (ℚ × ℚ) (1 / 2) (by norm_num)).restrictScalars ℤ
    periodicLatticeChain g ![L 1 1, L (1 / 2) 1] 2 = L (1 / 2) (1 / 2) ∧
      periodicLatticeChain g ![L 1 1, L (1 / 2) 1] 3 = L (1 / 4) (1 / 2) ∧
      periodicLatticeChain g ![L 1 1, L (1 / 2) 1] (-1) = L 1 2 := by
  intro L g
  have hg : ∀ a b : ℚ, (L a b).map (g : (ℚ × ℚ) →ₗ[ℤ] (ℚ × ℚ)) = L (a / 2) (b / 2) := by
    intro a b
    ext v
    simp only [Submodule.mem_map, L, Submodule.mem_prod, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨w, ⟨⟨k, hk⟩, ⟨l, hl⟩⟩, rfl⟩
      refine ⟨⟨k, ?_⟩, ⟨l, ?_⟩⟩
      · simp [g, ← hk]; ring
      · simp [g, ← hl]; ring
    · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
      refine ⟨(k • a, l • b), ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩, ?_⟩
      ext
      · simp [g, ← hk]; ring
      · simp [g, ← hl]; ring
  have h0 := chain_natCast g ![L 1 1, L (1 / 2) 1] 0
  have h1 := chain_natCast g ![L 1 1, L (1 / 2) 1] 1
  have h2 := chain_add g ![L 1 1, L (1 / 2) 1] 0
  have h3 := chain_add g ![L 1 1, L (1 / 2) 1] 1
  have h4 := chain_add g ![L 1 1, L (1 / 2) 1] (-1)
  norm_num at h0 h1 h2 h3 h4
  refine ⟨by rw [h2, h0, hg], by rw [h3, h1, hg]; norm_num, ?_⟩
  refine Submodule.map_injective_of_injective (f := (g : (ℚ × ℚ) →ₗ[ℤ] (ℚ × ℚ))) g.injective ?_
  rw [← h4, h1, hg]
  norm_num

open ValuativeRel in
/-- The standard chain over a local field with uniformiser `ϖ`: for `0 ≤ r < n` the lattice `Λ_r` is
spanned by the first `r` unit vectors, divided by `ϖ`, and the other unit vectors, and the chain
continues these lattices by the multiplication with `ϖ⁻¹`. -/
theorem mem_standard_chain {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {ϖ : 𝒪[K]} (h : Irreducible ϖ) {n : ℕ} [NeZero n]
    (g : (Fin n → K) ≃ₗ[𝒪[K]] (Fin n → K)) (hg : ∀ v, g v = (ϖ : K)⁻¹ • v) (i : ℤ) (v : Fin n → K) :
    v ∈ periodicLatticeChain g (fun r => Submodule.span 𝒪[K]
        (Set.range fun j => Pi.single j (if j < r then (ϖ : K)⁻¹ else 1))) i ↔
      ∀ j : Fin n, (ϖ : K) ^ (i / n + if (j : ℤ) < i % n then 1 else 0) * v j ∈ 𝒪[K] := by
  have h0 : (ϖ : K) ≠ 0 := fun h0 => h.ne_zero (Subtype.ext h0)
  have hq : ∀ (q : ℤ) (v : Fin n → K), (g ^ q) v = (ϖ : K) ^ (-q) • v := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro v
      rw [zpow_add_one, LinearEquiv.mul_apply, hg, ih, smul_smul, neg_add, zpow_add₀ h0,
        zpow_neg_one]
    | pred q ih =>
      intro v
      have h1 : g⁻¹ v = (ϖ : K) • v := by
        refine (LinearEquiv.symm_apply_eq g).2 ?_
        rw [hg, inv_smul_smul₀ h0]
      rw [zpow_sub_one, LinearEquiv.mul_apply, h1, ih, smul_smul, neg_sub, sub_neg_eq_add, add_comm,
        zpow_add₀ h0, neg_neg, zpow_one]
  have hs : (g ^ (i / n)).symm v = (ϖ : K) ^ (i / n) • v := by
    rw [LinearEquiv.symm_apply_eq, hq, smul_smul, ← zpow_add₀ h0, neg_add_cancel, zpow_zero,
      one_smul]
  have hn : (0 : ℤ) < n := Int.natCast_pos.2 (NeZero.pos n)
  have hr := Int.emod_nonneg i hn.ne'
  have hr' := Int.emod_lt_of_pos i hn
  rw [periodicLatticeChain, Submodule.mem_map_equiv, hs, Submodule.mem_span_range_iff_exists_fun]
  simp_rw [← Pi.single_smul, Finset.univ_sum_single, funext_iff]
  have hj : ∀ j : Fin n, (ϖ : K) ^ (i / n + if (j : ℤ) < i % n then 1 else 0) * v j =
      (if j < Fin.ofNat n (i % n).toNat then (ϖ : K)⁻¹ else 1)⁻¹ * ((ϖ : K) ^ (i / n) • v) j := by
    intro j
    have h1 : j < Fin.ofNat n (i % n).toNat ↔ (j : ℤ) < i % n := by
      rw [Fin.lt_def, Fin.val_ofNat, Nat.mod_eq_of_lt (by lia)]
      lia
    rw [zpow_add₀ h0, mul_comm (_ ^ _), mul_assoc, Pi.smul_apply, smul_eq_mul]
    congr 1
    by_cases h2 : (j : ℤ) < i % n
    · rw [if_pos h2, if_pos (h1.2 h2), inv_inv, zpow_one]
    · rw [if_neg h2, if_neg (mt h1.1 h2), inv_one, zpow_zero]
  have ha : ∀ j : Fin n, (if j < Fin.ofNat n (i % n).toNat then (ϖ : K)⁻¹ else 1) ≠ 0 := fun j => by
    split_ifs
    exacts [inv_ne_zero h0, one_ne_zero]
  simp_rw [hj]
  constructor
  · rintro ⟨c, hc⟩ j
    rw [← hc, Subring.smul_def, smul_eq_mul, mul_comm, mul_inv_cancel_right₀ (ha j)]
    exact (c j).2
  · exact fun H => ⟨fun j => ⟨_, H j⟩, fun j => by
      rw [Subring.smul_def, smul_eq_mul, mul_comm, mul_inv_cancel_left₀ (ha j)]⟩

end Published2.PeriodicLatticeChainSanity
