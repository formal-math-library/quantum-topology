/-
The simple module of a given dimension of the small quantum group of sl₂ is unique.
-/
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Rep
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The simple modules of `u_ζ(sl₂)` of a given dimension

A simple module of `u_ζ(sl₂)` of dimension `n + 1`, `n < ℓ`, has a vector killed by `E` and of
weight `ζ^m`, and its images under the powers of `F` form a basis on which the generators act as
on `simpleRep ζ ℓ n`.

## Main results

* `QuantumGroup.SmallSlTwo.exists_linearEquiv_simpleRep`: every simple module of dimension
  `n + 1` is isomorphic to `simpleRep ζ ℓ n`.
-/

noncomputable section

open Module

universe u

namespace QuantumGroup

namespace SmallSlTwo

attribute [local instance] isSmallRoot

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ)
  [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- For `ℓ > 1` and a natural number `a`, `[a] = 0` exactly when `ℓ` divides `a`. -/
theorem balancedInt_eq_zero_iff (hℓ : 1 < ℓ) (a : ℕ) : balancedInt ζ (a : ℤ) = 0 ↔ ℓ ∣ a := by
  have hd : (ζ : k) - (ζ : k)⁻¹ ≠ 0 :=
    (sub_inv_ne_zero_or ζ ℓ).resolve_right (by omega)
  have h := balancedInt_natCast_mul_sub ζ a
  rw [Units.val_inv_eq_inv_val] at h
  rw [← mul_left_inj' hd, zero_mul, h, sub_eq_zero, inv_pow,
    ← mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ ζ.ne_zero), ← pow_add, ← two_mul, pow_mul,
    (isPrimitiveRoot_sq ζ ℓ).pow_eq_one_iff_dvd]

omit hodd in
/-- `ζ^a = ζ^b` for exponents congruent modulo `ℓ`. -/
theorem zpow_eq_zpow_of_dvd {a b : ℤ} (h : (ℓ : ℤ) ∣ a - b) : ζ ^ a = ζ ^ b := by
  obtain ⟨t, ht⟩ := h
  have h1 : ζ ^ (ℓ : ℤ) = 1 := by
    rw [zpow_natCast]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, hζ.out.pow_eq_one, Units.val_one])
  rw [show a = b + (ℓ : ℤ) * t by omega, zpow_add, zpow_mul, h1, one_zpow, mul_one]

/-- `[a]` depends only on `a` modulo `ℓ`, for `ℓ > 1`. -/
theorem balancedInt_add_mul (hℓ : 1 < ℓ) (a t : ℕ) :
    balancedInt ζ ((a + ℓ * t : ℕ) : ℤ) = balancedInt ζ (a : ℤ) := by
  have hd : (ζ : k) - (ζ : k)⁻¹ ≠ 0 :=
    (sub_inv_ne_zero_or ζ ℓ).resolve_right (by omega)
  have hb : ∀ b : ℕ, balancedInt ζ (b : ℤ) =
      ((ζ : k) ^ b - ((ζ : k)⁻¹) ^ b) / ((ζ : k) - (ζ : k)⁻¹) := fun b => by
    rw [eq_div_iff hd, ← Units.val_inv_eq_inv_val, balancedInt_natCast_mul_sub]
  rw [hb, hb, pow_add, pow_add, pow_mul, pow_mul, inv_pow (ζ : k) ℓ, hζ.out.pow_eq_one, inv_one,
    one_pow, mul_one, mul_one]

omit hodd hζ in
/-- A submodule stable under the images of `E`, `F` and `K` is stable under the algebra. -/
theorem apply_mem_of_generators {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : SmallSlTwo ζ ℓ →ₐ[k] Module.End k V) (W : Submodule k V)
    (hE : ∀ v ∈ W, ρ (E ζ ℓ) v ∈ W) (hF : ∀ v ∈ W, ρ (F ζ ℓ) v ∈ W)
    (hK : ∀ v ∈ W, ρ (K ζ ℓ) v ∈ W) (a : SmallSlTwo ζ ℓ) : ∀ v ∈ W, ρ a v ∈ W := by
  obtain ⟨y, rfl⟩ : ∃ y, mk ζ ℓ y = a := RingQuot.mkAlgHom_surjective k (rel ζ ℓ) a
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    intro v hv
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply]
    exact W.smul_mem r hv
  | grade1 i =>
    rw [show mk ζ ℓ (FreeAlgebra.ι k i) = ![E ζ ℓ, F ζ ℓ, K ζ ℓ] i by fin_cases i <;> rfl]
    fin_cases i
    exacts [hE, hF, hK]
  | mul a b ha hb =>
    intro v hv
    rw [map_mul, map_mul, Module.End.mul_apply]
    exact ha _ (hb v hv)
  | add a b ha hb =>
    intro v hv
    rw [map_add, map_add, LinearMap.add_apply]
    exact W.add_mem (ha v hv) (hb v hv)

/-- In a non-zero module a vector killed by `E` can be chosen of weight `ζ^m` with `m ≥ ℓ`. -/
theorem exists_highestWeightVector {V : Type*} [AddCommGroup V] [Module k V] [Nontrivial V]
    (ρ : SmallSlTwo ζ ℓ →ₐ[k] Module.End k V) :
    ∃ (w : V) (m : ℕ), ℓ ≤ m ∧ w ≠ 0 ∧ ρ (E ζ ℓ) w = 0 ∧
      ρ (K ζ ℓ) w = ((ζ : k) ^ m) • w := by
  classical
  obtain ⟨v, hv0, hv⟩ : ∃ v : V, v ≠ 0 ∧ ρ (E ζ ℓ) v = 0 := by
    by_contra hne
    push Not at hne
    have hinj : Function.Injective (ρ (E ζ ℓ)) := (injective_iff_map_eq_zero _).mpr fun v hv =>
      by_contra fun h0 => hne v h0 hv
    have h := hinj.iterate ℓ
    rw [← Module.End.coe_pow, ← map_pow, E_pow, map_zero] at h
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    exact hxy (h (by simp))
  have hsum : ∑ j ∈ Finset.range ℓ, ρ (ofQuotient ζ ℓ (UqSl2.kProj ζ ℓ j)) v = v := by
    rw [← LinearMap.sum_apply, ← map_sum, ← map_sum, UqSl2.SmallR.sum_kProj, map_one, map_one,
      Module.End.one_apply]
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne hv0)
  refine ⟨ρ (ofQuotient ζ ℓ (UqSl2.kProj ζ ℓ j)) v, 2 * j + ℓ, by omega, hj, ?_, ?_⟩
  · rw [UqSl2.kProj, map_smul, map_smul, LinearMap.smul_apply, map_smul, map_sum, map_sum,
      LinearMap.sum_apply, map_sum, Finset.sum_eq_zero fun i _ => ?_, smul_zero]
    rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, map_pow (ofQuotient ζ ℓ),
      ofQuotient_gen, quotientGen]
    have h := congrArg (fun x => ρ x v) (K_pow_mul_E ζ ℓ i)
    simp only [map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply, hv, map_zero] at h
    rw [(smul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (pow_ne_zero _ ζ.ne_zero)), smul_zero]
  · have h := congrArg (fun x => ρ (ofQuotient ζ ℓ x) v)
      (UqSl2.SmallR.K_mul_kProj (q := ζ) (ℓ := ℓ) j)
    simp only [map_mul, map_smul, ofQuotient_gen, quotientGen, Module.End.mul_apply,
      LinearMap.smul_apply] at h
    rw [h, UqSl2.qp, Units.val_pow_eq_pow_val, ← pow_mul, pow_add, hζ.out.pow_eq_one, mul_one]

/-- **The simple module of dimension `n + 1` is unique up to isomorphism**, for `n < ℓ`. -/
theorem exists_linearEquiv_simpleRep {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : SmallSlTwo ζ ℓ →ₐ[k] Module.End k V)
    (hρ : Hopf.IsIrreducibleRep ρ) {n : ℕ} (hn : n < ℓ) (hV : finrank k V = n + 1) :
    ∃ e : (Fin (n + 1) → k) ≃ₗ[k] V, ∀ a x, e (simpleRep ζ ℓ n hn a x) = ρ a (e x) := by
  classical
  suffices h : ∃ e : (Fin (n + 1) → k) ≃ₗ[k] V,
      (∀ x, e (simpleRep ζ ℓ n hn (E ζ ℓ) x) = ρ (E ζ ℓ) (e x)) ∧
      (∀ x, e (simpleRep ζ ℓ n hn (F ζ ℓ) x) = ρ (F ζ ℓ) (e x)) ∧
      (∀ x, e (simpleRep ζ ℓ n hn (K ζ ℓ) x) = ρ (K ζ ℓ) (e x)) by
    obtain ⟨e, hE, hF, hK⟩ := h
    have heq : ((e.conjAlgEquiv k).toAlgHom.comp (simpleRep ζ ℓ n hn)) = ρ :=
      algHom_ext ζ ℓ (LinearMap.ext fun v => by simp [hE])
        (LinearMap.ext fun v => by simp [hF]) (LinearMap.ext fun v => by simp [hK])
    exact ⟨e, fun a x => by rw [← heq]; simp⟩
  by_cases h1 : ℓ = 1
  · obtain rfl : n = 0 := by omega
    have hp : ∀ y : SmallSlTwo ζ ℓ, y ^ ℓ = y := fun y =>
      (congrArg (y ^ ·) h1).trans (pow_one y)
    have hE : E ζ ℓ = 0 := by simpa [hp] using E_pow ζ ℓ
    have hF : F ζ ℓ = 0 := by simpa [hp] using F_pow ζ ℓ
    have hK : K ζ ℓ = 1 := by simpa [hp] using K_pow ζ ℓ
    exact ⟨LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hV]),
      by simp [hE], by simp [hF], by simp [hK]⟩
  have hℓ : 1 < ℓ := by have := order_pos ℓ; omega
  have hd0 : (ζ : k) - (ζ : k)⁻¹ ≠ 0 := (sub_inv_ne_zero_or ζ ℓ).resolve_right h1
  have : Nontrivial V := hρ.1
  obtain ⟨w, m, hm, hw0, hEw, hKw⟩ := exists_highestWeightVector ζ ℓ ρ
  set f : ℕ → V := fun i => (ρ (F ζ ℓ) ^ i) w with hf
  have hFf : ∀ i, ρ (F ζ ℓ) (f i) = f (i + 1) := fun i => by
    simp only [hf]; rw [pow_succ', Module.End.mul_apply]
  have hfℓ : ∀ i, ℓ ≤ i → f i = 0 := fun i hi => by
    simp only [hf]
    rw [← map_pow, show i = ℓ + (i - ℓ) by omega, pow_add, F_pow, zero_mul, map_zero,
      LinearMap.zero_apply]
  have hKf : ∀ i : ℕ, ρ (K ζ ℓ) (f i) =
      ((ζ ^ ((m : ℤ) - 2 * (i : ℤ)) : kˣ) : k) • f i := by
    intro i
    induction i with
    | zero => simp [hf, hKw]
    | succ i ih =>
      rw [← hFf, ← Module.End.mul_apply, ← map_mul, K_mul_F, map_smul, map_mul,
        LinearMap.smul_apply, Module.End.mul_apply, ih, map_smul, smul_smul,
        ← Units.val_pow_eq_pow_val, ← Units.val_inv_eq_inv_val, ← Units.val_mul, ← zpow_natCast,
        ← zpow_neg, ← zpow_add]
      congr 3
      push_cast
      ring
  have hKif : ∀ i : ℕ, ρ (K ζ ℓ ^ (ℓ - 1)) (f i) =
      ((ζ ^ (-((m : ℤ) - 2 * (i : ℤ))) : kˣ) : k) • f i := by
    intro i
    have hp : ∀ j : ℕ, ρ (K ζ ℓ ^ j) (f i) =
        (((ζ ^ ((m : ℤ) - 2 * (i : ℤ)) : kˣ) : k)) ^ j • f i := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, map_mul, Module.End.mul_apply, hKf, map_smul, ih, smul_smul, ← pow_succ']
    rw [hp, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    congr 2
    refine zpow_eq_zpow_of_dvd ζ ℓ ⟨(m : ℤ) - 2 * i, ?_⟩
    rw [Nat.cast_sub (order_pos ℓ)]
    ring
  have hEf : ∀ i : ℕ, i ≤ m → ρ (E ζ ℓ) (f (i + 1)) = eWeight ζ m (i + 1) • f i := by
    intro i
    have hcomm : ∀ v : V, ρ (E ζ ℓ) (ρ (F ζ ℓ) v) = ρ (F ζ ℓ) (ρ (E ζ ℓ) v) +
        ((ζ : k) - (ζ : k)⁻¹)⁻¹ • (ρ (K ζ ℓ) v - ρ (K ζ ℓ ^ (ℓ - 1)) v) := by
      intro v
      have h := congrArg (fun x => ρ x v) (E_mul_F_sub ζ ℓ)
      simp only [map_sub, map_smul, map_mul, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.mul_apply] at h
      rw [← h, add_sub_cancel]
    induction i with
    | zero =>
      intro _
      rw [← hFf 0, hcomm, hKf, hKif]
      rw [show ρ (E ζ ℓ) (f 0) = 0 by simpa [hf] using hEw, map_zero, zero_add, ← sub_smul,
        smul_smul]
      congr 1
      have h := eWeight_succ_sub ζ (n := m) (i := 0) (Nat.zero_le _) (Or.inl hd0)
      rw [show eWeight ζ m 0 = 0 by simp [eWeight, balancedInt], sub_zero] at h
      exact h.symm
    | succ i ih =>
      intro hi
      rw [← hFf (i + 1), hcomm, ih (by omega), map_smul, hFf, hKf, hKif, ← sub_smul, smul_smul,
        ← add_smul]
      congr 1
      rw [← eWeight_succ_sub ζ hi (Or.inl hd0), add_sub_cancel]
  have hex : ∃ i, f i = 0 := ⟨ℓ, hfℓ ℓ le_rfl⟩
  set d := Nat.find hex with hd
  have hfd : f d = 0 := Nat.find_spec hex
  have hdℓ : d ≤ ℓ := Nat.find_min' hex (hfℓ ℓ le_rfl)
  have hflt : ∀ i, i < d → f i ≠ 0 := fun i hi => Nat.find_min hex hi
  have hd1 : 0 < d := Nat.pos_of_ne_zero fun h => hw0 (by rw [h] at hfd; simpa [hf] using hfd)
  have hge : ∀ i, d ≤ i → f i = 0 := fun i hi => by
    induction i, hi using Nat.le_induction with
    | base => exact hfd
    | succ i _ ih => rw [← hFf, ih, map_zero]
  have hli : LinearIndependent k fun i : Fin d => f i := by
    refine Module.End.eigenvectors_linearIndependent' (ρ (K ζ ℓ))
      (fun i : Fin d => ((ζ ^ ((m : ℤ) - 2 * (i : ℤ)) : kˣ) : k)) ?_ _
      fun i => ⟨Module.End.mem_eigenspace_iff.mpr (hKf i), hflt i i.isLt⟩
    intro i j hij
    have h : ζ ^ (2 * (i : ℤ)) = ζ ^ (2 * (j : ℤ)) := by
      have h' : ζ ^ ((m : ℤ) - 2 * (i : ℤ)) = ζ ^ ((m : ℤ) - 2 * (j : ℤ)) := Units.ext hij
      rw [zpow_sub, zpow_sub] at h'
      exact inv_injective (mul_left_cancel h')
    have h2 : ((ζ : k) ^ 2) ^ (i : ℕ) = ((ζ : k) ^ 2) ^ (j : ℕ) := by
      have := congrArg (fun u : kˣ => (u : k)) h
      simp only [show ∀ a : ℕ, (2 : ℤ) * (a : ℤ) = ((2 * a : ℕ) : ℤ) from fun a => by
        push_cast; rfl, zpow_natCast, Units.val_pow_eq_pow_val, pow_mul] at this
      exact this
    exact Fin.ext ((isPrimitiveRoot_sq ζ ℓ).pow_inj (by omega) (by omega) h2)
  have htop : ∀ s, s < d → eWeight ζ m s = 0 →
      Submodule.span k (f '' {i | s ≤ i}) = ⊤ := by
    intro s hs hs0
    set W := Submodule.span k (f '' {i | s ≤ i})
    have hmem : ∀ i, s ≤ i → f i ∈ W := fun i hi =>
      Submodule.subset_span ⟨i, hi, rfl⟩
    have hgen : ∀ T : Module.End k V, (∀ i, s ≤ i → T (f i) ∈ W) → ∀ v ∈ W, T v ∈ W := by
      intro T hT v hv
      have hle : W ≤ W.comap T := Submodule.span_le.mpr (by rintro _ ⟨i, hi, rfl⟩; exact hT i hi)
      exact hle hv
    refine (hρ.2 W fun a => apply_mem_of_generators ζ ℓ ρ W (hgen _ ?_)
      (hgen _ fun i hi => ?_) (hgen _ fun i hi => ?_) a).resolve_left
        (fun h => hflt s hs (by simpa [h] using hmem s le_rfl))
    · intro i hi
      by_cases hid : i < d
      · rcases Nat.eq_zero_or_pos i with rfl | h0
        · rw [show ρ (E ζ ℓ) (f 0) = 0 by simpa [hf] using hEw]
          exact W.zero_mem
        · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rw [hEf i (by omega)]
          rcases Nat.lt_or_ge i s with his | his
          · rw [show i + 1 = s by omega, hs0, zero_smul]
            exact W.zero_mem
          · exact W.smul_mem _ (hmem i his)
      · rw [hge i (by omega), map_zero]
        exact W.zero_mem
    · rw [hFf]
      exact hmem _ (by omega)
    · rw [hKf]
      exact W.smul_mem _ (hmem i hi)
  have he0 : eWeight ζ m 0 = 0 := by simp [eWeight, balancedInt]
  have hspan : ⊤ ≤ Submodule.span k (Set.range fun i : Fin d => f i) := by
    rw [← htop 0 hd1 he0, Submodule.span_le]
    rintro _ ⟨i, -, rfl⟩
    by_cases hid : i < d
    · exact Submodule.subset_span ⟨⟨i, hid⟩, rfl⟩
    · rw [hge i (by omega)]
      exact Submodule.zero_mem _
  have hdn : d = n + 1 := by
    rw [← hV, Module.finrank_eq_card_basis (Basis.mk hli hspan), Fintype.card_fin]
  have hne : ∀ i, 0 < i → i < d → eWeight ζ m i ≠ 0 := by
    intro i hi0 hid h0
    have hW := htop i hid h0
    refine hli.notMem_span_image (x := ⟨0, hd1⟩) (s := {x : Fin d | i ≤ (x : ℕ)})
      (by simp only [Set.mem_ofPred_eq]; omega) ?_
    have hle : Submodule.span k (f '' {x | i ≤ x}) ≤
        Submodule.span k ((fun x : Fin d => f x) '' {x : Fin d | i ≤ (x : ℕ)}) := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxd : x < d
      · exact Submodule.subset_span ⟨⟨x, hxd⟩, hx, rfl⟩
      · rw [hge x (by omega)]
        exact Submodule.zero_mem _
    exact hle (hW ▸ Submodule.mem_top)
  have hlast : eWeight ζ m (n + 1) = 0 := by
    have h := hEf n (by omega)
    rw [hge (n + 1) (by omega), map_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_right (hflt n (by omega))
  have hdvd : ℓ ∣ m - n := by
    rw [eWeight, mul_eq_zero, balancedInt_eq_zero_iff ζ ℓ hℓ, balancedInt_eq_zero_iff ζ ℓ hℓ,
      show m + 1 - (n + 1) = m - n by omega] at hlast
    rcases hlast with h | h
    · obtain rfl : ℓ = n + 1 := Nat.le_antisymm (Nat.le_of_dvd (by omega) h) (by omega)
      by_contra hcon
      have hr : (m + 1) % (n + 1) ≠ 0 := fun hr => hcon <| by
        have := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hr) (dvd_refl (n + 1))
        rwa [show m + 1 - (n + 1) = m - n by omega] at this
      refine hne ((m + 1) % (n + 1)) (Nat.pos_of_ne_zero hr)
        (lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hdn.symm) ?_
      rw [eWeight, mul_eq_zero, balancedInt_eq_zero_iff ζ (n + 1) hℓ,
        balancedInt_eq_zero_iff ζ (n + 1) hℓ]
      exact Or.inr (Nat.dvd_sub_mod _)
    · exact h
  obtain ⟨t, ht⟩ := hdvd
  have hweight : ∀ i : ℕ, ζ ^ ((m : ℤ) - 2 * (i : ℤ)) = ζ ^ ((n : ℤ) - 2 * (i : ℤ)) := fun i =>
    zpow_eq_zpow_of_dvd ζ ℓ ⟨(t : ℤ), by
      rw [show m = n + ℓ * t by omega]; push_cast; ring⟩
  have heq : ∀ i : ℕ, i ≤ n → eWeight ζ m i = eWeight ζ n i := fun i hi => by
    rw [eWeight, eWeight, show m + 1 - i = (n + 1 - i) + ℓ * t by omega,
      balancedInt_add_mul ζ ℓ hℓ]
  set g : Fin (n + 1) → V := fun i => f i with hg
  have hgli : LinearIndependent k g :=
    hli.comp (Fin.cast hdn.symm) (Fin.cast_injective _)
  set B : Basis (Fin (n + 1)) k V :=
    basisOfLinearIndependentOfCardEqFinrank hgli (by rw [hV, Fintype.card_fin]) with hB
  set e : (Fin (n + 1) → k) ≃ₗ[k] V := B.equivFun.symm
  have hes : ∀ (i : ℕ) (hi : i < n + 1), e (Pi.single ⟨i, hi⟩ 1) = f i := fun i hi => by
    simp [e, hB, hg, Pi.single_apply, Basis.equivFun_symm_apply]
  have hext : ∀ a : SmallSlTwo ζ ℓ,
      (∀ i : Fin (n + 1),
        e (simpleRep ζ ℓ n hn a (Pi.single i 1)) = ρ a (e (Pi.single i 1))) →
      ∀ x, e (simpleRep ζ ℓ n hn a x) = ρ a (e x) := fun a h x => by
    rw [pi_eq_sum_univ' x]
    simp only [map_sum, map_smul, h]
  refine ⟨e, hext _ fun i => ?_, hext _ fun i => ?_, hext _ fun i => ?_⟩
  · obtain ⟨i, hi⟩ := i
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [simpleRep_E_single_zero, map_zero, hes]
      exact (show ρ (E ζ ℓ) (f 0) = 0 by simpa [hf] using hEw).symm
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [simpleRep_E_single_succ, map_smul, hes, hes, hEf j (by omega), heq (j + 1) (by omega)]
  · obtain ⟨i, hi⟩ := i
    by_cases hin : i + 1 < n + 1
    · rw [simpleRep_F_single ζ ℓ n hn i hin, hes, hes, hFf]
    · rw [show (⟨i, hi⟩ : Fin (n + 1)) = Fin.last n from
        Fin.ext (by simp only [Fin.val_last]; omega), simpleRep_F_single_last, map_zero]
      rw [show Fin.last n = ⟨n, by omega⟩ from rfl, hes, hFf, hge _ (by omega)]
  · obtain ⟨i, hi⟩ := i
    rw [simpleRep_K_single, map_smul, hes, hKf, hweight]

end SmallSlTwo

end QuantumGroup

end
