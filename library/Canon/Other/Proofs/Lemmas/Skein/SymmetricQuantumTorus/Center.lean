import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Canon.Other.Proofs.Lemmas.Skein.SymmetricQuantumTorus

/-!
# The centre of the symmetric quantum torus

Over a domain, at a parameter which is no root of unity, an element of the quantum torus that
commutes with `M + M⁻¹` and with `L + L⁻¹` is a scalar. Hence the symmetric part of the quantum
torus has only the scalars in its centre.
-/

noncomputable section

namespace Canon.QuantumTorus

variable {R : Type*} [CommRing R]

/-- The coefficient of a product with a monomial on the right. -/
lemma repr_mul_monomial (q : Rˣ) (x : QuantumTorus R q) (a b c d : ℤ) :
    (monomialBasis q).repr (x * monomial q c d) (a, b) =
      ((q ^ ((b - d) * c) : Rˣ) : R) * (monomialBasis q).repr x (a - c, b - d) := by
  have h : (Finsupp.lapply (a, b) ∘ₗ (monomialBasis q).repr.toLinearMap) ∘ₗ
      (LinearMap.mulRight R (monomial q c d)) =
      ((q ^ ((b - d) * c) : Rˣ) : R) •
        (Finsupp.lapply (a - c, b - d) ∘ₗ (monomialBasis q).repr.toLinearMap) := by
    refine (monomialBasis q).ext fun i => ?_
    obtain ⟨u, v⟩ := i
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smul_apply,
      LinearEquiv.coe_coe, Finsupp.lapply_apply, Module.Basis.repr_self]
    rw [monomialBasis_apply, monomial_mul_monomial, ← monomialBasis_apply, map_smul,
      Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, smul_eq_mul]
    by_cases huv : (u, v) = (a - c, b - d)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ huv
      simp
    · have : (u + c, v + d) ≠ (a, b) := fun h => huv <| by
        simp only [Prod.mk.injEq] at h ⊢
        omega
      simp [huv, this]
  exact LinearMap.congr_fun h x

/-- The coefficient of a product with a monomial on the left. -/
lemma repr_monomial_mul (q : Rˣ) (x : QuantumTorus R q) (a b c d : ℤ) :
    (monomialBasis q).repr (monomial q c d * x) (a, b) =
      ((q ^ (d * (a - c)) : Rˣ) : R) * (monomialBasis q).repr x (a - c, b - d) := by
  have h : (Finsupp.lapply (a, b) ∘ₗ (monomialBasis q).repr.toLinearMap) ∘ₗ
      (LinearMap.mulLeft R (monomial q c d)) =
      ((q ^ (d * (a - c)) : Rˣ) : R) •
        (Finsupp.lapply (a - c, b - d) ∘ₗ (monomialBasis q).repr.toLinearMap) := by
    refine (monomialBasis q).ext fun i => ?_
    obtain ⟨u, v⟩ := i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
      LinearEquiv.coe_coe, Finsupp.lapply_apply, Module.Basis.repr_self]
    rw [monomialBasis_apply, monomial_mul_monomial, ← monomialBasis_apply, map_smul,
      Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, smul_eq_mul]
    by_cases huv : (u, v) = (a - c, b - d)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ huv
      simp
    · have : (c + u, d + v) ≠ (a, b) := fun h => huv <| by
        simp only [Prod.mk.injEq] at h ⊢
        omega
      simp [huv, this]
  exact LinearMap.congr_fun h x

/-- A parameter without positive torsion has no torsion among its integer powers. -/
lemma zpow_eq_one_iff_of_pow_ne_one {q : Rˣ} (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) {k : ℤ} :
    q ^ k = 1 ↔ k = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_contra hk
  have hn : 0 < k.natAbs := Int.natAbs_pos.2 hk
  refine hq k.natAbs hn ?_
  obtain hk' | hk' := Int.natAbs_eq k
  · rw [← zpow_natCast, ← hk', h]
  · rw [hk', zpow_neg, inv_eq_one, zpow_natCast] at h
    exact h

variable [IsDomain R] {q : Rˣ} {x : QuantumTorus R q}

/-- An element commuting with `M + M⁻¹` involves no power of `L` but the zeroth. -/
lemma repr_eq_zero_of_commute_M (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (h : Commute x (monomial q 1 0 + monomial q (-1) 0)) {a b : ℤ} (hb : b ≠ 0) :
    (monomialBasis q).repr x (a, b) = 0 := by
  by_contra hne
  set s := ((monomialBasis q).repr x).support.filter fun u => u.2 = b with hs
  obtain ⟨⟨a', b'⟩, hmem, hmax⟩ := s.exists_max_image Prod.fst ⟨(a, b), by simp [hs, hne]⟩
  simp only [hs, Finset.mem_filter, Finsupp.mem_support_iff] at hmem
  obtain ⟨hne', rfl⟩ := hmem
  have hz : (monomialBasis q).repr x (a' + 2, b') = 0 := by
    by_contra h2
    have := hmax (a' + 2, b') (by simp [hs, h2])
    simp at this
  have e := congrArg (fun y => (monomialBasis q).repr y (a' + 1, b')) h.eq
  simp only [mul_add, add_mul, map_add, Finsupp.add_apply, repr_mul_monomial,
    repr_monomial_mul] at e
  rw [show a' + 1 - 1 = a' by ring, show a' + 1 - -1 = a' + 2 by ring, sub_zero, hz] at e
  simp only [mul_one, mul_zero, zero_mul, zpow_zero, Units.val_one, one_mul, add_zero] at e
  rw [mul_left_eq_self₀, or_iff_left hne', Units.val_eq_one] at e
  exact hb ((zpow_eq_one_iff_of_pow_ne_one hq).1 e)

/-- An element commuting with `L + L⁻¹` involves no power of `M` but the zeroth. -/
lemma repr_eq_zero_of_commute_L (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (h : Commute x (monomial q 0 1 + monomial q 0 (-1))) {a b : ℤ} (ha : a ≠ 0) :
    (monomialBasis q).repr x (a, b) = 0 := by
  by_contra hne
  set s := ((monomialBasis q).repr x).support.filter fun u => u.1 = a with hs
  obtain ⟨⟨a', b'⟩, hmem, hmax⟩ := s.exists_max_image Prod.snd ⟨(a, b), by simp [hs, hne]⟩
  simp only [hs, Finset.mem_filter, Finsupp.mem_support_iff] at hmem
  obtain ⟨hne', rfl⟩ := hmem
  have hz : (monomialBasis q).repr x (a', b' + 2) = 0 := by
    by_contra h2
    have := hmax (a', b' + 2) (by simp [hs, h2])
    simp at this
  have e := congrArg (fun y => (monomialBasis q).repr y (a', b' + 1)) h.eq
  simp only [mul_add, add_mul, map_add, Finsupp.add_apply, repr_mul_monomial,
    repr_monomial_mul] at e
  rw [show b' + 1 - 1 = b' by ring, show b' + 1 - -1 = b' + 2 by ring, sub_zero, hz] at e
  simp only [mul_zero, zpow_zero, Units.val_one, one_mul, add_zero] at e
  rw [eq_comm, mul_left_eq_self₀, or_iff_left hne', Units.val_eq_one] at e
  exact ha ((zpow_eq_one_iff_of_pow_ne_one hq).1 e)

/-- An element commuting with `M + M⁻¹` and with `L + L⁻¹` is a scalar. -/
lemma mem_bot_of_commute (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (hM : Commute x (monomial q 1 0 + monomial q (-1) 0))
    (hL : Commute x (monomial q 0 1 + monomial q 0 (-1))) :
    x ∈ (⊥ : Subalgebra R (QuantumTorus R q)) := by
  refine Algebra.mem_bot.2 ⟨(monomialBasis q).repr x (0, 0), ?_⟩
  apply (monomialBasis q).repr.injective
  ext ⟨a, b⟩
  rw [Algebra.algebraMap_eq_smul_one, ← monomial_zero_zero, map_smul, ← monomialBasis_apply,
    Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
  by_cases h0 : (a, b) = (0, 0)
  · simp [h0]
  · rw [Finsupp.single_eq_of_ne h0]
    by_cases ha : a = 0
    · exact (repr_eq_zero_of_commute_M hq hM fun hb => h0 (by simp [ha, hb])).symm
    · exact (repr_eq_zero_of_commute_L hq hL ha).symm

/-- The centre of the symmetric quantum torus at a parameter which is no root of unity consists
of the scalars. -/
theorem center_symmetricSubalgebra (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) :
    Subalgebra.center R (symmetricSubalgebra q) = ⊥ := by
  refine eq_bot_iff.2 fun y hy => ?_
  have hsym : ∀ a b : ℤ, monomial q a b + monomial q (-a) (-b) ∈ symmetricSubalgebra q := by
    intro a b
    rw [mem_symmetricSubalgebra, map_add, inversion_monomial, inversion_monomial, neg_neg,
      neg_neg, add_comm]
  have hc : ∀ a b : ℤ, Commute (y : QuantumTorus R q) (monomial q a b + monomial q (-a) (-b)) :=
    fun a b => congrArg Subtype.val
      (Subalgebra.mem_center_iff.1 hy ⟨_, hsym a b⟩).symm
  obtain ⟨r, hr⟩ := Algebra.mem_bot.1
    (mem_bot_of_commute hq (by simpa using hc 1 0) (by simpa using hc 0 1))
  exact Algebra.mem_bot.2 ⟨r, Subtype.ext hr⟩

/-- An algebra isomorphic to the symmetric quantum torus has only scalars in its centre, the
parameter being no root of unity. -/
theorem center_eq_bot_of_algEquiv {B : Type*} [Ring B] [Algebra R B] {A : Rˣ}
    (hA : ∀ n : ℕ, 0 < n → A ^ n ≠ 1) (e : B ≃ₐ[R] symmetricSubalgebra (A ^ 2)) :
    Subalgebra.center R B = ⊥ := by
  have hq : ∀ n : ℕ, 0 < n → (A ^ 2) ^ n ≠ 1 := fun n hn => by
    rw [← pow_mul]
    exact hA _ (by omega)
  refine eq_bot_iff.2 fun y hy => ?_
  have hey : e y ∈ Subalgebra.center R (symmetricSubalgebra (A ^ 2)) := by
    refine Subalgebra.mem_center_iff.2 fun z => ?_
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.1 hy w]
  rw [center_symmetricSubalgebra hq] at hey
  obtain ⟨r, hr⟩ := Algebra.mem_bot.1 hey
  exact Algebra.mem_bot.2 ⟨r, e.injective ((e.commutes r).trans hr)⟩

end Canon.QuantumTorus
