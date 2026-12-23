/-
Tests for the objects `V_n` of the Verlinde category of quantum `sl₂`.
-/
import Canon.QuantumSl2.WeylObject
import Canon.QuantumSl2.SpinHalf
import Canon.Lemmas.QuantumSl2.TiltingWeylRange
import Canon.Lemmas.QuantumSl2.TiltingInvertible
import Canon.Lemmas.QuantumSl2.TiltingRibbon
import Canon.Lemmas.QuantumSl2.TiltingTwistWeyl
import Canon.Lemmas.QuantumSl2.VerlindeFusion
import Canon.Lemmas.QuantumSl2.VerlindeBraidingLast

/-!
# Tests for the objects `V_n`

The object `weyl s n h` is defined for the `n` such that the quantum integers `[1], …, [n]` at
`q = s ^ 2` do not vanish, which is what `h` says. When `s ^ 4` is a primitive root of unity of
order `ℓ ≥ 2` the condition says `n < ℓ`; at `s = 1` over the rational numbers it holds for every
`n`. The divided powers of the Weyl module are genuine for every `q` and every `n`, and they
generate it from its highest weight vector, also where a quantum integer vanishes; for the `n` of
the condition they are `E ^ r / [r]!` and `F ^ r / [r]!`.

For every `s` the object `weyl s 0 h` is the unit object and `weyl s 1 h` is the object of spin
`1/2`, which is not the unit object unless it is zero and is its own dual, with loop value
`-q - q⁻¹`. When `s ^ 4` is a primitive root of unity of order `ℓ ≥ 2`, the objects
`weyl s 0 h, …, weyl s (ℓ - 2) h` are simple, pairwise non-isomorphic and every simple object
is isomorphic to one of them; `weyl s (ℓ - 1) h`, the image of the Steinberg module, is zero.
The dimension of `weyl s n h` taken with the twist is the quantum integer `[n + 1]`, the twist
on it is the scalar `s ^ (n (n + 2))`, its Frobenius–Perron dimension is
`sin ((n + 1) π / ℓ) / sin (π / ℓ)`, and the tensor product with `weyl s 1 h` is
`weyl s (n + 1) h ⊕ weyl s (n - 1) h`, truncated at the last simple object, which is
invertible. Values are computed at the levels `0`, `1`, `2` and `3` and at `q = e^{πi/8}`,
where there are seven simple objects.

At a root of unity the category has duals, and the tensor product of any two of the simple
objects is given by the fusion rules of the truncated Verlinde ring. At `q = e^{πi/ℓ}` the
braiding with itself of the last simple object `V_K`, `K = ℓ - 2`, is the scalar `i ^ K`: the
two invertible objects `𝟙` and `V_K` form a symmetric subcategory exactly when `K` is even, and
their associativity constraint is the non-trivial 3-cocycle exactly when `K` is odd.
-/

namespace QuantumSl2.WeylObject.Sanity

open CategoryTheory MonoidalCategory Limits VerlindeCat

universe u

variable {k : Type u} [Field k]

/-- Domain. When `s ^ 4` is a primitive root of unity of order `ℓ ≥ 2`, the quantum integers
`[1], …, [n]` at `q = s ^ 2` do not vanish exactly when `n < ℓ`: the objects defined are
`V_0, …, V_{ℓ-1}`. -/
theorem forall_qInt_ne_zero_iff_lt {s : kˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) (n : ℕ) :
    (∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) ↔ n < ℓ :=
  ⟨lt_of_qInt_sq_ne_zero hℓ hs, fun hn => qInt_sq_ne_zero_of_lt hℓ hs hn⟩

/-- Domain. At `s = 1` over the rational numbers, where `[j] = j`, no quantum integer `[j]`
with `j ≥ 1` vanishes: the object `V_n` is defined for every `n`. -/
theorem qInt_one_sq_ne_zero (j : ℕ) (h1 : 1 ≤ j) :
    QuantumGroup.qInt ((1 : ℚˣ) ^ 2) (j : ℤ) ≠ 0 := by
  have hsgn : (j : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  have h : QuantumGroup.qInt ((1 : ℚˣ) ^ 2) (j : ℤ) = (j : ℚ) := by
    simp [QuantumGroup.qInt, hsgn]
  rw [h]
  exact_mod_cast (by omega : j ≠ 0)

/-- Property. The divided powers of the Weyl module of highest weight `n` are genuine:
`[r]! E^(r) = E ^ r` and `[r]! F^(r) = F ^ r` for every `r`, also for the `r` with `[r]! = 0`, and
`E^(r)`, `F^(r)` shift the weights by `2 r`. -/
theorem isGenuine_weyl (q : kˣ) (n : ℕ) :
    (∀ r, QuantumGroup.qFactorial q r • (LusztigModule.weyl q n).divE r =
        (weylModule q n).E ^ r) ∧
      (∀ r, QuantumGroup.qFactorial q r • (LusztigModule.weyl q n).divF r =
        (weylModule q n).F ^ r) ∧
      (∀ r i j, (LusztigModule.weyl q n).divE r i j ≠ 0 →
        (weylModule q n).wt i = (weylModule q n).wt j + 2 * r) ∧
      ∀ r i j, (LusztigModule.weyl q n).divF r i j ≠ 0 →
        (weylModule q n).wt i = (weylModule q n).wt j - 2 * r :=
  LusztigModule.isGenuine_weyl q n

/-- Value. For every `q` the divided powers of `F` give the basis of the Weyl module of highest
weight `n` from its highest weight vector: `F^(r) v₀ = vᵣ`. -/
theorem weyl_divF_apply_zero (q : kˣ) (n r : ℕ) (i : Fin (n + 1)) :
    (LusztigModule.weyl q n).divF r i (0 : Fin (n + 1)) = if (i : ℕ) = r then 1 else 0 := by
  change (if (i : ℕ) = 0 + r then QuantumGroup.qBinomial q i r else 0) = _
  rw [zero_add]
  split_ifs with h
  · rw [h, QuantumGroup.qBinomial_self]
  · rfl

/-- Value. For `[2] = 0`, that is for `q ^ 2 = -1`, the square of `F` vanishes on the Weyl module of
highest weight `2`, and `F^(2) v₀ = v₂` all the same. -/
theorem weyl_two_of_qInt_two (q : kˣ) (h : QuantumGroup.qInt q 2 = 0) :
    (weylModule q 2).F ^ 2 = 0 ∧
      (LusztigModule.weyl q 2).divF 2 (2 : Fin 3) (0 : Fin 3) = 1 := by
  refine ⟨((LusztigModule.isGenuine_weyl q 2).2.1 2).symm.trans ?_,
    (weyl_divF_apply_zero q 2 2 2).trans (if_pos rfl)⟩
  rw [QuantumGroup.qFactorial_succ, Nat.cast_one, one_add_one_eq_two, h, mul_zero, zero_smul]
  rfl

/-- Value. Where `[1], …, [n]` do not vanish, the divided powers of the Weyl module of highest
weight `n` are the powers `E ^ r` and `F ^ r` divided by `[r]!`. -/
theorem weyl_div_eq (q : kˣ) (n : ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt q (j : ℤ) ≠ 0) (r : ℕ) :
    (LusztigModule.weyl q n).divE r = (QuantumGroup.qFactorial q r)⁻¹ • (weylModule q n).E ^ r ∧
      (LusztigModule.weyl q n).divF r =
        (QuantumGroup.qFactorial q r)⁻¹ • (weylModule q n).F ^ r := by
  have h1 := LusztigModule.isSmall_weyl h r
  rw [QuantumGroup.dividedPowerB, QuantumGroup.dividedPowerB, Ring.inverse_eq_inv'] at h1
  exact h1

/-- Value. For every `s` the object `V_0` is the unit object. -/
theorem nonempty_weyl_zero_iso_unit (s : kˣ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 0 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    Nonempty (weyl s 0 h ≅ 𝟙_ (VerlindeCat s)) :=
  nonempty_functor_obj_weyl_zero_iso_unit s (isTilting_weyl_zero (s ^ 2))

/-- Link. For every `s` the object `V_1` is the object of spin `1/2`, the image of the
fundamental tilting module. -/
theorem nonempty_spinHalf_iso_weyl_one (s : kˣ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    Nonempty (spinHalf s ≅ weyl s 1 h) :=
  nonempty_fundamental_iso_functor_obj_weyl_one s (isTilting_weyl_one (s ^ 2))

/-- Non-example. When `s ^ 4 ≠ -1` the object `V_1` is not isomorphic to the unit object `V_0`:
the weights `1` and `-1` of the fundamental module are not the weight `0` of the unit. -/
theorem not_nonempty_weyl_one_iso_unit (s : kˣ) (hs : (s : k) ^ 4 ≠ -1)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    ¬ Nonempty (weyl s 1 h ≅ 𝟙_ (VerlindeCat s)) := by
  rintro ⟨e⟩
  obtain ⟨e1⟩ := nonempty_spinHalf_iso_weyl_one s h
  have h0 : (e1 ≪≫ e).inv = 0 := hom_unit_fundamental_eq_zero s _
  apply id_fundamental_ne_zero s hs
  have h1 : (e1 ≪≫ e).hom ≫ (e1 ≪≫ e).inv = 𝟙 (spinHalf s) := (e1 ≪≫ e).hom_inv_id
  rw [h0, comp_zero] at h1
  exact h1.symm

/-- Property. The object `V_1` is its own dual, by a cup and a cap that obey the zigzag
identities and whose composite, the value of a loop, is `-q - q⁻¹` at `q = s ^ 2`. -/
theorem exists_exactPairing_weyl_one (s : kˣ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    ∃ P : ExactPairing (weyl s 1 h) (weyl s 1 h),
      P.coevaluation' ≫ P.evaluation' =
        (-((s : k) ^ 2) - ((s : k) ^ 2)⁻¹) • 𝟙 (𝟙_ (VerlindeCat s)) := by
  obtain ⟨e0⟩ := nonempty_spinHalf_iso_weyl_one s h
  have e : fundamental s ≅ weyl s 1 h := e0
  let P0 : ExactPairing (fundamental s) (fundamental s) := VerlindeCat.exactPairing s
  refine ⟨exactPairingCongr e.symm e.symm, ?_⟩
  have hc := VerlindeCat.cup_comp_cap s
  rw [inv_pow] at hc
  rw [← hc]
  change ((cup s ≫ fundamental s ◁ e.hom) ≫ e.hom ▷ weyl s 1 h) ≫
    (weyl s 1 h ◁ e.inv ≫ (e.inv ▷ fundamental s ≫ cap s)) = cup s ≫ cap s
  have h1 : e.hom ▷ weyl s 1 h ≫ weyl s 1 h ◁ e.inv =
      fundamental s ◁ e.inv ≫ e.hom ▷ fundamental s :=
    (whisker_exchange e.hom e.inv).symm
  simp only [Category.assoc]
  rw [reassoc_of% h1, ← whiskerLeft_comp_assoc, e.hom_inv_id, whiskerLeft_id, Category.id_comp,
    ← comp_whiskerRight_assoc, e.hom_inv_id, id_whiskerRight, Category.id_comp]

section RootOfUnity

variable {s : kˣ} {ℓ : ℕ}

/-- Link. When `s ^ 4` is a primitive root of unity of order `ℓ ≥ 2`, the object `V_n`, `n < ℓ`,
is the member `W_n` of the sequence of the lemma files. -/
theorem weyl_eq_weylSeq (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) {n : ℕ}
    (hn : n < ℓ) (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    weyl s n h = weylSeq hℓ hs n :=
  (weylSeq_eq hℓ hs hn (isTilting_weyl hℓ hs hn)).symm

/-- Property. The objects `V_0, …, V_{ℓ-2}` are simple. -/
theorem simple_weyl (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) {n : ℕ}
    (hn : n + 1 < ℓ) (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    Simple (weyl s n h) := by
  rw [weyl_eq_weylSeq hℓ hs (by omega)]
  exact simple_weylSeq hℓ hs n hn

/-- Value. The object `V_{ℓ-1}`, the image of the Steinberg module, is a zero object. -/
theorem isZero_weyl_pred (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ ℓ - 1 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    IsZero (weyl s (ℓ - 1) h) := by
  rw [weyl_eq_weylSeq hℓ hs (by omega)]
  exact isZero_weylSeq hℓ hs

/-- Property. The objects `V_0, …, V_{ℓ-2}` are pairwise non-isomorphic. -/
theorem eq_of_nonempty_weyl_iso (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) {m n : ℕ}
    (hm : m + 1 < ℓ) (hn : n + 1 < ℓ)
    (h₁ : ∀ j : ℕ, 1 ≤ j → j ≤ m → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0)
    (h₂ : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0)
    (h : Nonempty (weyl s m h₁ ≅ weyl s n h₂)) : m = n := by
  rw [weyl_eq_weylSeq hℓ hs (by omega), weyl_eq_weylSeq hℓ hs (by omega)] at h
  exact eq_of_nonempty_weylSeq_iso hℓ hs m n hm hn h

/-- Property. Every simple object is isomorphic to one of `V_0, …, V_{ℓ-2}`. -/
theorem exists_weyl_iso_of_simple (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)
    (X : VerlindeCat s) (hX : Simple X) :
    ∃ (n : ℕ) (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0),
      n + 1 < ℓ ∧ Nonempty (X ≅ weyl s n h) := by
  obtain ⟨n, hn, e⟩ := exists_weylSeq_iso_of_simple hℓ hs X hX
  refine ⟨n, qInt_sq_ne_zero_of_lt hℓ hs (by omega), hn, ?_⟩
  rw [weyl_eq_weylSeq hℓ hs (by omega)]
  exact e

/-- Value. The Frobenius–Perron dimension of `V_n`, `n < ℓ`, is
`sin ((n + 1) π / ℓ) / sin (π / ℓ)`. -/
theorem FPdim_weyl (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) {n : ℕ} (hn : n < ℓ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    TensorCat.FPdim (weyl s n h) =
      Real.sin ((n + 1 : ℕ) * Real.pi / ℓ) / Real.sin (Real.pi / ℓ) := by
  rw [weyl_eq_weylSeq hℓ hs hn]
  exact FPdim_weylSeq hℓ hs hn

/-- Value. The dimension of `V_n`, `n < ℓ`, taken with the twist of the Verlinde category and any
choice of duals, is the quantum integer `[n + 1]` at `q = s ^ 2`. -/
theorem ribbonDim_twist_weyl [RightRigidCategory (VerlindeCat s)] (hℓ : 2 ≤ ℓ)
    (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) {n : ℕ} (hn : n < ℓ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    TensorCat.ribbonDim (twist s) (weyl s n h) =
      QuantumGroup.qInt (s ^ 2) ((n : ℤ) + 1) • 𝟙 (𝟙_ (VerlindeCat s)) :=
  ribbonDim_twist_functor_obj_weyl hℓ hs (isTilting_weyl hℓ hs hn)

/-- Value. The twist of the Verlinde category is on `V_n`, `n < ℓ`, the scalar
`s ^ (n (n + 2))`, that is `q ^ (n (n + 2) / 2)` for the square root `s` of `q`. -/
theorem twist_hom_app_weyl (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) {n : ℕ}
    (hn : n < ℓ) (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    (twist s).hom.app (weyl s n h) = (s : k) ^ (n * (n + 2)) • 𝟙 (weyl s n h) :=
  twist_hom_app_functor_obj_weyl s (isTilting_weyl hℓ hs hn)

/-- Value. At the inverse parameter `s⁻¹` the twist is on `V_n`, `n < ℓ`, the scalar
`s ^ (-n (n + 2))`: the value `q ^ (-n (n + 2) / 2)` of the sources whose parameter `q` is the
inverse of the one used here. -/
theorem twist_inv_hom_app_weyl (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) {n : ℕ}
    (hn : n < ℓ) (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s⁻¹ ^ 2) (j : ℤ) ≠ 0) :
    (twist s⁻¹).hom.app (weyl s⁻¹ n h) = ((s : k) ^ (n * (n + 2)))⁻¹ • 𝟙 (weyl s⁻¹ n h) := by
  have hs' : IsPrimitiveRoot (((s⁻¹ : kˣ) : k) ^ 4) ℓ := by
    rw [Units.val_inv_eq_inv_val, inv_pow]
    exact hs.inv
  exact twist_inv_hom_app_functor_obj_weyl s (isTilting_weyl hℓ hs' hn)

/-- Value. The fusion rule: for `n + 2 < ℓ` the tensor product of `V_1` with `V_{n+1}` is the
direct sum of `V_{n+2}` and `V_n`. -/
theorem nonempty_weyl_one_tensor_weyl_iso (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)
    {n : ℕ} (hn : n + 2 < ℓ)
    (h₁ : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0)
    (h₂ : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0)
    (h₃ : ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0)
    (h₀ : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    Nonempty (weyl s 1 h₁ ⊗ weyl s (n + 1) h₂ ≅ weyl s (n + 2) h₃ ⊞ weyl s n h₀) := by
  obtain ⟨e1⟩ := nonempty_fundamental_iso_weylSeq_one hℓ hs
  obtain ⟨e⟩ := nonempty_fundamental_tensor_weylSeq_iso hℓ hs hn
  rw [weyl_eq_weylSeq hℓ hs (by omega : 1 < ℓ), weyl_eq_weylSeq hℓ hs (by omega : n + 1 < ℓ),
    weyl_eq_weylSeq hℓ hs hn, weyl_eq_weylSeq hℓ hs (by omega : n < ℓ)]
  exact ⟨whiskerRightIso e1.symm _ ≪≫ e⟩

/-- Value. The truncation of the fusion rule at the last simple object: when `s ^ 4` is a
primitive root of unity of order `m + 3`, that is, at the level `k = m + 1`, the tensor product
of `V_1` with `V_k` is `V_{k-1}`, because the Steinberg module `V_{k+1}` is negligible. -/
theorem nonempty_weyl_one_tensor_weyl_last_iso {m : ℕ}
    (hs : IsPrimitiveRoot ((s : k) ^ 4) (m + 3))
    (h₁ : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0)
    (h₂ : ∀ j : ℕ, 1 ≤ j → j ≤ m + 1 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0)
    (h₀ : ∀ j : ℕ, 1 ≤ j → j ≤ m → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    Nonempty (weyl s 1 h₁ ⊗ weyl s (m + 1) h₂ ≅ weyl s m h₀) := by
  have hℓ : 2 ≤ m + 3 := by omega
  obtain ⟨e1⟩ := nonempty_fundamental_iso_weylSeq_one hℓ hs
  obtain ⟨e⟩ := nonempty_fundamental_tensor_weylSeq_iso_of_add_three_eq hℓ hs (n := m) rfl
  rw [weyl_eq_weylSeq hℓ hs (by omega : 1 < m + 3),
    weyl_eq_weylSeq hℓ hs (by omega : m + 1 < m + 3), weyl_eq_weylSeq hℓ hs (by omega : m < m + 3)]
  exact ⟨whiskerRightIso e1.symm _ ≪≫ e⟩

/-- Value. The last simple object is invertible: when `s ^ 4` is a primitive root of unity of
order `m + 2`, that is, at the level `k = m`, the tensor square of `V_k` is the unit object. -/
theorem nonempty_weyl_last_tensor_self_iso_unit {m : ℕ}
    (hs : IsPrimitiveRoot ((s : k) ^ 4) (m + 2))
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ m → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    Nonempty (weyl s m h ⊗ weyl s m h ≅ 𝟙_ (VerlindeCat s)) := by
  have hℓ : 2 ≤ m + 2 := by omega
  rw [weyl_eq_weylSeq hℓ hs (by omega : m < m + 2)]
  exact nonempty_weylSeq_tensor_self_iso_unit hℓ hs rfl

/-- Value. At the level `k = 2`, where `s ^ 4` is a primitive fourth root of unity, the
Frobenius–Perron dimension of `V_1` is `√2`. -/
theorem FPdim_weyl_one_of_four (hs : IsPrimitiveRoot ((s : k) ^ 4) 4)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    TensorCat.FPdim (weyl s 1 h) = Real.sqrt 2 := by
  obtain ⟨e⟩ := nonempty_spinHalf_iso_weyl_one s h
  rw [← TensorCat.FrobeniusPerron.FPdim_eq_of_iso e]
  exact FPdim_fundamental_of_four hs

/-- Value. At the level `k = 2` the Frobenius–Perron dimension of `V_2` is `1`. -/
theorem FPdim_weyl_two_of_four (hs : IsPrimitiveRoot ((s : k) ^ 4) 4)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    TensorCat.FPdim (weyl s 2 h) = 1 := by
  rw [FPdim_weyl (by omega) hs (by omega : 2 < 4)]
  have e1 : ((2 + 1 : ℕ) : ℝ) * Real.pi / ((4 : ℕ) : ℝ) = Real.pi - Real.pi / 4 := by
    push_cast
    ring
  have e2 : Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 := by norm_num
  have hpos : 0 < Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    positivity
  rw [e1, e2, Real.sin_pi_sub, div_self hpos.ne']

/-- Value. At the level `k = 2` the tensor square of `V_1` is the direct sum of `V_2` and the
unit object `V_0`. -/
theorem nonempty_weyl_one_tensor_self_iso_of_four (hs : IsPrimitiveRoot ((s : k) ^ 4) 4)
    (h₁ : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0)
    (h₂ : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    Nonempty (weyl s 1 h₁ ⊗ weyl s 1 h₁ ≅ weyl s 2 h₂ ⊞ 𝟙_ (VerlindeCat s)) := by
  have h₀ : ∀ j : ℕ, 1 ≤ j → j ≤ 0 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0 :=
    fun j h1 h0 => absurd h0 (by omega)
  obtain ⟨e⟩ := nonempty_weyl_one_tensor_weyl_iso (by omega : 2 ≤ 4) hs (n := 0) (by omega)
    h₁ h₁ h₂ h₀
  obtain ⟨e0⟩ := nonempty_weyl_zero_iso_unit s h₀
  exact ⟨e ≪≫ biprod.mapIso (Iso.refl _) e0⟩

/-- Value. At the level `k = 0`, where `s ^ 4 = -1`, every simple object is the unit object
`V_0`. -/
theorem nonempty_iso_unit_of_simple_of_two (hs : IsPrimitiveRoot ((s : k) ^ 4) 2)
    (X : VerlindeCat s) (hX : Simple X) : Nonempty (X ≅ 𝟙_ (VerlindeCat s)) := by
  obtain ⟨n, h, hn, ⟨e⟩⟩ := exists_weyl_iso_of_simple le_rfl hs X hX
  obtain rfl : n = 0 := by omega
  obtain ⟨e0⟩ := nonempty_weyl_zero_iso_unit s h
  exact ⟨e ≪≫ e0⟩

/-- Value. At the level `k = 1`, where `s ^ 4` is a primitive cube root of unity, the object
`V_1` is invertible: its tensor square is the unit object. -/
theorem nonempty_weyl_one_tensor_self_iso_unit_of_three
    (hs : IsPrimitiveRoot ((s : k) ^ 4) 3)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    Nonempty (weyl s 1 h ⊗ weyl s 1 h ≅ 𝟙_ (VerlindeCat s)) :=
  nonempty_weyl_last_tensor_self_iso_unit (m := 1) hs h

/-- Value. At the level `k = 3`, where `s ^ 4` is a primitive fifth root of unity, the object
`X = V_2` obeys the Yang–Lee fusion rule `X ⊗ X ≅ X ⊕ 𝟙`. -/
theorem nonempty_weyl_two_tensor_self_iso_of_five (hs : IsPrimitiveRoot ((s : k) ^ 4) 5)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    Nonempty (weyl s 2 h ⊗ weyl s 2 h ≅ weyl s 2 h ⊞ 𝟙_ (VerlindeCat s)) := by
  rw [weyl_eq_weylSeq (by omega : 2 ≤ 5) hs (by omega : 2 < 5)]
  exact nonempty_weylSeq_two_tensor_self_iso_of_five (by omega) hs

/-- Property. When `s ^ 4` is a primitive root of unity of order `ℓ ≥ 2`, the Verlinde category
has duals, and with them the dimension of `V_n`, `n < ℓ`, taken with the twist, is the quantum
integer `[n + 1]` at `q = s ^ 2`. -/
theorem exists_rightRigidCategory_ribbonDim_twist_weyl (hℓ : 2 ≤ ℓ)
    (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) {n : ℕ} (hn : n < ℓ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    ∃ _ : RightRigidCategory (VerlindeCat s),
      TensorCat.ribbonDim (twist s) (weyl s n h) =
        QuantumGroup.qInt (s ^ 2) ((n : ℤ) + 1) • 𝟙 (𝟙_ (VerlindeCat s)) := by
  obtain ⟨inst⟩ := VerlindeCat.nonempty_rightRigidCategory hℓ hs
  exact ⟨inst, ribbonDim_twist_weyl hℓ hs hn h⟩

/-- Value. The fusion rules, the structure constants of the truncated Verlinde ring: at the
level `K`, where `s ^ 4` is a primitive root of unity of order `K + 2`, for `a, b, c ≤ K` the
space of morphisms from `V_c` to `V_a ⊗ V_b` has dimension `1` when
`|a - b| ≤ c ≤ min (a + b, 2 K - a - b)` and `c ≡ a + b` modulo `2`, and dimension `0`
otherwise. -/
theorem finrank_hom_weyl_tensor {K : ℕ} (hs : IsPrimitiveRoot ((s : k) ^ 4) (K + 2))
    {a b c : ℕ} (ha : a ≤ K) (hb : b ≤ K) (hc : c ≤ K)
    (h₁ : ∀ j : ℕ, 1 ≤ j → j ≤ a → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0)
    (h₂ : ∀ j : ℕ, 1 ≤ j → j ≤ b → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0)
    (h₃ : ∀ j : ℕ, 1 ≤ j → j ≤ c → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    Module.finrank k (weyl s c h₃ ⟶ weyl s a h₁ ⊗ weyl s b h₂) =
      if |(a : ℤ) - (b : ℤ)| ≤ (c : ℤ) ∧
          (c : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * (K : ℤ) - (a : ℤ) - (b : ℤ)) ∧
          (c : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2] then 1 else 0 := by
  have hℓ : 2 ≤ K + 2 := by omega
  rw [weyl_eq_weylSeq hℓ hs (by omega : a < K + 2), weyl_eq_weylSeq hℓ hs (by omega : b < K + 2),
    weyl_eq_weylSeq hℓ hs (by omega : c < K + 2)]
  exact finrank_hom_weylSeq_tensor' hℓ hs K rfl a b c ha hb hc

end RootOfUnity

/-- Value. At `s = e^{πi/16}`, so that `q = s ^ 2 = e^{πi/8}` and `q ^ 2` has order `8`, there
are seven simple objects up to isomorphism: `V_0, …, V_6` are simple and pairwise
non-isomorphic, every simple object is isomorphic to one of them, and `V_7` is zero. -/
theorem simples_of_exp_pi_div_sixteen (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 32)) :
    (∀ n h, n ≤ 6 → Simple (weyl s n h)) ∧
      (∀ m n h₁ h₂, m ≤ 6 → n ≤ 6 → Nonempty (weyl s m h₁ ≅ weyl s n h₂) → m = n) ∧
      (∀ X : VerlindeCat s, Simple X → ∃ n h, n ≤ 6 ∧ Nonempty (X ≅ weyl s n h)) ∧
      (∀ n : ℕ, (∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) ↔ n ≤ 7) ∧
      ∀ h, IsZero (weyl s 7 h) := by
  have h8 : IsPrimitiveRoot ((s : ℂ) ^ 4) 8 := by
    have h := Complex.isPrimitiveRoot_exp 8 (by norm_num)
    have e : (Complex.exp (2 * Real.pi * Complex.I / 32)) ^ 4 =
        Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hs, e]
    exact h
  refine ⟨fun n h hn => simple_weyl (by omega) h8 (by omega) h,
    fun m n h₁ h₂ hm hn h => eq_of_nonempty_weyl_iso (by omega) h8 (by omega) (by omega) h₁ h₂ h,
    fun X hX => ?_, fun n => ?_, fun h => isZero_weyl_pred (by omega) h8 h⟩
  · obtain ⟨n, h, hn, e⟩ := exists_weyl_iso_of_simple (by omega) h8 X hX
    exact ⟨n, h, by omega, e⟩
  · rw [forall_qInt_ne_zero_iff_lt (by omega) h8 n]
    omega

/-- Value. At `s = e^{πi/(2ℓ)}` with `ℓ = K + 2`, so that `q = e^{πi/ℓ}` and the level is `K`,
the braiding with itself of the last simple object `V_K`, whose tensor square is the unit
object, is the scalar `i ^ K`: it is `1` when `4` divides `K`, `-1` when `K ≡ 2` modulo `4`, and
`i` or `-i` when `K` is odd. -/
theorem braiding_weyl_last_of_eq_exp {K : ℕ} (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * ((K : ℂ) + 2))))
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ K → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    (β_ (weyl s K h) (weyl s K h)).hom = Complex.I ^ K • 𝟙 (weyl s K h ⊗ weyl s K h) :=
  VerlindeCat.braiding_weyl_last_of_eq_exp hs h

/-- Property. At `s = e^{πi/(2ℓ)}` with `ℓ = K + 2`, the braiding of the last simple object `V_K`
with itself squares to the identity exactly when `K` is even: the two invertible objects `𝟙`
and `V_K` form a symmetric subcategory exactly at the even levels. -/
theorem braiding_weyl_last_comp_self_eq_id_iff {K : ℕ} (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * ((K : ℂ) + 2))))
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ K → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    (β_ (weyl s K h) (weyl s K h)).hom ≫ (β_ (weyl s K h) (weyl s K h)).hom =
      𝟙 (weyl s K h ⊗ weyl s K h) ↔ Even K :=
  braiding_weyl_last_comp_self_eq_id_iff_of_eq_exp hs h

/-- Value. At `s = e^{πi/(2ℓ)}` with `ℓ = K + 2`, the two contractions
`(V_K ⊗ V_K) ⊗ V_K ⟶ V_K` along any morphism `f : V_K ⊗ V_K ⟶ 𝟙`, of the first two factors and,
after the associator, of the last two, differ by the sign `(-1) ^ K`: on the group `{𝟙, V_K}` of
order two the associativity constraint is the non-trivial 3-cocycle exactly when `K` is odd. At
the level `1` these two objects are all the simple objects. -/
theorem whiskerRight_weyl_last_of_eq_exp {K : ℕ} (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * ((K : ℂ) + 2))))
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ K → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0)
    (f : weyl s K h ⊗ weyl s K h ⟶ 𝟙_ (VerlindeCat s)) :
    f ▷ weyl s K h ≫ (λ_ (weyl s K h)).hom =
      (-1 : ℂ) ^ K • ((α_ (weyl s K h) (weyl s K h) (weyl s K h)).hom ≫
        weyl s K h ◁ f ≫ (ρ_ (weyl s K h)).hom) :=
  VerlindeCat.whiskerRight_weyl_last_of_eq_exp hs h f

end QuantumSl2.WeylObject.Sanity
