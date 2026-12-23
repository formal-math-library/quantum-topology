import Canon.QuantumGroup.IdempotentedCanonical
import Canon.QuantumGroup.IdempotentedBar.Sanity
import Canon.QuantumGroup.IdempotentedForm.Sanity
import Canon.QuantumGroup.LusztigCanonicalBasis.Sanity
import Canon.Lemmas.QuantumGroup.IdempotentedCanonical
import Canon.Lemmas.QuantumGroup.IdempotentedLeadingTerm
import Canon.Lemmas.QuantumGroup.IdempotentedSl2
import Canon.Lemmas.QuantumGroup.IdempotentedDividedPowers
import Canon.Lemmas.QuantumGroup.IdempotentedReorder
import Canon.Lemmas.QuantumGroup.LowestHighest.Existence
import Canon.QuantumGroup.Sl2Dot.Sanity

/-!
# Tests for the canonical basis of the idempotented quantum group

For every Cartan datum whose simple roots and coroots pair to the Cartan matrix:

* the idempotents `1_lam` and the divided powers `E_i^(a) 1_lam`, `F_i^(a) 1_lam` lie in the
  canonical basis `Ḃ`;
* `E_i^(a) F_i^(b) 1_lam` lies in `Ḃ` when `⟨h_i, lam⟩ ≤ b - a`, and `F_i^(b) E_i^(a) 1_lam` when
  `⟨h_i, lam⟩ ≥ b - a`, and for `a, b ≥ 1` only then; for `sl₂` these are the elements
  `E^(a) 1_{-n} F^(b)` and `F^(b) 1_n E^(a)` with `n ≥ a + b`, the known list of `Ḃ`;
* in particular `F_i E_i 1_lam` lies in `Ḃ` exactly when `⟨h_i, lam⟩ ≥ 0`, and `E_i F_i 1_lam`
  exactly when `⟨h_i, lam⟩ ≤ 0`;
* `0`, `q 1_lam`, `E_i F_i 1_lam + q 1_lam` and `-1_lam` do not lie in `Ḃ`: the first has
  square length `0`, the second and the third are not fixed by the bar involution, and the
  last has the sign of its leading term wrong;
* the elements of `Ḃ` are fixed by the bar involution and have square length in `1 + q ℤ[[q]]`
  for every Lusztig form of `U̇`;
* in rank one with `d = 1` the weight spaces of `U̇` map to the idempotented form
  `QuantumGroup.Sl2Dot.Udot` of quantum `sl₂`, compatibly with products and divided powers, and
  the elements of `Ḃ` listed above go into the explicit list
  `QuantumGroup.Sl2Dot.canonicalBasis`, term by term, while `E F 1_1` lies in neither;
* `Ḃ` is the basis that Lusztig constructs: it consists of the elements `b ♦ b''`, each fixed by its
  action on the tensor products of a lowest and a highest weight module, and there is exactly one
  of them for every two elements `b`, `b''` of the canonical basis of `f` and two weights that fit.

Outside root data, where some `⟨h_i, α_j⟩ ≠ a_ij`, the set `Ḃ` is empty (for instance in rank one
with the simple root `3`).
-/

namespace QuantumGroup.IdempotentedCanonicalSanity

open LusztigCanonicalBasisSanity

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X}
  {h : I → X →+ ℤ}

/-- Property. An element of the canonical basis is fixed by the bar involution. -/
theorem bar_eq_self_of_mem {lam mu : X} {β : AUdot.Hom C α h lam mu}
    (hβ : β ∈ AUdot.canonicalBasis C α h lam mu) : Udot.bar C α h lam mu β.1 = β.1 :=
  hβ.2.1

/-- Property. The square length of an element of the canonical basis lies in `1 + q ℤ[[q]]` for
every Lusztig form of `U̇`: each of them is the form `Udot.form` of the definition. -/
theorem form_self_isOnePlusExpansion_of_mem {B : ∀ lam mu : X,
    Udot.Hom C α h lam mu →ₗ[RatFunc ℚ] Udot.Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : Udot.IsLusztigForm C α h B) {lam mu : X} {β : AUdot.Hom C α h lam mu}
    (hβ : β ∈ AUdot.canonicalBasis C α h lam mu) : IsOnePlusExpansion (B lam mu β.1 β.1) := by
  obtain ⟨-, -, hp, -⟩ := hβ
  rw [hB.eq_form]
  exact hp

/-- Value. The square length of `E_i^(a) 1_lam` (for `e = 1`) and of `F_i^(a) 1_lam` (for
`e = -1`) for a Lusztig form of `U̇` is the square length of `θ_i^(a)` for Lusztig's form of
`f`. -/
theorem form_divWord_singleton (hα : ∀ i j, h i (α j) = C.cartan i j) {B : ∀ lam mu : X,
    Udot.Hom C α h lam mu →ₗ[RatFunc ℚ] Udot.Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : Udot.IsLusztigForm C α h B) (e : ℤˣ) (i : I) (a : ℕ) (lam mu : X)
    (hw : lam + Udot.wtDiv α [(e, i, a)] = mu) :
    B lam mu (UdotOver.divWord C α h (RatFunc ℚ) Udot.indeterminate [(e, i, a)] lam mu hw)
        (UdotOver.divWord C α h (RatFunc ℚ) Udot.indeterminate [(e, i, a)] lam mu hw) =
      LusztigAlgebraB.form C
        (dividedPowerB (Udot.indeterminate ^ C.d i) (LusztigAlgebraB.theta C i) a)
        (dividedPowerB (Udot.indeterminate ^ C.d i) (LusztigAlgebraB.theta C i) a) := by
  have hw' : lam + UdotOver.wt α ((List.replicate a i).map fun j => (e, j)) = mu := by
    rw [Udot.wt_map_replicate]; exact hw
  have h1 : dividedPowerB (Udot.indeterminate ^ C.d i) (LusztigAlgebraB.theta C i) a =
      LusztigAlgebraB.mk C (dividedPowerB (Udot.indeterminate ^ C.d i)
        (FreeAlgebra.ι (RatFunc ℚ) i) a) := (map_dividedPower _ _ (LusztigAlgebraB.mk C) a).symm
  rw [Udot.divWord_singleton_eq_smul_wordClass C α h e i a lam mu hw hw', h1,
    LusztigAlgebraB.form_mk, dividedPowerB]
  simp only [map_smul, LinearMap.smul_apply]
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [hB.restrict_pos lam mu _ _ hw' hw', Udot.lusztigWord_replicate]
  · rw [Udot.form_F_words hα hB lam mu _ _ hw' hw', Udot.lusztigWord_replicate]

/-- Example. The idempotents `1_lam` lie in the canonical basis. -/
theorem one_mem_canonicalBasis (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) :
    AUdot.one C α h lam ∈ AUdot.canonicalBasis C α h lam lam := by
  have hB := Udot.isLusztigForm_form hα
  have hw : lam + UdotOver.wt α ([] : List (ℤˣ × I)) = lam := by simp [UdotOver.wt]
  refine ⟨hα, Udot.bar_one C α h lam, ⟨0, ?_⟩, 0, 0, 1, 1, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Udot.form C α h lam lam (UdotOver.one C α h (RatFunc ℚ) Udot.indeterminate lam)
        (UdotOver.one C α h (RatFunc ℚ) Udot.indeterminate lam) = 1 := by
      rw [Udot.one_eq_wordClass C α h lam hw]
      exact Udot.form_one_one hB lam hw
    rw [show Udot.form C α h lam lam (AUdot.one C α h lam).1 (AUdot.one C α h lam).1 = 1
      from h1]
    simp
  · exact Submodule.subset_span ⟨[], rfl, LusztigFree.word_nil.symm⟩
  · exact Submodule.subset_span ⟨[], rfl, LusztigFree.word_nil.symm⟩
  · rw [map_one]
    exact LusztigCanonicalBasisSanity.one_mem_canonicalBasis C
  · rw [map_one]
    exact LusztigCanonicalBasisSanity.one_mem_canonicalBasis C
  · have h0 : (AUdot.one C α h lam).1.1 - Udot.plusMinus C α h lam 1 1 = 0 := by
      rw [Udot.plusMinus, map_one, map_one, mul_one]
      exact sub_self _
    rw [h0]
    exact zero_mem _

/-- Example. The divided powers `E_i^(a) 1_lam` (for `e = 1`) and `F_i^(a) 1_lam` (for
`e = -1`) lie in the canonical basis. -/
theorem divWord_singleton_mem_canonicalBasis (hα : ∀ i j, h i (α j) = C.cartan i j) (e : ℤˣ)
    (i : I) (a : ℕ) (lam mu : X) (hw : lam + Udot.wtDiv α [(e, i, a)] = mu) :
    AUdot.divWord C α h [(e, i, a)] lam mu hw ∈ AUdot.canonicalBasis C α h lam mu := by
  have hB := Udot.isLusztigForm_form hα
  have hform : IsOnePlusExpansion (Udot.form C α h lam mu
      (AUdot.divWord C α h [(e, i, a)] lam mu hw).1
      (AUdot.divWord C α h [(e, i, a)] lam mu hw).1) :=
    (form_divWord_singleton hα hB e i a lam mu hw) ▸
      isOnePlusExpansion_form_of_mem_canonicalBasis C (dividedPower_theta_mem_canonicalBasis C i a)
  have hx : dividedPowerB (Udot.indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) i) a ∈
      Submodule.span (RatFunc ℚ) {b | ∃ w : List I, w.length = a ∧ b = LusztigFree.word w} := by
    rw [dividedPowerB]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨List.replicate a i, List.length_replicate, (Udot.lusztigWord_replicate i a).symm⟩)
  have h1 : (1 : FreeAlgebra (RatFunc ℚ) I) ∈
      Submodule.span (RatFunc ℚ) {b | ∃ w : List I, w.length = 0 ∧ b = LusztigFree.word w} :=
    Submodule.subset_span ⟨[], rfl, LusztigFree.word_nil.symm⟩
  have hbx : LusztigAlgebraB.mk C (dividedPowerB (Udot.indeterminate ^ C.d i)
      (FreeAlgebra.ι (RatFunc ℚ) i) a) ∈ LusztigAlgebraB.canonicalBasis C := by
    rw [map_dividedPower]
    exact dividedPower_theta_mem_canonicalBasis C i a
  have hb1 : LusztigAlgebraB.mk C 1 ∈ LusztigAlgebraB.canonicalBasis C := by
    rw [map_one]
    exact LusztigCanonicalBasisSanity.one_mem_canonicalBasis C
  rcases Int.units_eq_one_or e with rfl | rfl
  · refine ⟨hα, Udot.bar_divWord C α h _ lam mu hw, hform, a, 0, _, 1, hx, h1, hbx, hb1, ?_⟩
    have h0 : (AUdot.divWord C α h [(1, i, a)] lam mu hw).1.1 - Udot.plusMinus C α h lam
        (dividedPowerB (Udot.indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) i) a) 1 = 0 := by
      change UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam
          (UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate [(1, i, a)]) -
        UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam
          (Udot.side 1 (dividedPowerB (Udot.indeterminate ^ C.d i)
            (FreeAlgebra.ι (RatFunc ℚ) i) a) * Udot.side (-1) 1) = 0
      rw [map_one (Udot.side (-1)), mul_one, UdotOver.divWordFree_singleton, map_dividedPower,
        Udot.side, FreeAlgebra.lift_ι_apply, sub_self]
    rw [h0]
    exact zero_mem _
  · refine ⟨hα, Udot.bar_divWord C α h _ lam mu hw, hform, 0, a, 1, _, h1, hx, hb1, hbx, ?_⟩
    have h0 : (AUdot.divWord C α h [(-1, i, a)] lam mu hw).1.1 - Udot.plusMinus C α h lam 1
        (dividedPowerB (Udot.indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) i) a) = 0 := by
      change UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam
          (UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate [(-1, i, a)]) -
        UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam
          (Udot.side 1 1 * Udot.side (-1) (dividedPowerB (Udot.indeterminate ^ C.d i)
            (FreeAlgebra.ι (RatFunc ℚ) i) a)) = 0
      rw [map_one (Udot.side 1), one_mul, UdotOver.divWordFree_singleton, map_dividedPower,
        Udot.side, FreeAlgebra.lift_ι_apply, sub_self]
    rw [h0]
    exact zero_mem _

/-- Value. The element `F_i E_i 1_lam` lies in the canonical basis exactly when
`⟨h_i, lam⟩ ≥ 0`: its square length is `(1 + q_i^(2 + 2 ⟨h_i, lam⟩)) / (1 - q_i²)²`, and it
differs from `θ_i⁺ θ_i⁻ 1_lam = E_i F_i 1_lam` by a multiple of `1_lam`. -/
theorem divWord_FE_mem_canonicalBasis_iff (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I)
    (lam : X) (hw : lam + Udot.wtDiv α [((-1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 1)] = lam) :
    AUdot.divWord C α h [(-1, i, 1), (1, i, 1)] lam lam hw ∈
      AUdot.canonicalBasis C α h lam lam ↔ 0 ≤ h i lam := by
  have hw' : lam + UdotOver.wt α [((-1 : ℤˣ), i), ((1 : ℤˣ), i)] = lam := by simp [UdotOver.wt]
  have hval : ∀ {B : ∀ lam mu : X,
      Udot.Hom C α h lam mu →ₗ[RatFunc ℚ] Udot.Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ},
      Udot.IsLusztigForm C α h B →
      (IsOnePlusExpansion (B lam lam (AUdot.divWord C α h [(-1, i, 1), (1, i, 1)] lam lam hw).1
        (AUdot.divWord C α h [(-1, i, 1), (1, i, 1)] lam lam hw).1) ↔ 0 ≤ h i lam) := by
    intro B hB
    have h1 : (AUdot.divWord C α h [(-1, i, 1), (1, i, 1)] lam lam hw).1 =
        Udot.wordClass C α h lam lam [(-1, i), (1, i)] hw' :=
      Udot.divWord_pair_eq_wordClass C α h (-1) 1 i i lam lam hw hw'
    rw [h1, Udot.form_FE_FE hα hB i lam hw',
      isOnePlusExpansion_one_add_zpow_mul_iff (C.d_pos i).ne']
    have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
    constructor
    · intro h2
      by_contra h3
      nlinarith
    · intro h2
      positivity
  have hB := Udot.isLusztigForm_form hα
  constructor
  · rintro ⟨-, -, hp, -⟩
    exact (hval hB).1 hp
  · intro hlam
    refine ⟨hα, Udot.bar_divWord C α h _ lam lam hw, (hval hB).2 hlam, 1, 1,
      FreeAlgebra.ι (RatFunc ℚ) i, FreeAlgebra.ι (RatFunc ℚ) i, ?_, ?_,
      theta_mem_canonicalBasis C i, theta_mem_canonicalBasis C i, ?_⟩
    · exact Submodule.subset_span ⟨[i], rfl, by simp [LusztigFree.word]⟩
    · exact Submodule.subset_span ⟨[i], rfl, by simp [LusztigFree.word]⟩
    · have h0 : (AUdot.divWord C α h [(-1, i, 1), (1, i, 1)] lam lam hw).1.1 -
          Udot.plusMinus C α h lam (FreeAlgebra.ι (RatFunc ℚ) i) (FreeAlgebra.ι (RatFunc ℚ) i) =
          (-(qInt (Udot.indeterminate ^ C.d i) (h i lam) : RatFunc ℚ)) •
            Udot.plusMinus C α h lam (LusztigFree.word []) (LusztigFree.word []) := by
        have h1 : Udot.plusMinus C α h lam 1 1 =
            UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam 1 := by
          rw [Udot.plusMinus, map_one, map_one, mul_one]
        rw [LusztigFree.word_nil, h1, ← Udot.mkFrom_FE_sub_EF]
        change UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam
            (UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate [(-1, i, 1), (1, i, 1)]) -
          UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam
            (Udot.side 1 (FreeAlgebra.ι (RatFunc ℚ) i) *
              Udot.side (-1) (FreeAlgebra.ι (RatFunc ℚ) i)) = _
        simp [UdotOver.divWordFree, Udot.side]
      rw [h0]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨[], [], Nat.zero_lt_one, Nat.zero_lt_one, rfl⟩)

/-- Value. The element `E_i F_i 1_lam` lies in the canonical basis exactly when
`⟨h_i, lam⟩ ≤ 0`: its square length is `(1 + q_i^(2 - 2 ⟨h_i, lam⟩)) / (1 - q_i²)²`, and it
is `θ_i⁺ θ_i⁻ 1_lam`. -/
theorem divWord_EF_mem_canonicalBasis_iff (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I)
    (lam : X) (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1)] = lam) :
    AUdot.divWord C α h [(1, i, 1), (-1, i, 1)] lam lam hw ∈
      AUdot.canonicalBasis C α h lam lam ↔ h i lam ≤ 0 := by
  have hw' : lam + UdotOver.wt α [((1 : ℤˣ), i), ((-1 : ℤˣ), i)] = lam := by simp [UdotOver.wt]
  have hval : ∀ {B : ∀ lam mu : X,
      Udot.Hom C α h lam mu →ₗ[RatFunc ℚ] Udot.Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ},
      Udot.IsLusztigForm C α h B →
      (IsOnePlusExpansion (B lam lam (AUdot.divWord C α h [(1, i, 1), (-1, i, 1)] lam lam hw).1
        (AUdot.divWord C α h [(1, i, 1), (-1, i, 1)] lam lam hw).1) ↔ h i lam ≤ 0) := by
    intro B hB
    have h1 : (AUdot.divWord C α h [(1, i, 1), (-1, i, 1)] lam lam hw).1 =
        Udot.wordClass C α h lam lam [(1, i), (-1, i)] hw' :=
      Udot.divWord_pair_eq_wordClass C α h 1 (-1) i i lam lam hw hw'
    rw [h1, Udot.form_EF_EF hα hB i lam hw',
      isOnePlusExpansion_one_add_zpow_mul_iff (C.d_pos i).ne']
    have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
    constructor
    · intro h2
      by_contra h3
      nlinarith
    · intro h2
      have h3 : (0 : ℤ) < 1 - h i lam := by omega
      positivity
  have hB := Udot.isLusztigForm_form hα
  constructor
  · rintro ⟨-, -, hp, -⟩
    exact (hval hB).1 hp
  · intro hlam
    refine ⟨hα, Udot.bar_divWord C α h _ lam lam hw, (hval hB).2 hlam, 1, 1,
      FreeAlgebra.ι (RatFunc ℚ) i, FreeAlgebra.ι (RatFunc ℚ) i, ?_, ?_,
      theta_mem_canonicalBasis C i, theta_mem_canonicalBasis C i, ?_⟩
    · exact Submodule.subset_span ⟨[i], rfl, by simp [LusztigFree.word]⟩
    · exact Submodule.subset_span ⟨[i], rfl, by simp [LusztigFree.word]⟩
    · have h0 : (AUdot.divWord C α h [(1, i, 1), (-1, i, 1)] lam lam hw).1.1 -
          Udot.plusMinus C α h lam (FreeAlgebra.ι (RatFunc ℚ) i) (FreeAlgebra.ι (RatFunc ℚ) i) =
          0 := by
        change UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam
            (UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate [(1, i, 1), (-1, i, 1)]) -
          UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam
            (Udot.side 1 (FreeAlgebra.ι (RatFunc ℚ) i) *
              Udot.side (-1) (FreeAlgebra.ι (RatFunc ℚ) i)) = _
        simp [UdotOver.divWordFree, Udot.side]
      rw [h0]
      exact zero_mem _

/-- Example. The elements `E_i^(a) F_i^(b) 1_lam` with `⟨h_i, lam⟩ ≤ b - a` lie in the canonical
basis: their square length is
`∑_t q_i^(2 t (t + b - a - ⟨h_i, lam⟩)) (θ_i^(t), θ_i^(t))² (θ_i^(a - t), θ_i^(a - t))
(θ_i^(b - t), θ_i^(b - t))`, and they are `(θ_i^(a))⁺ (θ_i^(b))⁻ 1_lam`. -/
theorem divWord_pos_neg_mem_canonicalBasis (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I)
    (a b : ℕ) (lam mu : X)
    (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, a), ((-1 : ℤˣ), i, b)] = mu)
    (hn : h i lam ≤ (b : ℤ) - a) :
    AUdot.divWord C α h [(1, i, a), (-1, i, b)] lam mu hw ∈
      AUdot.canonicalBasis C α h lam mu := by
  have hform : IsOnePlusExpansion (Udot.form C α h lam mu
      (AUdot.divWord C α h [(1, i, a), (-1, i, b)] lam mu hw).1
      (AUdot.divWord C α h [(1, i, a), (-1, i, b)] lam mu hw).1) := by
    rw [Udot.form_eq_lusztigForm hα]
    exact Udot.TensorRep.isOnePlusExpansion_tensorForm_rep_divWordFree_EF_vac C h lam i a b hn
  have hx : ∀ n : ℕ, dividedPowerB (Udot.indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) i) n ∈
      Submodule.span (RatFunc ℚ) {b | ∃ w : List I, w.length = n ∧ b = LusztigFree.word w} := by
    intro n
    rw [dividedPowerB]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨List.replicate n i, List.length_replicate, (Udot.lusztigWord_replicate i n).symm⟩)
  have hbx : ∀ n : ℕ, LusztigAlgebraB.mk C (dividedPowerB (Udot.indeterminate ^ C.d i)
      (FreeAlgebra.ι (RatFunc ℚ) i) n) ∈ LusztigAlgebraB.canonicalBasis C := by
    intro n
    rw [map_dividedPower]
    exact dividedPower_theta_mem_canonicalBasis C i n
  refine ⟨hα, Udot.bar_divWord C α h _ lam mu hw, hform, a, b, _, _, hx a, hx b, hbx a, hbx b, ?_⟩
  have h0 : (AUdot.divWord C α h [(1, i, a), (-1, i, b)] lam mu hw).1.1 - Udot.plusMinus C α h lam
      (dividedPowerB (Udot.indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) i) a)
      (dividedPowerB (Udot.indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) i) b) = 0 := by
    change UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam
        (UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate [(1, i, a), (-1, i, b)]) -
      UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam
        (Udot.side 1 (dividedPowerB (Udot.indeterminate ^ C.d i)
            (FreeAlgebra.ι (RatFunc ℚ) i) a) *
          Udot.side (-1) (dividedPowerB (Udot.indeterminate ^ C.d i)
            (FreeAlgebra.ι (RatFunc ℚ) i) b)) = 0
    rw [map_dividedPower, map_dividedPower, Udot.side, Udot.side, FreeAlgebra.lift_ι_apply,
      FreeAlgebra.lift_ι_apply]
    simp [UdotOver.divWordFree]
  rw [h0]
  exact zero_mem _

/-- Example. The elements `F_i^(b) E_i^(a) 1_lam` with `⟨h_i, lam⟩ ≥ b - a` lie in the canonical
basis: their square length is that of `E_i^(b) F_i^(a) 1_{-lam}`, and they differ from
`(θ_i^(a))⁺ (θ_i^(b))⁻ 1_lam = E_i^(a) F_i^(b) 1_lam` by a combination of products of fewer than
`a` generators `E_j` and fewer than `b` generators `F_j`. -/
theorem divWord_neg_pos_mem_canonicalBasis (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I)
    (a b : ℕ) (lam mu : X)
    (hw : lam + Udot.wtDiv α [((-1 : ℤˣ), i, b), ((1 : ℤˣ), i, a)] = mu)
    (hn : (b : ℤ) - a ≤ h i lam) :
    AUdot.divWord C α h [(-1, i, b), (1, i, a)] lam mu hw ∈
      AUdot.canonicalBasis C α h lam mu := by
  have hform : IsOnePlusExpansion (Udot.form C α h lam mu
      (AUdot.divWord C α h [(-1, i, b), (1, i, a)] lam mu hw).1
      (AUdot.divWord C α h [(-1, i, b), (1, i, a)] lam mu hw).1) := by
    rw [Udot.form_eq_lusztigForm hα]
    exact Udot.TensorRep.isOnePlusExpansion_tensorForm_rep_divWordFree_FE_vac C h lam i a b hn
  have hx : ∀ n : ℕ, dividedPowerB (Udot.indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) i) n ∈
      Submodule.span (RatFunc ℚ) {b | ∃ w : List I, w.length = n ∧ b = LusztigFree.word w} := by
    intro n
    rw [dividedPowerB]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨List.replicate n i, List.length_replicate, (Udot.lusztigWord_replicate i n).symm⟩)
  have hbx : ∀ n : ℕ, LusztigAlgebraB.mk C (dividedPowerB (Udot.indeterminate ^ C.d i)
      (FreeAlgebra.ι (RatFunc ℚ) i) n) ∈ LusztigAlgebraB.canonicalBasis C := by
    intro n
    rw [map_dividedPower]
    exact dividedPower_theta_mem_canonicalBasis C i n
  exact ⟨hα, Udot.bar_divWord C α h _ lam mu hw, hform, a, b, _, _, hx a, hx b, hbx a, hbx b,
    Udot.mkFrom_divWordFree_FE_sub_mem C α h lam i a b⟩

/-- Value. For `a, b ≥ 1` the element `E_i^(a) F_i^(b) 1_lam` lies in the canonical basis exactly
when `⟨h_i, lam⟩ ≤ b - a`: for the other weights the terms `t = 0` and `t = 1` of its square
length have orders `0` and `≤ 0` in `q`, and the square length does not lie in `1 + q ℤ[[q]]`. -/
theorem divWord_pos_neg_mem_canonicalBasis_iff (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (lam mu : X)
    (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, a), ((-1 : ℤˣ), i, b)] = mu) :
    AUdot.divWord C α h [(1, i, a), (-1, i, b)] lam mu hw ∈
      AUdot.canonicalBasis C α h lam mu ↔ h i lam ≤ (b : ℤ) - a := by
  refine ⟨?_, divWord_pos_neg_mem_canonicalBasis hα i a b lam mu hw⟩
  rintro ⟨-, -, hp, -⟩
  by_contra hn
  rw [Udot.form_eq_lusztigForm hα] at hp
  exact Udot.TensorRep.not_isOnePlusExpansion_tensorForm_rep_divWordFree_EF_vac C h lam i ha hb
    (not_le.mp hn) hp

/-- Value. For `a, b ≥ 1` the element `F_i^(b) E_i^(a) 1_lam` lies in the canonical basis exactly
when `⟨h_i, lam⟩ ≥ b - a`: for the other weights its square length, that of
`E_i^(b) F_i^(a) 1_{-lam}`, does not lie in `1 + q ℤ[[q]]`. -/
theorem divWord_neg_pos_mem_canonicalBasis_iff (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (lam mu : X)
    (hw : lam + Udot.wtDiv α [((-1 : ℤˣ), i, b), ((1 : ℤˣ), i, a)] = mu) :
    AUdot.divWord C α h [(-1, i, b), (1, i, a)] lam mu hw ∈
      AUdot.canonicalBasis C α h lam mu ↔ (b : ℤ) - a ≤ h i lam := by
  refine ⟨?_, divWord_neg_pos_mem_canonicalBasis hα i a b lam mu hw⟩
  rintro ⟨-, -, hp, -⟩
  by_contra hn
  rw [Udot.form_eq_lusztigForm hα] at hp
  exact Udot.TensorRep.not_isOnePlusExpansion_tensorForm_rep_divWordFree_FE_vac C h lam i ha hb
    (not_le.mp hn) hp

/-- Value. In rank one, with weights the integers, the elements `E^(a) 1_{-n} F^(b)` and
`F^(b) 1_n E^(a)` with `n ≥ a + b`, which make up the list of the canonical basis of `U̇(sl₂)`,
lie in the canonical basis: the first is `E^(a) F^(b) 1_{2 b - n}` and the second is
`F^(b) E^(a) 1_{n - 2 a}`. -/
theorem sl2_divWord_mem_canonicalBasis (C : CartanDatum (Fin 1)) (a b : ℕ) (n : ℤ)
    (hn : (a : ℤ) + b ≤ n)
    (hw : 2 * (b : ℤ) - n + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((1 : ℤˣ), 0, a), ((-1 : ℤˣ), 0, b)] = 2 * (a : ℤ) - n)
    (hw' : n - 2 * (a : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((-1 : ℤˣ), 0, b), ((1 : ℤˣ), 0, a)] = n - 2 * (b : ℤ)) :
    AUdot.divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, a), (-1, 0, b)]
        (2 * (b : ℤ) - n) (2 * (a : ℤ) - n) hw ∈
      AUdot.canonicalBasis C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (2 * (b : ℤ) - n) (2 * (a : ℤ) - n) ∧
    AUdot.divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, 0, b), (1, 0, a)]
        (n - 2 * (a : ℤ)) (n - 2 * (b : ℤ)) hw' ∈
      AUdot.canonicalBasis C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (n - 2 * (a : ℤ)) (n - 2 * (b : ℤ)) := by
  have hα : ∀ i j : Fin 1, (AddMonoidHom.id ℤ) ((fun _ : Fin 1 => (2 : ℤ)) j) = C.cartan i j :=
    fun i j => by
      rw [Subsingleton.elim j i, C.cartan_diag]
      rfl
  refine ⟨divWord_pos_neg_mem_canonicalBasis hα 0 a b _ _ hw ?_,
    divWord_neg_pos_mem_canonicalBasis hα 0 a b _ _ hw' ?_⟩
  · change 2 * (b : ℤ) - n ≤ (b : ℤ) - a
    omega
  · change (b : ℤ) - a ≤ n - 2 * (a : ℤ)
    omega

/-- Value. In rank one, with weights the integers, and for `a, b ≥ 1`: each of the elements
`E^(a) 1_{-n} F^(b)` and `F^(b) 1_n E^(a)` lies in the canonical basis exactly when `n ≥ a + b`,
the range of the list of the canonical basis of `U̇(sl₂)`. -/
theorem sl2_divWord_mem_canonicalBasis_iff (C : CartanDatum (Fin 1)) {a b : ℕ} (ha : a ≠ 0)
    (hb : b ≠ 0) (n : ℤ)
    (hw : 2 * (b : ℤ) - n + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((1 : ℤˣ), 0, a), ((-1 : ℤˣ), 0, b)] = 2 * (a : ℤ) - n)
    (hw' : n - 2 * (a : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
      [((-1 : ℤˣ), 0, b), ((1 : ℤˣ), 0, a)] = n - 2 * (b : ℤ)) :
    (AUdot.divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, a), (-1, 0, b)]
        (2 * (b : ℤ) - n) (2 * (a : ℤ) - n) hw ∈
      AUdot.canonicalBasis C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (2 * (b : ℤ) - n) (2 * (a : ℤ) - n) ↔ (a : ℤ) + b ≤ n) ∧
    (AUdot.divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, 0, b), (1, 0, a)]
        (n - 2 * (a : ℤ)) (n - 2 * (b : ℤ)) hw' ∈
      AUdot.canonicalBasis C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        (n - 2 * (a : ℤ)) (n - 2 * (b : ℤ)) ↔ (a : ℤ) + b ≤ n) := by
  have hα : ∀ i j : Fin 1, (AddMonoidHom.id ℤ) ((fun _ : Fin 1 => (2 : ℤ)) j) = C.cartan i j :=
    fun i j => by
      rw [Subsingleton.elim j i, C.cartan_diag]
      rfl
  refine ⟨(divWord_pos_neg_mem_canonicalBasis_iff hα 0 ha hb _ _ hw).trans ?_,
    (divWord_neg_pos_mem_canonicalBasis_iff hα 0 ha hb _ _ hw').trans ?_⟩
  · change 2 * (b : ℤ) - n ≤ (b : ℤ) - a ↔ (a : ℤ) + b ≤ n
    omega
  · change (b : ℤ) - a ≤ n - 2 * (a : ℤ) ↔ (a : ℤ) + b ≤ n
    omega

/-- Value. In rank one, with weights the integers: `F E 1_n` lies in the canonical basis of
`U̇(sl₂)` exactly when `n ≥ 0`, and `E F 1_n` exactly when `n ≤ 0`. These are the elements
`F^(1) 1_{n+2} E^(1)` with `n + 2 ≥ 2` and `E^(1) 1_{n-2} F^(1)` with `-(n - 2) ≥ 2` of the
list of the canonical basis of `U̇(sl₂)`. -/
theorem sl2_divWord_FE_EF_mem_canonicalBasis_iff (C : CartanDatum (Fin 1)) (n : ℤ)
    (hw : n + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((-1 : ℤˣ), 0, 1), ((1 : ℤˣ), 0, 1)] = n)
    (hw' : n + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), 0, 1), ((-1 : ℤˣ), 0, 1)] = n) :
    (AUdot.divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, 0, 1), (1, 0, 1)]
        n n hw ∈ AUdot.canonicalBasis C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n n ↔
      0 ≤ n) ∧
    (AUdot.divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, 1), (-1, 0, 1)]
        n n hw' ∈ AUdot.canonicalBasis C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n n ↔
      n ≤ 0) := by
  have hα : ∀ i j : Fin 1, (AddMonoidHom.id ℤ) ((fun _ : Fin 1 => (2 : ℤ)) j) = C.cartan i j :=
    fun i j => by
      rw [Subsingleton.elim j i, C.cartan_diag]
      rfl
  exact ⟨divWord_FE_mem_canonicalBasis_iff hα 0 n hw,
    divWord_EF_mem_canonicalBasis_iff hα 0 n hw'⟩

/-- Non-example. `0` does not lie in the canonical basis: its square length is `0`. -/
theorem zero_not_mem_canonicalBasis (lam mu : X) :
    (0 : AUdot.Hom C α h lam mu) ∉ AUdot.canonicalBasis C α h lam mu := by
  rintro ⟨-, -, ⟨p, hp⟩, -⟩
  have h0 : Udot.form C α h lam mu (0 : AUdot.Hom C α h lam mu).1
      (0 : AUdot.Hom C α h lam mu).1 = 0 :=
    map_zero _
  rw [h0, map_zero] at hp
  have h1 := congrArg (fun f : LaurentSeries ℚ => f.coeff 0) hp
  simp only [HahnSeries.coeff_zero, HahnSeries.coeff_add, HahnSeries.coeff_one, if_true,
    coeff_zero_ofPowerSeries_X_mul, add_zero] at h1
  exact zero_ne_one h1

/-- Default. Outside root data, where a simple coroot and a simple root do not pair to the entry
of the Cartan matrix, the canonical basis is empty. -/
theorem canonicalBasis_eq_empty_of_pairing_ne (i j : I) (hij : h i (α j) ≠ C.cartan i j)
    (lam mu : X) : AUdot.canonicalBasis C α h lam mu = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hβ => hij (hβ.1 i j)

/-- Default. In rank one with the simple root `3`, which pairs to `3` and not to `2` with the
simple coroot, the canonical basis is empty in every weight space. -/
theorem canonicalBasis_three_eq_empty (C : CartanDatum (Fin 1)) (n m : ℤ) :
    AUdot.canonicalBasis C (fun _ : Fin 1 => (3 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n m = ∅ :=
  canonicalBasis_eq_empty_of_pairing_ne 0 0 (by rw [C.cartan_diag]; decide) n m

/-- Non-example. `q 1_lam` does not lie in the canonical basis: the bar involution sends it
to `q⁻¹ 1_lam`. -/
theorem T_smul_one_not_mem_canonicalBasis (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) :
    (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • AUdot.one C α h lam ∉
      AUdot.canonicalBasis C α h lam lam := by
  rintro ⟨-, hbar, -, -⟩
  obtain ⟨e, he⟩ : ∃ e : Udot.Hom C α h lam lam,
      e = UdotOver.one C α h (RatFunc ℚ) Udot.indeterminate lam := ⟨_, rfl⟩
  have hbe : Udot.bar C α h lam lam e = e := he ▸ Udot.bar_one C α h lam
  have h1 : ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • AUdot.one C α h lam).1 =
      (RatFunc.X : RatFunc ℚ) • e := by
    rw [he]
    change (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
      UdotOver.one C α h (RatFunc ℚ) Udot.indeterminate lam = _
    rw [UdotOver.T_smul]
    simp [Udot.indeterminate]
    rfl
  rw [h1, Udot.bar_indeterminate_smul, hbe, he] at hbar
  exact Udot.TensorRep.inv_smul_mkFrom_one_ne C α h hα lam (congrArg Subtype.val hbar)

/-- Non-example. `E_i F_i 1_lam + q 1_lam` does not lie in the canonical basis: the bar
involution sends it to `E_i F_i 1_lam + q⁻¹ 1_lam`.  Its leading term is `θ_i⁺ θ_i⁻ 1_lam`,
as for the element `E_i F_i 1_lam`, which lies in the canonical basis when `⟨h_i, lam⟩ ≤ 0`. -/
theorem divWord_EF_add_T_smul_one_not_mem_canonicalBasis
    (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I) (lam : X)
    (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1)] = lam) :
    AUdot.divWord C α h [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1)] lam lam hw +
        (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • AUdot.one C α h lam ∉
      AUdot.canonicalBasis C α h lam lam := by
  rintro ⟨-, hbar, -, -⟩
  obtain ⟨e, he⟩ : ∃ e : Udot.Hom C α h lam lam,
      e = UdotOver.one C α h (RatFunc ℚ) Udot.indeterminate lam := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Udot.Hom C α h lam lam,
      d = UdotOver.divWord C α h (RatFunc ℚ) Udot.indeterminate
        [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1)] lam lam hw := ⟨_, rfl⟩
  have hbe : Udot.bar C α h lam lam e = e := he ▸ Udot.bar_one C α h lam
  have hbd : Udot.bar C α h lam lam d = d := hd ▸ Udot.bar_divWord C α h _ lam lam hw
  have h1 : (AUdot.divWord C α h [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1)] lam lam hw +
      (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • AUdot.one C α h lam).1 =
      d + (RatFunc.X : RatFunc ℚ) • e := by
    rw [he, hd]
    change UdotOver.divWord C α h (RatFunc ℚ) Udot.indeterminate
        [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1)] lam lam hw +
      (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
        UdotOver.one C α h (RatFunc ℚ) Udot.indeterminate lam = _
    rw [UdotOver.T_smul]
    simp [Udot.indeterminate]
    rfl
  rw [h1, map_add, hbd, Udot.bar_indeterminate_smul, hbe] at hbar
  have h2 : (RatFunc.X : RatFunc ℚ)⁻¹ • e = (RatFunc.X : RatFunc ℚ) • e := add_left_cancel hbar
  rw [he] at h2
  exact Udot.TensorRep.inv_smul_mkFrom_one_ne C α h hα lam (congrArg Subtype.val h2)

/-- Non-example. `-1_lam` does not lie in the canonical basis: the leading term `b⁺ b''⁻ 1_lam`
fixes the sign.  The vector `-1_lam (1 ⊗ 1) = -(1 ⊗ 1)` of `f ⊗ f` would be congruent to
`b ⊗ b''` modulo tensors whose second factor is shorter than `b''`; for `b''` of positive
length this makes `b ⊗ b''` orthogonal to itself, and for `b''` a constant it gives
`(1, b) (1, b'') = -1`, while these constant terms are `0` or `1`. -/
theorem neg_one_not_mem_canonicalBasis (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) :
    -AUdot.one C α h lam ∉ AUdot.canonicalBasis C α h lam lam := by
  rintro ⟨-, -, -, n, n', x, y, -, hy, hbx, hby, hspan⟩
  exact Udot.TensorRep.neg_one_sub_not_mem_span C α h hα lam hy
    (LusztigAlgebraB.form_self_ne_zero_of_mem_canonicalBasis C hbx)
    (LusztigAlgebraB.form_self_ne_zero_of_mem_canonicalBasis C hby)
    (LusztigAlgebraB.form_one_mul_form_one_ne_neg_one C hbx hby) hspan

/-- Link with the idempotented form of quantum `sl₂` and its list of the canonical basis. Let
`C` be a Cartan datum of rank one with `d = 1`, with weights `ℤ`, simple root `2` and simple
coroot the identity. There are `ℚ(q)`-linear maps `Φ` from the weight spaces `1_m U̇ 1_n` of the
idempotented quantum group to `QuantumGroup.Sl2Dot.Udot` that send products to products and the
elements `1_n`, `E^(a) 1_n`, `F^(b) 1_n`, `F E 1_n`, `E F 1_n` to the elements of the same name
of the integral form of `U̇(sl₂)`. The elements `1_n`, `E^(a) 1_n`, `F^(b) 1_n` lie in the
canonical basis `Ḃ` and their images lie in the list `QuantumGroup.Sl2Dot.canonicalBasis`;
whenever `F E 1_n` or `E F 1_n` lies in `Ḃ`, its image lies in the list; and `E F 1_1` does not
lie in `Ḃ`, nor does its image lie in the list. -/
theorem sl2_exists_linearMap_sl2Dot (C : CartanDatum (Fin 1)) (hd : C.d 0 = 1) :
    ∃ Φ : ∀ n m : ℤ, Udot.Hom C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n m →ₗ[
        RatFunc ℚ] Sl2Dot.Udot,
      (∀ (n m l : ℤ)
          (x : AUdot.Hom C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) m l)
          (y : AUdot.Hom C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n m),
        Φ n l (AUdot.comp C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n m l x y).1 =
          Φ m l x.1 * Φ n m y.1) ∧
      (∀ n : ℤ,
        Φ n n (AUdot.one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n).1 =
          Sl2Dot.divEF 0 0 n ∧
        AUdot.one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n ∈
          AUdot.canonicalBasis C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n n ∧
        Sl2Dot.divEF 0 0 n ∈ Sl2Dot.canonicalBasis) ∧
      (∀ (a : ℕ) (n m : ℤ)
          (hw : n + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), 0, a)] = m),
        Φ n m (AUdot.divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, a)]
          n m hw).1 = Sl2Dot.divFE a 0 n ∧
        AUdot.divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0, a)] n m hw ∈
          AUdot.canonicalBasis C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n m ∧
        Sl2Dot.divFE a 0 n ∈ Sl2Dot.canonicalBasis) ∧
      (∀ (b : ℕ) (n m : ℤ)
          (hw : n + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((-1 : ℤˣ), 0, b)] = m),
        Φ n m (AUdot.divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, 0, b)]
          n m hw).1 = Sl2Dot.divEF 0 b n ∧
        AUdot.divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, 0, b)] n m hw ∈
          AUdot.canonicalBasis C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n m ∧
        Sl2Dot.divEF 0 b n ∈ Sl2Dot.canonicalBasis) ∧
      (∀ (n : ℤ)
          (hw : n + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
            [((-1 : ℤˣ), 0, 1), ((1 : ℤˣ), 0, 1)] = n),
        Φ n n (AUdot.divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          [(-1, 0, 1), (1, 0, 1)] n n hw).1 = Sl2Dot.divFE 1 1 n ∧
        (AUdot.divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
            [(-1, 0, 1), (1, 0, 1)] n n hw ∈
            AUdot.canonicalBasis C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n n →
          Sl2Dot.divFE 1 1 n ∈ Sl2Dot.canonicalBasis)) ∧
      (∀ (n : ℤ)
          (hw : n + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
            [((1 : ℤˣ), 0, 1), ((-1 : ℤˣ), 0, 1)] = n),
        Φ n n (AUdot.divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          [(1, 0, 1), (-1, 0, 1)] n n hw).1 = Sl2Dot.divEF 1 1 n ∧
        (AUdot.divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
            [(1, 0, 1), (-1, 0, 1)] n n hw ∈
            AUdot.canonicalBasis C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n n →
          Sl2Dot.divEF 1 1 n ∈ Sl2Dot.canonicalBasis)) ∧
      ∀ hw : (1 : ℤ) + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
          [((1 : ℤˣ), 0, 1), ((-1 : ℤˣ), 0, 1)] = 1,
        AUdot.divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
            [(1, 0, 1), (-1, 0, 1)] 1 1 hw ∉
          AUdot.canonicalBasis C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1 1 ∧
        Sl2Dot.divEF 1 1 1 ∉ Sl2Dot.canonicalBasis := by
  have hα : ∀ i j : Fin 1, (AddMonoidHom.id ℤ) ((fun _ : Fin 1 => (2 : ℤ)) j) = C.cartan i j :=
    fun i j => by
      rw [Subsingleton.elim j i, C.cartan_diag]
      rfl
  have hEF : ∀ (a b : ℕ) (n : ℤ), (b : ℤ) - a ≤ n → n ≤ (b : ℤ) - a →
      Sl2Dot.divEF a b n = Sl2Dot.divFE a b n := by
    intro a b n h1 h2
    obtain rfl : n = (b : ℤ) - a := le_antisymm h2 h1
    exact Sl2Dot.divEF_sub_eq_divFE_sub a b
  have hzero : ∀ (a : ℕ) (n : ℤ), Sl2Dot.divEF a 0 n = Sl2Dot.divFE a 0 n := fun a n =>
    Subtype.ext (Sl2Dot.Udot.ext (by
      rw [Sl2Dot.incl_divEF, Sl2Dot.incl_divFE, Sl2Dot.divPow_zero, mul_one, one_mul]))
  have hzero' : ∀ (b : ℕ) (n : ℤ), Sl2Dot.divEF 0 b n = Sl2Dot.divFE 0 b n := fun b n =>
    Subtype.ext (Sl2Dot.Udot.ext (by
      rw [Sl2Dot.incl_divEF, Sl2Dot.incl_divFE, Sl2Dot.divPow_zero, mul_one, one_mul]))
  refine ⟨UdotSl2.toUdot C hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m l x y
    exact UdotSl2.toUdot_comp C hd n m l x.1 y.1
  · intro n
    refine ⟨Sl2Dot.Udot.ext ?_, one_mem_canonicalBasis hα n, ?_⟩
    · rw [Sl2Dot.incl_divEF, Sl2Dot.divPow_zero, Sl2Dot.divPow_zero, one_mul, one_mul]
      exact UdotSl2.incl_toUdot_one C hd n
    · rcases le_total n 0 with h0 | h0
      · exact Sl2Dot.divEF_mem_canonicalBasis 0 0 n (by simpa using h0)
      · rw [hzero 0 n]
        exact Sl2Dot.divFE_mem_canonicalBasis 0 0 n (by simpa using h0)
  · intro a n m hw
    refine ⟨Sl2Dot.Udot.ext ?_, divWord_singleton_mem_canonicalBasis hα 1 0 a n m hw, ?_⟩
    · rw [Sl2Dot.incl_divFE, Sl2Dot.divPow_zero, one_mul]
      exact UdotSl2.incl_toUdot_divWord_E C hd a n m hw
    · rcases le_total (-(a : ℤ)) n with h0 | h0
      · exact Sl2Dot.divFE_mem_canonicalBasis a 0 n (by simpa using h0)
      · rw [← hzero a n]
        exact Sl2Dot.divEF_mem_canonicalBasis a 0 n (by simpa using h0)
  · intro b n m hw
    refine ⟨Sl2Dot.Udot.ext ?_, divWord_singleton_mem_canonicalBasis hα (-1) 0 b n m hw, ?_⟩
    · rw [Sl2Dot.incl_divEF, Sl2Dot.divPow_zero, one_mul]
      exact UdotSl2.incl_toUdot_divWord_F C hd b n m hw
    · rcases le_total n (b : ℤ) with h0 | h0
      · exact Sl2Dot.divEF_mem_canonicalBasis 0 b n (by simpa using h0)
      · rw [hzero' b n]
        exact Sl2Dot.divFE_mem_canonicalBasis 0 b n (by simpa using h0)
  · intro n hw
    refine ⟨Sl2Dot.Udot.ext ?_, fun hmem => ?_⟩
    · rw [Sl2Dot.incl_divFE, Sl2Dot.divPow_one, Sl2Dot.divPow_one]
      refine (UdotSl2.incl_toUdot_divWord C hd [(-1, 0, 1), (1, 0, 1)] n n hw).trans ?_
      simp [UdotSl2.letter_one, UdotSl2.letter_neg_one]
    · have h0 : (0 : ℤ) ≤ n := (divWord_FE_mem_canonicalBasis_iff hα 0 n hw).1 hmem
      exact Sl2Dot.divFE_mem_canonicalBasis 1 1 n (by simpa using h0)
  · intro n hw
    refine ⟨Sl2Dot.Udot.ext ?_, fun hmem => ?_⟩
    · rw [Sl2Dot.incl_divEF, Sl2Dot.divPow_one, Sl2Dot.divPow_one]
      refine (UdotSl2.incl_toUdot_divWord C hd [(1, 0, 1), (-1, 0, 1)] n n hw).trans ?_
      simp [UdotSl2.letter_one, UdotSl2.letter_neg_one]
    · have h0 : n ≤ (0 : ℤ) := (divWord_EF_mem_canonicalBasis_iff hα 0 n hw).1 hmem
      exact Sl2Dot.divEF_mem_canonicalBasis 1 1 n (by simpa using h0)
  · intro hw
    refine ⟨fun hmem => ?_, fun hmem => ?_⟩
    · have h0 : (1 : ℤ) ≤ 0 := (divWord_EF_mem_canonicalBasis_iff hα 0 1 hw).1 hmem
      exact absurd h0 (by norm_num)
    · refine Sl2Dot.of_E_mul_F_one_ne_of_mem_canonicalBasis _ hmem ?_
      rw [Sl2Dot.coe_divEF, Sl2Dot.divPow_one, Sl2Dot.divPow_one]

/-- Link with the list of the canonical basis of `U̇(sl₂)`, for all exponents. Let `C` be a
Cartan datum of rank one with `d = 1`, with weights `ℤ`, simple root `2` and simple coroot the
identity. There are `ℚ(q)`-linear maps `Φ` from the weight spaces of the idempotented quantum
group to `QuantumGroup.Sl2Dot.Udot` that send products to products, `E^(a) F^(b) 1_n` to
`Sl2Dot.divEF a b n` and `F^(b) E^(a) 1_n` to `Sl2Dot.divFE a b n`. For `n ≤ b - a` the element
`E^(a) F^(b) 1_n` lies in the canonical basis `Ḃ` and its image lies in the list
`QuantumGroup.Sl2Dot.canonicalBasis`; for `n ≥ b - a` the same holds for `F^(b) E^(a) 1_n`. -/
theorem sl2_exists_linearMap_sl2Dot_divWord (C : CartanDatum (Fin 1)) (hd : C.d 0 = 1) :
    ∃ Φ : ∀ n m : ℤ, Udot.Hom C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n m →ₗ[
        RatFunc ℚ] Sl2Dot.Udot,
      (∀ (n m l : ℤ)
          (x : AUdot.Hom C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) m l)
          (y : AUdot.Hom C (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n m),
        Φ n l (AUdot.comp C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n m l x y).1 =
          Φ m l x.1 * Φ n m y.1) ∧
      ∀ (a b : ℕ) (n m : ℤ)
        (hw : n + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
          [((1 : ℤˣ), 0, a), ((-1 : ℤˣ), 0, b)] = m)
        (hw' : n + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ))
          [((-1 : ℤˣ), 0, b), ((1 : ℤˣ), 0, a)] = m),
        Φ n m (AUdot.divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          [(1, 0, a), (-1, 0, b)] n m hw).1 = Sl2Dot.divEF a b n ∧
        Φ n m (AUdot.divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
          [(-1, 0, b), (1, 0, a)] n m hw').1 = Sl2Dot.divFE a b n ∧
        (n ≤ (b : ℤ) - a →
          AUdot.divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
              [(1, 0, a), (-1, 0, b)] n m hw ∈
            AUdot.canonicalBasis C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n m ∧
          Sl2Dot.divEF a b n ∈ Sl2Dot.canonicalBasis) ∧
        ((b : ℤ) - a ≤ n →
          AUdot.divWord C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
              [(-1, 0, b), (1, 0, a)] n m hw' ∈
            AUdot.canonicalBasis C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n m ∧
          Sl2Dot.divFE a b n ∈ Sl2Dot.canonicalBasis) := by
  have hα : ∀ i j : Fin 1, (AddMonoidHom.id ℤ) ((fun _ : Fin 1 => (2 : ℤ)) j) = C.cartan i j :=
    fun i j => by
      rw [Subsingleton.elim j i, C.cartan_diag]
      rfl
  refine ⟨UdotSl2.toUdot C hd, fun n m l x y => UdotSl2.toUdot_comp C hd n m l x.1 y.1,
    fun a b n m hw hw' => ⟨Sl2Dot.Udot.ext ?_, Sl2Dot.Udot.ext ?_, fun hn => ⟨?_, ?_⟩,
      fun hn => ⟨?_, ?_⟩⟩⟩
  · rw [Sl2Dot.incl_divEF]
    refine (UdotSl2.incl_toUdot_divWord C hd [(1, 0, a), (-1, 0, b)] n m hw).trans ?_
    simp [UdotSl2.letter_one, UdotSl2.letter_neg_one]
  · rw [Sl2Dot.incl_divFE]
    refine (UdotSl2.incl_toUdot_divWord C hd [(-1, 0, b), (1, 0, a)] n m hw').trans ?_
    simp [UdotSl2.letter_one, UdotSl2.letter_neg_one]
  · exact divWord_pos_neg_mem_canonicalBasis hα 0 a b n m hw hn
  · exact Sl2Dot.divEF_mem_canonicalBasis a b n hn
  · exact divWord_neg_pos_mem_canonicalBasis hα 0 a b n m hw' hn
  · exact Sl2Dot.divFE_mem_canonicalBasis a b n hn

/-- Link with Lusztig's construction. For `n`, `n' : I → ℕ` let `V` be the tensor product of the
lowest weight module of lowest weight `-n`, generated by `ξ`, and the highest weight module of
highest weight `n'`, generated by `η`. An element of `1_mu (AU̇) 1_lam` lies in `Ḃ` exactly when
there are elements `b`, `b''` of the canonical basis of `f` such that for all `n`, `n'` with
`⟨h_i, lam⟩ = n'_i - n_i` it sends `ξ ⊗ η` to the element of the canonical basis of `V` attached to
them, which is fixed by the bar map of `V` and is `b ξ ⊗ b'' η` plus a combination of such tensors
with coefficients in `q ℤ[q]`. -/
theorem mem_canonicalBasis_iff_isCanonicalElement (hα : ∀ i j, h i (α j) = C.cartan i j)
    {lam mu : X} (β : AUdot.Hom C α h lam mu) :
    β ∈ AUdot.canonicalBasis C α h lam mu ↔
      ∃ b ∈ LusztigAlgebraB.canonicalBasis C, ∃ b'' ∈ LusztigAlgebraB.canonicalBasis C,
        ∀ n n' : I → ℕ, (∀ i, h i lam = (n' i : ℤ) - n i) →
          LowestHighest.IsCanonicalElement C n n' b b''
            (LowestHighest.onVac C n n' h α hα lam β.1.1) :=
  LowestHighest.mem_canonicalBasis_iff C α h lam hα β

/-- Property. For two elements `b`, `b''` of the canonical basis of `f`, of weights `ν`, `ν''`, and
two weights with `mu - lam = ν - ν''` exactly one element `b ♦ b''` of `Ḃ` in `1_mu (AU̇) 1_lam`
sends `ξ ⊗ η` to the element of the canonical basis attached to `b` and `b''`, in all the tensor
products of `mem_canonicalBasis_iff_isCanonicalElement`. -/
theorem existsUnique_mem_canonicalBasis (hα : ∀ i j, h i (α j) = C.cartan i j) {lam mu : X}
    {ν ν'' : I →₀ ℕ} {b b'' : LusztigAlgebraB C} (hb : b ∈ LusztigAlgebraB.canonicalBasis C)
    (hb'' : b'' ∈ LusztigAlgebraB.canonicalBasis C) (hν : b ∈ LusztigAlgebraB.weightSpace C ν)
    (hν'' : b'' ∈ LusztigAlgebraB.weightSpace C ν'')
    (hmu : lam + Finsupp.linearCombination ℕ α ν = mu + Finsupp.linearCombination ℕ α ν'') :
    ∃! β : AUdot.Hom C α h lam mu, β ∈ AUdot.canonicalBasis C α h lam mu ∧
      ∀ n n' : I → ℕ, (∀ i, h i lam = (n' i : ℤ) - n i) →
        LowestHighest.IsCanonicalElement C n n' b b''
          (LowestHighest.onVac C n n' h α hα lam β.1.1) := by
  obtain ⟨β, hβ, huniq⟩ :=
    LowestHighest.existsUnique_isCanonicalElement C α h lam hα hb hb'' hν hν'' hmu
  exact ⟨β, ⟨(mem_canonicalBasis_iff_isCanonicalElement hα β).2 ⟨b, hb, b'', hb'', hβ⟩, hβ⟩,
    fun β' hβ' => huniq β' hβ'.2⟩

end QuantumGroup.IdempotentedCanonicalSanity
