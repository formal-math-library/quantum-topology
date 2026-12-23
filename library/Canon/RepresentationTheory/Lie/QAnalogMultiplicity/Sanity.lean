import Canon.Lemmas.ComplementaryLemmas.WeylCharacter.CartanDatum
import Canon.Lemmas.ComplementaryLemmas.WeylCharacter.GLThreeAdjoint
import Canon.RepresentationTheory.Lie.QAnalogMultiplicity
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section

open RootPairing LaurentPolynomial AddMonoidAlgebra

namespace QAnalogMultiplicitySanity

/-- `ℤˣ = {1, -1}`. -/
lemma units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- `-1 ≠ 1` in `ℤˣ`. -/
lemma units_neg_one_ne_one : (-1 : ℤˣ) ≠ 1 := by decide

/-- Multiplication `ℤ × ℤ → ℤ` is a perfect pairing. -/
lemma isPerfPair_mul_int : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- `u ↦ c u`, `ℤˣ ↪ ℤ`, for `c ≠ 0`. -/
def unitsScale (c : ℤ) (hc : c ≠ 0) : ℤˣ ↪ ℤ :=
  ⟨fun u => c * u, fun _ _ h => Units.ext (mul_left_cancel₀ hc h)⟩

/-- `unitsScale_apply` for the `SL₂` root datum. -/
@[simp] lemma unitsScale_apply (c : ℤ) (hc : c ≠ 0) (u : ℤˣ) : unitsScale c hc u = c * u := rfl

/-- The root datum of `SL₂`: `X = Y = ℤ`, roots `±2`, coroots `±1`, indexed by `ℤˣ`. -/
def sl2 : RootPairing ℤˣ ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul_int
  root := unitsScale 2 two_ne_zero
  coroot := unitsScale 1 one_ne_zero
  root_coroot_two u := by rcases units_int_cases u with rfl | rfl <;> simp only [unitsScale_apply,
      Units.val_one, mul_one, LinearMap.mul_apply_apply, Units.val_neg, Int.reduceNeg, mul_neg,
      map_neg, LinearMap.neg_apply, neg_neg]
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp only [unitsScale_apply, Units.val_one, mul_one, LinearMap.mul_apply_apply,
        Int.zsmul_eq_mul, Int.reduceMul, Int.reduceSub, Equiv.neg_apply, Units.val_neg,
        Int.reduceNeg, mul_neg, map_neg, LinearMap.neg_apply, neg_mul, sub_neg_eq_add,
        Int.reduceAdd, neg_neg]
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp only [unitsScale_apply, Units.val_one, mul_one, LinearMap.mul_apply_apply,
        Int.zsmul_eq_mul, Int.reduceSub, Equiv.neg_apply, Units.val_neg, Int.reduceNeg, mul_neg,
        sub_neg_eq_add, Int.reduceAdd, neg_neg, map_neg, LinearMap.neg_apply]

/-- `sl2_root` for the `SL₂` root datum. -/
lemma sl2_root (u : ℤˣ) : sl2.root u = 2 * u := by simp only [sl2, unitsScale_apply]

/-- `sl2_coroot` for the `SL₂` root datum. -/
lemma sl2_coroot' (u : ℤˣ) (x : ℤ) : sl2.coroot' u x = x * u := by simp only [sl2,
    LinearMap.flip_apply, unitsScale_apply, one_mul, LinearMap.mul_apply_apply]

/-- `sl2_pairing` for the `SL₂` root datum. -/
lemma sl2_pairing (u v : ℤˣ) : sl2.pairing u v = 2 * u * v := by
  rw [← root_coroot_eq_pairing]; simp only [sl2, unitsScale_apply, one_mul,
      LinearMap.mul_apply_apply, mul_assoc]

/-- `sl2_reflectionPerm` for the `SL₂` root datum. -/
lemma sl2_reflectionPerm (u v : ℤˣ) : sl2.reflectionPerm u v = -v := rfl

/-- The base `{α}`, `α = 2`, of `sl2`. -/
def sl2Base : sl2.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp only [sl2, unitsScale_apply,
        Units.val_one, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true])
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp only [sl2, unitsScale_apply,
        Units.val_one, mul_one, ne_eq, one_ne_zero, not_false_eq_true])
  root_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], by simp only [sl2, unitsScale_apply, Units.val_one, mul_one,
        Units.val_neg, Int.reduceNeg, mul_neg, neg_neg]⟩)
  coroot_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], by simp only [sl2, unitsScale_apply, Units.val_one, mul_one,
        Units.val_neg, Int.reduceNeg, mul_neg, neg_neg]⟩)

/-- `sl2Base_isPos_one` for the `SL₂` root datum. -/
lemma sl2Base_isPos_one : sl2Base.IsPos 1 := by
  rw [Base.isPos_iff,
    Base.height_one_of_mem_support (b := sl2Base) (i := 1) (Finset.mem_singleton_self 1)]
  norm_num

/-- `sl2Base_not_isPos_neg_one` for the `SL₂` root datum. -/
lemma sl2Base_not_isPos_neg_one : ¬ sl2Base.IsPos (-1) := by
  rw [Base.isPos_iff, Base.height_eq_sum (b := sl2Base) (f := fun _ => -1) ?_] <;>
    simp only [sl2, sl2Base, Int.reduceNeg, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_singleton, Int.nsmul_eq_mul, Nat.cast_one, mul_one, Int.neg_pos, Int.reduceLT,
        not_false_eq_true, unitsScale_apply, Units.val_neg, Units.val_one, mul_neg,
        Int.zsmul_eq_mul, neg_mul, one_mul, Finset.sum_singleton]

/-- `sl2Base_isPos_iff` for the `SL₂` root datum. -/
lemma sl2Base_isPos_iff (u : ℤˣ) : sl2Base.IsPos u ↔ u = 1 := by
  rcases units_int_cases u with rfl | rfl
  · exact iff_of_true sl2Base_isPos_one rfl
  · exact iff_of_false sl2Base_not_isPos_neg_one units_neg_one_ne_one

/-- `sl2Base_filter_isPos` for the `SL₂` root datum. -/
lemma sl2Base_filter_isPos {d : DecidablePred sl2Base.IsPos} :
    @Finset.filter ℤˣ sl2Base.IsPos d Finset.univ = {1} := by
  ext u
  rw [Finset.mem_filter, sl2Base_isPos_iff, Finset.mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The simple roots of `sl2Base`. -/
lemma sl2Base_support : sl2Base.support = {1} := rfl

/-- `⟨μ, α^∨⟩ ≥ a` for the simple coroot iff `μ ≥ a`. -/
lemma sl2_le_coroot_iff (a μ : ℤ) : (∀ i ∈ sl2Base.support, a ≤ sl2.coroot' i μ) ↔ a ≤ μ := by
  refine ⟨fun h => ?_, fun h i hi => ?_⟩
  · have h1 := h 1 (by rw [sl2Base_support]; exact Finset.mem_singleton_self 1)
    rwa [sl2_coroot', Units.val_one, mul_one] at h1
  · rw [sl2Base_support, Finset.mem_singleton] at hi
    subst hi
    rwa [sl2_coroot', Units.val_one, mul_one]

/-- The reflection `s = s_α` in the Weyl group. -/
def sl2S : sl2.weylGroup := weylGroup.ofIdx sl2 1

/-- The pairing `ℤ × ℤ → ℤ` of `sl2` is multiplication. -/
lemma sl2_toLinearMap_apply (x y : ℤ) : sl2.toLinearMap x y = x * y := rfl

/-- `α̌_u = u`. -/
lemma sl2_coroot_apply (u : ℤˣ) : sl2.coroot u = u := by
  show 1 * (u : ℤ) = u
  rw [one_mul]

/-- `⟨α_u, y⟩ = 2 u y`. -/
lemma sl2_root'_apply (u : ℤˣ) (y : ℤ) : sl2.root' u y = 2 * u * y := rfl

/-- `s_{-α} = s_α` as automorphisms. -/
lemma sl2_reflection_neg_one : Equiv.reflection sl2 (-1) = Equiv.reflection sl2 1 := by
  refine RootPairing.Equiv.ext ?_ ?_ ?_
  · exact LinearMap.ext fun x => by
      simp [← Equiv.weightEquiv_apply, reflection_apply, sl2_toLinearMap_apply, sl2_coroot_apply,
        sl2_root]
  · exact LinearMap.ext fun y => by
      simp [← Equiv.coweightEquiv_apply, coreflection_apply, sl2_root'_apply,
        sl2_coroot_apply]
  · exact _root_.Equiv.ext fun j => rfl

/-- `s x = -x`. -/
lemma sl2S_smul (x : ℤ) : ((sl2S : sl2.weylGroup) : sl2.Aut) • x = -x := by
  show Equiv.reflection sl2 1 • x = -x
  rw [Equiv.reflection_smul, reflection_apply, sl2_coroot', sl2_root]
  simp only [Units.val_one, mul_one, smul_eq_mul]
  ring

/-- `W = {1, s}`. -/
lemma sl2_weylGroup_cases (w : sl2.weylGroup) : w = 1 ∨ w = sl2S := by
  obtain ⟨g, hg⟩ := w
  have key : g = 1 ∨ g = Equiv.reflection sl2 1 := by
    refine weylGroup.induction (P := sl2)
      (pred := fun g _ => g = 1 ∨ g = Equiv.reflection sl2 1) ?_ ?_ ?_ hg
    · intro i
      rcases units_int_cases i with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inr sl2_reflection_neg_one
    · exact Or.inl rfl
    · intro x y _ _ hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Or.inl (one_mul 1)
      · exact Or.inr (one_mul _)
      · exact Or.inr (mul_one _)
      · exact Or.inl (mul_eq_one_iff_inv_eq.mpr (Equiv.reflection_inv sl2 1))
  rcases key with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `s ≠ 1`. -/
lemma sl2S_ne_one : sl2S ≠ 1 := by
  intro h
  have h1 := congrArg (fun w : sl2.weylGroup => (w : sl2.Aut) • (1 : ℤ)) h
  simp only [sl2S_smul, OneMemClass.coe_one, one_smul] at h1
  omega

/-- A sum over `W` is the sum of the terms at `1` and `s`. -/
lemma sl2_finsum {A : Type*} [AddCommMonoid A] (f : sl2.weylGroup → A) :
    ∑ᶠ w, f w = f 1 + f sl2S := by
  classical
  rw [finsum_eq_sum_of_support_subset f (s := {1, sl2S}) (fun w _ => by
    rcases sl2_weylGroup_cases w with rfl | rfl <;> simp), Finset.sum_pair sl2S_ne_one.symm]

/-- `1` fixes every root index. -/
lemma sl2_perm_one (u : ℤˣ) : sl2.weylGroupToPerm 1 u = u := rfl

/-- `s` negates every root index. -/
lemma sl2_perm_s (u : ℤˣ) : sl2.weylGroupToPerm sl2S u = -u := rfl

/-- `1⁻¹` fixes every root index. -/
lemma sl2_perm_one_inv (u : ℤˣ) : sl2.weylGroupToPerm 1⁻¹ u = u := by
  rw [inv_one]; rfl

/-- `s⁻¹` negates every root index. -/
lemma sl2_perm_s_inv (u : ℤˣ) : sl2.weylGroupToPerm sl2S⁻¹ u = -u := by
  rw [map_inv]; rfl

/-- `N(1) = ∅`. -/
lemma sl2_inversionSet_one : sl2Base.inversionSet 1 = ∅ := by
  ext u
  simp only [Base.inversionSet, sl2_perm_one_inv, and_not_self, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false]

/-- `N(s) = {α}`. -/
lemma sl2_inversionSet_s : sl2Base.inversionSet sl2S = {1} := by
  ext u
  simp only [Base.inversionSet, Set.mem_ofPred_eq, sl2_perm_s_inv, Set.mem_singleton_iff]
  rcases units_int_cases u with rfl | rfl
  · exact iff_of_true ⟨sl2Base_isPos_one, sl2Base_not_isPos_neg_one⟩ rfl
  · exact iff_of_false (fun h => sl2Base_not_isPos_neg_one h.1) units_neg_one_ne_one

/-- `ℓ(1) = 0`. -/
lemma sl2_inversionSet_one_ncard : (sl2Base.inversionSet 1).ncard = 0 := by
  rw [sl2_inversionSet_one, Set.ncard_empty]

/-- `ℓ(s) = 1`. -/
lemma sl2_inversionSet_s_ncard : (sl2Base.inversionSet sl2S).ncard = 1 := by
  rw [sl2_inversionSet_s, Set.ncard_singleton]

/-- `1 α = α` on root indices through `P.Aut`. -/
lemma sl2_one_smul_idx (u : ℤˣ) : ((1 : sl2.weylGroup) : sl2.Aut) • u = u := rfl

/-- `s α = -α` on root indices through `P.Aut`. -/
lemma sl2S_smul_idx (u : ℤˣ) : ((sl2S : sl2.weylGroup) : sl2.Aut) • u = -u := rfl

/-- `1 · x = x`. -/
lemma sl2_dot_one (x : ℤ) : sl2Base.weylDot 1 x = x := by
  have hf : ∀ {d : DecidablePred fun α : ℤˣ => sl2Base.IsPos α ∧
      ¬ sl2Base.IsPos (((1 : sl2.weylGroup) : sl2.Aut) • α)},
      @Finset.filter ℤˣ _ d Finset.univ = ∅ := fun {_} =>
    Finset.filter_false_of_mem fun u _ h => h.2 (by rw [sl2_one_smul_idx]; exact h.1)
  rw [Base.weylDot, hf, Finset.sum_empty, add_zero]
  rfl

/-- `s · x = -x - 2`. -/
lemma sl2_dot_s (x : ℤ) : sl2Base.weylDot sl2S x = -x - 2 := by
  have hf : ∀ {d : DecidablePred fun α : ℤˣ => sl2Base.IsPos α ∧
      ¬ sl2Base.IsPos (((sl2S : sl2.weylGroup) : sl2.Aut) • α)},
      @Finset.filter ℤˣ _ d Finset.univ = {1} := by
    intro d
    ext u
    rw [Finset.mem_filter, Finset.mem_singleton, sl2S_smul_idx]
    rcases units_int_cases u with rfl | rfl
    · exact iff_of_true ⟨Finset.mem_univ _, sl2Base_isPos_one, sl2Base_not_isPos_neg_one⟩ rfl
    · exact iff_of_false (fun h => sl2Base_not_isPos_neg_one h.2.1) units_neg_one_ne_one
  rw [Base.weylDot, hf, Finset.sum_singleton, sl2S_smul, sl2_root, Units.val_one]
  ring

/-- Proves an identity of finite sums of monomials in `ℤ[T;T⁻¹][ℤ]` coefficientwise. -/
macro "sl2monomials" : tactic =>
  `(tactic| focus
    refine AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
      AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, Finsupp.coe_add,
      Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> first | (exfalso; omega) | ring)

/-- `Σ_w ε(w) e^{w·x} = e^x − e^{-x-2}`. -/
lemma sl2_weylAlternant (x : ℤ) :
    sl2Base.weylAlternant x = single x 1 - single (-x - 2) 1 := by
  rw [Base.weylAlternant, sl2_finsum, sl2_dot_one, sl2_dot_s, sl2_inversionSet_one_ncard,
    sl2_inversionSet_s_ncard]
  simp only [pow_zero, pow_one]
  sl2monomials

/-- The character `e^n + e^{n-2} + ⋯ + e^{-n}` of the irreducible module of dimension
`n + 1`. -/
def sl2Character (n : ℕ) : ℤ →₀ ℤ :=
  ∑ k ∈ Finset.range (n + 1), Finsupp.single ((n : ℤ) - 2 * k) 1

/-- The coefficient of `e^μ` in the character of highest weight `n` is `1` if `|μ| ≤ n` and
`μ` has the parity of `n`, and `0` otherwise. -/
lemma sl2Character_apply (n : ℕ) (μ : ℤ) :
    sl2Character n μ = if |μ| ≤ n ∧ (2 : ℤ) ∣ n - μ then 1 else 0 := by
  rw [sl2Character, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  split_ifs with h
  · obtain ⟨⟨h1, h2⟩, k, hk⟩ := (and_congr_left' abs_le).1 h
    lift k to ℕ using by omega
    rw [Finset.sum_eq_single k (fun j _ hj => if_neg (by omega)) fun hk' => by
      rw [Finset.mem_range] at hk'; omega]
    exact if_pos (by omega)
  · refine Finset.sum_eq_zero fun k hk => if_neg fun h' => h ?_
    rw [Finset.mem_range] at hk
    exact ⟨abs_le.2 ⟨by omega, by omega⟩, k, by omega⟩

/-- Weyl's character formula for `SL₂`: the character of highest weight `n` is
`e^n + e^{n-2} + ⋯ + e^{-n}`. -/
theorem isWeylCharacter_sl2Character (n : ℕ) :
    ComplementaryLemmas.IsWeylCharacter sl2Base (n : ℤ) (sl2Character n) := by
  refine ⟨(sl2_le_coroot_iff 0 _).2 n.cast_nonneg, ?_⟩
  have h : ((sl2Character n).sum fun μ c => single μ (c : ℤ[T;T⁻¹])) =
      ∑ k ∈ Finset.range (n + 1), single ((n : ℤ) - 2 * k) (1 : ℤ[T;T⁻¹]) := by
    rw [sl2Character, ← Finsupp.sum_finsetSum_index (fun _ => by simp) fun _ _ _ => by
      rw [Int.cast_add, single_add]]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Finsupp.sum_single_index (by simp), Int.cast_one]
  rw [h, sl2_weylAlternant, sl2_weylAlternant, Finset.sum_mul]
  have hk : ∀ k ∈ Finset.range (n + 1), single ((n : ℤ) - 2 * k) (1 : ℤ[T;T⁻¹]) *
      (single 0 1 - single (-0 - 2) 1) =
        single ((n : ℤ) - 2 * k) 1 - single ((n : ℤ) - 2 * (k + 1 : ℕ)) 1 := fun k _ => by
    rw [mul_sub, single_mul_single, single_mul_single, mul_one, add_zero]
    congr 2
    push_cast
    ring
  rw [Finset.sum_congr rfl hk, Finset.sum_range_sub', Nat.cast_zero, mul_zero, sub_zero]
  congr 2
  push_cast
  ring

/-- The multiplicity of the weight `μ` in the irreducible module of highest weight `n` of `SL₂` is
`1` if `|μ| ≤ n` and `μ` has the parity of `n`, and `0` otherwise.
Catalogue: rt-def-central-element-s-built-q-weight-multiplicities. -/
theorem weightMultiplicity_sl2 (n : ℕ) (μ : ℤ) :
    ComplementaryLemmas.weightMultiplicity sl2Base (n : ℤ) μ =
      if |μ| ≤ n ∧ (2 : ℤ) ∣ n - μ then 1 else 0 := by
  rw [(isWeylCharacter_sl2Character n).weightMultiplicity_eq, sl2Character_apply]

/-- `S_n = Σ_μ z_μ` over the `μ` with `0 ≤ μ ≤ n` of the parity of `n`. -/
lemma qAnalogCentralElement_sl2 {A : Type*} [AddCommGroup A] (z : ℤ → A) (n : ℕ) (s : Finset ℤ)
    (hs : ∀ μ, μ ∈ s ↔ 0 ≤ μ ∧ μ ≤ n ∧ (2 : ℤ) ∣ n - μ) :
    sl2Base.qAnalogCentralElement z n = ∑ μ ∈ s, z μ := by
  refine (finsum_congr (g := fun μ => if μ ∈ s then z μ else 0) fun μ => ?_).trans ?_
  · simp only [sl2_le_coroot_iff, weightMultiplicity_sl2, hs]
    split_ifs with h1 h2 h3 h4 h5
    · rw [one_smul]
    · exact absurd ⟨h1, (abs_le.1 h2.1).2, h2.2⟩ h3
    · exact absurd ⟨abs_le.2 ⟨by omega, h4.2.1⟩, h4.2.2⟩ h2
    · rw [zero_smul]
    · exact absurd h5.1 h1
    · rfl
  · rw [finsum_eq_sum_of_support_subset (s := s) _ fun μ hμ => by
      by_contra h; exact hμ (if_neg h)]
    exact Finset.sum_congr rfl fun μ hμ => if_pos hμ

/-- The Satake image `Σ_{ν ∈ Wμ} e^ν` of Bernstein's `z_μ` for `SL₂` (`W = {±1}`). -/
def sl2OrbitSum (μ : ℤ) : AddMonoidAlgebra ℤ[T;T⁻¹] ℤ :=
  if μ = 0 then single 0 1 else single μ 1 + single (-μ) 1

/-- In Bernstein's basis (`Z` free on the `z_μ`, Theorem 8.1, here the free module
`ℤ →₀ ℤ[q^{±1/2}]`): `S_{3ϖ} = z_{3ϖ} + z_ϖ` for `SL₂`, as `L_{3ϖ}` has the dominant weights `3ϖ`
and `ϖ`, each of multiplicity one.
Catalogue: rt-def-central-element-s-built-q-weight-multiplicities. -/
theorem qAnalogCentralElement_sl2_three :
    sl2Base.qAnalogCentralElement (fun μ : ℤ => (Finsupp.single μ 1 : ℤ →₀ ℤ[T;T⁻¹])) 3 =
      Finsupp.single 3 1 + Finsupp.single 1 1 := by
  refine (qAnalogCentralElement_sl2 _ 3 {3, 1} fun μ => by
    rw [Finset.mem_insert, Finset.mem_singleton]; push_cast; omega).trans ?_
  exact Finset.sum_pair (by norm_num)

/-- In the Satake image (`z_μ ↦ Σ_{ν ∈ Wμ} e^ν`): `S_α ↦ e^α + 1 + e^{-α}`, the character
of the adjoint representation `L_α` of `SL₂`.
Catalogue: rt-def-central-element-s-built-q-weight-multiplicities. -/
theorem qAnalogCentralElement_sl2_satake_adjoint :
    sl2Base.qAnalogCentralElement sl2OrbitSum 2 = single 2 1 + single 0 1 + single (-2) 1 := by
  refine (qAnalogCentralElement_sl2 _ 2 {2, 0} fun μ => by
    rw [Finset.mem_insert, Finset.mem_singleton]; push_cast; omega).trans ?_
  rw [Finset.sum_pair (by norm_num), sl2OrbitSum, sl2OrbitSum, if_neg (by norm_num), if_pos rfl]
  abel

/-- For `λ = −α` (not dominant) `S_λ = 0`, for every family `z`.
Catalogue: rt-def-central-element-s-built-q-weight-multiplicities. -/
theorem qAnalogCentralElement_sl2_not_dominant {A : Type*} [AddCommGroup A] (z : ℤ → A) :
    sl2Base.qAnalogCentralElement z (-2) = 0 := by
  have h : ∀ μ, ComplementaryLemmas.weightMultiplicity sl2Base (-2) μ = 0 := fun μ => by
    rw [ComplementaryLemmas.weightMultiplicity, dif_neg]
    rintro ⟨χ, h, -⟩
    have := (sl2_le_coroot_iff 0 (-2)).1 h
    omega
  simp only [Base.qAnalogCentralElement, h, zero_smul, ite_self, finsum_zero]

/-- For `GL₃` and the highest weight `λ = (1, 0, -1)`, whose module is the adjoint representation,
the coefficient of `z_0` in `S_λ` is `2`, the multiplicity of the weight zero.
Catalogue: rt-def-central-element-s-built-q-weight-multiplicities. -/
theorem qAnalogCentralElement_gl3_adjoint : RootPairingExamples.gl3Base.qAnalogCentralElement
    (fun μ : ℤ × ℤ × ℤ => if μ = 0 then (1 : ℤ[T;T⁻¹]) else 0) (1, 0, -1) = 2 := by
  rw [Base.qAnalogCentralElement, finsum_eq_single _ 0 fun μ hμ => by
    rw [if_neg hμ, smul_zero, ite_self]]
  simp only [map_zero, le_refl, implies_true, if_true,
    ComplementaryLemmas.GLThree.weightMultiplicity_adjoint_zero]
  rw [zsmul_one]
  norm_num

/-- The multiplicities are determined by Weyl's character formula.
Catalogue: rt-def-central-element-s-built-q-weight-multiplicities. -/
theorem weightMultiplicity_eq_of_isWeylCharacter {ι M N : Type*} [Fintype ι] [AddCommGroup M]
    [AddCommGroup N] {P : RootPairing ι ℤ M N} {b : P.Base} {l : M} {χ : M →₀ ℤ}
    (h : ComplementaryLemmas.IsWeylCharacter b l χ) : ComplementaryLemmas.weightMultiplicity b l = χ :=
  funext h.weightMultiplicity_eq

/-- For a Cartan datum of finite type the multiplicities are the coefficients of its Weyl character.
Catalogue: rt-def-central-element-s-built-q-weight-multiplicities. -/
theorem weightMultiplicity_eq_weylCharacter {I : Type*} [Fintype I] [DecidableEq I]
    {C : QuantumGroup.CartanDatum I} (hC : C.IsFiniteType) [Fintype C.roots] {l : I → ℤ}
    (hl : C.IsDominant l) :
    ComplementaryLemmas.weightMultiplicity (ComplementaryLemmas.simpleBase hC) l = (C.weylCharacter l).coeff :=
  funext (ComplementaryLemmas.weightMultiplicity_eq_coeff_weylCharacter hC hl)

open LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `𝔤𝔩₂(ℚ)`. -/
abbrev gl2 := Matrix (Fin 2) (Fin 2) ℚ

/-- `e = E₁₂`. -/
def eMat : gl2 := !![0, 1; 0, 0]

/-- `h = diag(1, −1)`. -/
def hMat : gl2 := !![1, 0; 0, -1]

/-- `−h/2`, with `⁅e, −h/2⁆ = e`. -/
def hHalf : gl2 := !![-1/2, 0; 0, 1/2]

/-- The Cartan subalgebra `ℚ h` of `𝔤𝔩₂` used for weights. -/
def cartan : LieSubalgebra ℚ gl2 :=
  { Submodule.span ℚ {hMat} with
    lie_mem' := by
      intro x y hx hy
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hx : x ∈ Submodule.span ℚ {hMat})
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hy : y ∈ Submodule.span ℚ {hMat})
      rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
      exact (Submodule.span ℚ {hMat}).zero_mem }

/-- Membership in the span of a pair. -/
lemma mem_span_pair' (a b x : gl2) :
    x ∈ Submodule.span ℚ (Set.range ![a, b]) ↔ ∃ s t : ℚ, s • a + t • b = x := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c 0, c 1, by simp [Fin.sum_univ_two]⟩
  · rintro ⟨s, t, rfl⟩
    exact ⟨![s, t], by simp [Fin.sum_univ_two]⟩

/-- The zero weight space of `𝔤𝔩₂` for `ℚ h` is `span(1, −h/2)`, the diagonal. -/
lemma gl2_weightSpace_zero :
    (weightSpace gl2 (0 : cartan → ℚ) : Submodule ℚ gl2) =
      Submodule.span ℚ (Set.range ![1, hHalf]) := by
  ext v
  rw [LieSubmodule.mem_toSubmodule, mem_weightSpace, mem_span_pair']
  constructor
  · intro h
    have H : hMat * v - v * hMat = 0 := by
      have h' := h ⟨hMat, Submodule.mem_span_singleton_self hMat⟩
      rw [LieSubalgebra.coe_bracket_of_module, Pi.zero_apply, zero_smul] at h'
      exact h'
    have h01 := congrFun (congrFun H 0) 1
    have h10 := congrFun (congrFun H 1) 0
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at h01 h10
    simp [hMat] at h01 h10
    refine ⟨(v 0 0 + v 1 1) / 2, v 1 1 - v 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [hHalf]
    all_goals linarith
  · rintro ⟨s, t, rfl⟩ x
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (x.2 : (x : gl2) ∈ Submodule.span ℚ {hMat})
    rw [LieSubalgebra.coe_bracket_of_module, ← hc, Pi.zero_apply, zero_smul]
    show (c • hMat) * (s • 1 + t • hHalf) - (s • 1 + t • hHalf) * (c • hMat) = 0
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    fin_cases i <;> fin_cases j
    all_goals simp [hMat, hHalf]
    all_goals ring

/-- Characterisation, easiest instance: in the adjoint representation of `𝔤𝔩₂`, the invariants
of the centralizer `Z(e) = span(1, e)` of `e = E₁₂` are `span(1, e)` (not the centre `ℚ · 1`,
the invariants of all of `𝔤𝔩₂`, nor `ker ad e` alone by accident of a smaller algebra).
Catalogue: rt-def-generalized-exponents. -/
theorem centralizerInvariants_gl2_e :
    centralizerInvariants ℚ gl2 eMat = Submodule.span ℚ (Set.range ![1, eMat]) := by
  ext v
  simp only [centralizerInvariants, Submodule.mem_iInf, LinearMap.mem_ker, toEnd_apply_apply]
  rw [mem_span_pair']
  constructor
  · intro h
    have H : eMat * v - v * eMat = 0 := h eMat (lie_self eMat)
    have h00 := congrFun (congrFun H 0) 0
    have h01 := congrFun (congrFun H 0) 1
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at h00 h01
    simp [eMat] at h00 h01
    refine ⟨v 0 0, v 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [eMat]
    all_goals linarith
  · rintro ⟨s, t, rfl⟩ x hx
    have h1 : ⁅x, (1 : gl2)⁆ = 0 := show x * 1 - 1 * x = 0 by rw [mul_one, one_mul, sub_self]
    rw [lie_add, lie_smul, lie_smul, hx, h1, smul_zero, smul_zero, add_zero]

/-- `1, −h/2` are linearly independent. -/
lemma linearIndependent_one_hHalf : LinearIndependent ℚ ![(1 : gl2), hHalf] :=
  LinearIndependent.pair_iff.2 fun s t h => by
    have h00 := congrFun (congrFun h 0) 0
    have h11 := congrFun (congrFun h 1) 1
    simp [hHalf] at h00 h11
    constructor <;> linarith

/-- `1, e` are linearly independent. -/
lemma linearIndependent_one_eMat : LinearIndependent ℚ ![(1 : gl2), eMat] :=
  LinearIndependent.pair_iff.2 fun s t h => by
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp [eMat] at h00 h01
    constructor <;> linarith

/-- A vector of both `V(0)` and `V^{Z(e)}` is scalar. -/
lemma gl2_weight_inv_scalar (x : gl2)
    (hW : x ∈ (weightSpace gl2 (0 : cartan → ℚ) : Submodule ℚ gl2))
    (hA : x ∈ centralizerInvariants ℚ gl2 eMat) : ∃ a : ℚ, x = a • (1 : gl2) := by
  rw [gl2_weightSpace_zero, mem_span_pair'] at hW
  rw [centralizerInvariants_gl2_e, mem_span_pair'] at hA
  obtain ⟨s, t, rfl⟩ := hW
  obtain ⟨s', t', h⟩ := hA
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [eMat, hHalf] at h00 h11
  refine ⟨s', ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [hHalf]
  all_goals linarith

/-- Test (Kostant: the generalized exponents of the adjoint representation are the exponents):
for `𝔤𝔩₂` with `n = e` at the weight `0` of `ℚ h`, `(0, 1)` are generalized exponents, via
`v = (1, −h/2)`, `u = (1, e) = (e⁰ · 1, e¹ · (−h/2))`.
Catalogue: rt-def-generalized-exponents. -/
theorem isGeneralizedExponents_gl2_adjoint :
    IsGeneralizedExponents ℚ gl2 cartan 0 eMat ![0, 1] := by
  refine ⟨(Module.Basis.span linearIndependent_one_hHalf).map
      (LinearEquiv.ofEq _ _ gl2_weightSpace_zero.symm),
    (Module.Basis.span linearIndependent_one_eMat).map
      (LinearEquiv.ofEq _ _ centralizerInvariants_gl2_e.symm), ?_⟩
  intro i
  simp only [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
  fin_cases i
  · show (1 : gl2) = (toEnd ℚ gl2 gl2 eMat ^ 0) 1
    rw [pow_zero, Module.End.one_apply]
  · show eMat = (toEnd ℚ gl2 gl2 eMat ^ 1) hHalf
    rw [pow_one, toEnd_apply_apply]
    show eMat = eMat * hHalf - hHalf * eMat
    ext i j
    fin_cases i <;> fin_cases j
    all_goals norm_num [eMat, hHalf]

/-- Non-instance: `(0, 0)` are not generalized exponents of the adjoint representation of `𝔤𝔩₂`
at `n = e` (it would put two independent vectors in `V(0) ∩ V^{Z(e)} = ℚ · 1`).
Catalogue: rt-def-generalized-exponents. -/
theorem not_isGeneralizedExponents_gl2_zero_zero :
    ¬ IsGeneralizedExponents ℚ gl2 cartan 0 eMat ![0, 0] := by
  rintro ⟨v, u, huv⟩
  have hsc : ∀ i, ∃ a : ℚ, (u i : gl2) = a • (1 : gl2) := fun i =>
    gl2_weight_inv_scalar _ (by
      rw [huv i, show (![0, 0] : Fin 2 → ℕ) i = 0 from by fin_cases i <;> rfl, pow_zero,
        Module.End.one_apply]
      exact (v i).2) (u i).2
  obtain ⟨a, ha⟩ := hsc 0
  obtain ⟨b, hb⟩ := hsc 1
  have hli := Fintype.linearIndependent_iff.1 u.linearIndependent ![b, -a] (by
    apply Subtype.ext
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero]
    rw [ha, hb, smul_smul, smul_smul, ← add_smul, show b * a + -a * b = 0 by ring, zero_smul])
  have ha0 : a = 0 := by simpa using hli 1
  apply u.ne_zero 0
  apply Subtype.ext
  rw [ha, ha0, zero_smul, Submodule.coe_zero]

/-- Degenerate case: the trivial representation `ℚ` of the abelian Lie algebra `ℚ` (`n = 1`
acting by `0`, `V(0) = V^{Z(n)} = ℚ`) has the single generalized exponent `0`.
Catalogue: rt-def-generalized-exponents. -/
theorem generalizedExponents_trivial :
    generalizedExponents ℚ ℚ (⊤ : LieSubalgebra ℚ ℚ) 0 (1 : ℚ) = {0} := by
  have hlie : ∀ x y : ℚ, ⁅x, y⁆ = 0 := fun x y =>
    show x * y - y * x = 0 by rw [mul_comm, sub_self]
  have hW : (weightSpace ℚ (0 : (⊤ : LieSubalgebra ℚ ℚ) → ℚ) : Submodule ℚ ℚ) = ⊤ :=
    Submodule.eq_top_iff'.2 fun v => (LieSubmodule.mem_toSubmodule _).2
      ((mem_weightSpace _ _).2 fun x => by
        rw [LieSubalgebra.coe_bracket_of_module, Pi.zero_apply, zero_smul]
        exact hlie _ _)
  have hA : centralizerInvariants ℚ ℚ (1 : ℚ) = ⊤ :=
    Submodule.eq_top_iff'.2 fun v => by
      simp only [centralizerInvariants, Submodule.mem_iInf, LinearMap.mem_ker,
        toEnd_apply_apply]
      exact fun x _ => hlie x v
  have hzero : toEnd ℚ ℚ ℚ (1 : ℚ) = 0 :=
    LinearMap.ext fun x => by
      rw [toEnd_apply_apply, LinearMap.zero_apply]
      exact hlie _ _
  have hex : ∃ m, ∃ k : Fin m → ℕ,
      IsGeneralizedExponents ℚ ℚ (⊤ : LieSubalgebra ℚ ℚ) 0 (1 : ℚ) k :=
    ⟨1, fun _ => 0, (Module.Basis.singleton (Fin 1) ℚ).map (LinearEquiv.ofTop _ hW).symm,
      (Module.Basis.singleton (Fin 1) ℚ).map (LinearEquiv.ofTop _ hA).symm, fun i => by
        simp only [Module.Basis.map_apply, LinearEquiv.coe_ofTop_symm_apply,
          Module.Basis.singleton_apply, pow_zero, Module.End.one_apply]⟩
  rw [generalizedExponents, dif_pos hex]
  obtain ⟨v, u, huv⟩ := hex.choose_spec.choose_spec
  generalize hex.choose_spec.choose = k at v u huv ⊢
  generalize hex.choose = m at k v u huv ⊢
  have hm : m = 1 := by
    have h := Module.finrank_eq_card_basis v
    rw [(LinearEquiv.ofTop _ hW).finrank_eq, Module.finrank_self, Fintype.card_fin] at h
    exact h.symm
  subst hm
  have hk : k 0 = 0 := by
    by_contra hk
    apply u.ne_zero 0
    apply Subtype.ext
    rw [huv 0, hzero, zero_pow hk, LinearMap.zero_apply, Submodule.coe_zero]
  rw [List.ofFn_succ, List.ofFn_zero, hk]
  rfl

end QAnalogMultiplicitySanity
