import Canon.RepresentationTheory.Hecke.QAnalog
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section

open RootPairing LaurentPolynomial AddMonoidAlgebra

namespace QAnalogSanity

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

/-- `⟨x, 2ρ^∨⟩ = x`. -/
lemma sl2_twoRho (x : ℤ) : sl2Base.twoRhoCheckPairing x = x := by
  rw [Base.twoRhoCheckPairing, sl2Base_filter_isPos, Finset.sum_singleton, sl2_coroot']
  simp

/-- The elements of `ℕ{α}` are the even naturals. -/
lemma sl2_mem_closure {x : ℤ} (hx : x ∈ AddSubmonoid.closure (sl2.root '' ↑sl2Base.support)) :
    ∃ k : ℕ, x = 2 * k := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨u, hu, rfl⟩ := hy
    rw [sl2Base_support, Finset.coe_singleton, Set.mem_singleton_iff] at hu
    subst hu
    exact ⟨1, by simp [sl2_root]⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := hz
    exact ⟨a + b, by push_cast; ring⟩

/-- `α = 2 ∈ ℕ{α}`. -/
lemma sl2_two_mem : (2 : ℤ) ∈ AddSubmonoid.closure (sl2.root '' ↑sl2Base.support) :=
  AddSubmonoid.subset_closure ⟨1, by rw [sl2Base_support]; simp, by simp [sl2_root]⟩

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
macro "monomials" : tactic =>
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
  monomials

/-- The Hall–Littlewood alternant at `μ = 0` is `1 − e^{-2}` (only `w = 1` is a minimal
coset representative, and `c_α = 1`). -/
lemma sl2_HL_zero (t : ℤ[T;T⁻¹]) :
    sl2Base.hallLittlewoodAlternant t 0 = single 0 1 - single (-2) 1 := by
  have hpos : ∀ i, sl2Base.IsPos i → sl2.coroot' i 0 = 0 →
      sl2Base.IsPos (sl2.weylGroupToPerm 1 i) := fun i hi _ => by rwa [sl2_perm_one]
  have hneg : ¬ ∀ i, sl2Base.IsPos i → sl2.coroot' i 0 = 0 →
      sl2Base.IsPos (sl2.weylGroupToPerm sl2S i) := fun h =>
    sl2Base_not_isPos_neg_one (by
      have h1 := h 1 sl2Base_isPos_one (by simp)
      rwa [sl2_perm_s] at h1)
  rw [Base.hallLittlewoodAlternant, sl2_finsum, if_pos hpos, if_neg hneg, add_zero,
    sl2Base_filter_isPos, Finset.prod_singleton, sl2_dot_one, sl2_inversionSet_one_ncard,
    sl2_perm_one, sl2_root]
  simp only [map_zero, if_true, pow_zero, Units.val_one, mul_one, mul_sub,
    single_mul_single, zero_add]

/-- The Hall–Littlewood alternant at `μ ≠ 0` is
`e^μ − t e^{μ-2} − e^{-μ-2} + t e^{-μ}`. -/
lemma sl2_HL_ne (t : ℤ[T;T⁻¹]) {μ : ℤ} (hμ : μ ≠ 0) :
    sl2Base.hallLittlewoodAlternant t μ =
      single μ 1 - single (μ - 2) t - single (-μ - 2) 1 + single (-μ) t := by
  have hc : ∀ u : ℤˣ, sl2.coroot' u μ ≠ 0 := fun u => by
    rw [sl2_coroot']
    rcases units_int_cases u with rfl | rfl <;> simpa using hμ
  rw [Base.hallLittlewoodAlternant, sl2_finsum, if_pos (fun i _ h => absurd h (hc i)),
    if_pos (fun i _ h => absurd h (hc i)), sl2Base_filter_isPos, Finset.prod_singleton,
    Finset.prod_singleton, if_neg (hc 1), sl2_dot_one, sl2_dot_s, sl2_inversionSet_one_ncard,
    sl2_inversionSet_s_ncard, sl2_perm_one, sl2_perm_s, sl2_root, sl2_root]
  simp only [pow_zero, pow_one, Units.val_one,
    Units.val_neg, mul_one, mul_neg, neg_neg, mul_sub, single_mul_single, one_mul]
  monomials

/-- For `μ, ν ≥ 0` the coefficient of `e^ν` in the Hall–Littlewood alternant of `μ` (at
`t = q⁻¹`) is `[μ = ν] − q⁻¹ [μ = ν + 2]`. -/
lemma sl2_HL_coeff {μ ν : ℤ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    (sl2Base.hallLittlewoodAlternant (T (-2)) μ).coeff ν =
      (if μ = ν then 1 else 0) - (if μ = ν + 2 then T (-2) else 0) := by
  rcases eq_or_ne μ 0 with rfl | h0
  · rw [sl2_HL_zero]
    simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.coe_sub,
      Pi.sub_apply, Finsupp.single_apply]
    split_ifs <;> first | (exfalso; omega) | ring
  · rw [sl2_HL_ne _ h0]
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
      AddMonoidAlgebra.coeff_single, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply,
      Pi.sub_apply, Finsupp.single_apply]
    split_ifs <;> first | (exfalso; omega) | ring

/-- The family `μ ↦ 1` on `μ = n, n − 2, …, ≥ 0`. -/
def sl2Family : ℕ → (ℤ →₀ ℤ[T;T⁻¹])
  | 0 => Finsupp.single 0 1
  | 1 => Finsupp.single 1 1
  | n + 2 => Finsupp.single ((n : ℤ) + 2) 1 + sl2Family n

/-- `sl2Family n` is supported on dominant `μ ≤ n`. -/
lemma sl2Family_support : ∀ (n : ℕ), ∀ μ ∈ (sl2Family n).support,
    0 ≤ μ ∧ (n : ℤ) - μ ∈ AddSubmonoid.closure (sl2.root '' ↑sl2Base.support)
  | 0, μ, h => by
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
    subst this
    exact ⟨le_rfl, by rw [Nat.cast_zero, sub_zero]; exact zero_mem _⟩
  | 1, μ, h => by
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
    subst this
    exact ⟨zero_le_one, by rw [Nat.cast_one, sub_self]; exact zero_mem _⟩
  | n + 2, μ, h => by
    rcases Finset.mem_union.mp (Finsupp.support_add h) with h' | h'
    · have := Finset.mem_singleton.mp (Finsupp.support_single_subset h')
      subst this
      exact ⟨by positivity, by rw [Nat.cast_add, Nat.cast_ofNat, sub_self]; exact zero_mem _⟩
    · obtain ⟨h1, h2⟩ := sl2Family_support n μ h'
      refine ⟨h1, ?_⟩
      have := add_mem h2 sl2_two_mem
      push_cast
      convert this using 1
      ring

/-- `e^{n+2} − e^{-n-4} = HL(n + 2) + q⁻¹ (e^n − e^{-n-2})`. -/
lemma sl2_weyl_step (n : ℤ) (hn : 0 ≤ n) :
    sl2Base.weylAlternant (n + 2) =
      sl2Base.hallLittlewoodAlternant (T (-2)) (n + 2) +
        (T (-2) : ℤ[T;T⁻¹]) • sl2Base.weylAlternant n := by
  rw [sl2_weylAlternant, sl2_weylAlternant, sl2_HL_ne _ (by omega)]
  monomials

/-- The right side of (6.10) for `sl2Family (n + 2)` in terms of that for `n`. -/
lemma sl2Family_sum_step (n : ℕ) :
    ((sl2Family (n + 2)).sum fun μ c =>
      (T (-sl2Base.twoRhoCheckPairing (((n + 2 : ℕ) : ℤ) - μ)) * c) •
        sl2Base.hallLittlewoodAlternant (T (-2)) μ) =
      sl2Base.hallLittlewoodAlternant (T (-2)) ((n : ℤ) + 2) + (T (-2) : ℤ[T;T⁻¹]) •
        ((sl2Family n).sum fun μ c =>
          (T (-sl2Base.twoRhoCheckPairing ((n : ℤ) - μ)) * c) •
            sl2Base.hallLittlewoodAlternant (T (-2)) μ) := by
  simp only [sl2_twoRho]
  rw [show sl2Family (n + 2) = Finsupp.single ((n : ℤ) + 2) 1 + sl2Family n from rfl,
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [mul_add, add_smul]),
    Finsupp.sum_single_index (by simp), Finsupp.smul_sum]
  congr 1
  · push_cast
    simp
  · refine Finsupp.sum_congr fun μ _ => ?_
    rw [show -(((n + 2 : ℕ) : ℤ) - μ) = -2 + -((n : ℤ) - μ) by push_cast; ring, T_add,
      smul_smul, mul_assoc]

/-- (6.10) holds for `sl2Family n`. -/
lemma sl2Family_eq : ∀ n : ℕ, ((sl2Family n).sum fun μ c =>
    (T (-sl2Base.twoRhoCheckPairing ((n : ℤ) - μ)) * c) •
      sl2Base.hallLittlewoodAlternant (T (-2)) μ) = sl2Base.weylAlternant n
  | 0 => by
    rw [show sl2Family 0 = Finsupp.single 0 1 from rfl, Finsupp.sum_single_index (by simp),
      sl2_twoRho, sl2_HL_zero, sl2_weylAlternant]
    simp only [Nat.cast_zero, sub_zero, neg_zero, T_zero, mul_one, one_smul, zero_sub]
  | 1 => by
    rw [show sl2Family 1 = Finsupp.single 1 1 from rfl, Finsupp.sum_single_index (by simp),
      sl2_twoRho, sl2_HL_ne _ one_ne_zero, sl2_weylAlternant]
    simp only [Nat.cast_one, sub_self, neg_zero, T_zero, mul_one, one_smul]
    monomials
  | n + 2 => by
    rw [sl2Family_sum_step, sl2Family_eq n, ← sl2_weyl_step _ (by positivity)]
    norm_cast

/-- `sl2Family n` is an expansion (6.10) for `λ = n`. -/
lemma sl2Family_expansion (n : ℕ) : sl2Base.IsQAnalogExpansion (n : ℤ) (sl2Family n) :=
  ⟨fun μ hμ => ⟨(sl2_le_coroot_iff 0 μ).2 (sl2Family_support n μ hμ).1,
    (sl2Family_support n μ hμ).2⟩, (sl2Family_eq n).symm⟩

/-- For `n ≥ 0`, `d_μ(L_n; q)` is the value of an expansion (6.10) of `n`. -/
lemma sl2_qAnalog_spec {n : ℤ} (hn : 0 ≤ n) :
    ∃ d, sl2Base.IsQAnalogExpansion n d ∧
      ∀ μ, sl2Base.qAnalogWeightMultiplicity n μ = d μ := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have hex : (∀ i ∈ sl2Base.support, 0 ≤ sl2.coroot' i (m : ℤ)) ∧
      ∃ d, sl2Base.IsQAnalogExpansion (m : ℤ) d :=
    ⟨(sl2_le_coroot_iff 0 _).2 hn, _, sl2Family_expansion m⟩
  exact ⟨hex.2.choose, hex.2.choose_spec, fun μ => by
    rw [Base.qAnalogWeightMultiplicity, dif_pos hex]⟩

/-- `d_μ(L_λ; q) = 0` unless `λ − μ ∈ ℕα`. -/
lemma sl2_qAnalog_eq_zero {l μ : ℤ} (h : ∀ k : ℕ, l - μ ≠ 2 * k) :
    sl2Base.qAnalogWeightMultiplicity l μ = 0 := by
  rw [Base.qAnalogWeightMultiplicity]
  split_ifs with hex
  · by_contra hne
    obtain ⟨k, hk⟩ := sl2_mem_closure
      (hex.2.choose_spec.1 μ (Finsupp.mem_support_iff.mpr hne)).2
    exact h k hk
  · rfl

/-- An expansion of `n` vanishes at `n + 2`. -/
lemma sl2_expansion_above {n : ℤ} {d : ℤ →₀ ℤ[T;T⁻¹]} (hd : sl2Base.IsQAnalogExpansion n d) :
    d (n + 2) = 0 := by
  by_contra hne
  obtain ⟨k, hk⟩ := sl2_mem_closure (hd.1 _ (Finsupp.mem_support_iff.mpr hne)).2
  omega

/-- Comparing the coefficients of `e^ν`, `ν ≥ 0`, in an expansion (6.10) of `n ≥ 0`. -/
lemma sl2_expansion_coeff {n : ℤ} {d : ℤ →₀ ℤ[T;T⁻¹]} (hd : sl2Base.IsQAnalogExpansion n d)
    (hn : 0 ≤ n) {ν : ℤ} (hν : 0 ≤ ν) :
    T (-(n - ν)) * d ν - T (-(n - (ν + 2))) * d (ν + 2) * T (-2) = if n = ν then 1 else 0 := by
  have h := congrArg (fun x : AddMonoidAlgebra ℤ[T;T⁻¹] ℤ => x.coeff ν) hd.2
  rw [sl2_weylAlternant, Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h
  rw [Finset.sum_congr rfl (g := fun μ => (if μ = ν then T (-(n - μ)) * d μ else 0) -
    (if μ = ν + 2 then T (-(n - μ)) * d μ * T (-2) else 0)) (fun μ hμ => by
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
        sl2_HL_coeff ((sl2_le_coroot_iff 0 μ).1 (hd.1 μ hμ).1) hν, sl2_twoRho]
      split_ifs <;> ring),
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at h
  simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.coe_sub,
    Pi.sub_apply, Finsupp.single_apply] at h
  have e1 : (if ν ∈ d.support then T (-(n - ν)) * d ν else 0) = T (-(n - ν)) * d ν := by
    split_ifs with h1
    · rfl
    · rw [Finsupp.notMem_support_iff.mp h1, mul_zero]
  have e2 : (if ν + 2 ∈ d.support then T (-(n - (ν + 2))) * d (ν + 2) * T (-2) else 0) =
      T (-(n - (ν + 2))) * d (ν + 2) * T (-2) := by
    split_ifs with h1
    · rfl
    · rw [Finsupp.notMem_support_iff.mp h1, mul_zero, zero_mul]
  rw [e1, e2] at h
  rw [← h]
  split_ifs <;> first | (exfalso; omega) | ring

/-- The top coefficient of an expansion of `n ≥ 0` is `1`. -/
lemma sl2_expansion_top {n : ℤ} {d : ℤ →₀ ℤ[T;T⁻¹]} (hd : sl2Base.IsQAnalogExpansion n d)
    (hn : 0 ≤ n) : d n = 1 := by
  have h := sl2_expansion_coeff hd hn hn
  simpa only [if_true, sl2_expansion_above hd, mul_zero, zero_mul, sub_zero, sub_self, neg_zero,
    T_zero, one_mul] using h

/-- `d_n(L_n; q) = 1` for `n ≥ 0`. -/
lemma sl2_qAnalog_self {n : ℤ} (hn : 0 ≤ n) : sl2Base.qAnalogWeightMultiplicity n n = 1 := by
  obtain ⟨d, hd, hq⟩ := sl2_qAnalog_spec hn
  rw [hq, sl2_expansion_top hd hn]

/-- `d_μ(L_{μ+2}; q) = 1` for `μ ≥ 0`. -/
lemma sl2_qAnalog_add_two {μ : ℤ} (hμ : 0 ≤ μ) :
    sl2Base.qAnalogWeightMultiplicity (μ + 2) μ = 1 := by
  obtain ⟨d, hd, hq⟩ := sl2_qAnalog_spec (n := μ + 2) (by omega)
  have htop := sl2_expansion_top hd (by omega)
  have h := sl2_expansion_coeff hd (by omega) hμ
  rw [if_neg (by omega), show -(μ + 2 - μ) = -2 by ring, sub_self, neg_zero, T_zero, one_mul,
    htop, one_mul, sub_eq_zero] at h
  rw [hq]
  exact (isUnit_T (-2)).mul_left_cancel (h.trans (mul_one _).symm)

/-- `P(κ) = p` as soon as `q^{-⟨κ, ρ^∨⟩} d_τ(L_{κ+τ}; q) = p` for all `τ ≥ n₀`. -/
lemma sl2_stable_eq {κ : ℤ} {p : ℤ[T;T⁻¹]} {n₀ : ℤ}
    (h : ∀ τ : ℤ, n₀ ≤ τ → T (-sl2Base.twoRhoCheckPairing κ) *
      sl2Base.qAnalogWeightMultiplicity (κ + τ) τ = p) :
    sl2Base.stableQAnalogWeightMultiplicity κ = p := by
  have hex : ∃ p : ℤ[T;T⁻¹], ∃ n : ℤ, ∀ τ : ℤ, (∀ i ∈ sl2Base.support, n ≤ sl2.coroot' i τ) →
      T (-sl2Base.twoRhoCheckPairing κ) * sl2Base.qAnalogWeightMultiplicity (κ + τ) τ = p :=
    ⟨p, n₀, fun τ hτ => h τ ((sl2_le_coroot_iff n₀ τ).1 hτ)⟩
  rw [Base.stableQAnalogWeightMultiplicity, dif_pos hex]
  obtain ⟨n, hn⟩ := hex.choose_spec
  rw [← hn (max n n₀) ((sl2_le_coroot_iff n _).2 (le_max_left _ _)), h _ (le_max_right _ _)]

/-- Test, adjoint representation of `sl₂` (`λ = θ = α = 2`): `d_θ(L_θ; q) = 1` and
`d_0(L_θ; q) = 1` (`= P_{n_0, n_θ}`; the Kostka–Foulkes value `K_{θ,0}(q) = q` is what an
unnormalised or `q ↔ q⁻¹`-flipped definition returns).
Catalogue: rt-def-q-analog-weight-multiplicity. -/
theorem qAnalogWeightMultiplicity_sl2_adjoint :
    sl2Base.qAnalogWeightMultiplicity 2 2 = 1 ∧ sl2Base.qAnalogWeightMultiplicity 2 0 = 1 :=
  ⟨sl2_qAnalog_self (by norm_num), by simpa using sl2_qAnalog_add_two (μ := 0) le_rfl⟩

/-- `d_λ(L_λ; q) = 1`, for every dominant weight `λ = n ≥ 0` of `sl₂`.
Catalogue: rt-def-q-analog-weight-multiplicity. -/
theorem qAnalogWeightMultiplicity_sl2_self (n : ℤ) (hn : 0 ≤ n) :
    sl2Base.qAnalogWeightMultiplicity n n = 1 :=
  sl2_qAnalog_self hn

/-- Non-instance: `ϖ = 1` is not a weight of `L_{2ϖ}` (`2 − 1 ∉ ℕα`), so `d_ϖ(L_{2ϖ}; q) = 0`;
neither is `4 > 2`.
Catalogue: rt-def-q-analog-weight-multiplicity. -/
theorem qAnalogWeightMultiplicity_sl2_not_le :
    sl2Base.qAnalogWeightMultiplicity 2 1 = 0 ∧ sl2Base.qAnalogWeightMultiplicity 2 4 = 0 :=
  ⟨sl2_qAnalog_eq_zero fun k => by omega, sl2_qAnalog_eq_zero fun k => by omega⟩

/-- Degenerate case decided by the definition: for `λ = -ϖ` (not dominant) the value is `0`.
Catalogue: rt-def-q-analog-weight-multiplicity. -/
theorem qAnalogWeightMultiplicity_sl2_not_dominant :
    sl2Base.qAnalogWeightMultiplicity (-1) (-1) = 0 := by
  rw [Base.qAnalogWeightMultiplicity, dif_neg]
  rintro ⟨h, -⟩
  have := (sl2_le_coroot_iff 0 (-1)).1 h
  omega

/-- Test (Proposition 9.2, `κ = α`): `P(α) = q^{-1}` (the only partition of `α` has one part).
Catalogue: rt-def-stable-function-p-nonnegative-elements-root-lattice. -/
theorem stableQAnalogWeightMultiplicity_sl2_root :
    sl2Base.stableQAnalogWeightMultiplicity 2 = T (-2) :=
  sl2_stable_eq (n₀ := 0) fun τ hτ => by
    rw [sl2_twoRho, add_comm, sl2_qAnalog_add_two hτ, mul_one]

/-- Test (Proposition 9.2, `κ = 0`): `P(0) = 1`.
Catalogue: rt-def-stable-function-p-nonnegative-elements-root-lattice. -/
theorem stableQAnalogWeightMultiplicity_sl2_zero :
    sl2Base.stableQAnalogWeightMultiplicity 0 = 1 :=
  sl2_stable_eq (n₀ := 0) fun τ hτ => by
    rw [sl2_twoRho, zero_add, sl2_qAnalog_self hτ, neg_zero, T_zero, one_mul]

/-- Non-instance: `P(ϖ) = 0` and `P(−α) = 0` (`ϖ ∉ Q`, `−α ≱ 0`).
Catalogue: rt-def-stable-function-p-nonnegative-elements-root-lattice. -/
theorem stableQAnalogWeightMultiplicity_sl2_off_cone :
    sl2Base.stableQAnalogWeightMultiplicity 1 = 0 ∧
      sl2Base.stableQAnalogWeightMultiplicity (-2) = 0 :=
  ⟨sl2_stable_eq (n₀ := 0) fun τ _ => by
      rw [sl2_qAnalog_eq_zero fun k => by omega, mul_zero],
    sl2_stable_eq (n₀ := 0) fun τ _ => by
      rw [sl2_qAnalog_eq_zero fun k => by omega, mul_zero]⟩

end QAnalogSanity
