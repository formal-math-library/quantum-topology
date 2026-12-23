import Canon.Lemmas.QuantumAffine.ScreeningConverse
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Published2.MonomialOrder.Sanity
import Canon.Published2.QCharacter.HighestMonomial
import Canon.QuantumGroup.QuantumAffineMonomialOrder

/-!
# Tests for the highest monomial

In finite type the highest monomial is unique and multiplicative, and the q-character of a simple
module has one. The fundamental module of `sl(2)` is an example.
-/

namespace Published2.QCharacter.HighestMonomialSanity

open QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine AddMonoidAlgebra
open Published2.MonomialOrder Published2.MonomialOrder.Sanity

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {χ χ' : QCharacterRing I} {m m' : I × ℂˣ →₀ ℤ}

/-- In finite type the highest monomial is unique. -/
theorem isHighestMonomial_unique (hC : C.IsFiniteType) (h : IsHighestMonomial C q χ m)
    (h' : IsHighestMonomial C q χ m') : m = m' :=
  isBelow_antisymm hC (h'.2 m (h.1 ▸ one_ne_zero)) (h.2 m' (h'.1 ▸ one_ne_zero))

/-- In finite type the highest monomial of a product is the product of the highest monomials. -/
theorem isHighestMonomial_mul (hC : C.IsFiniteType) (h : IsHighestMonomial C q χ m)
    (h' : IsHighestMonomial C q χ' m') : IsHighestMonomial C q (χ * χ') (m + m') := by
  classical
  have key {a b : I × ℂˣ →₀ ℤ} (ha : χ.coeff a ≠ 0) (hb : χ'.coeff b ≠ 0) :
      IsBelow C q (a + b) (m + m') := by
    rw [IsBelow, add_sub_add_comm]
    exact add_mem (h.2 a ha) (h'.2 b hb)
  refine ⟨?_, fun n hn => ?_⟩
  · rw [coeff_mul_add_of_uniqueAdd, h.1, h'.1, mul_one]
    intro a b ha hb hab
    have e : m' - b = a - m := by rw [sub_eq_sub_iff_add_eq_add, hab, add_comm]
    have : a = m := isBelow_antisymm hC (h.2 a (Finsupp.mem_support_iff.1 ha)) (by
      rw [IsBelow, ← e]
      exact h'.2 b (Finsupp.mem_support_iff.1 hb))
    exact ⟨this, add_left_cancel (this ▸ hab)⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ :=
      Finset.mem_add.1 (support_coeff_mul_subset χ χ' (Finsupp.mem_support_iff.2 hn))
    exact key (Finsupp.mem_support_iff.1 ha) (Finsupp.mem_support_iff.1 hb)

/-- The strict form of the order: the other monomials are lower. -/
theorem isHighestMonomial_iff : IsHighestMonomial C q χ m ↔
    χ.coeff m = 1 ∧ ∀ n ≠ m, χ.coeff n ≠ 0 → IsAProductBelow C q n m := by
  have key (n : I × ℂˣ →₀ ℤ) : IsBelow C q n m ↔ ∃ β, n + aProduct C q β = m := by
    simp only [IsBelow, ← eq_sub_iff_add_eq']
    constructor
    · generalize m - n = x
      intro hx
      induction hx using AddSubmonoid.closure_induction with
      | mem x hx =>
        obtain ⟨y, rfl⟩ := hx
        exact ⟨.single y 1, by simp [aProduct]⟩
      | zero => exact ⟨0, by simp [aProduct]⟩
      | add x y _ _ hx hy =>
        obtain ⟨β, rfl⟩ := hx
        obtain ⟨γ, rfl⟩ := hy
        exact ⟨β + γ, by simp [aProduct, Finsupp.sum_add_index', add_smul]⟩
    · rintro ⟨β, hβ⟩
      rw [← hβ]
      exact sum_mem fun x _ => nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self x)) _
  refine and_congr_right fun _ => ⟨fun h n hnm hn => ⟨hnm, (key n).1 (h n hn)⟩, fun h n hn => ?_⟩
  by_cases hnm : n = m
  · exact hnm ▸ isBelow_refl n
  · exact (key n).2 (h n hnm hn).2

/-- **Example.** The q-character of a simple module has a highest monomial, which is dominant. -/
theorem exists_isHighestMonomial (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (S : TypeOneModule C q) [IsSimpleModule (QuantumAffine C q) S] :
    ∃ m, IsDominant m ∧ IsHighestMonomial C q (qCharacter C q S) m := by
  obtain ⟨m, v, hm, hv0, hv, hvp⟩ := exists_highest_monomial hC hq S
  refine ⟨m, fun x => hm x, (coeff_qCharacter_highest hC hq S hv0 hv hvp).1, fun n hn => ?_⟩
  obtain ⟨-, h2⟩ := LoopAction.lSpace_highest
    (loopAction C q S S.typeOne.1 (qPow_sub_inv_ne_zero hq)) C.cartan_diag C.cartan_nonpos C.d_pos
    hq hC.shortStrings hv (LoopAction.iSup_layer_eq_top _
      (fun i => sub_inv_pow_ne_zero hq (C.d_pos i)) hv hvp hv0
      (isSimple_loopAction S.typeOne.1 (qPow_sub_inv_ne_zero hq)))
  obtain ⟨k, s, hs, he⟩ := h2 _ ((coeff_qCharacter_ne_zero_iff S.typeOne hq n).1 hn)
  obtain rfl := monomialEigen_injective C.d_pos hq he
  rw [IsBelow, sub_add_cancel_left]
  clear hn he
  induction k generalizing s with
  | zero =>
    obtain rfl : s = 0 := hs
    simp
  | succ k ih =>
    obtain ⟨s, hs, i, c, rfl⟩ := hs
    rw [neg_sub', sub_neg_eq_add]
    exact add_mem (ih _ hs) (AddSubmonoid.subset_closure ⟨(i, c), rfl⟩)

private theorem neg_single_ne (a b : ℂˣ) :
    -Finsupp.single (0, b) 1 ≠ (Finsupp.single (0, a) 1 : Fin 1 × ℂˣ →₀ ℤ) := fun h => by
  have := DFunLike.congr_fun h (0, a)
  rw [Finsupp.neg_apply, Finsupp.single_eq_same, Finsupp.single_apply] at this
  split_ifs at this
  all_goals omega

/-- **Example.** The q-character `Y_a + Y_{a q²}⁻¹` of the fundamental module of `sl(2)` has the
highest monomial `Y_a`. -/
theorem isHighestMonomial_fundamental (q a : ℂˣ) : IsHighestMonomial (CartanDatum.typeA 1) q
    (single (.single (0, a) 1) 1 + single (-.single (0, a * q ^ 2) 1) 1)
    (.single (0, a) 1) := by
  refine ⟨by simp [neg_single_ne], fun n hn => ?_⟩
  rcases eq_or_ne n (.single (0, a) 1) with rfl | h₁
  · exact isBelow_refl _
  rcases eq_or_ne n (-.single (0, a * q ^ 2) 1) with rfl | h₂
  · exact isBelow_fundamental q a
  · simp [h₁, h₂] at hn

/-- The other monomial of the fundamental module is not the highest one. -/
theorem not_isHighestMonomial_fundamental (q a : ℂˣ) : ¬ IsHighestMonomial (CartanDatum.typeA 1) q
    (single (.single (0, a) 1) 1 + single (-.single (0, a * q ^ 2) 1) 1)
    (-.single (0, a * q ^ 2) 1) := fun h => neg_single_ne _ _ <|
  isHighestMonomial_unique (CartanDatum.isFiniteType_typeA 1) h (isHighestMonomial_fundamental q a)

/-- A monomial with the coefficient `2` is not a highest one. -/
theorem not_isHighestMonomial_two (C : CartanDatum I) (q : ℂˣ) (m : I × ℂˣ →₀ ℤ) :
    ¬ IsHighestMonomial C q (single m 2) m := by
  rintro ⟨h, -⟩
  simp at h

end Published2.QCharacter.HighestMonomialSanity
