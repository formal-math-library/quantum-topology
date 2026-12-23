import Canon.Published2.QCharacter.RightNegative
import Canon.Lemmas.RootSystem.SemisimpleCoprime
import Canon.QuantumGroup.QuantumAffineQCharacter
import Mathlib.GroupTheory.OrderOfElement

/-!
# Tests of right-negative monomials

* The monomials `A_{i,a}⁻¹` are right-negative, and products of right-negative monomials are.
* Dominant monomials are not right-negative.
* The condition concerns every string of points.
-/

namespace Published2.QCharacterSanity.RightNegative

open QCharacter QuantumGroup QuantumGroup.QuantumAffine

section Group

variable {I G : Type*} [Group G] {q : G} {m m' : I × G →₀ ℤ}

/-- A monomial `m ≠ 1` is right-negative if its variables with no variable to the right have
negative exponents. -/
theorem isRightNegative_iff : IsRightNegative q m ↔ m ≠ 0 ∧ ∀ x, m x ≠ 0 →
    (∀ l : ℤ, 0 < l → ∀ j, m (j, x.2 * q ^ l) = 0) → m x < 0 := by
  refine and_congr_right fun _ => ⟨fun h x hx hr => ?_, fun h a L hL j hj => h _ hj ?_⟩
  · have h1 := h x.2 0 ⟨⟨x.1, by simpa using hx⟩, fun l ⟨j, hj⟩ => le_of_not_gt fun hl =>
      hj (hr l hl j)⟩ x.1
    simp only [zpow_zero, mul_one] at h1
    exact h1 hx
  · intro l hl i
    by_contra hi
    rw [mul_assoc, ← zpow_add] at hi
    have := hL.2 ⟨i, hi⟩
    omega

/-- Every variable of one of two monomials has a rightmost one of them to its right. -/
theorem exists_rightmost (hq : ¬ IsOfFinOrder q) {x : I × G} (hx : m x ≠ 0 ∨ m' x ≠ 0) :
    ∃ L : ℤ, 0 ≤ L ∧ (∃ i, m (i, x.2 * q ^ L) ≠ 0 ∨ m' (i, x.2 * q ^ L) ≠ 0) ∧
      ∀ l, L < l → ∀ j, m (j, x.2 * q ^ l) = 0 ∧ m' (j, x.2 * q ^ l) = 0 := by
  classical
  have hf : {l : ℤ | ∃ i, m (i, x.2 * q ^ l) ≠ 0 ∨ m' (i, x.2 * q ^ l) ≠ 0}.Finite := by
    refine Set.Finite.of_finite_image (f := fun l => x.2 * q ^ l) ?_ fun l _ l' _ h =>
      injective_zpow_iff_not_isOfFinOrder.2 hq (mul_left_cancel h)
    refine ((m.support ∪ m'.support).finite_toSet.image Prod.snd).subset ?_
    rintro _ ⟨l, ⟨i, hi⟩, rfl⟩
    exact ⟨(i, x.2 * q ^ l), by simpa using hi, rfl⟩
  obtain ⟨L, hL, hmax⟩ := hf.isCompact.exists_isGreatest ⟨0, x.1, by simpa using hx⟩
  refine ⟨L, hmax ⟨x.1, by simpa using hx⟩, hL, fun l hl j => ?_⟩
  by_contra h
  exact absurd (hmax (a := l) ⟨j, not_and_or.1 h⟩) (not_le.2 hl)

/-- A rightmost variable of two right-negative monomials has no positive exponent in either. -/
theorem nonpos_of_rightmost (h : IsRightNegative q m) {x : I × G}
    (hr : ∀ l : ℤ, 0 < l → ∀ j, m (j, x.2 * q ^ l) = 0) : m x ≤ 0 := by
  by_cases hx : m x = 0
  · exact hx.le
  · exact ((isRightNegative_iff.1 h).2 x hx hr).le

/-- A right-negative monomial is not dominant. -/
theorem not_isDominant {q : ℂˣ} {m : I × ℂˣ →₀ ℤ} (hq : ¬ IsOfFinOrder q)
    (h : IsRightNegative q m) : ¬ IsDominant m := by
  intro hd
  obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 h.1
  obtain ⟨L, -, ⟨i, hi⟩, hr⟩ := exists_rightmost (m' := m) hq (Or.inl hx)
  refine absurd ((isRightNegative_iff.1 h).2 (i, x.2 * q ^ L) (hi.elim id id) fun l hl j => ?_)
    (not_lt.2 (hd _))
  rw [mul_assoc, ← zpow_add]
  exact (hr _ (by omega) j).1

/-- Products of right-negative monomials are right-negative. -/
theorem isRightNegative_add (hq : ¬ IsOfFinOrder q) (h : IsRightNegative q m)
    (h' : IsRightNegative q m') : IsRightNegative q (m + m') := by
  have key : ∀ x : I × G, m x ≠ 0 ∨ m' x ≠ 0 → ∃ L : ℤ, 0 ≤ L ∧
      (∃ i, (m + m') (i, x.2 * q ^ L) ≠ 0) ∧
      ∀ l, L < l → ∀ j, m (j, x.2 * q ^ l) = 0 ∧ m' (j, x.2 * q ^ l) = 0 := by
    intro x hx
    obtain ⟨L, hL, ⟨i, hi⟩, hr⟩ := exists_rightmost hq hx
    have h1 : ∀ l : ℤ, 0 < l → ∀ j, m (j, x.2 * q ^ L * q ^ l) = 0 ∧
        m' (j, x.2 * q ^ L * q ^ l) = 0 := fun l hl j => by
      rw [mul_assoc, ← zpow_add]
      exact hr _ (by omega) j
    have h2 := nonpos_of_rightmost h (x := (i, x.2 * q ^ L)) fun l hl j => (h1 l hl j).1
    have h3 := nonpos_of_rightmost h' (x := (i, x.2 * q ^ L)) fun l hl j => (h1 l hl j).2
    refine ⟨L, hL, ⟨i, ?_⟩, hr⟩
    rw [Finsupp.add_apply]
    omega
  rw [isRightNegative_iff]
  refine ⟨fun h0 => ?_, fun x hx hr => ?_⟩
  · obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 h.1
    obtain ⟨L, -, ⟨i, hi⟩, -⟩ := key x (Or.inl hx)
    exact hi (by rw [h0]; rfl)
  · have hx' : m x ≠ 0 ∨ m' x ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hx (by rw [Finsupp.add_apply, hn.1, hn.2, add_zero])
    obtain ⟨L, hL, ⟨i, hi⟩, hr'⟩ := key x hx'
    obtain rfl : L = 0 := le_antisymm (le_of_not_gt fun h0 => hi (hr L h0 i)) hL
    have h2 := nonpos_of_rightmost h (x := x) fun l hl j => (hr' l hl j).1
    have h3 := nonpos_of_rightmost h' (x := x) fun l hl j => (hr' l hl j).2
    rw [Finsupp.add_apply] at hx ⊢
    omega

/-- A variable and the inverse of another one on the same string: the monomial is right-negative if
the inverse is on the right. -/
theorem isRightNegative_single_sub_single_iff (hq : ¬ IsOfFinOrder q) (i j : I) (a : G) (l : ℤ) :
    IsRightNegative q (Finsupp.single (j, a * q ^ l) 1 - Finsupp.single (i, a) 1) ↔ l < 0 := by
  have hinj := injective_zpow_iff_not_isOfFinOrder.2 hq
  have h1 : ∀ (k : I) (t : ℤ), t ≠ l → Finsupp.single (j, a * q ^ l) (1 : ℤ) (k, a * q ^ t) = 0 :=
    fun k t ht => Finsupp.single_eq_of_ne fun h =>
      ht (hinj (mul_left_cancel (congrArg Prod.snd h)))
  have h2 : ∀ (k : I) (t : ℤ), t ≠ 0 → Finsupp.single (i, a) (1 : ℤ) (k, a * q ^ t) = 0 :=
    fun k t ht => Finsupp.single_eq_of_ne fun h => ht (hinj (by simpa using congrArg Prod.snd h))
  rw [isRightNegative_iff]
  constructor
  · rintro ⟨h0, h⟩
    by_contra hl
    have hx : Finsupp.single (i, a) (1 : ℤ) (j, a * q ^ l) = 0 := by
      rcases eq_or_ne l 0 with rfl | hl0
      · refine Finsupp.single_eq_of_ne fun h => h0 ?_
        rw [h, sub_self]
      · exact h2 j l hl0
    have := h (j, a * q ^ l) (by simp [hx]) fun t ht k => by
      rw [mul_assoc, ← zpow_add, Finsupp.sub_apply, h1 k _ (by omega), h2 k _ (by omega), sub_zero]
    simp [hx] at this
  · intro hl
    have hx : Finsupp.single (j, a * q ^ l) (1 : ℤ) (i, a) = 0 := by
      have := h1 i 0 hl.ne'
      rwa [zpow_zero, mul_one] at this
    refine ⟨fun h0 => ?_, fun x hx' hr => ?_⟩
    · have := DFunLike.congr_fun h0 (i, a)
      simp [hx] at this
    · rcases eq_or_ne x (i, a) with rfl | hxi
      · simp [hx]
      · have hxj : x = (j, a * q ^ l) := by
          by_contra hxj
          exact hx' (by simp [Finsupp.single_eq_of_ne hxi, Finsupp.single_eq_of_ne hxj])
        have := hr (-l) (by omega) i
        rw [hxj, zpow_neg, mul_inv_cancel_right, Finsupp.sub_apply, hx] at this
        simp at this

/-- The strings are considered one by one: a variable with a positive exponent on a string of its
own is in the way. -/
theorem not_isRightNegative_sub (hq : ¬ IsOfFinOrder q) {i j : I} {a b : G}
    (h : ∀ l : ℤ, a * q ^ l ≠ b) :
    ¬ IsRightNegative q (Finsupp.single (i, a) 1 - Finsupp.single (j, b) 1) := by
  intro H
  have hb : ∀ (l : ℤ) (k : I), (Finsupp.single (j, b) (1 : ℤ)) (k, a * q ^ l) = 0 := fun l k =>
    Finsupp.single_eq_of_ne fun e => h l (congrArg Prod.snd e)
  have ha := hb 0 i
  rw [zpow_zero, mul_one] at ha
  have h1 := (isRightNegative_iff.1 H).2 (i, a) (by simp [ha]) fun l hl k => by
    rw [Finsupp.sub_apply, hb, sub_zero]
    refine Finsupp.single_eq_of_ne fun e => hl.ne' ?_
    exact injective_zpow_iff_not_isOfFinOrder.2 hq (by simpa using congrArg Prod.snd e)
  simp [ha] at h1

end Group

section Root

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

omit [DecidableEq I] in
/-- The variables of `A_{i,a}` at the neighbours of `i` lie to the left of `Y_{i,a q_i}`. -/
theorem neighbour_lt (hC : C.IsFiniteType) {i j : I} (hj : j ≠ i) {k : ℕ}
    (hk : k < (-C.cartan j i).toNat) :
    (C.d j : ℤ) * (2 * k + 1 - (-C.cartan j i).toNat) < C.d i := by
  have hk' : (k : ℤ) + 1 ≤ -C.cartan j i := by omega
  rw [Int.toNat_of_nonneg (by omega)]
  have h4 := hC.cartan_mul_cartan_lt_four hj
  have hs := C.symm j i
  have hdi : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hdj : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
  have h1 : (C.d j : ℤ) * (2 * k + 1 - -C.cartan j i) ≤ C.d j * (-C.cartan j i - 1) :=
    mul_le_mul_of_nonneg_left (by omega) hdj.le
  refine h1.trans_lt ?_
  rcases le_or_gt (-C.cartan j i) 1 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos hdj.le (by omega)).trans_lt hdi
  · have h2 : -C.cartan i j ≤ 1 := by nlinarith
    nlinarith

/-- The monomials `A_{i,a}⁻¹` are right-negative. -/
theorem isRightNegative_neg_aExponent (hC : C.IsFiniteType) {q : ℂˣ} (hq : ¬ IsOfFinOrder q) (i : I)
    (a : ℂˣ) : IsRightNegative q (-aExponent C q i a) := by
  have hinj := injective_zpow_iff_not_isOfFinOrder.2 hq
  have hd := C.d_pos i
  have hne : ∀ t : ℤ, t < C.d i → a * q ^ t ≠ a * q ^ C.d i := fun t ht h =>
    ht.ne (hinj (by simpa using h))
  have htop : aExponent C q i a (i, a * q ^ C.d i) = 1 := by
    rw [aExponent, _root_.QuantumAffine.rootExponent, Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne, Finsupp.finsetSum_apply,
      Finset.sum_eq_zero]
    · rfl
    · intro j hj
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun k _ => Finsupp.single_eq_of_ne fun h =>
        Finset.ne_of_mem_erase hj (congrArg Prod.fst h).symm
    · intro h
      refine hne (-C.d i) (by omega) ?_
      simpa using (congrArg Prod.snd h).symm
  have hsupp : ∀ x, aExponent C q i a x ≠ 0 →
      x = (i, a * q ^ C.d i) ∨ ∃ t : ℤ, t < C.d i ∧ x.2 = a * q ^ t := fun x hx => by
    by_contra hcon
    push Not at hcon
    refine hx ?_
    have h1 : (Finsupp.single (i, a * (q ^ C.d i)⁻¹) (1 : ℤ)) x = 0 :=
      Finsupp.single_eq_of_ne fun h => hcon.2 (-C.d i) (by omega) (by simp [h])
    have h2 : ∀ j ∈ Finset.univ.erase i, (∑ k ∈ Finset.range (-C.cartan j i).toNat, Finsupp.single
        (j, a * (q ^ C.d j) ^ (2 * (k : ℤ) + 1 - (-C.cartan j i).toNat)) (1 : ℤ)) x = 0 :=
      fun j hj => by
        rw [Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun k hk => Finsupp.single_eq_of_ne fun h => ?_
        refine hcon.2 _ (neighbour_lt hC (Finset.ne_of_mem_erase hj) (Finset.mem_range.1 hk)) ?_
        rw [h, zpow_mul, zpow_natCast]
    rw [aExponent, _root_.QuantumAffine.rootExponent, Finsupp.sub_apply, Finsupp.add_apply, h1,
      Finsupp.single_eq_of_ne hcon.1, Finsupp.finsetSum_apply, Finset.sum_eq_zero h2]
    rfl
  rw [isRightNegative_iff]
  refine ⟨fun h0 => ?_, fun x hx hr => ?_⟩
  · have := DFunLike.congr_fun h0 (i, a * q ^ C.d i)
    simp [htop] at this
  · rcases hsupp x (by simpa using hx) with rfl | ⟨t, ht, hxt⟩
    · simp [htop]
    · have := hr (C.d i - t) (by omega) i
      rw [hxt, mul_assoc, ← zpow_add, add_sub_cancel, Finsupp.neg_apply, zpow_natCast, htop] at this
      omega

end Root

end Published2.QCharacterSanity.RightNegative
