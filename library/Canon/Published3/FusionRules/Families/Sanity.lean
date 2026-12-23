import Canon.Published3.FusionRules.Families
import Canon.Published3.FusionRules.Isomorphism
import Canon.CategoryTheory.Monoidal.Fusion.RankFive
import Canon.FusionRules.SmallRank
import Canon.RingTheory.Sl2VerlindeRing
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the fusion rules of groups and of the integer spins of `SU(2)`

The fusion rules of a group are the structure constants of its group ring, also when the group is
not commutative. The integer spins at the levels `3`, `5`, `7` and `9` have the rules printed for
these levels. At every odd level they span a subring of the Verlinde ring, and the rules of `SU(2)`
are the product of theirs with the rules of the group of order two.
-/

namespace Published3.FusionRules.Sanity

open Module

section Group

/-- Property. The fusion rules of a finite group are the structure constants of its group ring in
the basis of the group elements. -/
theorem single_mul_single {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] (a b : G) :
    (AddMonoidAlgebra.single a 1 * AddMonoidAlgebra.single b 1 : AddMonoidAlgebra ℤ G)
      = ∑ c, groupFusionRule G a b c • AddMonoidAlgebra.single c 1 := by
  rw [AddMonoidAlgebra.single_mul_single, one_mul, Finset.sum_eq_single (a + b)]
  · rw [groupFusionRule, if_pos rfl, one_smul]
  · exact fun c _ hc => by rw [groupFusionRule, if_neg (Ne.symm hc), zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Example. In the rules of the symmetric group on three letters the transpositions of the letters
`0, 1` and `1, 2` have the product that sends `0` to `1` and `1` to `2`; in the other order they
have another one. -/
theorem symmetric_group : groupFusionRule (Additive (Equiv.Perm (Fin 3)))
      (.ofMul (Equiv.swap 0 1)) (.ofMul (Equiv.swap 1 2)) (.ofMul (finRotate 3)) = 1 ∧
    groupFusionRule (Additive (Equiv.Perm (Fin 3)))
      (.ofMul (Equiv.swap 1 2)) (.ofMul (Equiv.swap 0 1)) (.ofMul (finRotate 3)) = 0 := by
  decide

/-- Value. The rules of the cyclic group of order five are those of `SU(5)` at level one. -/
theorem cyclic_five : ∀ i j l : ZMod 5,
    groupFusionRule (ZMod 5) i j l = FusionTable.cyclicFive i l j := by
  decide

end Group

section IntegerSpin

/-- Value. The spin `l` occurs in the product of the spins `i` and `j` at level `2 m + 1` when
`|i - j| ≤ l ≤ i + j` and `i + j + l ≤ 2 m + 1`, and then once. -/
theorem integerSpin_eq (m : ℕ) (i j l : Fin (m + 1)) : integerSpinFusionRule m i j l =
    if (i : ℕ) ≤ j + l ∧ (j : ℕ) ≤ i + l ∧ (l : ℕ) ≤ i + j ∧ (i : ℕ) + j + l ≤ 2 * m + 1
      then 1 else 0 := by
  unfold integerSpinFusionRule AffineSl2.fusionCoeff
  congr 1
  simp only [eq_iff_iff]
  omega

/-- Example. At level three there are the Fibonacci rules. -/
theorem level_three : integerSpinFusionRule 1 = FusionRules.fibonacci := by
  decide

/-- Example. At level five the labels `α` and `β` of the printed rules are the spins `2` and `1`. -/
theorem level_five : ∃ e : FusionRuleIso (integerSpinFusionRule 2) FusionRules.a15Half,
    e.toEquiv 0 = 0 ∧ e.toEquiv 2 = 1 ∧ e.toEquiv 1 = 2 :=
  ⟨⟨Equiv.swap 1 2, by decide⟩, by decide⟩

/-- Example. At level seven the labels `α`, `ω` and `ρ` of the printed rules are the spins `3`, `1`
and `2`. -/
theorem level_seven : ∃ e : FusionRuleIso (integerSpinFusionRule 3) FusionRules.a17Half,
    e.toEquiv 0 = 0 ∧ e.toEquiv 3 = 1 ∧ e.toEquiv 1 = 2 ∧ e.toEquiv 2 = 3 :=
  ⟨⟨⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩, by decide⟩, by decide⟩

/-- Example. At level nine there are the rules of the fusion table of `SU(2)₉/ℤ₂`. -/
theorem level_nine : ∀ i j l : Fin 5,
    integerSpinFusionRule 4 i j l = FusionTable.su2NineEven i l j := by
  decide

/-- Property. In the Verlinde ring of level `2 m + 1` the basis elements with even index multiply by
the rules of the integer spins, so they span a subring. -/
theorem verlinde_even {m : ℕ} {A : Type*} [Ring A] {V : Basis (Fin (2 * m + 1 + 1)) ℤ A}
    {dual : Fin (2 * m + 1 + 1) → Fin (2 * m + 1 + 1)} (h : IsSl2VerlindeRing (2 * m + 1) V dual)
    (i j : Fin (m + 1)) :
    V ⟨2 * i, by omega⟩ * V ⟨2 * j, by omega⟩
      = ∑ l : Fin (m + 1), integerSpinFusionRule m i j l • V ⟨2 * l, by omega⟩ := by
  simp only [h.2.2, integerSpin_eq, ite_smul, one_smul, zero_smul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun l hl => ⟨i + j - l, ?_⟩) (fun l _ => i + j - l) ?_ ?_ ?_ ?_ ?_
  · rw [Finset.mem_Icc] at hl
    omega
  · intro l hl
    rw [Finset.mem_Icc] at hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    rw [Finset.mem_Icc]
    omega
  · intro l hl
    rw [Finset.mem_Icc] at hl
    simp only
    omega
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    ext
    simp only
    omega
  · intro l hl
    rw [Finset.mem_Icc] at hl
    rw [dif_pos (by omega)]
    congr 2
    simp only
    omega

/-- Property. The rules of `SU(2)` at the level `2 m + 1` are the product of those of the integer
spins with the rules of the group of order two, the rules of the semion. -/
theorem exists_iso_prod (m : ℕ) : ∃ e : FusionRuleIso
    (fun a b c : Fin (2 * m + 2) => AffineSl2.fusionCoeff (2 * m + 1) a b c)
    (fun a b c : Fin (m + 1) × ZMod 2 =>
      integerSpinFusionRule m a.1 b.1 c.1 * groupFusionRule (ZMod 2) a.2 b.2 c.2),
    ∀ i : Fin (m + 1), e.toEquiv ⟨2 * i, by omega⟩ = (i, 0) := by
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  let f : Fin (2 * m + 2) → Fin (m + 1) × ZMod 2 := fun a =>
    if h : (a : ℕ) % 2 = 0 then (⟨a / 2, by omega⟩, 0) else (⟨(2 * m + 1 - a) / 2, by omega⟩, 1)
  let g : Fin (m + 1) × ZMod 2 → Fin (2 * m + 2) := fun x =>
    if x.2 = 0 then ⟨2 * x.1, by omega⟩ else ⟨2 * m + 1 - 2 * x.1, by omega⟩
  have hfg : ∀ x, f (g x) = x := by
    rintro ⟨i, x⟩
    obtain rfl | rfl := hz x
    · simp [f, g]
    · have h1 : ¬ (2 * m + 1 - 2 * (i : ℕ)) % 2 = 0 := by omega
      have h2 : (2 * m + 1 - (2 * m + 1 - 2 * (i : ℕ))) / 2 = i := by omega
      simp [f, g, h1, h2]
  have hgf : ∀ a, g (f a) = a := by
    intro a
    by_cases h : (a : ℕ) % 2 = 0
    · simp only [f, g, dif_pos h, if_true]
      ext
      simp only
      omega
    · simp only [f, g, dif_neg h, one_ne_zero, if_false]
      ext
      simp only
      omega
  refine ⟨⟨⟨f, g, hgf, hfg⟩, fun a b c => ?_⟩, fun i => ?_⟩
  · have h1 : ∀ x y z : ZMod 2, groupFusionRule (ZMod 2) x y z = if x + y = z then 1 else 0 :=
      fun _ _ _ => rfl
    simp only [Equiv.coe_fn_mk, h1, integerSpin_eq, AffineSl2.fusionCoeff, f]
    by_cases ha : (a : ℕ) % 2 = 0 <;> by_cases hb : (b : ℕ) % 2 = 0 <;>
      by_cases hc : (c : ℕ) % 2 = 0 <;>
      simp only [dif_pos, dif_neg, ha, hb, hc, not_false_eq_true, add_zero, zero_add, h2, if_true,
        mul_one, one_ne_zero, zero_ne_one, if_false, mul_zero]
    all_goals first
      | rw [if_neg (by omega)]
      | (congr 1; simp only [eq_iff_iff]; omega)
  · simp [f]

end IntegerSpin

end Published3.FusionRules.Sanity
