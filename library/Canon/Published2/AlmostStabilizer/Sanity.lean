/-
Tests for `Canon.Published2.AlmostStabilizer`: the almost stabiliser of a subset.
-/
import Canon.Published2.AlmostStabilizer
import Mathlib.Algebra.Group.Action.Opposite
import Mathlib.Algebra.Group.Action.TypeTags
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic

/-!
# Tests for the almost stabiliser

* It contains the stabiliser, it is everything for a finite set, and it does not change when the set
  is replaced by its complement or by an almost equal set.
* For the action of a group on itself from the right it consists of the elements `s` for which a
  subset `S` and its translate `S * s` are almost equal.
* All translations almost stabilise a half-line of the integers, though none but the identity
  stabilises it; the even integers are almost stabilised by the even translations only.
-/

namespace Published2.AlmostStabilizer.Sanity

open Set
open scoped Pointwise symmDiff

variable {G X : Type*} [Group G] [MulAction G X]

/-- The stabiliser of a set is contained in the almost stabiliser. -/
theorem stabilizer_le (S : Set X) : MulAction.stabilizer G S ≤ almostStabilizer G S := fun g hg => by
  have hg : g • S = S := hg
  change ((g • S) ∆ S).Finite
  simp [hg]

/-- Every element almost stabilises a finite set. -/
theorem almostStabilizer_of_finite {S : Set X} (hS : S.Finite) : almostStabilizer G S = ⊤ :=
  top_unique fun g _ => ((hS.image (g • ·)).union hS).subset symmDiff_le_sup

/-- A set and its complement have the same almost stabiliser. -/
theorem almostStabilizer_compl (S : Set X) : almostStabilizer G Sᶜ = almostStabilizer G S := by
  ext g
  change ((g • Sᶜ) ∆ Sᶜ).Finite ↔ ((g • S) ∆ S).Finite
  rw [smul_set_compl, compl_symmDiff_compl]

/-- Almost equal sets have the same almost stabiliser. -/
theorem almostStabilizer_congr {S T : Set X} (h : (S ∆ T).Finite) :
    almostStabilizer G S = almostStabilizer G T := by
  have key : ∀ S T : Set X, (S ∆ T).Finite → almostStabilizer G S ≤ almostStabilizer G T :=
    fun S T h g (hg : ((g • S) ∆ S).Finite) => by
      have h₁ : ((g • T) ∆ (g • S)).Finite := by
        rw [← smul_set_symmDiff, symmDiff_comm]
        exact h.image _
      exact (h₁.union (hg.union h)).subset
        ((symmDiff_triangle _ (g • S) _).trans (sup_le_sup_left (symmDiff_triangle _ S _) _))
  exact (key S T h).antisymm (key T S (by rwa [symmDiff_comm]))

/-- For the action of a group on itself from the right, `s` belongs to the almost stabiliser of `S`
exactly if `S` and its right translate by `s` differ by finitely many elements. -/
theorem op_mem_almostStabilizer_iff (S : Set G) (s : G) :
    MulOpposite.op s ∈ almostStabilizer Gᵐᵒᵖ S ↔ (((fun x => x * s) '' S) ∆ S).Finite :=
  Iff.rfl

/-- Every translation of the integers almost stabilises a half-line. -/
theorem almostStabilizer_Iic (n : ℤ) : almostStabilizer (Multiplicative ℤ) (Iic n) = ⊤ := by
  refine top_unique fun g _ => (finite_Icc (n - |g.toAdd|) (n + |g.toAdd|)).subset ?_
  have h : g • Iic n = Iic (g.toAdd + n) := by
    ext m
    rw [mem_smul_set_iff_inv_smul_mem]
    change -g.toAdd + m ≤ n ↔ m ≤ g.toAdd + n
    omega
  rw [h]
  have h₁ := le_abs_self g.toAdd
  have h₂ := neg_abs_le g.toAdd
  rintro m (⟨k, l⟩ | ⟨k, l⟩) <;> simp only [mem_Iic, mem_Icc] at * <;> omega

/-- A translation of the integers almost stabilises the set of the even integers exactly if it is a
translation by an even integer. -/
theorem mem_almostStabilizer_even_iff (n : ℤ) :
    Multiplicative.ofAdd n ∈ almostStabilizer (Multiplicative ℤ) {m : ℤ | Even m} ↔ Even n := by
  have h : Multiplicative.ofAdd n • {m : ℤ | Even m} = {m | Even (m - n)} := by
    ext m
    rw [mem_smul_set_iff_inv_smul_mem]
    change Even (-n + m) ↔ Even (m - n)
    rw [neg_add_eq_sub]
  change ((Multiplicative.ofAdd n • {m : ℤ | Even m}) ∆ {m : ℤ | Even m}).Finite ↔ _
  rw [h]
  constructor
  · intro hf
    by_contra hn
    refine infinite_univ (α := ℤ) (hf.subset fun m _ => ?_)
    by_cases hm : Even m
    · exact Or.inr ⟨hm, fun k => hn (by simpa using hm.sub k)⟩
    · exact Or.inl ⟨(Int.not_even_iff_odd.1 hm).sub_odd (Int.not_even_iff_odd.1 hn), hm⟩
  · intro hn
    have : {m : ℤ | Even (m - n)} = {m : ℤ | Even m} := by
      ext m
      simp [Int.even_sub, hn]
    simp [this]

end Published2.AlmostStabilizer.Sanity
