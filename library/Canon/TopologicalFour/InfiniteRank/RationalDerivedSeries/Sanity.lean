/-
Tests for the rational derived series.
-/
import Canon.TopologicalFour.InfiniteRank.RationalDerivedSeries
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Tests for the rational derived series

* An element lies in the next term exactly when it lies in the one before and a power of it is
  a product of commutators there.
* The terms decrease and contain the derived series, properly for the group of order two.
* The integers, and in two steps the group of the Klein bottle, have trivial terms.
* A map of a term to a torsion-free abelian group kills the next term.
-/

namespace TopologicalFour

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- The description of the source. -/
theorem mem_rationalDerivedSeries_succ_iff {n : ℕ} {x : G} :
    x ∈ rationalDerivedSeries G (n + 1) ↔ x ∈ rationalDerivedSeries G n ∧
      ∃ k : ℕ, 0 < k ∧ x ^ k ∈ ⁅rationalDerivedSeries G n, rationalDerivedSeries G n⁆ := by
  set H := rationalDerivedSeries G n
  have key : ∀ (y : H) (k : ℕ),
      Abelianization.of y ^ k = 1 ↔ (y : G) ^ k ∈ ⁅H, H⁆ := fun y k => by
    rw [← map_pow, ← MonoidHom.mem_ker, Abelianization.ker_of, ← Subgroup.map_subtype_commutator,
      ← Subgroup.coe_pow]
    exact (Subgroup.mem_map_iff_mem H.subtype_injective).symm
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, ?_⟩
    obtain ⟨k, hk, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (hy : IsOfFinOrder _)
    exact ⟨k, hk, (key y k).1 h⟩
  · rintro ⟨hx, k, hk, h⟩
    exact ⟨⟨x, hx⟩, isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, (key ⟨x, hx⟩ k).2 h⟩, rfl⟩

/-- The terms decrease. -/
theorem rationalDerivedSeries_succ_le (n : ℕ) :
    rationalDerivedSeries G (n + 1) ≤ rationalDerivedSeries G n :=
  fun _ hx => (mem_rationalDerivedSeries_succ_iff.1 hx).1

/-- The derived series lies inside. -/
theorem derivedSeries_le_rationalDerivedSeries (n : ℕ) :
    derivedSeries G n ≤ rationalDerivedSeries G n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    refine le_trans (Subgroup.commutator_mono ih ih) fun x hx => ?_
    exact mem_rationalDerivedSeries_succ_iff.2
      ⟨Subgroup.commutator_le_self _ hx, 1, one_pos, by rwa [pow_one]⟩

/-- A map of a term to a torsion-free abelian group kills the next term. -/
theorem map_eq_one_of_mem_rationalDerivedSeries {A : Type*} [CommGroup A] {n : ℕ}
    (hA : ∀ (a : A) (k : ℕ), 0 < k → a ^ k = 1 → a = 1)
    (f : rationalDerivedSeries G n →* A) (x : rationalDerivedSeries G n)
    (hx : (x : G) ∈ rationalDerivedSeries G (n + 1)) : f x = 1 := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain rfl : y = x := Subtype.ext hyx
  obtain ⟨k, hk, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (hy : IsOfFinOrder _)
  exact hA _ k hk (by rw [← Abelianization.lift_apply_of f y, ← map_pow, h, map_one])

/-- In the group of order two every term is the whole group. -/
theorem rationalDerivedSeries_zmod_two (n : ℕ) :
    rationalDerivedSeries (Multiplicative (ZMod 2)) n = ⊤ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine eq_top_iff.2 fun x _ => mem_rationalDerivedSeries_succ_iff.2
      ⟨ih ▸ Subgroup.mem_top x, 2, two_pos, ?_⟩
    have h : x ^ 2 = 1 := (by decide : ∀ y : Multiplicative (ZMod 2), y ^ 2 = 1) x
    rw [h]
    exact one_mem _

/-- So the series differs from the derived series. -/
theorem rationalDerivedSeries_ne_derivedSeries :
    rationalDerivedSeries (Multiplicative (ZMod 2)) 1 ≠
      derivedSeries (Multiplicative (ZMod 2)) 1 := by
  have h : derivedSeries (Multiplicative (ZMod 2)) 1 = ⊥ :=
    eq_bot_iff.2 (Subgroup.commutator_le.2 fun a _ b _ => by
      rw [Subgroup.mem_bot, commutatorElement_def, mul_comm a b]
      group)
  rw [rationalDerivedSeries_zmod_two, h]
  exact top_ne_bot

/-- In a torsion-free group the term after a commutative one is trivial. -/
theorem rationalDerivedSeries_succ_eq_bot
    (hG : ∀ (x : G) (k : ℕ), 0 < k → x ^ k = 1 → x = 1) {n : ℕ}
    (hn : ∀ a ∈ rationalDerivedSeries G n, ∀ b ∈ rationalDerivedSeries G n, a * b = b * a) :
    rationalDerivedSeries G (n + 1) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨-, k, hk, h⟩ := mem_rationalDerivedSeries_succ_iff.1 hx
  have hc : ⁅rationalDerivedSeries G n, rationalDerivedSeries G n⁆ ≤ ⊥ :=
    Subgroup.commutator_le.2 fun a ha b hb => by
      rw [Subgroup.mem_bot, commutatorElement_def, hn a ha b hb]
      group
  exact Subgroup.mem_bot.2 (hG x k hk (Subgroup.mem_bot.1 (hc h)))

/-- The rational derived series of the integers stops after one step. -/
theorem rationalDerivedSeries_int : rationalDerivedSeries (Multiplicative ℤ) 1 = ⊥ := by
  refine rationalDerivedSeries_succ_eq_bot (fun x k hk hx => ?_) fun a _ b _ => mul_comm a b
  have h : (k : ℤ) * x.toAdd = 0 := by simpa using congrArg Multiplicative.toAdd hx
  rcases mul_eq_zero.1 h with h | h
  · omega
  · exact Multiplicative.toAdd.injective (by simpa using h)

/-- The group of the Klein bottle, `ℤ ⋊ ℤ` with `t a t⁻¹ = a⁻¹`: the first term contains `a`,
which is no product of commutators, and the second is trivial. -/
theorem rationalDerivedSeries_klein :
    let φ : Multiplicative ℤ →* MulAut (Multiplicative ℤ) := zpowersHom _ (MulEquiv.inv _)
    SemidirectProduct.inl (Multiplicative.ofAdd 1) ∈
        rationalDerivedSeries (Multiplicative ℤ ⋊[φ] Multiplicative ℤ) 1 ∧
      rationalDerivedSeries (Multiplicative ℤ ⋊[φ] Multiplicative ℤ) 2 = ⊥ := by
  intro φ
  have hz : ∀ (x : Multiplicative ℤ) (k : ℕ), 0 < k → x ^ k = 1 → x = 1 := fun x k hk hx => by
    have h : (k : ℤ) * x.toAdd = 0 := by simpa using congrArg Multiplicative.toAdd hx
    rcases mul_eq_zero.1 h with h | h
    · omega
    · exact Multiplicative.toAdd.injective (by simpa using h)
  set a : Multiplicative ℤ ⋊[φ] Multiplicative ℤ :=
    SemidirectProduct.inl (Multiplicative.ofAdd 1)
  set t : Multiplicative ℤ ⋊[φ] Multiplicative ℤ :=
    SemidirectProduct.inr (Multiplicative.ofAdd 1)
  have ha : a ^ 2 = ⁅a, t⁆ := by
    refine SemidirectProduct.ext ?_ ?_ <;>
      simp [a, t, φ, sq, commutatorElement_def, zpowersHom_apply]
  refine ⟨mem_rationalDerivedSeries_succ_iff.2 ⟨Subgroup.mem_top a, 2, two_pos, ?_⟩, ?_⟩
  · rw [ha]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top t)
  have hright : ∀ x ∈ rationalDerivedSeries (Multiplicative ℤ ⋊[φ] Multiplicative ℤ) 1,
      x.right = 1 := fun x hx =>
    map_eq_one_of_mem_rationalDerivedSeries hz
      (SemidirectProduct.rightHom.comp (rationalDerivedSeries _ 0).subtype)
      ⟨x, Subgroup.mem_top x⟩ hx
  refine rationalDerivedSeries_succ_eq_bot (fun x k hk hx => ?_) fun b hb c hc => ?_
  · have hr : x.right = 1 := hz _ k hk <| by
      have h := congrArg SemidirectProduct.rightHom hx
      rwa [map_pow, map_one] at h
    have hl : x = SemidirectProduct.inl x.left := SemidirectProduct.ext rfl (by simpa using hr)
    rw [hl, ← map_pow, ← map_one SemidirectProduct.inl] at hx
    rw [hl, hz _ k hk (SemidirectProduct.inl_injective hx), map_one]
  · refine SemidirectProduct.ext ?_ ?_ <;> simp [hright b hb, hright c hc, mul_comm]

end TopologicalFour
