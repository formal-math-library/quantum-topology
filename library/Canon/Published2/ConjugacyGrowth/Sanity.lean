import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Links2.ConjugacyGrowth
import Canon.Published2.ConjugacyGrowth
import Canon.Published2.WordLength.Sanity
import Mathlib.GroupTheory.Finiteness

/-!
# Tests for the growth of conjugacy classes and of loops

Squaring in an infinite cyclic group makes the classes grow like `2 ^ n` and no slower, and so does
`z ↦ z ^ 2` with the loops of the circle. An inner automorphism does not make them grow. The growth
does not depend on the generators. The loops of a path-connected space grow as the conjugacy classes
of its fundamental group under the induced endomorphism.
-/

namespace Published2.ConjugacyGrowthTests

open FundamentalGroup

/-- Squaring in an infinite cyclic group makes the conjugacy classes grow like `2 ^ n` and no
slower. -/
theorem conjugacyGrowthLE_sq_iff {r : ℝ} :
    ConjugacyGrowthLE (powMonoidHom 2 : Multiplicative ℤ →* Multiplicative ℤ) r ↔ 2 ≤ r := by
  have hgen : Subgroup.closure {Multiplicative.ofAdd (1 : ℤ)} = ⊤ :=
    (Subgroup.eq_top_iff' _).2 fun x => Subgroup.mem_closure_singleton.2
      ⟨x.toAdd, by rw [← ofAdd_zsmul, zsmul_one]; rfl⟩
  have hiter (n : ℕ) (k : ℤ) : (powMonoidHom 2 : Multiplicative ℤ →* Multiplicative ℤ)^[n]
      (Multiplicative.ofAdd k) = Multiplicative.ofAdd (2 ^ n * k) := by
    induction n with
    | zero => rw [pow_zero, one_mul]; rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, powMonoidHom_apply, ← ofAdd_nsmul, pow_succ']
      congr 1
      rw [nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]
  constructor
  · intro h
    obtain ⟨C, hC⟩ := h.exists_le hgen (Multiplicative.ofAdd 1)
    have hC' (n : ℕ) : 2 ^ n ≤ C * r ^ n := by
      obtain ⟨m, hm, hm'⟩ := hC n
      refine le_trans ?_ hm'
      obtain ⟨y, hy, hym⟩ := conjugacyLength_le_iff.1 hm
      obtain rfl := isConj_iff_eq.1 hy
      rw [hiter, WordLengthTests.wordLength_int, mul_one, Int.natAbs_pow, Nat.cast_le] at hym
      exact_mod_cast hym
    have h₀ := hC' 0
    have h₁ := hC' 1
    simp only [pow_zero, mul_one, pow_one] at h₀ h₁
    have hr : 0 < r := by
      by_contra hr
      nlinarith
    by_contra hr'
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C ((one_lt_div hr).2 (not_le.1 hr'))
    rw [div_pow, lt_div_iff₀ (pow_pos hr n)] at hn
    exact absurd (hC' n) (not_le.2 hn)
  · intro h
    refine ⟨_, Set.finite_singleton _, hgen, fun g => ⟨g.toAdd.natAbs, fun n =>
      ⟨2 ^ n * g.toAdd.natAbs, conjugacyLength_le_iff.2 ⟨_, .refl _, ?_⟩, ?_⟩⟩⟩
    · have := WordLengthTests.wordLength_int (2 ^ n * g.toAdd)
      rw [← hiter, Int.natAbs_mul, Int.natAbs_pow] at this
      exact this.le
    · rw [Nat.cast_mul, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two h n) (Nat.cast_nonneg _)

/-- The generators do not matter: a bound of the growth holds for one finite generating set exactly
when it holds for any other one. -/
theorem conjugacyGrowthLE_iff {G : Type*} [Group G] {θ : G →* G} {r : ℝ} {S : Set G} (hS : S.Finite)
    (hS' : Subgroup.closure S = ⊤) :
    ConjugacyGrowthLE θ r ↔ ∀ g : G, ∃ C : ℝ, ∀ n : ℕ, ∃ m : ℕ,
      conjugacyLength S (ConjClasses.mk (θ^[n] g)) ≤ m ∧ m ≤ C * r ^ n :=
  ⟨fun h => h.exists_le hS', fun h => ⟨S, hS, hS', h⟩⟩

/-- An inner automorphism of a finitely generated group does not make the conjugacy classes grow. -/
theorem conjugacyGrowthLE_conj {G : Type*} [Group G] [Group.FG G] (h : G) :
    ConjugacyGrowthLE (MulAut.conj h).toMonoidHom 1 := by
  obtain ⟨S, hS, hS'⟩ := Group.fg_iff.1 ‹Group.FG G›
  refine ⟨S, hS', hS, fun g => ?_⟩
  obtain ⟨k, hk⟩ := exists_wordLength_le hS g
  refine ⟨k, fun n => ⟨k, conjugacyLength_le_iff.2 ⟨g, ?_, hk⟩, by rw [one_pow, mul_one]⟩⟩
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (isConj_iff.2 ⟨h, rfl⟩).symm.trans ih

variable {X : Type*} [TopologicalSpace X]

/-- In a path-connected space the free loops grow as the conjugacy classes of the fundamental group
under the endomorphism induced by the map and any path from the image of the base point to the base
point. -/
theorem loopGrowthLE_iff_conjugacyGrowthLE [PathConnectedSpace X] {f : C(X, X)} {r : ℝ} {x : X}
    (p : Path (f x) x) : LoopGrowthLE f r ↔
      ConjugacyGrowthLE ((fundamentalGroupMulEquivOfPath p).toMonoidHom.comp (map f x)) r :=
  loopGrowthLE_iff p

/-- The map `z ↦ z ^ 2` of the circle makes the loops grow like `2 ^ n` and no slower. -/
theorem loopGrowthLE_circle_iff {r : ℝ} :
    LoopGrowthLE ⟨fun z : Circle => z ^ (2 : ℤ), continuous_zpow 2⟩ r ↔ 2 ≤ r := by
  let p := PathConnectedSpace.somePath (Circle.zpowMap 2 1) 1
  let e := Circle.fundamentalGroupEquiv 1
  have he (g) : e (inducedEnd (Circle.zpowMap 2) p g) = powMonoidHom 2 (e g) :=
    (Circle.fundamentalGroupEquiv_mulEquivOfPath p _).trans
      (Circle.fundamentalGroupEquiv_map_zpow 2 1 g)
  refine (loopGrowthLE_iff p).trans (Iff.trans ?_ conjugacyGrowthLE_sq_iff)
  exact ⟨fun h => h.congr e he, fun h => h.congr e.symm fun g => e.injective <| by
    rw [e.apply_symm_apply, he, e.apply_symm_apply]⟩

end Published2.ConjugacyGrowthTests
