import Canon.Published3.FusionRules.Isomorphism
import Canon.Published3.FusionRules.Families
import Canon.FusionRules.SmallRank
import Canon.RingTheory.ZPlusRing
import Mathlib.Data.ZMod.Basic

/-!
# Tests for isomorphisms of fusion rules

For two based rings of finite rank the isomorphisms of their fusion rules are the isomorphisms of
the based rings. For two groups they are the isomorphisms of the groups; so the two groups of order
four have fusion rules that are not isomorphic. The product of two Fibonacci rules has an
automorphism that exchanges the factors, and the Fibonacci rule has none but the identity. The rules
`X² = 1 + n X` are not isomorphic for different `n`.
-/

namespace Published3.FusionRuleIso.Sanity

open Module

section BasedRings

variable {L L' A A' : Type*} [Fintype L] [Fintype L'] [Ring A] [Ring A'] {b : Basis L ℤ A}
  {b' : Basis L' ℤ A'} {N : L → L → L → ℕ} {N' : L' → L' → L' → ℕ}

/-- Property. Let `N` and `N'` be the structure constants of two rings with bases `b` and `b'`.
An isomorphism `e` of the fusion rules extends to a ring isomorphism that sends `b i` to
`b' (e i)`; it is an isomorphism of based rings. -/
theorem exists_isBasedRingIso (hN : ∀ i j, b i * b j = ∑ l, N i j l • b l)
    (hN' : ∀ i j, b' i * b' j = ∑ l, N' i j l • b' l) (e : FusionRuleIso N N') :
    ∃ f : A ≃+* A', (∀ i, f (b i) = b' (e.toEquiv i)) ∧
      IsBasedRingIso (Set.range b) (Set.range b') f := by
  have hf : ∀ i, b.equiv b' e.toEquiv (b i) = b' (e.toEquiv i) := fun i => b.equiv_apply i b' _
  have hb : ∀ i j, b.equiv b' e.toEquiv (b i * b j)
      = b.equiv b' e.toEquiv (b i) * b.equiv b' e.toEquiv (b j) := by
    intro i j
    rw [hf, hf, hN, hN', map_sum, ← e.toEquiv.sum_comp]
    exact Finset.sum_congr rfl fun l _ => by rw [map_nsmul, hf, e.map_coeff]
  have hm : ∀ x y, b.equiv b' e.toEquiv (x * y)
      = b.equiv b' e.toEquiv x * b.equiv b' e.toEquiv y := by
    have h : (LinearMap.mul ℤ A).compr₂ (b.equiv b' e.toEquiv).toLinearMap
        = (LinearMap.mul ℤ A').compl₁₂ (b.equiv b' e.toEquiv).toLinearMap
          (b.equiv b' e.toEquiv).toLinearMap :=
      b.ext fun i => b.ext fun j => hb i j
    exact fun x y => congrArg (fun g => g x y) h
  refine ⟨{ (b.equiv b' e.toEquiv).toAddEquiv with map_mul' := hm }, hf, ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨e.toEquiv i, (hf i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨b (e.toEquiv.symm i), ⟨_, rfl⟩, (hf _).trans (by rw [e.toEquiv.apply_symm_apply])⟩

/-- Property. Conversely, every isomorphism of the based rings comes from exactly one isomorphism
of their fusion rules. -/
theorem existsUnique_of_isBasedRingIso (hN : ∀ i j, b i * b j = ∑ l, N i j l • b l)
    (hN' : ∀ i j, b' i * b' j = ∑ l, N' i j l • b' l) (f : A ≃+* A')
    (hf : IsBasedRingIso (Set.range b) (Set.range b') f) :
    ∃! e : FusionRuleIso N N', ∀ i, f (b i) = b' (e.toEquiv i) := by
  have h1 : ∀ i, ∃ i', b' i' = f (b i) := fun i => by
    have h : f (b i) ∈ Set.range b' := hf ▸ ⟨b i, ⟨i, rfl⟩, rfl⟩
    exact h
  choose g hg using h1
  have hinj : Function.Injective g := fun i j h =>
    b.injective (f.injective (by rw [← hg, ← hg, h]))
  have hsurj : Function.Surjective g := fun i' => by
    have h : b' i' ∈ f '' Set.range b := hf.symm ▸ ⟨i', rfl⟩
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h
    exact ⟨i, b'.injective ((hg i).trans hi)⟩
  have hc : ∀ i j l, N' (g i) (g j) (g l) = N i j l := by
    intro i j l
    have h2 : ∑ l', N' (g i) (g j) l' • b' l' = ∑ l, N i j l • b' (g l) := by
      rw [← hN', hg, hg, ← map_mul, hN, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_nsmul, hg]
    have h3 := congrArg (fun x => b'.repr x (g l)) h2
    simp only [map_sum, map_nsmul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      Basis.repr_self] at h3
    rw [Finset.sum_eq_single (g l), Finset.sum_eq_single l] at h3
    · simpa using h3
    · exact fun j _ hj => by rw [Finsupp.single_eq_of_ne' (hinj.ne hj), smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun j _ hj => by rw [Finsupp.single_eq_of_ne' hj, smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  refine ⟨⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, hc⟩, fun i => (hg i).symm, fun e he => ?_⟩
  obtain ⟨e, hec⟩ := e
  congr 1
  exact Equiv.ext fun i => b'.injective ((he i).symm.trans (hg i).symm)

end BasedRings

/-- Property. A bijection of two groups is an isomorphism of their fusion rules exactly when it is
an isomorphism of groups. -/
theorem group_iff {G H : Type*} [AddGroup G] [AddGroup H] [DecidableEq G] [DecidableEq H]
    (f : G ≃ H) : (∃ e : FusionRuleIso (groupFusionRule G) (groupFusionRule H), e.toEquiv = f) ↔
      ∀ a b, f (a + b) = f a + f b := by
  constructor
  · rintro ⟨e, rfl⟩ a b
    have h := e.map_coeff a b (a + b)
    simp only [groupFusionRule, if_true] at h
    by_contra hne
    rw [if_neg fun h' => hne h'.symm] at h
    exact zero_ne_one h
  · refine fun h => ⟨⟨f, fun a b c => ?_⟩, rfl⟩
    simp only [groupFusionRule, ← h, f.apply_eq_iff_eq]

/-- Non-example. The fusion rules of the two groups of order four, the cyclic group and the product
of two groups of order two, are not isomorphic. -/
theorem isEmpty_groups_of_order_four : IsEmpty (FusionRuleIso (groupFusionRule (ZMod 4))
    (groupFusionRule (ZMod 2 × ZMod 2))) := by
  refine ⟨fun e => ?_⟩
  have h := (group_iff e.toEquiv).1 ⟨e, rfl⟩
  have h2 : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide
  have h1 : e.toEquiv (1 + 1) = e.toEquiv (0 + 0) := by rw [h, h, h2, h2]
  exact absurd (e.toEquiv.injective h1) (by decide)

/-- Non-example. The Fibonacci rule `τ² = 1 + τ` and the rule `s² = 1` of the group of order two are
not isomorphic, though both have two labels. -/
theorem isEmpty_fibonacci_group :
    IsEmpty (FusionRuleIso FusionRules.fibonacci (groupFusionRule (ZMod 2))) := by
  refine ⟨fun e => ?_⟩
  have h := e.map_coeff 1 1 1
  have h2 : ∀ x : ZMod 2, groupFusionRule (ZMod 2) x x x = 1 → x = 0 := by decide
  have h0 := e.map_coeff 0 0 0
  exact absurd (e.toEquiv.injective ((h2 _ h).trans (h2 _ h0).symm)) (by decide)

/-- Example. The two factors of the product of two Fibonacci rules can be exchanged. -/
theorem fibFib_swap : ∃ e : FusionRuleIso FusionRules.fibFib FusionRules.fibFib,
    e.toEquiv 0 = 0 ∧ e.toEquiv 1 = 2 ∧ e.toEquiv 2 = 1 ∧ e.toEquiv 3 = 3 :=
  ⟨⟨Equiv.swap 1 2, by decide⟩, by decide⟩

/-- Value. The Fibonacci rule has no automorphism but the identity. -/
theorem fibonacci_automorphism (e : FusionRuleIso FusionRules.fibonacci FusionRules.fibonacci) :
    e.toEquiv = Equiv.refl _ := by
  have h1 := e.map_coeff 0 0 1
  have h2 : ∀ x y : Fin 2, x ≠ y → FusionRules.fibonacci x x y = FusionRules.fibonacci 0 0 1 →
      x = 0 ∧ y = 1 := by decide
  have h3 := h2 _ _ (e.toEquiv.injective.ne (by decide)) h1
  exact Equiv.ext fun i => by fin_cases i; exacts [h3.1, h3.2]

/-- Non-example. The generalised Yang–Lee rules `X² = 1 + n X` on two labels are isomorphic only for
equal `n`: an isomorphism preserves the multiplicities and not only the labels that occur. -/
theorem yangLee_iff (m n : ℕ) : Nonempty (FusionRuleIso
    (![![![1, 0], ![0, 1]], ![![0, 1], ![1, m]]] : Fin 2 → Fin 2 → Fin 2 → ℕ)
    (![![![1, 0], ![0, 1]], ![![0, 1], ![1, n]]] : Fin 2 → Fin 2 → Fin 2 → ℕ)) ↔ m = n := by
  constructor
  · rintro ⟨e⟩
    have h := e.map_coeff 1 1 1
    have h0 := e.map_coeff 0 0 1
    have h2 : ∀ x y : Fin 2, x ≠ y → x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 := by decide
    obtain ⟨h3, h4⟩ | ⟨h3, h4⟩ := h2 _ _ (e.toEquiv.injective.ne (by decide : (0 : Fin 2) ≠ 1))
    · rw [h4] at h
      exact h.symm
    · rw [h3, h4] at h0
      exact absurd h0 one_ne_zero
  · rintro rfl
    exact ⟨⟨Equiv.refl _, fun _ _ _ => rfl⟩⟩

end Published3.FusionRuleIso.Sanity
