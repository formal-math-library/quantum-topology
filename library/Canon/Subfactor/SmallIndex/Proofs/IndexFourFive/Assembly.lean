import Canon.Subfactor.SmallIndex.Proofs.ExistingModels
import Canon.Subfactor.SmallIndex.Proofs.TenOfParts

/-!
# Index between four and five: ten invariants from eight classes

Eight classes of realised irreducible standard λ-lattices of squared modulus in `(4, 5)` that
together cover all but the Temperley–Lieb–Jones ones bound the number of standard invariants by
ten, if two lattices of one of the first six are isomorphic and of three lattices of one of the
last two (the classes of the graphs `3311` and `2221`, each with two invariants) two are.

## Main results

* `SmallIndexSubfactors.exists_isomorphic_of_eight_classes`: classes give the bound.
-/

open scoped ENNReal
open VonNeumannAlgebra (jonesIndex)

universe u

namespace SmallIndexSubfactors

open Subfactor

/-- Among eleven lattices in eight classes, six of isomorphic lattices and two of at most two
standard invariants, two are isomorphic. -/
theorem exists_isomorphic_of_eight_classes
    (C : Fin 8 → ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄],
      LambdaLattice 𝔄 → Prop)
    (hcover : ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      (L : LambdaLattice 𝔄), L.IsStandard → IsRealised.{u} L → L.alg 0 1 = ⊥ →
        4 < L.modulus ^ 2 → L.modulus ^ 2 < 5 →
        ¬ L.toCommutingSquareLattice.IsTemperleyLiebJones → ∃ i, C i 𝔄 L)
    (hsame : ∀ i (𝔄 𝔅 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
      (L : LambdaLattice 𝔄) (L' : LambdaLattice 𝔅), L.IsStandard → L'.IsStandard →
        i.val < 6 → C i 𝔄 L → C i 𝔅 L' → L.Isomorphic L')
    (hthree : ∀ i (𝔄 𝔅 ℭ : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
      [Ring ℭ] [StarRing ℭ] [Algebra ℂ ℭ] [StarModule ℂ ℭ]
      (L₁ : LambdaLattice 𝔄) (L₂ : LambdaLattice 𝔅) (L₃ : LambdaLattice ℭ), L₁.IsStandard →
        L₂.IsStandard → L₃.IsStandard → 6 ≤ i.val → C i 𝔄 L₁ → C i 𝔅 L₂ → C i ℭ L₃ →
        L₁.Isomorphic L₂ ∨ L₁.Isomorphic L₃ ∨ L₂.Isomorphic L₃)
    (𝔄 : Fin 11 → Type) [∀ k, Ring (𝔄 k)] [∀ k, StarRing (𝔄 k)] [∀ k, Algebra ℂ (𝔄 k)]
    [∀ k, StarModule ℂ (𝔄 k)] (L : ∀ k, LambdaLattice (𝔄 k))
    (hL : ∀ k, (L k).IsStandard ∧ IsRealised.{u} (L k) ∧ (L k).alg 0 1 = ⊥ ∧
      4 < (L k).modulus ^ 2 ∧
      (L k).modulus ^ 2 < 5 ∧ ¬ (L k).toCommutingSquareLattice.IsTemperleyLiebJones) :
    ∃ k l, k ≠ l ∧ (L k).Isomorphic (L l) := by
  classical
  choose c hc using fun k =>
    hcover (𝔄 k) (L k) (hL k).1 (hL k).2.1 (hL k).2.2.1 (hL k).2.2.2.1 (hL k).2.2.2.2.1
      (hL k).2.2.2.2.2
  by_cases hpair : ∃ k l, k ≠ l ∧ c k = c l ∧ (c k).val < 6
  · obtain ⟨k, l, hkl, heq, h6⟩ := hpair
    exact ⟨k, l, hkl, hsame (c k) _ _ _ _ (hL k).1 (hL l).1 h6 (hc k) (heq ▸ hc l)⟩
  push Not at hpair
  -- a class holds at most its number of standard invariants, so one of the last two holds three
  obtain ⟨i, hi⟩ : ∃ i : Fin 8, (if i.val < 6 then 1 else 2) <
      (Finset.univ.filter fun k => c k = i).card := by
    by_contra hle
    push Not at hle
    have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
      fun k _ => Finset.mem_univ _
    rw [Finset.card_univ, Fintype.card_fin] at h
    have h10 : ∑ i : Fin 8, (if i.val < 6 then 1 else 2) = 10 := by decide
    exact absurd (h.le.trans ((Finset.sum_le_sum fun i _ => hle i).trans h10.le)) (by decide)
  have h6 : ¬ i.val < 6 := fun h6 => by
    rw [if_pos h6] at hi
    obtain ⟨k, hk, l, hl, hne⟩ := Finset.one_lt_card.1 hi
    rw [Finset.mem_filter] at hk hl
    exact absurd (hk.2.symm ▸ h6) (Nat.not_lt.2 (hpair k l hne (hk.2.trans hl.2.symm)))
  rw [if_neg h6] at hi
  obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := Finset.two_lt_card_iff.1 hi
  have hC : ∀ k ∈ Finset.univ.filter fun k => c k = i, C i (𝔄 k) (L k) := fun k hk =>
    (Finset.mem_filter.1 hk).2 ▸ hc k
  rcases hthree i _ _ _ _ _ _ (hL a).1 (hL b).1 (hL d).1 (Nat.le_of_not_lt h6) (hC a ha) (hC b hb)
    (hC d hd) with h | h | h
  exacts [⟨a, b, hab, h⟩, ⟨a, d, had, h⟩, ⟨b, d, hbd, h⟩]

end SmallIndexSubfactors
