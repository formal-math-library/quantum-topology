/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.SimpleTruncation
import Canon.QuantumGroup.HernandezLeclerc.Proofs.ExpansionMonomials

/-!
# The simple classes of `C_1` are the cluster monomials

The truncation of a simple module is a frozen monomial times the expansion of its exponents, and
these products are the cluster monomials.

## Main statements

* `QuantumGroup.QuantumAffine.image_clusterMonomials_eq_simple`.
-/

noncomputable section

open Finset

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine Cluster

variable {n : ℕ} {C : CartanDatum (Fin n)} {q : ℂˣ} {I₀ : Finset (Fin n)}

open SkewSymmetrizableSeed

/-- **The simple classes are the images of the cluster monomials.** -/
theorem image_clusterMonomials_eq_simple (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable)
    (hd : C.IsSymmetric) (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (hq : ¬ IsOfFinOrder q) :
    let S := ((indeterminates (n := n)), (-hernandezLeclercMatrix C.cartan I₀))
    let mem := IsInCategoryC C q (bipartiteHeight I₀) 1
    ∀ Φ : clusterSubring S →+ RepGroup C q, IsClassRingIso C q mem Φ →
      (∀ i, (∃ V : TypeOneModule C q,
          IsKirillovReshetikhin C q V i 1 (q ^ (2 - bipartiteHeight I₀ i)) ∧
          ∃ a : clusterSubring S, (a : DoubledField n) = indeterminates (Fin.castAdd n i) ∧
            Φ a = RepGroup.of C q V) ∧
        ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i) ∧
          ∃ a : clusterSubring S, (a : DoubledField n) = indeterminates (Fin.natAdd n i) ∧
            Φ a = RepGroup.of C q V) →
      Φ '' {a | (a : DoubledField n) ∈ clusterMonomials S} =
        RepGroup.of C q '' {V | mem V ∧ IsSimpleModule (QuantumAffine C q) V} := by
  classical
  intro S mem Φ hΦ hval
  obtain ⟨φ, hφ, -⟩ := exists_injective_addMonoidHom_qCharacter C q hfin hq
  have hid := truncation_comp_eq_coe hfin hsimple hd hI₀ hq hΦ hval hφ
  have hcm := clusterMonomials_hernandezLeclercMatrix (isExpansionRule_bipartiteRank hd hI₀)
    (cartan_comm_of_isSymmetric hd) hI₀ (isDefiniteBlock_bipartiteAdjacency hfin hd)
  have hinjz : Function.Injective fun e : ℤ => q ^ e :=
    injective_zpow_iff_not_isOfFinOrder.mpr hq
  have hne : ∀ e e' : ℤ, q ^ e = q ^ e' ↔ e = e' := fun e e' => hinjz.eq_iff
  have hmono : ∀ {V : TypeOneModule C q} {a : clusterSubring S},
      Φ a = RepGroup.of C q V → (a : DoubledField n) = truncation C q I₀ (qCharacter C q V) :=
    fun h => by rw [← hid, h, hφ]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨γ, f, hγf, haz⟩ := hcm.le ha
    let A : Fin n → ℕ := fun k =>
      if k ∈ I₀ then f k else ((f k : ℤ) - γ (mutableEquiv n k)).toNat
    let B : Fin n → ℕ := fun k =>
      if k ∈ I₀ then ((f k : ℤ) - γ (mutableEquiv n k)).toNat else f k
    let m : Fin n × ℂˣ →₀ ℤ := ∑ k, (Finsupp.single (k, q ^ bipartiteHeight I₀ k) (A k : ℤ) +
      Finsupp.single (k, q ^ (bipartiteHeight I₀ k + 2)) (B k : ℤ))
    have hm : ∀ x, m x ≠ 0 → x ∈ categoryVariables q (bipartiteHeight I₀) 1 := by
      intro x hx
      rw [Finsupp.finsetSum_apply] at hx
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      rw [Finsupp.add_apply] at hk
      rcases (show x = (k, q ^ bipartiteHeight I₀ k) ∨
          x = (k, q ^ (bipartiteHeight I₀ k + 2)) from by
        by_contra h
        simp only [not_or] at h
        exact hk (by simp [Finsupp.single_eq_of_ne h.1, Finsupp.single_eq_of_ne h.2])) with
        rfl | rfl
      · exact ⟨0, Nat.zero_le 1, by simp⟩
      · exact ⟨1, le_rfl, by simp [add_comm]⟩
    have hA : ∀ k, m (k, q ^ bipartiteHeight I₀ k) = A k := by
      intro k
      simp only [m, Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply,
        Prod.mk.injEq]
      rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp)]
      simp [hne]
    have hB : ∀ k, m (k, q ^ (bipartiteHeight I₀ k + 2)) = B k := by
      intro k
      simp only [m, Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply,
        Prod.mk.injEq]
      rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp)]
      simp [hne]
    have hdom : IsDominant m := fun x => by
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_nonneg fun k _ => ?_
      rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      positivity
    obtain ⟨V, hV, htop⟩ := exists_typeOne_hasTopMonomial hfin hq hdom
    have hmemV : mem V := (isInCategoryC_iff_of_hasTopMonomial hfin hd hI₀ hq hdom htop).2 hm
    obtain ⟨b, hb⟩ : RepGroup.of C q V ∈ Φ.range :=
      hΦ.2.1.ge (AddSubgroup.subset_closure ⟨V, hmemV, rfl⟩)
    have hab : b = a := by
      refine Subtype.ext ((hmono hb).trans ?_)
      rw [truncation_qCharacter_simple hfin hd hI₀ hq V htop hm A B hA hB, haz]
      refine congrArg₂ (· * ·) ?_
        (congrArg (fun γ => blockExpansion (bipartiteRank C I₀) univ γ (bipartiteSign I₀) S) ?_)
      · refine Finset.prod_congr rfl fun k _ => ?_
        by_cases hk : k ∈ I₀ <;> simp [A, B, hk]
      · funext l
        have hl := hγf (mutableVertex l)
        have hl' : mutableEquiv n (mutableVertex l) = l := (mutableEquiv n).apply_symm_apply l
        simp only [A, B, hl'] at hl ⊢
        split_ifs <;> omega
    exact ⟨V, ⟨hmemV, hV⟩, by rw [← hb, hab]⟩
  · rintro _ ⟨V, ⟨hmemV, hV⟩, rfl⟩
    have : IsSimpleModule (QuantumAffine C q) V := hV
    obtain ⟨b, hb⟩ : RepGroup.of C q V ∈ Φ.range :=
      hΦ.2.1.ge (AddSubgroup.subset_closure ⟨V, hmemV, rfl⟩)
    refine ⟨b, ?_, hb⟩
    obtain ⟨m, -, hdom, -, -, -, htop⟩ := exists_highest_hasTopMonomial hfin hq V
    have hsupp := (isInCategoryC_iff_of_hasTopMonomial hfin hd hI₀ hq hdom htop).1 hmemV
    show (b : DoubledField n) ∈ clusterMonomials S
    rw [hmono hb, truncation_qCharacter_simple hfin hd hI₀ hq V htop hsupp
      (fun k => (m (k, q ^ bipartiteHeight I₀ k)).toNat)
      (fun k => (m (k, q ^ (bipartiteHeight I₀ k + 2))).toNat)
      (fun k => (Int.toNat_of_nonneg (hdom _)).symm) (fun k => (Int.toNat_of_nonneg (hdom _)).symm)]
    refine hcm.ge ⟨_, _, fun k => ?_, rfl⟩
    have h1 := hdom (k, q ^ bipartiteHeight I₀ k)
    have h2 := hdom (k, q ^ (bipartiteHeight I₀ k + 2))
    simp only [mutableVertex_mutableEquiv, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
    split_ifs <;> omega

end QuantumGroup.QuantumAffine
