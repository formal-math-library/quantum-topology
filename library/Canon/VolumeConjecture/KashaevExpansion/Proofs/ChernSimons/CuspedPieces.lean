/-
The developed chain of a cycle of cells relative to balls.
-/
import Canon.Lemmas.ExtendedBloch.CuspClass

/-!
# The pieces of a relative chain

The simplices of a chain of the complex relative to balls form a chain of the space.  Projected to
the quotient it is the projection of the relative chain, and for a cycle of cells an invariant
function of two-simplices that vanishes in the balls vanishes on its boundary.

## Main definitions

* `VolumeConjecture.Expansion.relativePart`: the simplices of a relative chain.

## Main results

* `VolumeConjecture.Expansion.push_relativePart`
* `VolumeConjecture.Expansion.map_sbdry_relativePart_eq_zero`
-/

noncomputable section

open Finsupp SingularSubdivision Set CuspChains

namespace VolumeConjecture.Expansion

variable {G H P M : Type*} [Group G] [TopologicalSpace H] [MulAction G H] [MulAction G P]
  [ContinuousConstSMul G H] [TopologicalSpace M] {B : BallSystem G H P}

/-- The simplices of a chain of the complex relative to the balls. -/
def relativePart (B : BallSystem G H P) (k : ℕ) : (B.Simplex k →₀ ℤ) →ₗ[ℤ] SChain H k :=
  linearCombination ℤ (Sum.elim (fun τ => single τ.1 1) fun _ => 0)

omit [ContinuousConstSMul G H] in
/-- The simplices of the part are simplices of the chain. -/
theorem exists_inl_of_mem_relativePart {k : ℕ} {r : B.Simplex k →₀ ℤ} {τ : C(Splx k, H)}
    (hτ : τ ∈ (relativePart B k r).support) :
    ∃ h : ∀ p, ¬ range τ ⊆ B.ball p, Sum.inl ⟨τ, h⟩ ∈ r.support := by
  classical
  rw [relativePart, linearCombination_apply, Finsupp.sum] at hτ
  obtain ⟨s, hs, hτs⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
  rcases s with ⟨σ, hσ⟩ | q
  · obtain rfl : τ = σ := Finset.mem_singleton.1
      (support_single_subset (Finsupp.support_smul hτs))
    exact ⟨hσ, hs⟩
  · simp at hτs

omit [ContinuousConstSMul G H] in
/-- The linear combinations on the part. -/
theorem linearCombination_relativePart {k : ℕ} {A : Type*} [AddCommGroup A]
    (J : C(Splx k, H) → A) (r : B.Simplex k →₀ ℤ) :
    linearCombination ℤ J (relativePart B k r) =
      linearCombination ℤ (Sum.elim (fun τ => J τ.1) fun _ => 0) r := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single s m => rcases s with σ | q <;> simp [relativePart]

omit [ContinuousConstSMul G H] in
/-- The image of the part in the quotient is the projection. -/
theorem push_relativePart (π : C(H, M)) (k : ℕ) (r : B.Simplex k →₀ ℤ) :
    push π k (relativePart B k r) = B.project π k r := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single s m =>
    rcases s with σ | q <;>
      simp [relativePart, BallSystem.project, push_single, smul_single]

omit [ContinuousConstSMul G H] in
/-- Reduction recovers a relative chain of positive degree from its part. -/
theorem reduceChain_relativePart (k : ℕ) (r : B.Simplex (k + 1) →₀ ℤ) :
    B.reduceChain (k + 1) (relativePart B (k + 1) r) = r := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single s m =>
    rcases s with σ | q
    · simp [relativePart, BallSystem.reduceChain, B.reduce_of_forall σ.2, smul_single]
    · exact absurd q.2 (Nat.succ_ne_zero k)

/-- **An invariant function vanishes on the boundary of the part of a cycle**, when it vanishes on
the simplices in the balls. -/
theorem map_sbdry_relativePart_eq_zero {A : Type*} [AddCommGroup A] (J : C(Splx 2, H) → A)
    (hinv : ∀ (g : G) τ, J (g • τ) = J τ)
    (hball : ∀ p (τ : C(Splx 2, H)), range τ ⊆ B.ball p → J τ = 0)
    {ι : Type*} [Fintype ι] (σ : ι → C(Splx 3, B.Hat)) (ε : ι → ℤ)
    (pair : ι × Fin 4 → ι × Fin 4) (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (hglue : ∀ f, ∃ g : G, g • (σ f.1).comp (SingularSubdivision.face 2 f.2) =
      (σ (pair f).1).comp (SingularSubdivision.face 2 (pair f).2)) :
    linearCombination ℤ J
      (sbdry H 2 (relativePart B 3 (B.toRelative 3 (∑ j, single (σ j) (ε j))))) = 0 := by
  classical
  set c := ∑ j, single (σ j) (ε j)
  set L := linearCombination ℤ (Sum.elim (fun τ => J τ.1) fun _ => 0 : B.Simplex 2 → A) with hL
  have hred : ∀ e : SChain H 2, L (B.reduceChain 2 e) = linearCombination ℤ J e := fun e => by
    induction e using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single τ m =>
      rw [BallSystem.reduceChain, linearCombination_single, map_smul, linearCombination_single]
      congr 1
      by_cases h : ∀ p, ¬ range τ ⊆ B.ball p
      · simp [hL, B.reduce_of_forall h]
      · obtain ⟨p, hp⟩ := _root_.not_forall_not.1 h
        rw [B.reduce_succ_of_subset (n := 1) hp, map_zero, hball p τ hp]
  rw [← hred, ← B.boundary_reduceChain, reduceChain_relativePart, B.boundary_toRelative]
  have hLinv : ∀ (g : G) (r : B.Simplex 2 →₀ ℤ), L (mapDomain (g • ·) r) = L r := fun g r => by
    induction r using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [mapDomain_add, map_add, ha, hb]
    | single s m =>
      rw [mapDomain_single]
      rcases s with τ | q
      · simp only [hL, linearCombination_single]
        exact congrArg (m • ·) (hinv g τ.1)
      · exact absurd q.2 (by norm_num)
  have hK : ∀ (g : G) (τ : C(Splx 2, B.Hat)),
      L (B.toRelative 2 (single (g • τ) 1)) = L (B.toRelative 2 (single τ 1)) := fun g τ => by
    rw [← hLinv g (B.toRelative 2 (single τ 1)), ← B.toRelative_smul g, push_single]
    rfl
  simp only [c, map_sum]
  have hsingle : ∀ j, L (B.toRelative 2 (sbdry B.Hat 2 (single (σ j) (ε j)))) =
      ∑ i : Fin 4, (ε j * (-1) ^ (i : ℕ)) •
        L (B.toRelative 2 (single ((σ j).comp (SingularSubdivision.face 2 i)) 1)) := fun j => by
    rw [← smul_single_one, map_smul, map_smul, map_smul, sbdry_single, map_sum, map_sum,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_smul]
  simp only [hsingle]
  rw [← Fintype.sum_prod_type' (f := fun j (i : Fin 4) => (ε j * (-1) ^ (i : ℕ)) •
    L (B.toRelative 2 (single ((σ j).comp (SingularSubdivision.face 2 i)) 1)))]
  refine Finset.sum_involution (fun f _ => pair f) (fun f _ => ?_) (fun f _ hne he => hne ?_)
    (fun _ _ => Finset.mem_univ _) fun f _ => hpair f
  · obtain ⟨g, hg⟩ := hglue f
    rw [hsign f, ← hg, hK, neg_smul, add_neg_cancel]
  · have h := hsign f
    rw [he] at h
    rw [show ε f.1 * (-1) ^ (f.2 : ℕ) = 0 by omega, zero_smul]

end VolumeConjecture.Expansion

end
