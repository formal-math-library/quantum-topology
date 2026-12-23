import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Adjacent
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Freezing a mutable index

Freezing a mutable index `i` of a seed makes the upper cluster algebra larger, and every element
of the cluster algebra of the frozen seed is an element of the original cluster algebra divided by
a power of the variable at `i`.
-/

namespace Canon.QuantumSeed

open Set Submodule

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]

/-- The seed with the mutable index `i` frozen: the column of `i` is deleted. -/
def freeze (S : QuantumSeed v F ex) (i : ex) : QuantumSeed v F (ex.erase (i : ι)) where
  B j l := S.B j ⟨l, Finset.mem_of_mem_erase l.2⟩
  Λ := S.Λ
  M := S.M
  B_skew _ _ := S.B_skew ⟨_, _⟩ ⟨_, _⟩
  Λ_skew := S.Λ_skew
  compatible := by
    obtain ⟨d, hd, h⟩ := S.compatible
    exact ⟨d, hd, fun j l => h j ⟨l, Finset.mem_of_mem_erase l.2⟩⟩
  M_mul := S.M_mul
  linearIndependent_M := S.linearIndependent_M
  exists_fraction := S.exists_fraction

/-- Freezing commutes with mutation at the other indices. -/
lemma isMutationAt_freeze (S : QuantumSeed v F ex) (i : ex) (l : ↥(ex.erase (i : ι))) :
    IsMutationAt l (S.freeze i)
      ((S.mutate ⟨l, Finset.mem_of_mem_erase l.2⟩).freeze i) := by
  have h := S.isMutationAt_mutate ⟨l, Finset.mem_of_mem_erase l.2⟩
  refine ⟨?_, h.eq_of_apply_eq_zero, h.clusterRelation, h.compatibilityMatrix_eq_of_ne,
    h.compatibilityMatrix_eq⟩
  ext j m
  change mutateExchangeMatrix S.B _ j _ = mutateExchangeMatrix _ l j m
  simp only [mutateExchangeMatrix, freeze, Subtype.ext_iff]

/-- Every seed equivalent to a frozen seed is, up to reordering, the freezing of a seed equivalent
to the original one with the same variable at the frozen index. -/
lemma exists_isReindexing_of_equivalent_freeze (S : QuantumSeed v F ex) (i : ex)
    {U : QuantumSeed v F (ex.erase (i : ι))} (h : MutationEquivalent (S.freeze i) U) :
    ∃ V : QuantumSeed v F ex, MutationEquivalent S V ∧
      V.M (Pi.single (i : ι) 1) = S.M (Pi.single (i : ι) 1) ∧
      ∃ σ, IsReindexing σ (V.freeze i) U := by
  induction mutationEquivalent_iff_reflTransGen.1 h with
  | refl => exact ⟨S, .refl S, rfl, _, IsReindexing.refl _⟩
  | @tail b c hb hstep ih =>
    obtain ⟨V, hV, hVi, σ, hσ⟩ := ih (mutationEquivalent_iff_reflTransGen.2 hb)
    rcases hstep with ⟨l, hl⟩ | ⟨π, hπ⟩
    · set l₀ : ↥(ex.erase (i : ι)) := ⟨σ.symm l, (hσ.symm.mem_iff l).2 l.2⟩
      refine ⟨V.mutate ⟨l₀, Finset.mem_of_mem_erase l₀.2⟩,
        hV.trans _ _ _ (.rel _ _ (.inl ⟨_, V.isMutationAt_mutate _⟩)), ?_, σ, ?_⟩
      · rw [← hVi]
        exact (V.isMutationAt_mutate _).eq_of_apply_eq_zero _
          (Pi.single_eq_of_ne (Finset.ne_of_mem_erase l₀.2) 1)
      · have e := (existsUnique_isMutationAt (V.freeze i) l₀).unique
          (hl.reindex hσ.symm) (V.isMutationAt_freeze i l₀)
        rw [← e]
        exact (isReindexing_reindex c σ.symm hσ.symm.mem_iff).symm
    · exact ⟨V, hV, hVi, _, hσ.trans hπ⟩

/-- Freezing enlarges the upper cluster algebra. -/
theorem quantumUpperClusterAlgebra_le_freeze (S : QuantumSeed v F ex) (i : ex) :
    S.quantumUpperClusterAlgebra ≤ (S.freeze i).quantumUpperClusterAlgebra := by
  refine le_iInf₂ fun U hU => ?_
  obtain ⟨V, hV, -, σ, hσ⟩ := S.exists_isReindexing_of_equivalent_freeze i hU
  rw [quantumUpperClusterAlgebra_eq_of_equivalent hV]
  refine V.quantumUpperClusterAlgebra_le_laurentTorus.trans fun x hx => ?_
  refine span_mono ?_ hx
  rintro _ ⟨α, rfl⟩
  exact ⟨_, hσ.frame_eq α⟩

/-- Every element of the cluster algebra of a frozen seed becomes an element of the original
cluster algebra after multiplication with a power of the variable at the frozen index. -/
theorem exists_pow_mul_mem_of_mem_freeze (S : QuantumSeed v F ex) (i : ex) {z : F}
    (hz : z ∈ (S.freeze i).quantumClusterAlgebra) :
    ∃ N : ℕ, S.M (Pi.single (i : ι) 1) ^ N * z ∈ S.quantumClusterAlgebra := by
  set x := S.M (Pi.single (i : ι) 1)
  have hxA : x ∈ S.quantumClusterAlgebra :=
    S.M_mem_quantumClusterAlgebra _ fun l _ => by by_cases h : l = i <;> simp [h]
  rw [quantumClusterAlgebra, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hz
  induction hz using span_induction with
  | mem z hz =>
    refine And.left (?_ : (∃ N : ℕ, x ^ N * z ∈ S.quantumClusterAlgebra) ∧
      ∃ c : k, x * z = c • (z * x))
    induction hz using Submonoid.closure_induction with
    | mem z hz =>
      obtain ⟨U, α, hU, hα, rfl⟩ := hz
      obtain ⟨V, hV, hVi, σ, hσ⟩ := S.exists_isReindexing_of_equivalent_freeze i hU
      rw [reindex_apply_frame hσ α]
      change (∃ N : ℕ, x ^ N * V.M (α ∘ σ) ∈ _) ∧ ∃ c : k, x * V.M (α ∘ σ) = c • (V.M (α ∘ σ) * x)
      rw [show x = V.M (Pi.single (i : ι) 1) from hVi.symm]
      refine ⟨⟨(-α (σ i)).toNat, ?_⟩, _, V.M_mul_comm _ _⟩
      rw [quantumClusterAlgebra_eq_of_equivalent hV, ← zpow_natCast, ← M_zsmul, M_mul_M]
      refine Subalgebra.smul_mem _ (V.M_mem_quantumClusterAlgebra _ fun l hl => ?_) _
      rcases eq_or_ne l (i : ι) with rfl | hli
      · simp; omega
      · simpa [Pi.single_eq_of_ne hli] using
          hα _ ((hσ.mem_iff l).2 (Finset.mem_erase.2 ⟨hli, hl⟩))
    | one => exact ⟨⟨0, by simp [one_mem]⟩, 1, by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨⟨N, hN⟩, c, hc⟩ := ha
      obtain ⟨⟨M, hM⟩, d, hd⟩ := hb
      have hp : ∀ m : ℕ, x ^ m * a = c ^ m • (a * x ^ m) := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, hc, smul_mul_assoc, smul_smul,
            mul_assoc, pow_succ c]
      refine ⟨⟨N + M, ?_⟩, c * d, ?_⟩
      · rw [pow_add, mul_assoc, ← mul_assoc (x ^ M), hp, smul_mul_assoc, mul_assoc a,
          mul_smul_comm, ← mul_assoc]
        exact Subalgebra.smul_mem _ (mul_mem hN hM) _
      · rw [← mul_assoc, hc, smul_mul_assoc, mul_assoc, hd, mul_smul_comm, smul_smul, mul_assoc]
  | zero => exact ⟨0, by simp [zero_mem]⟩
  | add a b _ _ ha hb =>
    obtain ⟨N, hN⟩ := ha
    obtain ⟨M, hM⟩ := hb
    refine ⟨N + M, ?_⟩
    rw [mul_add]
    refine add_mem ?_ ?_
    · rw [add_comm, pow_add, mul_assoc]
      exact mul_mem (pow_mem hxA M) hN
    · rw [pow_add, mul_assoc]
      exact mul_mem (pow_mem hxA N) hM
  | smul c a _ ha =>
    obtain ⟨N, hN⟩ := ha
    exact ⟨N, by rw [mul_smul_comm]; exact Subalgebra.smul_mem _ hN c⟩

end Canon.QuantumSeed
