import Canon.Other.Proofs.QuantumGroup.RMatrixAction
import Mathlib.LinearAlgebra.Pi

/-!
# The R-matrix on a finite sum of modules

The action of the R-matrix on a finite sum of modules is assembled from its actions on the pairs
of summands.
-/

noncomputable section

open TensorProduct

namespace Canon.LusztigSpecialisation

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] [CharZero k]
  {ζ s : kˣ} {word : List I} {J : Type*} {V : J → Type*} [∀ j, AddCommGroup (V j)]
  [∀ j, Module k (V j)] [∀ j, Module (LusztigSpecialisation D ζ) (V j)]
  [∀ j, IsScalarTower k (LusztigSpecialisation D ζ) (V j)]

omit [Fintype I] in
/-- The weight vectors of a product are the tuples of weight vectors. -/
lemma mem_weightSpace_pi {μ : I → ℤ} {v : ∀ j, V j} :
    v ∈ weightSpace D ζ (∀ j, V j) μ ↔ ∀ j, v j ∈ weightSpace D ζ (V j) μ := by
  simp only [mem_weightSpace, funext_iff, Pi.smul_apply]
  exact ⟨fun h j => ⟨fun i => h.1 i j, fun i t => h.2 i t j⟩,
    fun h => ⟨fun i j => (h j).1 i, fun i t j => (h j).2 i t⟩⟩

omit [Fintype I] in
/-- A finite product of modules of type one is of type one. -/
lemma isTypeOne_pi {J : Type*} [Finite J] {U : J → Type*} [∀ j, AddCommGroup (U j)]
    [∀ j, Module k (U j)] {ζ : kˣ} [∀ j, Module (LusztigSpecialisation D ζ) (U j)]
    [∀ j, IsScalarTower k (LusztigSpecialisation D ζ) (U j)]
    (h : ∀ j, IsTypeOne D ζ (U j)) : IsTypeOne D ζ (∀ j, U j) := by
  classical
  cases nonempty_fintype J
  refine eq_top_iff.2 fun v _ => ?_
  rw [← Finset.univ_sum_single v]
  refine Submodule.sum_mem _ fun j _ => ?_
  refine Submodule.iSup_induction (motive := fun u => Pi.single j u ∈ _) _
    ((h j) ▸ Submodule.mem_top (x := v j)) (fun μ u hu => Submodule.mem_iSup_of_mem μ
      (mem_weightSpace_pi.2 fun i => ?_)) (by simp) fun a b ha hb => by
        rw [Pi.single_add]; exact add_mem ha hb
  rcases eq_or_ne i j with rfl | hij
  · simpa using hu
  · simp [hij]

variable [Fintype J] [DecidableEq J]

/-- The endomorphism of the tensor square of a product made of maps on the pairs of factors. -/
def piRMatrix (R : ∀ i j, V i ⊗[k] V j →ₗ[k] V i ⊗[k] V j) :
    (∀ l, V l) ⊗[k] (∀ l, V l) →ₗ[k] (∀ l, V l) ⊗[k] (∀ l, V l) :=
  ∑ i, ∑ j, TensorProduct.map (LinearMap.single k V i) (LinearMap.single k V j) ∘ₗ R i j ∘ₗ
    TensorProduct.map (LinearMap.proj i) (LinearMap.proj j)

/-- Such a map is the R-matrix action when each of its parts is. -/
lemma isRMatrixAction_piRMatrix {R : ∀ i j, V i ⊗[k] V j →ₗ[k] V i ⊗[k] V j}
    (hs : s ^ D.weightDenominator = ζ) (hword : D.IsLongestWord word)
    (hR : ∀ i j, IsRMatrixAction D ζ s word (V i) (V j) (R i j)) :
    IsRMatrixAction D ζ s word (∀ l, V l) (∀ l, V l) (piRMatrix R) := by
  refine ⟨hs, hword, isTypeOne_pi fun i => (hR i i).2.2.1, isTypeOne_pi fun i => (hR i i).2.2.1,
    fun μ ν v hv w hw => ?_⟩
  have h : ∀ i j, (Function.support fun m => rMatrixTerm D ζ s word (V i) (V j) m μ ν
        (v i) (w j)).Finite ∧
      R i j (v i ⊗ₜ[k] w j) =
        ∑ᶠ m, rMatrixTerm D ζ s word (V i) (V j) m μ ν (v i) (w j) := fun i j => by
    obtain ⟨-, -, -, -, h'⟩ := hR i j
    exact h' μ ν _ (mem_weightSpace_pi.1 hv i) _ (mem_weightSpace_pi.1 hw j)
  have e : ∀ m, rMatrixTerm D ζ s word (∀ l, V l) (∀ l, V l) m μ ν v w =
      ∑ i, ∑ j, TensorProduct.map (LinearMap.single k V i) (LinearMap.single k V j)
        (rMatrixTerm D ζ s word (V i) (V j) m μ ν (v i) (w j)) := fun m => by
    simp only [rMatrixTerm, map_smul, TensorProduct.map_tmul, LinearMap.coe_single,
      ← Finset.smul_sum, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul]
    congr 2 <;> exact (Finset.univ_sum_single _).symm
  have hfin : (Function.support fun m =>
      rMatrixTerm D ζ s word (∀ l, V l) (∀ l, V l) m μ ν v w).Finite := by
    refine (Set.finite_iUnion fun i => Set.finite_iUnion fun j => (h i j).1).subset fun m hm => ?_
    simp only [Set.mem_iUnion, Function.mem_support]
    by_contra hc
    push Not at hc
    exact hm ((e m).trans (by simp [hc]))
  refine ⟨hfin, ?_⟩
  simp only [e]
  rw [finsum_sum_comm]
  · simp only [piRMatrix, LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.proj_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [finsum_sum_comm]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [(h i j).2, map_finsum _ (h i j).1]
    · exact fun j _ => (h i j).1.subset (Function.support_comp_subset (map_zero _) _)
  · intro i _
    refine (Set.finite_iUnion fun j => (h i j).1).subset fun m hm => ?_
    simp only [Set.mem_iUnion, Function.mem_support]
    by_contra hc
    push Not at hc
    exact hm (by simp [hc])

end Canon.LusztigSpecialisation

end
