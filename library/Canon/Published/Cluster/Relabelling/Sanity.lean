/-
Tests for the relabelling of quantum seeds.
-/
import Canon.Cluster.QuantumSeed.Sanity
import Canon.Lemmas.Cluster.Reordering
import Canon.Published.Cluster.Relabelling

/-!
# Tests for the relabelling of quantum seeds

* The variable and the entries of the matrices at the new names `σ i` are the old ones at `i`.
* The relabelled seed is the only reordering of the given one by `σ` with the relabelled
  compatibility matrix.
* Relabellings compose: the permutations that preserve the exchangeable indices act on the seeds.
* A relabelling carries the mutation at `i` to the mutation at `σ i`, and does not change the
  quantum cluster algebra.
* Exchanging the two indices of the seed of type `A₂` changes the sign of its exchange matrix, so it
  gives another seed; a cyclic permutation of three frozen indices is told from its inverse.
-/

namespace Published.Cluster

namespace RelabellingSanity

open Matrix _root_.Cluster QuantumSeedSanity

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- Value. The variable of the relabelled seed at the index `σ i` is the variable of the seed at the
index `i`. -/
theorem relabelQuantumSeed_M_single (σ : Equiv.Perm ι) (hσ : ∀ i, σ i ∈ ex ↔ i ∈ ex)
    (S : QuantumSeed v F ex) (i : ι) :
    (relabelQuantumSeed σ hσ S).M (Pi.single (σ i) 1) = S.M (Pi.single i 1) := by
  change S.M (Pi.single (σ i) 1 ∘ σ) = _
  congr 1
  ext j
  simp [Pi.single_apply]

/-- Value. The entries of the compatibility matrix of the relabelled seed. -/
theorem relabelQuantumSeed_Λ_apply (σ : Equiv.Perm ι) (hσ : ∀ i, σ i ∈ ex ↔ i ∈ ex)
    (S : QuantumSeed v F ex) (i j : ι) : (relabelQuantumSeed σ hσ S).Λ (σ i) (σ j) = S.Λ i j := by
  simp [relabelQuantumSeed]

/-- Value. The entries of the exchange matrix of the relabelled seed. -/
theorem relabelQuantumSeed_B_apply (σ : Equiv.Perm ι) (hσ : ∀ i, σ i ∈ ex ↔ i ∈ ex)
    (S : QuantumSeed v F ex) (i : ι) (j : ex) :
    (relabelQuantumSeed σ hσ S).B (σ i) ⟨σ j, (hσ j).2 j.2⟩ = S.B i j := by
  simp [relabelQuantumSeed]

/-- Property. The relabelled seed is the only reordering of the seed by `σ`. -/
theorem isReordering_iff (σ : Equiv.Perm ι) (hσ : ∀ i, σ i ∈ ex ↔ i ∈ ex)
    (S S' : QuantumSeed v F ex) : S.IsReordering σ S' ↔ S' = relabelQuantumSeed σ hσ S :=
  (QuantumSeed.eq_reorder_iff hσ).symm

/-- Property. Relabelling by the identity does nothing. -/
theorem relabelQuantumSeed_one (S : QuantumSeed v F ex) :
    relabelQuantumSeed 1 (fun _ => Iff.rfl) S = S :=
  rfl

/-- Property. Relabelling by `τ` and then by `σ` is relabelling by `σ τ`. -/
theorem relabelQuantumSeed_relabelQuantumSeed (σ τ : Equiv.Perm ι) (hσ : ∀ i, σ i ∈ ex ↔ i ∈ ex)
    (hτ : ∀ i, τ i ∈ ex ↔ i ∈ ex) (S : QuantumSeed v F ex) :
    relabelQuantumSeed σ hσ (relabelQuantumSeed τ hτ S) =
      relabelQuantumSeed (σ * τ) (fun i => (hσ (τ i)).trans (hτ i)) S :=
  rfl

/-- Property. Relabelling carries the mutation of a seed at the index `i` to the mutation of the
relabelled seed at the index `σ i`. -/
theorem isMutation_relabelQuantumSeed (σ : Equiv.Perm ι) (hσ : ∀ i, σ i ∈ ex ↔ i ∈ ex)
    {S S' : QuantumSeed v F ex} {i : ex} (h : S.IsMutation i S') :
    (relabelQuantumSeed σ hσ S).IsMutation ⟨σ i, (hσ i).2 i.2⟩ (relabelQuantumSeed σ hσ S') := by
  obtain ⟨T, hT⟩ := exists_isMutation (relabelQuantumSeed σ hσ S) ⟨σ i, (hσ i).2 i.2⟩
  rwa [(isReordering_iff σ hσ S' T).1
    (((isReordering_iff σ hσ S _).2 rfl).mutation rfl h hT)] at hT

/-- Property. A relabelled seed is mutation equivalent to the seed. -/
theorem mutationEquiv_relabelQuantumSeed (σ : Equiv.Perm ι) (hσ : ∀ i, σ i ∈ ex ↔ i ∈ ex)
    (S : QuantumSeed v F ex) : S.MutationEquiv (relabelQuantumSeed σ hσ S) :=
  mutationEquiv_of_isReordering ((isReordering_iff σ hσ S _).2 rfl)

/-- Property. A relabelled seed has the same quantum cluster algebra. -/
theorem clusterAlgebra_relabelQuantumSeed (σ : Equiv.Perm ι) (hσ : ∀ i, σ i ∈ ex ↔ i ∈ ex)
    (S : QuantumSeed v F ex) : (relabelQuantumSeed σ hσ S).clusterAlgebra = S.clusterAlgebra :=
  (clusterAlgebra_eq_of_mutationEquiv (mutationEquiv_relabelQuantumSeed σ hσ S)).symm

/-- Example. Exchanging the two indices of the seed of type `A₂` changes the sign of its exchange
matrix; the relabelled seed is another seed. -/
theorem relabelQuantumSeed_swap_seedA₂ :
    (relabelQuantumSeed (Equiv.swap 0 1) (by simp) seedA₂).B = -seedA₂.B ∧
      relabelQuantumSeed (Equiv.swap 0 1) (by simp) seedA₂ ≠ seedA₂ := by
  have h : (relabelQuantumSeed (Equiv.swap 0 1) (by simp) seedA₂).B = -seedA₂.B := by
    ext i ⟨j, hj⟩
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨h, fun h' => ?_⟩
  rw [h'] at h
  exact absurd (congrFun (congrFun h 0) ⟨1, Finset.mem_univ 1⟩) (by decide)

/-- Value. If the first two of three frozen variables satisfy `X₀ X₁ = q X₁ X₀`, then after the
cyclic renaming `0 ↦ 1 ↦ 2 ↦ 0` the variables with the names `1` and `2` do. -/
theorem relabelQuantumSeed_finRotate_Λ_apply
    (S : QuantumSeed (Units.mk0 (2 : ℚ) two_ne_zero) (Skein.QuantumTorus.FractionField ℚ
      (Units.mk0 2 two_ne_zero) (TorusModel.form !![0, 1, 3; -1, 0, 2; -3, -2, 0]))
      (∅ : Finset (Fin 3)))
    (hS : S.Λ = !![0, 1, 3; -1, 0, 2; -3, -2, 0]) :
    (relabelQuantumSeed (finRotate 3) (by simp) S).Λ 1 2 = 1 := by
  change S.Λ 0 1 = 1
  rw [hS]
  rfl

end RelabellingSanity

end Published.Cluster
