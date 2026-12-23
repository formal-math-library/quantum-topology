import Canon.Published.Cluster.SeedRelabelling
import Canon.Cluster.SemifieldClusterComplex
import Canon.Lemmas.Cluster.SemifieldSeed.Basic
import Canon.Lemmas.Cluster.SemifieldSeed.PentagonExample
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.InitialSeed

/-!
# Tests for relabelled seeds

The permutations of the labels act on the labelled seeds, freely and from the right. The orbits are
the seeds without labels, the cluster as a set and the cluster variables of the cluster algebra do
not change, and mutations are carried to mutations.

Values: in rank three the cyclic permutation of the labels; for the seed of type `A₂` with trivial
coefficients, five alternate mutations give the seed with its two labels exchanged, which is a
different labelled seed.
-/

namespace Published.Cluster.SeedRelabellingSanity

open ClusterAlgebra _root_.Cluster _root_.Cluster.SemifieldSeed

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*}

/-! ### An action of the permutations -/

/-- The identity permutation changes nothing. -/
theorem relabel_one (S : SemifieldSeed P F ι) : relabel S 1 = S := rfl

/-- Relabelling twice. -/
theorem relabel_relabel (S : SemifieldSeed P F ι) (σ τ : Equiv.Perm ι) :
    relabel (relabel S σ) τ = relabel S (σ * τ) := rfl

/-- Different permutations give different seeds, since the cluster variables are different. -/
theorem relabel_injective (S : SemifieldSeed P F ι) : Function.Injective (relabel S) := by
  intro σ τ h
  exact Equiv.ext fun i =>
    S.algebraicIndependent.injective (congrFun (congrArg SemifieldSeed.x h) i)

/-- The cluster as a set does not change. -/
theorem range_relabel_x (S : SemifieldSeed P F ι) (σ : Equiv.Perm ι) :
    Set.range (relabel S σ).x = Set.range S.x :=
  σ.surjective.range_comp S.x

/-- The relabelled seeds are those that are identified with a seed when labels are forgotten. -/
theorem isRelabellingOf_iff (T S : SemifieldSeed P F ι) :
    IsRelabellingOf T S ↔ ∃ σ, T = relabel S σ := by
  refine exists_congr fun σ => ⟨fun h => SemifieldSeed.ext h.1 h.2.1 h.2.2, fun h => ?_⟩
  subst h
  exact ⟨rfl, rfl, rfl⟩

/-! ### Mutations -/

/-- The exchange variable of the relabelled seed. -/
theorem exchangeVariable_relabel [Fintype ι] (S : SemifieldSeed P F ι) (σ : Equiv.Perm ι) (k : ι) :
    (relabel S σ).exchangeVariable k = S.exchangeVariable (σ k) := by
  have h1 : ∀ f : ι → F, ∏ i, f (σ i) = ∏ i, f i := fun f => Equiv.prod_comp σ f
  exact congrArg₂ (fun a b : F => (coeff (S.y (σ k)) * a + b) / (coeff (S.y (σ k) + 1) * S.x (σ k)))
    (h1 fun i => S.x i ^ (S.B i (σ k)).toNat) (h1 fun i => S.x i ^ (-S.B i (σ k)).toNat)

variable [Fintype ι] [DecidableEq ι]

/-- Mutation at the label `k` of the relabelled seed is mutation at `σ k` of the seed. -/
theorem mutate_relabel (S : SemifieldSeed P F ι) (σ : Equiv.Perm ι) (k : ι) :
    (relabel S σ).mutate k = relabel (S.mutate (σ k)) σ := by
  refine SemifieldSeed.ext (funext fun i => ?_) (funext fun i => ?_) (Matrix.ext fun i j => ?_)
  · change Function.update (fun i => S.x (σ i)) k _ i = Function.update S.x (σ k) _ (σ i)
    rw [exchangeVariable_relabel]
    by_cases h : i = k
    · simp [h]
    · simp [h, σ.injective.ne h]
  · simp [mutate, relabel]
  · simp [mutate, relabel, matrixMutation]

/-- Relabelling carries a sequence of mutations to another one. -/
theorem reachable_relabel {S T : SemifieldSeed P F ι} (h : S.Reachable T) (σ : Equiv.Perm ι) :
    (relabel S σ).Reachable (relabel T σ) := by
  induction h with
  | refl => exact Reachable.refl _
  | @tail U _ _ h ih =>
    obtain ⟨k, rfl⟩ := h
    have h1 := reachable_mutate (relabel U σ) (σ.symm k)
    rw [mutate_relabel, Equiv.apply_symm_apply] at h1
    exact Relation.ReflTransGen.trans ih h1

/-- The cluster algebras of a seed and of a relabelled seed have the same cluster variables. -/
theorem clusterVariables_relabel (S : SemifieldSeed P F ι) (σ : Equiv.Perm ι) :
    clusterVariables (relabel S σ) = clusterVariables S := by
  have h1 : ∀ (S : SemifieldSeed P F ι) (σ : Equiv.Perm ι),
      clusterVariables S ⊆ clusterVariables (relabel S σ) := by
    intro S σ z hz
    obtain ⟨T, hT, hz⟩ := Set.mem_iUnion₂.1 hz
    exact Set.mem_iUnion₂.2 ⟨relabel T σ, reachable_relabel hT σ, (range_relabel_x T σ).symm ▸ hz⟩
  have h2 := h1 (relabel S σ) σ⁻¹
  rw [relabel_relabel, mul_inv_cancel, relabel_one] at h2
  exact h2.antisymm (h1 S σ)

/-! ### Values -/

/-- In rank three the cyclic permutation `0 ↦ 1 ↦ 2 ↦ 0` gives the variable `x₁` the label `0`, and
the entry of the matrix in row `1` and column `2` the place in row `0` and column `1`. -/
theorem relabel_finRotate (S : SemifieldSeed P F (Fin 3)) :
    (relabel S (finRotate 3)).x 0 = S.x 1 ∧ (relabel S (finRotate 3)).y 0 = S.y 1 ∧
      (relabel S (finRotate 3)).B 0 1 = S.B 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg S.x (by decide)
  · exact congrArg S.y (by decide)
  · exact congrArg₂ S.B (by decide) (by decide)

/-- The matrix `[[0, 2], [-1, 0]]` is skew-symmetrizable. -/
theorem isSkewSymmetrizable_two_one :
    (!![0, 2; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).IsSkewSymmetrizable := by
  refine ⟨![1, 2], fun i => ?_, fun i j => ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases j <;> simp

/-- In rank two, with coefficients in the tropical semifield of one generator, the exchange of the
two labels exchanges the variables, the coefficients and the two entries of the matrix. -/
theorem relabel_swap (h : (!![0, 2; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).IsSkewSymmetrizable) :
    let S := StatementNotions.initialSeed (P := Tropical ℤ) ![Tropical.trop 1, Tropical.trop 2] _ h
    (relabel S (Equiv.swap 0 1)).x = ![AmbientField.var 1, AmbientField.var 0] ∧
      (relabel S (Equiv.swap 0 1)).y = ![Tropical.trop 2, Tropical.trop 1] ∧
      (relabel S (Equiv.swap 0 1)).B = !![0, -1; 2, 0] := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, Matrix.ext fun i j => ?_⟩
  · fin_cases i <;> simp [relabel, StatementNotions.initialSeed]
  · fin_cases i <;> simp [relabel, StatementNotions.initialSeed]
  · fin_cases i <;> fin_cases j <;> simp [relabel, StatementNotions.initialSeed]

open PentagonSeedExample in
/-- Five alternate mutations of the seed of type `A₂` exchange its two labels; the labelled seed
is not the one at the start. -/
theorem pentagon : ((((seed.mutate 0).mutate 1).mutate 0).mutate 1).mutate 0 =
      relabel seed (Equiv.swap 0 1) ∧ relabel seed (Equiv.swap 0 1) ≠ seed := by
  refine ⟨SemifieldSeed.ext turned_eq.1 turned_eq.2.1 turned_eq.2.2, fun h => ?_⟩
  exact x_zero_ne_x_one (congrFun (congrArg SemifieldSeed.x h) 1)

end Published.Cluster.SeedRelabellingSanity
