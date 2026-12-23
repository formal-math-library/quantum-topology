import Canon.Published5.FilteredAlgebra
import Canon.RingTheory.Bialgebra.FilteredGraded.Sanity

/-!
# Tests for filtered algebras and filtered coalgebras
-/

namespace Published5.FilteredAlgebraTests

open DirectSum TensorProduct

variable {K A : Type*} [Field K]

section Algebra

variable [Ring A] [Algebra K A]

/-- For a decreasing filtration the condition is the one of the library. -/
theorem isFilteredAlgebra_decreasing_iff (F : DecreasingFiltration K A) :
    IsFilteredAlgebra (.decreasing F) ↔ F.IsAlgebraFiltration :=
  ⟨fun h => ⟨h.one_mem, h.mul_le⟩, fun h => ⟨h.one_mem, h.mul_le⟩⟩

/-- Example: both canonical filtrations of a graded algebra make it a filtered algebra. -/
theorem isFilteredAlgebra_canonical (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜] :
    IsFilteredAlgebra (.increasing (canonicalIncreasingFiltration 𝒜)) ∧
      IsFilteredAlgebra (.decreasing (canonicalDecreasingFiltration 𝒜)) := by
  have hmul : ∀ i j, 𝒜 i * 𝒜 j ≤ 𝒜 (i + j) := fun i j =>
    Submodule.mul_le.2 fun _ hx _ hy => SetLike.GradedMul.mul_mem hx hy
  refine ⟨⟨?_, fun p q => ?_⟩, (isFilteredAlgebra_decreasing_iff _).2
    (FilteredGradedSanity.isAlgebraFiltration_canonicalDecreasingFiltration 𝒜 hmul)⟩
  · exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem le_rfl SetLike.GradedOne.one_mem)
  · change (⨆ (i) (_ : i ≤ p), 𝒜 i) * (⨆ (i) (_ : i ≤ q), 𝒜 i) ≤ _
    simp only [Submodule.iSup_mul, Submodule.mul_iSup]
    exact iSup₂_le fun j hj => iSup₂_le fun i hi => (hmul i j).trans
      (le_iSup₂_of_le (f := fun k (_ : k ≤ p + q) => 𝒜 k) (i + j) (add_le_add hi hj) le_rfl)

variable (V : Submodule K A) (hV : 1 ≤ V)

/-- The filtration of an algebra by the products of at most `n` elements of a subspace `V` that
contains `1`. -/
def powers : IncreasingFiltration K A where
  toFun n := V ^ n
  monotone := pow_right_monotone hV

/-- Example: the powers of a subspace that contains `1` make every algebra a filtered algebra. -/
theorem isFilteredAlgebra_powers : IsFilteredAlgebra (.increasing (powers V hV)) :=
  ⟨(pow_zero V).ge (Submodule.mem_one.2 ⟨1, map_one _⟩), fun p q => (pow_add V p q).ge⟩

/-- The filtration `K ⊆ V ⊆ V ⊆ …` of an algebra by a subspace `V` that contains `1`. -/
def twoSteps : IncreasingFiltration K A where
  toFun n := n.casesOn 1 fun _ => V
  monotone := monotone_nat_of_le_succ fun n => by cases n <;> [exact hV; exact le_rfl]

/-- Example and non-example: the filtration `K ⊆ V ⊆ V ⊆ …` makes the algebra a filtered algebra
exactly if `V` is closed under products. -/
theorem isFilteredAlgebra_twoSteps_iff :
    IsFilteredAlgebra (.increasing (twoSteps V hV)) ↔ V * V ≤ V := by
  refine ⟨fun h => h.mul_le 1 1, fun h => ⟨Submodule.mem_one.2 ⟨1, map_one _⟩, fun p q => ?_⟩⟩
  match p, q with
  | 0, q => exact (one_mul _).trans_le ((twoSteps V hV).monotone (Nat.zero_add q).ge)
  | p + 1, 0 => exact (mul_one _).le
  | p + 1, q + 1 => exact h

/-- Step `0` of an increasing filtration that makes `A` a filtered algebra is a subalgebra. -/
theorem exists_subalgebra (F : IncreasingFiltration K A) (h : IsFilteredAlgebra (.increasing F)) :
    ∃ S : Subalgebra K A, Subalgebra.toSubmodule S = F 0 :=
  ⟨(F 0).toSubalgebra h.one_mem fun _ _ hx hy => h.mul_le 0 0 (Submodule.mul_mem_mul hx hy), rfl⟩

end Algebra

/-- Non-example: with the steps `K, K, 0, 0, …` the field `K` is not a filtered algebra. -/
theorem not_isFilteredAlgebra_topTopFiltration (K : Type*) [Field K] :
    ¬ IsFilteredAlgebra (.decreasing (FilteredGradedSanity.topTopFiltration K)) := fun h =>
  FilteredGradedSanity.not_isAlgebraFiltration_topTopFiltration K
    ((isFilteredAlgebra_decreasing_iff _).1 h)

section Coalgebra

variable [AddCommGroup A] [Module K A] [Coalgebra K A]

/-- For a decreasing filtration the condition is the one of the library. -/
theorem isFilteredCoalgebra_decreasing_iff (F : DecreasingFiltration K A) :
    IsFilteredCoalgebra (.decreasing F) ↔ F.IsCoalgebraFiltration :=
  ⟨fun h => ⟨h.comul_mem⟩, fun h => ⟨h.comul_mem⟩⟩

/-- Example: both canonical filtrations of a graded coalgebra make it a filtered coalgebra. -/
theorem isFilteredCoalgebra_canonical (𝒜 : ℕ → Submodule K A) [GradedCoalgebra 𝒜] :
    IsFilteredCoalgebra (.increasing (canonicalIncreasingFiltration 𝒜)) ∧
      IsFilteredCoalgebra (.decreasing (canonicalDecreasingFiltration 𝒜)) := by
  refine ⟨⟨fun n a ha => ?_⟩, (isFilteredCoalgebra_decreasing_iff _).2
    (FilteredGradedSanity.isCoalgebraFiltration_canonicalDecreasingFiltration 𝒜
      GradedCoalgebra.comul_mem)⟩
  have hle : ∀ {i n : ℕ}, i ≤ n → 𝒜 i ≤ canonicalIncreasingFiltration 𝒜 n :=
    fun {i n} h => le_iSup₂_of_le (f := fun i (_ : i ≤ n) => 𝒜 i) i h le_rfl
  refine (iSup₂_le fun i hi a ha => Submodule.mem_comap.2 ?_ : (⨆ (i) (_ : i ≤ n), 𝒜 i) ≤
    (Submodule.tensorAntidiagonal (canonicalIncreasingFiltration 𝒜) n).comap
      (Coalgebra.comul (R := K))) ha
  refine (iSup₂_le fun pq hpq => ?_ : Submodule.tensorAntidiagonal 𝒜 i ≤ _)
    (GradedCoalgebra.comul_mem i a ha)
  exact (Submodule.map₂_le_map₂ (hle le_rfl) (hle (by omega : pq.2 ≤ n - pq.1))).trans
    (le_iSup₂_of_le (f := fun (rs : ℕ × ℕ) (_ : rs.1 + rs.2 = n) => Submodule.map₂
      (TensorProduct.mk K A A) (canonicalIncreasingFiltration 𝒜 rs.1)
      (canonicalIncreasingFiltration 𝒜 rs.2)) (pq.1, n - pq.1) (by dsimp only; omega) le_rfl)

/-- An increasing filtration of a coalgebra that starts with zero is zero. -/
theorem eq_bot_of_zero_eq_bot (F : IncreasingFiltration K A)
    (hF : IsFilteredCoalgebra (.increasing F)) (h0 : F 0 = ⊥) (n : ℕ) : F n = ⊥ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    refine eq_bot_iff.2 fun a ha => ?_
    have h : Submodule.tensorAntidiagonal F n ≤ ⊥ := iSup₂_le fun pq hpq => by
      rcases Nat.eq_zero_or_pos pq.2 with hq | hq
      · rw [hq, h0, Submodule.map₂_bot_right]
      · rw [ih pq.1 (by omega), Submodule.map₂_bot_left]
    have h1 := Coalgebra.rTensor_counit_comul (R := K) a
    rw [(Submodule.mem_bot K).1 (h (hF.comul_mem n a ha)), map_zero] at h1
    have h2 := congrArg (TensorProduct.lid K A) h1
    rwa [map_zero, TensorProduct.lid_tmul, one_smul, eq_comm] at h2

end Coalgebra

end Published5.FilteredAlgebraTests
