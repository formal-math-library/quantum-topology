import Canon.VonNeumann.Hyperfinite
import Canon.Lemmas.VonNeumann.Basic
import Canon.Lemmas.VonNeumann.Diagonal
import Canon.Lemmas.VonNeumann.FreeGroupAmplification
import Canon.Lemmas.VonNeumann.Separability
import Canon.Lemmas.VonNeumann.UltrastrongDensity
import Canon.Lemmas.VonNeumann.WeakClosure
import Canon.VonNeumann.Witnesses.FinitaryPermutations
import Mathlib.Algebra.Algebra.Subalgebra.Unitization
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Logic.Encodable.Basic

/-!
# Tests for hyperfinite von Neumann algebras

* Finite-dimensional von Neumann algebras are hyperfinite, in particular every von Neumann
  algebra on a finite-dimensional space and the scalars on any space.
* The group von Neumann algebra of the finitary permutations of `ℕ` is a hyperfinite factor of
  type II₁.
* The diagonal operators on `ℓ²(ℕ)`, a copy of `ℓ^∞(ℕ)`, form a hyperfinite algebra.
* The weak operator closure in the definition may be replaced by the bicommutant, the sequence
  by any countable family directed by inclusion, and the algebras of the sequence need not
  contain the identity operator.
* A hyperfinite algebra moves each vector inside a separable set.
* In a hyperfinite algebra with a trace `τ`, finite sets of elements are approximated by
  finite-dimensional subalgebras in the norm `‖x‖₂ = √τ(x⋆ x)`.
* The algebra of all bounded operators on `H` is hyperfinite exactly when `H` is separable: it is
  hyperfinite on `ℓ²(ℕ)` and not hyperfinite on `ℓ²(ℝ)`.
* The amplification of the von Neumann algebra of the free group on two letters, on a separable
  space, is not hyperfinite: finite-dimensional algebras must increase.
-/

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Examples -/

/-- A finite-dimensional von Neumann algebra is hyperfinite: take the constant sequence. -/
theorem isHyperfinite_of_finiteDimensional (M : VonNeumannAlgebra H)
    (h : FiniteDimensional ℂ M.toStarSubalgebra) : M.IsHyperfiniteB := by
  refine ⟨fun _ => M.toStarSubalgebra, monotone_const, fun _ => h, ?_⟩
  rw [Set.iUnion_const]
  exact (Bicommutant.isClosed_image_ofCLM_vonNeumannAlgebra M).closure_eq.symm

/-- On a finite-dimensional Hilbert space every von Neumann algebra is hyperfinite. -/
theorem isHyperfinite_of_finiteDimensional_space [FiniteDimensional ℂ H]
    (M : VonNeumannAlgebra H) : M.IsHyperfiniteB := by
  have hfin : FiniteDimensional ℂ (H →L[ℂ] H) :=
    (LinearMap.toContinuousLinearMap : (H →ₗ[ℂ] H) ≃ₗ[ℂ] (H →L[ℂ] H)).finiteDimensional
  exact isHyperfinite_of_finiteDimensional M
    (FiniteDimensional.finiteDimensional_submodule M.toStarSubalgebra.toSubalgebra.toSubmodule)

/-- The algebra of scalar operators is hyperfinite, on any Hilbert space. -/
theorem isHyperfinite_scalarOperators : (scalarOperators H).IsHyperfiniteB := by
  refine isHyperfinite_of_finiteDimensional _ ?_
  have hle : (scalarOperators H).toStarSubalgebra.toSubalgebra.toSubmodule ≤
      Submodule.span ℂ {(1 : H →L[ℂ] H)} := by
    intro x hx
    obtain ⟨c, rfl⟩ := mem_scalarOperators.mp hx
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  exact Submodule.finiteDimensional_of_le hle

/-- The group von Neumann algebra `L(S_∞)` of the finitary permutations of `ℕ` is hyperfinite:
it is the weak operator closure of the union of the group algebras of the finite symmetric
groups. -/
theorem isHyperfinite_groupVN_finitaryPerm :
    (GroupVonNeumann.groupVN GroupVonNeumann.finitaryPerm).IsHyperfiniteB :=
  ⟨fun n => GroupVonNeumann.groupSpan (GroupVonNeumann.permBelow n),
    GroupVonNeumann.groupSpan_permBelow_mono,
    GroupVonNeumann.finiteDimensional_groupSpan_permBelow,
    GroupVonNeumann.image_ofCLM_groupVN_finitaryPerm⟩

/-- A hyperfinite factor of type II₁ exists: `L(S_∞)`. -/
theorem exists_isIIOneFactor_and_isHyperfinite :
    ∃ M : VonNeumannAlgebra (GroupVonNeumann.GroupL2 (Equiv.Perm ℕ)),
      M.IsIIOneFactor ∧ M.IsHyperfiniteB :=
  ⟨_, GroupVonNeumann.isIIOneFactor_groupVN_finitaryPerm, isHyperfinite_groupVN_finitaryPerm⟩

/-- The algebra of diagonal operators on `ℓ²(ℕ)`, that is `ℓ^∞(ℕ)` acting by multiplication, is
hyperfinite: it is the weak operator closure of the diagonal operators that are eventually
constant. -/
theorem isHyperfinite_diagonal : (DiagonalOperators.diagonal ℕ).IsHyperfiniteB :=
  ⟨DiagonalOperators.diagAlg, DiagonalOperators.diagAlg_mono,
    DiagonalOperators.finiteDimensional_diagAlg, DiagonalOperators.image_ofCLM_diagonal⟩

/-! ### Properties -/

/-- Bicommutant form of the definition: `M` is hyperfinite exactly when it is the bicommutant of
the union of an increasing sequence of finite-dimensional `*`-subalgebras. -/
theorem isHyperfinite_iff_bicommutant (M : VonNeumannAlgebra H) :
    M.IsHyperfiniteB ↔ ∃ A : ℕ → StarSubalgebra ℂ (H →L[ℂ] H), Monotone A ∧
      (∀ n, FiniteDimensional ℂ (A n)) ∧
      (M : Set (H →L[ℂ] H)) =
        Set.centralizer (Set.centralizer (⋃ n, (A n : Set (H →L[ℂ] H)))) := by
  constructor
  · rintro ⟨A, hA, hfin, h⟩
    refine ⟨A, hA, hfin, ?_⟩
    rw [WeakClosure.closure_image_iUnion A hA] at h
    exact ContinuousLinearMapWOT.ofCLM_injective.image_injective h
  · rintro ⟨A, hA, hfin, h⟩
    refine ⟨A, hA, hfin, ?_⟩
    rw [WeakClosure.closure_image_iUnion A hA, h]

/-- The sequence in the definition may be replaced by any countable family of finite-dimensional
`*`-subalgebras that is directed by inclusion. -/
theorem isHyperfinite_iff_exists_directed (M : VonNeumannAlgebra H) :
    M.IsHyperfiniteB ↔ ∃ (ι : Type) (_ : Countable ι) (_ : Nonempty ι)
      (A : ι → StarSubalgebra ℂ (H →L[ℂ] H)), Directed (fun a b => a ≤ b) A ∧
      (∀ i, FiniteDimensional ℂ (A i)) ∧
      ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) =
        closure (ContinuousLinearMapWOT.ofCLM '' ⋃ i, (A i : Set (H →L[ℂ] H))) := by
  constructor
  · rintro ⟨A, hA, hfin, h⟩
    exact ⟨ℕ, inferInstance, inferInstance, A, hA.directed_le, hfin, h⟩
  · rintro ⟨ι, hι, hne, A, hA, hfin, h⟩
    have : Encodable ι := Encodable.ofCountable ι
    have : Inhabited ι := Classical.inhabited_of_nonempty hne
    refine ⟨A ∘ hA.sequence A, hA.sequence_mono, fun n => hfin _, ?_⟩
    have hunion : (⋃ n, ((A ∘ hA.sequence A) n : Set (H →L[ℂ] H))) =
        ⋃ i, (A i : Set (H →L[ℂ] H)) := by
      apply Set.Subset.antisymm
      · exact Set.iUnion_subset fun n => Set.subset_iUnion (fun i => (A i : Set (H →L[ℂ] H))) _
      · refine Set.iUnion_subset fun i => ?_
        exact Set.Subset.trans (hA.le_sequence i)
          (Set.subset_iUnion (fun n => ((A ∘ hA.sequence A) n : Set (H →L[ℂ] H)))
            (Encodable.encode i + 1))
    rw [hunion]
    exact h

/-- The algebras of the sequence need not contain the identity operator: `M` is hyperfinite
exactly when it is the weak operator closure of the union of an increasing sequence of
finite-dimensional `*`-algebras of operators, unital or not. -/
theorem isHyperfinite_iff_exists_nonUnital (M : VonNeumannAlgebra H) :
    M.IsHyperfiniteB ↔ ∃ A : ℕ → NonUnitalStarSubalgebra ℂ (H →L[ℂ] H), Monotone A ∧
      (∀ n, FiniteDimensional ℂ (A n)) ∧
      ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) =
        closure (ContinuousLinearMapWOT.ofCLM '' ⋃ n, (A n : Set (H →L[ℂ] H))) := by
  constructor
  · rintro ⟨A, hA, hfin, h⟩
    exact ⟨fun n => (A n).toNonUnitalStarSubalgebra, fun m n hmn x hx => hA hmn hx,
      fun n => hfin n, h⟩
  · rintro ⟨A, hA, hfin, h⟩
    have hsub : ∀ n, (A n : Set (H →L[ℂ] H)) ⊆ M := by
      intro n a ha
      have hmem : ContinuousLinearMapWOT.ofCLM a ∈
          ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) := by
        rw [h]
        exact subset_closure ⟨a, Set.mem_iUnion.mpr ⟨n, ha⟩, rfl⟩
      obtain ⟨b, hb, hba⟩ := hmem
      rwa [← ContinuousLinearMapWOT.ofCLM_injective hba]
    have hle : ∀ n, StarAlgebra.adjoin ℂ (A n : Set (H →L[ℂ] H)) ≤ M.toStarSubalgebra :=
      fun n => StarAlgebra.adjoin_le (hsub n)
    refine ⟨fun n => StarAlgebra.adjoin ℂ (A n : Set (H →L[ℂ] H)),
      fun m n hmn => StarAlgebra.adjoin_mono (hA hmn), fun n => ?_, ?_⟩
    · have hA' : FiniteDimensional ℂ (A n).toSubmodule := hfin n
      have hspan : (StarAlgebra.adjoin ℂ (A n : Set (H →L[ℂ] H))).toSubalgebra.toSubmodule ≤
          Submodule.span ℂ {(1 : H →L[ℂ] H)} ⊔ (A n).toSubmodule := by
        intro x hx
        have hx' : x ∈ (NonUnitalStarSubalgebra.unitization (R := ℂ) (A n)).range := by
          rw [NonUnitalStarSubalgebra.unitization_range]
          exact hx
        obtain ⟨u, rfl⟩ := hx'
        change algebraMap ℂ (H →L[ℂ] H) u.fst + (u.snd : H →L[ℂ] H) ∈ _
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) u.snd.2
      exact Submodule.finiteDimensional_of_le hspan
    · apply Set.Subset.antisymm
      · rw [h]
        refine closure_mono (Set.image_mono (Set.iUnion_mono fun n => ?_))
        exact StarAlgebra.subset_adjoin ℂ _
      · refine closure_minimal (Set.image_mono (Set.iUnion_subset fun n => hle n)) ?_
        exact Bicommutant.isClosed_image_ofCLM_vonNeumannAlgebra M

/-- The algebras of an approximating sequence are contained in `M`, and they commute with the
commutant of `M`. -/
theorem IsHyperfiniteB.exists_le {M : VonNeumannAlgebra H} (hM : M.IsHyperfiniteB) :
    ∃ A : ℕ → StarSubalgebra ℂ (H →L[ℂ] H), Monotone A ∧ (∀ n, FiniteDimensional ℂ (A n)) ∧
      (∀ n, A n ≤ M.toStarSubalgebra) ∧
      ∀ y : H →L[ℂ] H, (∀ n, ∀ a ∈ A n, a * y = y * a) → y ∈ M.commutant := by
  obtain ⟨A, hA, hfin, h⟩ := (isHyperfinite_iff_bicommutant M).mp hM
  refine ⟨A, hA, hfin, fun n a ha => ?_, fun y hy => ?_⟩
  · have : a ∈ (M : Set (H →L[ℂ] H)) := by
      rw [h]
      exact Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨n, ha⟩)
    exact this
  · rw [mem_commutant_iff]
    intro g hg
    have hg' : g ∈ Set.centralizer (Set.centralizer (⋃ n, (A n : Set (H →L[ℂ] H)))) := by
      rw [← h]
      exact hg
    refine (hg' y ?_).symm
    intro a ha
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
    exact hy n a hn

/-- A hyperfinite von Neumann algebra moves each vector inside a separable set. -/
theorem IsHyperfiniteB.isSeparable_apply {M : VonNeumannAlgebra H} (hM : M.IsHyperfiniteB)
    (ξ : H) : TopologicalSpace.IsSeparable {y : H | ∃ x ∈ M, x ξ = y} := by
  obtain ⟨A, -, hfin, h⟩ := hM
  have hsep := WeakClosure.isSeparable_apply_closure
    (fun n => (A n).toSubalgebra.toSubmodule) hfin ξ
  refine hsep.mono ?_
  rintro y ⟨x, hx, rfl⟩
  refine ⟨x, ?_, rfl⟩
  have hmem : ContinuousLinearMapWOT.ofCLM x ∈
      ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) := ⟨x, hx, rfl⟩
  rw [h] at hmem
  exact hmem

/-- **Local approximation in the trace norm.** In a hyperfinite von Neumann algebra `M` with a
trace `τ`, every finite subset of `M` lies within any prescribed distance `ε > 0` of some
finite-dimensional `*`-subalgebra `B ⊆ M`, for the norm `‖x‖₂ = √τ(x⋆ x)`. -/
theorem IsHyperfiniteB.exists_finiteDimensional_approx {M : VonNeumannAlgebra H}
    (hM : M.IsHyperfiniteB) {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ)
    (S : Finset (H →L[ℂ] H)) (hS : ∀ x ∈ S, x ∈ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : StarSubalgebra ℂ (H →L[ℂ] H), FiniteDimensional ℂ B ∧ B ≤ M.toStarSubalgebra ∧
      ∀ x ∈ S, ∃ y ∈ B, Real.sqrt (τ (star (x - y) * (x - y))).re ≤ ε := by
  classical
  obtain ⟨A, hA, hfin, h⟩ := (isHyperfinite_iff_bicommutant M).mp hM
  obtain ⟨Ξ, hΞ, -⟩ := hτ.exists_vecSum
  have hle : ∀ n, A n ≤ M.toStarSubalgebra := by
    intro n a ha
    have : a ∈ (M : Set (H →L[ℂ] H)) := by
      rw [h]
      exact Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨n, ha⟩)
    exact this
  have key : ∀ x ∈ S, ∃ n, ∃ a ∈ A n, ‖ampApply Ξ (x - a)‖ < ε := by
    intro x hx
    have hx' : x ∈ Set.centralizer (Set.centralizer
        ((WeakClosure.chainUnion A hA : StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H))) := by
      rw [WeakClosure.coe_chainUnion, ← h]
      exact hS x hx
    obtain ⟨a, ha, hlt⟩ := Bicommutant.exists_norm_ampApply_sub_lt _ hx' Ξ hε
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (show a ∈ ⋃ n, (A n : Set (H →L[ℂ] H)) from ha)
    exact ⟨n, a, hn, hlt⟩
  choose! n a ha hlt using key
  refine ⟨A (S.sup n), hfin _, hle _, fun x hx =>
    ⟨a x, hA (Finset.le_sup hx) (ha x hx), ?_⟩⟩
  have hmem : x - a x ∈ M := sub_mem (hS x hx) (hle _ (ha x hx))
  rw [hΞ _ (mul_mem (star_mem hmem) hmem), vecSum_star_mul_self, Complex.ofReal_re,
    Real.sqrt_sq (norm_nonneg _)]
  exact (hlt x hx).le

/-! ### All bounded operators: hyperfinite exactly on separable spaces -/

/-- If the algebra of all bounded operators on `H` is hyperfinite, then `H` is separable. -/
theorem separableSpace_of_isHyperfinite_allOperators (h : (allOperators H).IsHyperfiniteB) :
    TopologicalSpace.SeparableSpace H := by
  by_cases htriv : ∀ ξ : H, ξ = 0
  · have : Subsingleton H := ⟨fun a b => (htriv a).trans (htriv b).symm⟩
    infer_instance
  · obtain ⟨ξ, hξ⟩ := not_forall.mp htriv
    have hsep := h.isSeparable_apply ξ
    have huniv : {y : H | ∃ x ∈ allOperators H, x ξ = y} = Set.univ := by
      refine Set.eq_univ_of_forall fun y => ?_
      obtain ⟨x, hx⟩ := WeakClosure.exists_apply_eq hξ y
      exact ⟨x, mem_allOperators x, hx⟩
    rw [huniv] at hsep
    exact TopologicalSpace.isSeparable_univ_iff.mp hsep

/-- On a separable Hilbert space the algebra of all bounded operators is hyperfinite: the
identity and the rank-one operators built from a dense sequence span an approximating
sequence. -/
theorem isHyperfinite_allOperators [TopologicalSpace.SeparableSpace H] :
    (allOperators H).IsHyperfiniteB := by
  obtain ⟨A, hA, hfin, h⟩ := WeakClosure.exists_chain_closure_eq_univ (H := H)
  refine ⟨A, hA, hfin, ?_⟩
  rw [h]
  refine Set.eq_univ_of_forall fun T => ⟨T.toCLM, mem_allOperators _, rfl⟩

/-- The algebra of all bounded operators on `H` is hyperfinite exactly when `H` is separable. -/
theorem isHyperfinite_allOperators_iff :
    (allOperators H).IsHyperfiniteB ↔ TopologicalSpace.SeparableSpace H :=
  ⟨separableSpace_of_isHyperfinite_allOperators, fun _ => isHyperfinite_allOperators⟩

/-- The algebra of all bounded operators on `ℓ²(ℕ)`, an infinite-dimensional factor that is not
of type II₁, is hyperfinite. -/
theorem isHyperfinite_allOperators_lp_nat :
    (allOperators (lp (fun _ : ℕ => ℂ) 2)).IsHyperfiniteB := by
  have := OperatorSeparability.separableSpace_lp ℕ
  exact isHyperfinite_allOperators

/-- The algebra of all bounded operators on the non-separable Hilbert space `ℓ²(ℝ)` is not
hyperfinite. -/
theorem not_isHyperfinite_allOperators_lp_real :
    ¬ (allOperators (lp (fun _ : ℝ => ℂ) 2)).IsHyperfiniteB :=
  fun h => OperatorSeparability.not_separableSpace_lp ℝ
    (separableSpace_of_isHyperfinite_allOperators h)

/-- On a separable space too there is an algebra which is not hyperfinite: the amplification
`L(F₂) ⊗̄ B(ℓ²(ℕ))` of the von Neumann algebra of the free group on two letters.  It is the weak
closure of a countable union of finite-dimensional `*`-algebras, but of no increasing one. -/
theorem not_isHyperfinite_freeGroupAmplification :
    ¬ FreeGroupAmplification.algebra.IsHyperfiniteB :=
  FreeGroupAmplification.not_exists_monotone

end VonNeumannAlgebra
