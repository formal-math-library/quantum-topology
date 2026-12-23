/-
Tests for the amplification of a von Neumann algebra and for matrices over it.
-/
import Canon.Published.VonNeumann.Amplification

/-!
# Tests for amplifications and matrix algebras

* `x ⊕ x ⊕ ⋯` applies `x` to every component, and its matrix is diagonal with entries `x`;
* matrix entries multiply like matrices, and the adjoint is the conjugate transpose;
* the amplification of `M` and the matrix algebra over the commutant of `M` are the commutants of
  each other, and the amplification is contained in the matrix algebra;
* the amplification is isomorphic to `M` as soon as there is a copy of `H`, and for one copy the
  amplification and the matrix algebra agree;
* for two copies of a space `H ≠ 0` the projection onto the first copy is in the matrix algebra
  over every `M` and in no amplification, so the two algebras differ;
* over the bounded operators on `H` the matrix algebra is everything, over the scalars it consists
  of the matrices of scalars, so that it does not contain `x ⊕ x ⊕ ⋯` for other operators `x`.
-/

namespace Published.VonNeumann.AmplificationSanity

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- On `H ⊕ H` the operator `x ⊕ x` maps `(ξ, η)` to `(x ξ, x η)`. -/
theorem diagonal_pair (x : H →L[ℂ] H) (ξ : lp (fun _ : Fin 2 => H) 2) :
    (diagonal (Fin 2) x ξ 0, diagonal (Fin 2) x ξ 1) = (x (ξ 0), x (ξ 1)) :=
  rfl

/-- For finitely many copies the entries of a product are given by matrix multiplication. -/
theorem entry_mul [Fintype ι] (S T : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2) (i j : ι) :
    entry (S * T) i j = ∑ k, entry S i k * entry T k j := by
  classical
  ext ξ
  have h := (lp.hasSum_single (by simp) (T (lp.single 2 j ξ))).map S S.continuous
  have h' := (h.map (lp.evalCLM ℂ (fun _ : ι => H) 2 i)
    (lp.evalCLM ℂ (fun _ : ι => H) 2 i).continuous).unique (hasSum_fintype _)
  rw [entry_apply, sum_apply]
  refine h'.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [mul_apply_eq_comp, entry_apply, entry_apply]
  rfl

/-- The map `x ↦ x ⊕ x ⊕ ⋯` is injective as soon as there is a copy of `H`, so the amplification of
`M` is isomorphic to `M`. -/
theorem diagonal_injective [Nonempty ι] : Function.Injective (diagonal ι : (H →L[ℂ] H) → _) := by
  classical
  obtain ⟨a⟩ := ‹Nonempty ι›
  intro x y h
  have h' := congrArg (fun T => entry T a a) h
  simpa [entry_diagonal] using h'

variable [CompleteSpace H]

/-- The matrix of the adjoint is the conjugate transpose. -/
theorem entry_star (T : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2) (i j : ι) :
    entry (star T) i j = star (entry T j i) := by
  classical
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.eq_adjoint_iff]
  intro ξ η
  have h := ContinuousLinearMap.adjoint_inner_left T (lp.single 2 i η) (lp.single 2 j ξ)
  rw [lp.inner_single_right, lp.inner_single_left] at h
  simpa [entry_apply] using h

/-- The commutant of the amplification of `M` is the matrix algebra over the commutant of `M`. -/
theorem commutant_amplification (M : VonNeumannAlgebra H) :
    (amplification ι M).commutant = matrixAlgebra ι M.commutant := by
  refine SetLike.coe_injective ?_
  have h := setOf_forall_entry_mem ι M.commutant
  rw [VonNeumannAlgebra.commutant_commutant] at h
  exact h.symm

/-- The commutant of the matrix algebra over `M` is the amplification of the commutant of `M`. -/
theorem commutant_matrixAlgebra (M : VonNeumannAlgebra H) :
    (matrixAlgebra ι M).commutant = amplification ι M.commutant := by
  rw [← VonNeumannAlgebra.commutant_commutant M, ← commutant_amplification,
    VonNeumannAlgebra.commutant_commutant, VonNeumannAlgebra.commutant_commutant]

/-- The amplification of `M` consists of matrices over `M`. -/
theorem amplification_le_matrixAlgebra (M : VonNeumannAlgebra H) :
    amplification ι M ≤ matrixAlgebra ι M := by
  classical
  rintro _ ⟨x, hx, rfl⟩ i j
  change entry (diagonal ι x) i j ∈ M
  rw [entry_diagonal]
  split_ifs
  · exact hx
  · exact zero_mem M

/-- The operator `x ⊕ x ⊕ ⋯` is in the amplification of `M` exactly when `x` is in `M`, as soon as
there is a copy of `H`. -/
theorem diagonal_mem_amplification_iff [Nonempty ι] (M : VonNeumannAlgebra H) (x : H →L[ℂ] H) :
    diagonal ι x ∈ amplification ι M ↔ x ∈ M := by
  classical
  obtain ⟨a⟩ := ‹Nonempty ι›
  refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, h⟩
  have h' := congrArg (fun T => entry T a a) h
  change entry (diagonal ι y) a a = entry (diagonal ι x) a a at h'
  rw [entry_diagonal, entry_diagonal, if_pos rfl, if_pos rfl] at h'
  exact h' ▸ hy

/-- The operator `x ⊕ x ⊕ ⋯` is a matrix over `M` exactly when `x` is in `M`, as soon as there is a
copy of `H`. -/
theorem diagonal_mem_matrixAlgebra_iff [Nonempty ι] (M : VonNeumannAlgebra H) (x : H →L[ℂ] H) :
    diagonal ι x ∈ matrixAlgebra ι M ↔ x ∈ M := by
  classical
  obtain ⟨a⟩ := ‹Nonempty ι›
  refine ⟨fun h => ?_, fun hx => amplification_le_matrixAlgebra M ⟨x, hx, rfl⟩⟩
  have h' : entry (diagonal ι x) a a ∈ M := h a a
  rwa [entry_diagonal, if_pos rfl] at h'

/-- For one copy of `H` the amplification of `M` and the matrix algebra over `M` agree. -/
theorem amplification_eq_matrixAlgebra [Unique ι] (M : VonNeumannAlgebra H) :
    amplification ι M = matrixAlgebra ι M := by
  classical
  refine le_antisymm (amplification_le_matrixAlgebra M) fun T hT => ?_
  refine ⟨entry T default default, hT _ _, ext_entry fun i j => ?_⟩
  rw [Subsingleton.elim i default, Subsingleton.elim j default]
  exact (entry_diagonal _ _ _).trans (if_pos rfl)

/-- The matrix units are matrices over every von Neumann algebra. -/
theorem matrixUnit_mem_matrixAlgebra [DecidableEq ι] (M : VonNeumannAlgebra H) (i j : ι) :
    matrixUnit i j ∈ matrixAlgebra ι M := by
  intro k l
  rw [entry_matrixUnit]
  split_ifs
  · exact one_mem M
  · exact zero_mem M

/-- The projection onto the first of two copies of `H ≠ 0` is in no amplification. -/
theorem matrixUnit_notMem_amplification [Nontrivial H] (M : VonNeumannAlgebra H) :
    matrixUnit 0 0 ∉ amplification (Fin 2) M := by
  rintro ⟨x, -, h⟩
  have h₀ := congrArg (fun T => entry T 0 0) h
  have h₁ := congrArg (fun T => entry T 1 1) h
  change entry (diagonal (Fin 2) x) 0 0 = _ at h₀
  change entry (diagonal (Fin 2) x) 1 1 = _ at h₁
  rw [entry_diagonal, entry_matrixUnit] at h₀ h₁
  simp only [if_true, and_self, one_ne_zero, if_false] at h₀ h₁
  exact one_ne_zero (h₀.symm.trans h₁)

/-- For two copies of `H ≠ 0` the amplification is smaller than the matrix algebra. -/
theorem amplification_lt_matrixAlgebra [Nontrivial H] (M : VonNeumannAlgebra H) :
    amplification (Fin 2) M < matrixAlgebra (Fin 2) M :=
  lt_of_le_of_ne (amplification_le_matrixAlgebra M) fun h =>
    matrixUnit_notMem_amplification M (h ▸ matrixUnit_mem_matrixAlgebra M 0 0)

/-- The von Neumann algebra of all bounded operators on `H`. -/
noncomputable def bounded (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : VonNeumannAlgebra H :=
  ⟨⊤, by
    change Set.centralizer (Set.centralizer Set.univ) = Set.univ
    exact Set.eq_univ_of_univ_subset Set.subset_centralizer_centralizer⟩

/-- Over all bounded operators the matrix algebra consists of all bounded operators. -/
theorem matrixAlgebra_bounded : matrixAlgebra ι (bounded H) = bounded (lp (fun _ : ι => H) 2) :=
  SetLike.ext fun _ => ⟨fun _ => trivial, fun _ _ _ => trivial⟩

/-- Over the commutant of all bounded operators, which are the scalars, the matrix algebra does not
contain `x ⊕ x ⊕ ⋯` for an operator `x` that does not commute with some other operator. -/
theorem diagonal_notMem_matrixAlgebra [Nonempty ι] {x y : H →L[ℂ] H} (h : y * x ≠ x * y) :
    diagonal ι x ∉ matrixAlgebra ι (bounded H).commutant := fun hx =>
  h (VonNeumannAlgebra.mem_commutant_iff.1 ((diagonal_mem_matrixAlgebra_iff _ x).1 hx) y trivial)

end Published.VonNeumann.AmplificationSanity
