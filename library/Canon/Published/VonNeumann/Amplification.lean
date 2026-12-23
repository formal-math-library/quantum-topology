/-
The amplification of a von Neumann algebra and the von Neumann algebra of matrices over it.
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# Amplifications and matrices over a von Neumann algebra

Let `M` be a von Neumann algebra on a Hilbert space `H` and let `ℓ²(ι, H)` be the Hilbert sum of
copies of `H` indexed by `ι`, which is `H ⊕ ⋯ ⊕ H` for finite `ι`.  An operator on `ℓ²(ι, H)` is a
square matrix of operators on `H`.  The diagonal matrices with one element of `M` repeated along
the diagonal form the amplification of `M`; the matrices with all entries in `M` form the matrix
algebra over `M`.  Both are von Neumann algebras: the commutant of the amplification of `M` is the
matrix algebra over the commutant of `M`.

## Main definitions

* `Published.VonNeumann.diagonal`: the operator `x ⊕ x ⊕ ⋯` on `ℓ²(ι, H)`.
* `Published.VonNeumann.entry`: the matrix entries of an operator on `ℓ²(ι, H)`.
* `Published.VonNeumann.amplification`: the amplification of a von Neumann algebra.
* `Published.VonNeumann.matrixAlgebra`: the matrices over a von Neumann algebra.
-/

open scoped ENNReal

noncomputable section

namespace Published.VonNeumann

variable (ι : Type*) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator `x ⊕ x ⊕ ⋯` on `ℓ²(ι, H)`: it applies `x` to every component. -/
def diagonal (x : H →L[ℂ] H) : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2 :=
  lp.mapCLM 2 (fun _ => x) (norm_nonneg x) fun _ => le_rfl

@[simp] theorem diagonal_apply (x : H →L[ℂ] H) (ξ : lp (fun _ : ι => H) 2) (i : ι) :
    diagonal ι x ξ i = x (ξ i) :=
  rfl

variable {ι}

open Classical in
/-- The entry in the row `i` and the column `j` of an operator on `ℓ²(ι, H)`: the component `i` of
its value at a vector that is concentrated in the component `j`. -/
def entry (T : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2) (i j : ι) : H →L[ℂ] H :=
  lp.evalCLM ℂ (fun _ : ι => H) 2 i ∘L T ∘L lp.singleContinuousLinearMap ℂ (fun _ : ι => H) 2 j

theorem entry_apply [inst : DecidableEq ι] (T : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2)
    (i j : ι) (ξ : H) : entry T i j ξ = T (lp.single 2 j ξ) i := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  rfl

/-- An operator on `ℓ²(ι, H)` is determined by its entries. -/
theorem ext_entry {S T : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2}
    (h : ∀ i j, entry S i j = entry T i j) : S = T := by
  classical
  refine lp.ext_continuousLinearMap (by simp) fun j => ?_
  ext ξ i
  have := congrArg (fun f : H →L[ℂ] H => f ξ) (h i j)
  simpa [entry_apply] using this

theorem diagonal_single [DecidableEq ι] (x : H →L[ℂ] H) (j : ι) (ξ : H) :
    diagonal ι x (lp.single 2 j ξ) = lp.single 2 j (x ξ) := by
  ext i
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

theorem entry_diagonal [DecidableEq ι] (x : H →L[ℂ] H) (i j : ι) :
    entry (diagonal ι x) i j = if i = j then x else 0 := by
  ext ξ
  by_cases h : i = j
  · subst h
    simp [entry_apply]
  · simp [entry_apply, h]

theorem entry_diagonal_mul (x : H →L[ℂ] H)
    (T : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2) (i j : ι) :
    entry (diagonal ι x * T) i j = x * entry T i j := by
  classical
  ext ξ
  simp [entry_apply]

theorem entry_mul_diagonal (x : H →L[ℂ] H)
    (T : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2) (i j : ι) :
    entry (T * diagonal ι x) i j = entry T i j * x := by
  classical
  ext ξ
  simp [entry_apply, diagonal_single]

/-- An operator commutes with `x ⊕ x ⊕ ⋯` exactly when all its entries commute with `x`. -/
theorem diagonal_mul_eq_iff (x : H →L[ℂ] H)
    (T : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2) :
    diagonal ι x * T = T * diagonal ι x ↔ ∀ i j, x * entry T i j = entry T i j * x := by
  refine ⟨fun h i j => ?_, fun h => ext_entry fun i j => ?_⟩
  · rw [← entry_diagonal_mul, h, entry_mul_diagonal]
  · rw [entry_diagonal_mul, h, entry_mul_diagonal]

/-- The operator on `ℓ²(ι, H)` that moves the component `j` to the component `i` and forgets the
other components. -/
def matrixUnit [DecidableEq ι] (i j : ι) : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2 :=
  lp.singleContinuousLinearMap ℂ (fun _ : ι => H) 2 i ∘L lp.evalCLM ℂ (fun _ : ι => H) 2 j

@[simp] theorem matrixUnit_apply [DecidableEq ι] (i j : ι) (ξ : lp (fun _ : ι => H) 2) :
    matrixUnit i j ξ = lp.single 2 i (ξ j) :=
  rfl

theorem entry_matrixUnit [DecidableEq ι] (i j k l : ι) :
    entry (matrixUnit i j : lp (fun _ : ι => H) 2 →L[ℂ] _) k l =
      if k = i ∧ l = j then 1 else 0 := by
  ext ξ
  by_cases hk : k = i <;> by_cases hl : j = l <;> simp [entry_apply, hk, hl, eq_comm]

variable [CompleteSpace H]

theorem star_diagonal (x : H →L[ℂ] H) : star (diagonal ι x) = diagonal ι (star x) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro ξ η
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- An operator commutes with `x ⊕ x ⊕ ⋯` for every `x` in `M` exactly when all its entries are in
the commutant of `M`. -/
theorem mem_centralizer_diagonal_iff (M : VonNeumannAlgebra H)
    (T : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2) :
    T ∈ Set.centralizer (diagonal ι '' (M : Set (H →L[ℂ] H))) ↔
      ∀ i j, entry T i j ∈ M.commutant := by
  simp only [Set.mem_centralizer_iff, Set.forall_mem_image, diagonal_mul_eq_iff,
    VonNeumannAlgebra.mem_commutant_iff, SetLike.mem_coe]
  exact ⟨fun h i j x hx => h hx i j, fun h x hx i j => h i j x hx⟩

variable (ι)

/-- An operator that commutes with everything that commutes with the operators `x ⊕ x ⊕ ⋯` for `x`
in `M` is itself of this form. -/
theorem centralizer_centralizer_diagonal (M : VonNeumannAlgebra H) :
    Set.centralizer (Set.centralizer (diagonal ι '' (M : Set (H →L[ℂ] H)))) =
      diagonal ι '' (M : Set (H →L[ℂ] H)) := by
  classical
  refine subset_antisymm (fun T hT => ?_) Set.subset_centralizer_centralizer
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨a⟩⟩
  · exact ⟨1, one_mem M, ext_entry fun i => isEmptyElim i⟩
  have hunit : ∀ i j : ι, matrixUnit i j * T = T * matrixUnit i j := fun i j =>
    hT _ ((mem_centralizer_diagonal_iff M _).2 fun k l => by
      rw [entry_matrixUnit]
      split_ifs
      · exact one_mem M.commutant
      · exact zero_mem M.commutant)
  have key : ∀ i j (ξ : H), T (lp.single 2 j ξ) i = if i = j then entry T a a ξ else 0 := by
    intro i j ξ
    have h := congrArg (fun S : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2 =>
      S (lp.single 2 a ξ) i) (hunit j a)
    simp only [mul_apply_eq_comp, matrixUnit_apply, lp.single_apply] at h
    rw [Pi.single_eq_same] at h
    rw [← h, entry_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  refine ⟨entry T a a, ?_, ext_entry fun i j => ?_⟩
  · rw [← VonNeumannAlgebra.commutant_commutant M]
    refine VonNeumannAlgebra.mem_commutant_iff.2 fun y hy => ?_
    have h := hT (diagonal ι y) ((mem_centralizer_diagonal_iff M _).2 fun i j => by
      rw [entry_diagonal]
      split_ifs
      · exact hy
      · exact zero_mem M.commutant)
    exact (diagonal_mul_eq_iff y T).1 h a a
  · ext ξ
    rw [entry_diagonal, entry_apply, key]
    split_ifs <;> rfl

/-- The map `x ↦ x ⊕ x ⊕ ⋯`, a homomorphism of `*`-algebras. -/
def diagonalHom : (H →L[ℂ] H) →⋆ₐ[ℂ] (lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2) where
  toFun := diagonal ι
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' x := (star_diagonal x).symm

/-- The **amplification** of a von Neumann algebra `M` on `H`: the operators `x ⊕ x ⊕ ⋯` on the
Hilbert sum `ℓ²(ι, H)` of copies of `H`, for `x` in `M`.

See more: banica-principles-operator-algebras p.113
See more: standard notion (Jones, Von Neumann Algebras, §§3.2–3.3)
Convention: the number of copies is the cardinality of any set `ι`, finite or infinite, where the first source has finitely many. -/
def amplification (M : VonNeumannAlgebra H) : VonNeumannAlgebra (lp (fun _ : ι => H) 2) where
  toStarSubalgebra := M.toStarSubalgebra.map (diagonalHom ι)
  centralizer_centralizer' := centralizer_centralizer_diagonal ι M

/-- The operators on `ℓ²(ι, H)` whose entries lie in `M` are those that commute with the operators
`x ⊕ x ⊕ ⋯` for `x` in the commutant of `M`. -/
theorem setOf_forall_entry_mem (M : VonNeumannAlgebra H) :
    {T : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2 | ∀ i j, entry T i j ∈ M} =
      StarSubalgebra.centralizer ℂ (diagonal ι '' (M.commutant : Set (H →L[ℂ] H))) := by
  ext T
  have hstar : star (diagonal ι '' (M.commutant : Set (H →L[ℂ] H))) ⊆
      diagonal ι '' (M.commutant : Set (H →L[ℂ] H)) := by
    rintro S ⟨x, hx, h⟩
    exact ⟨star x, star_mem hx, by rw [← star_diagonal, h, star_star]⟩
  rw [StarSubalgebra.coe_centralizer, Set.union_eq_self_of_subset_right hstar]
  refine Iff.trans ?_ (mem_centralizer_diagonal_iff M.commutant T).symm
  rw [VonNeumannAlgebra.commutant_commutant]
  rfl

/-- The **matrix algebra** over a von Neumann algebra `M` on `H`: the operators on the Hilbert sum
`ℓ²(ι, H)` of copies of `H` all of whose matrix entries lie in `M`.  It is also written
`M ⊗ B(ℓ²(ι))` and, for `n` copies, `M_n(M)`.

See more: banica-principles-operator-algebras p.113
See more: standard notion (Anantharaman and Popa, An introduction to II1 factors (draft), Examples 5.1.1 (b);
Jones, Von Neumann Algebras, 4.3)
Convention: the number of copies is the cardinality of any set `ι`, finite or infinite, where the first source has finitely many. -/
def matrixAlgebra (M : VonNeumannAlgebra H) : VonNeumannAlgebra (lp (fun _ : ι => H) 2) where
  toStarSubalgebra := StarSubalgebra.copy _ {T | ∀ i j, entry T i j ∈ M}
    (setOf_forall_entry_mem ι M)
  centralizer_centralizer' := by
    rw [StarSubalgebra.copy_eq]
    exact Set.centralizer_centralizer_centralizer _

end Published.VonNeumann
