import Canon.Subfactor.Witnesses.MatrixHyperfinite
import Canon.Lemmas.Subfactor.RightDualBasis
import Canon.Lemmas.VonNeumann.SimpleFactor
import Canon.Lemmas.VonNeumann.TraceUnique

/-!
# Operators as matrices over an isometry family

An isometry family `v i : H → K` identifies the operators on `K` with the matrices of operators
on `H`: an operator `T` has the entries `entry v i j T`, and `ofEntries v A` is the operator with
the entries `A i j`.  This file holds the calculus of entries (sums, products, adjoints), and the
trace of the matrices over a von Neumann algebra with a trace: the normalised sum of the traces
of the diagonal entries, the only trace when the algebra is a factor.  Matrices over an algebra
that is mapped into the operators on `H` give operators on `K` (`ofMatrix`); this turns a simple
decomposition of operators into a decomposition of a bimodule with a right dual basis.

## Main statements

* `MatrixAmplification.entry_ofEntries`, `MatrixAmplification.ofEntries_entry`,
  `MatrixAmplification.ext_entry`: operators are their matrices of entries.
* `MatrixAmplification.entry_sum`: the entries of a finite sum (sums of two operators, products
  and adjoints are in `Canon.Subfactor.Witnesses.MatrixHyperfinite`).
* `MatrixAmplification.isTrace_matrices`, `MatrixAmplification.trace_matrices_eq`: the trace of
  the matrices over an algebra with a trace, and its uniqueness over a factor.
* `MatrixAmplification.exists_simple_submodules_of_ofMatrix`: minimal generating projections of
  the matrices that commute with the matrices of the left multiplications of a bimodule split the
  bimodule into simple sub-bimodules with scalar endomorphisms and positive ranks.
-/

namespace MatrixAmplification

open ContinuousLinearMap
open scoped TensorProduct

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator on `K` whose matrix entries with respect to an isometry family are the
operators `A i j`. -/
noncomputable def ofEntries (v : ι → H →L[ℂ] K) (A : ι → ι → H →L[ℂ] H) : K →L[ℂ] K :=
  ∑ i, ∑ j, v i ∘L A i j ∘L adjoint (v j)

variable {v : ι → H →L[ℂ] K}

/-- The operator with given entries acts on the range of `v j` through the column `j`. -/
theorem ofEntries_apply (hv : IsIsometryFamily v) (A : ι → ι → H →L[ℂ] H) (j : ι) (ξ : H) :
    ofEntries v A (v j ξ) = ∑ i, v i (A i j ξ) := by
  unfold ofEntries
  simp only [sum_apply, ContinuousLinearMap.comp_apply, hv.adjoint_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl]
  · intro l _ hl
    rw [if_neg hl, map_zero, map_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The entries of the operator with given entries. -/
theorem entry_ofEntries (hv : IsIsometryFamily v) (A : ι → ι → H →L[ℂ] H) (i j : ι) :
    entry v i j (ofEntries v A) = A i j := by
  ext ξ
  rw [entry_apply, ofEntries_apply hv, map_sum]
  simp only [hv.adjoint_apply]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro l _ hl
    rw [if_neg (Ne.symm hl)]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- An operator is the operator with its own entries. -/
theorem ofEntries_entry (hv : IsIsometryFamily v) (T : K →L[ℂ] K) :
    ofEntries v (fun i j => entry v i j T) = T :=
  hv.ext fun j ξ => (ofEntries_apply hv _ j ξ).trans (hv.apply_eq_sum_entry T j ξ).symm

/-- Operators with the same entries are equal. -/
theorem ext_entry (hv : IsIsometryFamily v) {S T : K →L[ℂ] K}
    (h : ∀ i j, entry v i j S = entry v i j T) : S = T := by
  rw [← ofEntries_entry hv S, ← ofEntries_entry hv T]
  exact congrArg (ofEntries v) (funext fun i => funext fun j => h i j)

omit [Fintype ι] [DecidableEq ι] in
/-- The entries of the zero operator. -/
theorem entry_zero (i j : ι) : entry v i j (0 : K →L[ℂ] K) = 0 := by
  unfold entry
  rw [zero_comp, comp_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- The entries of a finite sum. -/
theorem entry_sum {κ : Type*} (s : Finset κ) (i j : ι) (T : κ → K →L[ℂ] K) :
    entry v i j (∑ l ∈ s, T l) = ∑ l ∈ s, entry v i j (T l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, entry_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, entry_add, ih]

variable {M₀ : VonNeumannAlgebra H}

/-- The operator with entries in `M₀` lies in the matrices over `M₀`. -/
theorem mem_matrices_ofEntries (hv : IsIsometryFamily v) {A : ι → ι → H →L[ℂ] H}
    (hA : ∀ i j, A i j ∈ M₀) : ofEntries v A ∈ matrices v M₀ := by
  rw [mem_matrices_iff hv]
  intro i j
  rw [entry_ofEntries hv]
  exact hA i j

/-- The diagonal entry `i₀` of the coefficient `(i, i)` of an operator with respect to the matrix
units of an isometry family is the diagonal entry `i` of the operator. -/
theorem entry_coeff_unit (hv : IsIsometryFamily v) (i₀ i : ι) (T : K →L[ℂ] K) :
    entry v i₀ i₀ (coeff (unit v) i i T) = entry v i i T := by
  ext ξ
  unfold coeff
  rw [entry_sum, sum_apply, Finset.sum_eq_single i₀]
  · show adjoint (v i₀) (unit v i₀ i (T (unit v i i₀ (v i₀ ξ)))) = _
    rw [unit_apply hv, if_pos rfl]
    show adjoint (v i₀) (v i₀ (adjoint (v i) (T (v i ξ)))) = _
    rw [hv.adjoint_apply, if_pos rfl]
    rfl
  · intro l _ hl
    show adjoint (v i₀) (unit v l i (T (unit v i l (v i₀ ξ)))) = 0
    rw [unit_apply hv, if_neg hl, map_zero, map_zero, map_zero]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

/-- **The trace of the matrices.** For a trace `τ₀` of `M₀`, the normalised sum of the values of
`τ₀` at the diagonal entries is a trace of the matrices over `M₀`. -/
theorem isTrace_matrices (hv : IsIsometryFamily v) [Nonempty ι] {τ₀ : (H →L[ℂ] H) → ℂ}
    (hτ₀ : M₀.IsTrace τ₀) :
    (matrices v M₀).IsTrace fun T => (Fintype.card ι : ℂ)⁻¹ * ∑ i, τ₀ (entry v i i T) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h := isTrace_ampTrace (isMatrixUnits_unit hv) (unit_mem_matrices hv M₀)
    (isTrace_diagonal hv i₀ hτ₀)
  have e : ampTrace (unit v) (fun T => τ₀ (entry v i₀ i₀ T)) =
      fun T => (Fintype.card ι : ℂ)⁻¹ * ∑ i, τ₀ (entry v i i T) := by
    funext T
    unfold ampTrace
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    show τ₀ (entry v i₀ i₀ (coeff (unit v) i i T)) = _
    rw [entry_coeff_unit hv]
  rwa [e] at h

/-- The matrices over a factor form a factor. -/
theorem isFactor_matrices (hv : IsIsometryFamily v) [Nonempty ι] (hM₀ : M₀.IsFactorB) :
    (matrices v M₀).IsFactorB :=
  isFactor_of_unitsCommutant (isMatrixUnits_unit hv) (unit_mem_matrices hv M₀)
    (isFactor_diagonal hv hM₀)

/-- **Uniqueness of the trace of the matrices.** Over a factor `M₀` with a trace `τ₀`, every
trace of the matrices over `M₀` is the normalised sum of the values of `τ₀` at the diagonal
entries. -/
theorem trace_matrices_eq (hv : IsIsometryFamily v) [Nonempty ι] (hM₀ : M₀.IsFactorB)
    {τ₀ : (H →L[ℂ] H) → ℂ} (hτ₀ : M₀.IsTrace τ₀) {t : (K →L[ℂ] K) → ℂ}
    (ht : (matrices v M₀).IsTrace t) {T : K →L[ℂ] K} (hT : T ∈ matrices v M₀) :
    t T = (Fintype.card ι : ℂ)⁻¹ * ∑ i, τ₀ (entry v i i T) :=
  (isTrace_matrices hv hτ₀).eq_of_isFactor (isFactor_matrices hv hM₀) ht hT

section OfMatrix

variable {A : Type*} [Ring A] [Algebra ℂ A] (f : A →ₐ[ℂ] (H →L[ℂ] H))

/-- The operator on `K` whose entries with respect to an isometry family are the images under
`f` of the entries of a matrix over `A`. -/
noncomputable def ofMatrix (v : ι → H →L[ℂ] K) (f : A →ₐ[ℂ] (H →L[ℂ] H)) (q : Matrix ι ι A) :
    K →L[ℂ] K :=
  ofEntries v fun i j => f (q i j)

variable {f}

/-- The entries of the operator of a matrix. -/
theorem entry_ofMatrix (hv : IsIsometryFamily v) (q : Matrix ι ι A) (i j : ι) :
    entry v i j (ofMatrix v f q) = f (q i j) :=
  entry_ofEntries hv _ i j

/-- The operator of a product of matrices. -/
theorem ofMatrix_mul (hv : IsIsometryFamily v) (q q' : Matrix ι ι A) :
    ofMatrix v f (q * q') = ofMatrix v f q * ofMatrix v f q' := by
  refine ext_entry hv fun i j => ?_
  rw [entry_ofMatrix hv, entry_mul hv, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [entry_ofMatrix hv, entry_ofMatrix hv, map_mul]

/-- The operator of a multiple of a matrix. -/
theorem ofMatrix_smul (hv : IsIsometryFamily v) (c : ℂ) (q : Matrix ι ι A) :
    ofMatrix v f (c • q) = c • ofMatrix v f q := by
  refine ext_entry hv fun i j => ?_
  rw [entry_ofMatrix hv, entry_smul, entry_ofMatrix hv, Matrix.smul_apply, map_smul]

/-- The operator of the zero matrix. -/
theorem ofMatrix_zero (hv : IsIsometryFamily v) : ofMatrix v f (0 : Matrix ι ι A) = 0 := by
  refine ext_entry hv fun i j => ?_
  rw [entry_ofMatrix hv, entry_zero, Matrix.zero_apply, map_zero]

/-- The operator of a finite sum of matrices. -/
theorem ofMatrix_sum (hv : IsIsometryFamily v) {κ : Type*} (s : Finset κ)
    (q : κ → Matrix ι ι A) : ofMatrix v f (∑ l ∈ s, q l) = ∑ l ∈ s, ofMatrix v f (q l) := by
  refine ext_entry hv fun i j => ?_
  rw [entry_ofMatrix hv, entry_sum, Matrix.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun l _ => (entry_ofMatrix hv (q l) i j).symm

/-- Matrices with the same operator are equal when `f` is injective. -/
theorem ofMatrix_injective (hv : IsIsometryFamily v) (hf : Function.Injective f) :
    Function.Injective (ofMatrix v f) := by
  intro q q' h
  refine Matrix.ext fun i j => hf ?_
  rw [← entry_ofMatrix hv q, ← entry_ofMatrix hv q', h]

variable {N : VonNeumannAlgebra H}

/-- The operator of a matrix lies in the matrices over an algebra that contains the values of
`f`. -/
theorem ofMatrix_mem_matrices (hv : IsIsometryFamily v) (hfN : ∀ a, f a ∈ N)
    (q : Matrix ι ι A) : ofMatrix v f q ∈ matrices v N :=
  mem_matrices_ofEntries hv fun i j => hfN (q i j)

/-- Every operator of the matrices over the range of `f` is the operator of a matrix. -/
theorem exists_ofMatrix_eq (hv : IsIsometryFamily v) (hN : ∀ T ∈ N, ∃ a, f a = T)
    {T : K →L[ℂ] K} (hT : T ∈ matrices v N) : ∃ q : Matrix ι ι A, ofMatrix v f q = T := by
  choose a ha using fun i j => hN _ ((mem_matrices_iff hv).1 hT i j)
  refine ⟨Matrix.of a, ext_entry hv fun i j => ?_⟩
  rw [entry_ofMatrix hv]
  exact ha i j

end OfMatrix

section Decomposition

open MulOpposite

variable {M₁ : Type*} [Ring M₁] [Algebra ℂ M₁] {N₁ : Subalgebra ℂ M₁}
variable {X : Type*} [AddCommGroup X] [Module (↥N₁ ⊗[ℂ] (↥N₁)ᵐᵒᵖ) X] [Module ℂ X]
  [IsScalarTower ℂ (↥N₁ ⊗[ℂ] (↥N₁)ᵐᵒᵖ) X]
variable {N : VonNeumannAlgebra H}

/-- **From the simple decomposition of operators to the simple decomposition of a bimodule.**
Let `X` be a bimodule over an algebra `N₁` that `f` identifies with the von Neumann algebra `N`
with a trace, with a finite right dual basis `x`, `φ` whose matrices of left multiplications
are the matrices of `θ`. If `θ 1` is the sum of pairwise orthogonal nonzero projections `p i` of
the matrices over `N` that commute with `θ N`, are minimal and generating, then `X` is the
internal direct sum of simple sub-bimodules with scalar endomorphisms and with positive ranks. -/
theorem exists_simple_submodules_of_ofMatrix {x : ι → X} {φ : ι → X →+ ↥N₁}
    (hb : Subfactor.IsRightDualBasis (A := ↥N₁) N₁ le_rfl x φ) {τ : (H →L[ℂ] H) → ℂ}
    (hτ : N.IsTrace τ) {f : ↥N₁ →ₐ[ℂ] (H →L[ℂ] H)} (hf : Function.Injective f)
    (hfN : ∀ T, T ∈ N ↔ ∃ a, f a = T) (hv : IsIsometryFamily v)
    {θ : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hθ : ∀ a, θ (f a) = ofMatrix v f (Subfactor.leftMatrix N₁ x φ a))
    {s : ℕ} (p : Fin s → K →L[ℂ] K)
    (hp : ∀ i, IsStarProjection (p i) ∧ p i ∈ matrices v N ∧ p i ≠ 0 ∧
      ∀ a ∈ N, p i * θ a = θ a * p i)
    (horth : ∀ i j, i ≠ j → p i * p j = 0) (hsum : ∑ i, p i = θ 1)
    (hmin : ∀ i, ∀ c ∈ matrices v N, (∀ a ∈ N, c * θ a = θ a * c) →
      ∃ z : ℂ, p i * c * p i = z • p i)
    (hgen : ∀ i, ∀ z ∈ matrices v N, p i * z = z → z ≠ 0 →
      ∃ (m : ℕ) (a : Fin m → H →L[ℂ] H) (w : Fin m → K →L[ℂ] K),
        (∀ l, a l ∈ N) ∧ (∀ l, w l ∈ matrices v N) ∧ ∑ l, θ (a l) * z * w l = p i)
    {τ₁ : ↥N₁ →+ ℂ} (hτ₁ : ∀ a, τ₁ a = τ (f a)) :
    ∃ P : Fin s → Submodule (↥N₁ ⊗[ℂ] (↥N₁)ᵐᵒᵖ) X, iSupIndep P ∧ ⨆ i, P i = ⊤ ∧
      ∀ i, IsSimpleModule (↥N₁ ⊗[ℂ] (↥N₁)ᵐᵒᵖ) (P i) ∧
        (∀ g : P i →ₗ[↥N₁ ⊗[ℂ] (↥N₁)ᵐᵒᵖ] P i, ∃ z : ℂ, g = z • LinearMap.id) ∧
        ∃ ρ : ℝ, 0 < ρ ∧ Subfactor.HasRightRank (A := ↥N₁) N₁ le_rfl τ₁ (P i) (ρ : ℂ) := by
  have hfmem : ∀ a, f a ∈ N := fun a => (hfN _).2 ⟨a, rfl⟩
  have hinj := ofMatrix_injective (f := f) hv hf
  have hex : ∀ T ∈ matrices v N, ∃ q : Matrix ι ι ↥N₁, ofMatrix v f q = T := fun T hT =>
    exists_ofMatrix_eq hv (fun T hT => (hfN T).1 hT) hT
  choose q hq using fun i => hex (p i) (hp i).2.1
  obtain ⟨P, hind, htop, hP⟩ := Subfactor.exists_simple_decomposition_of_leftMatrix hb q
    (fun i a => hinj (by
      rw [ofMatrix_mul hv, ofMatrix_mul hv, hq, ← hθ]
      exact (hp i).2.2.2 _ (hfmem a)))
    (fun i => hinj (by
      rw [ofMatrix_mul hv, hq]
      exact (hp i).1.isIdempotentElem.eq))
    (fun i j hij => hinj (by rw [ofMatrix_mul hv, hq, hq, horth i j hij, ofMatrix_zero hv]))
    (hinj (by
      rw [ofMatrix_sum hv, ← hθ, map_one, ← hsum]
      exact Finset.sum_congr rfl fun i _ => hq i))
    (fun i h0 => (hp i).2.2.1 (by rw [← hq i, h0, ofMatrix_zero hv]))
    (fun i c hc => by
      obtain ⟨z, hz⟩ := hmin i (ofMatrix v f c) (ofMatrix_mem_matrices hv hfmem c) (fun a ha => by
        obtain ⟨a', rfl⟩ := (hfN a).1 ha
        rw [hθ, ← ofMatrix_mul hv, ← ofMatrix_mul hv, hc])
      refine ⟨z, hinj ?_⟩
      rw [ofMatrix_mul hv, ofMatrix_mul hv, ofMatrix_smul hv, hq, hz])
    (fun i z hz hz0 => by
      obtain ⟨m, a, w, ha, hw, haw⟩ := hgen i (ofMatrix v f z) (ofMatrix_mem_matrices hv hfmem z)
        (by rw [← hq i, ← ofMatrix_mul hv, hz])
        (fun h0 => hz0 (hinj (by rw [h0, ofMatrix_zero hv])))
      choose a' ha' using fun l => (hfN (a l)).1 (ha l)
      choose w' hw' using fun l => hex (w l) (hw l)
      refine ⟨m, a', w', hinj ?_⟩
      rw [ofMatrix_sum hv, hq, ← haw]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ofMatrix_mul hv, ofMatrix_mul hv, ← hθ, ha', hw'])
    τ₁
  refine ⟨P, hind, htop, fun i => ⟨(hP i).1, (hP i).2.1, ?_⟩⟩
  have hne : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    refine (hp i).2.2.1 (ext_entry hv fun j => (hι.false j).elim)
  have ht := isTrace_matrices hv hτ
  have h1 : star (p i) * p i = p i := by
    rw [(hp i).1.isSelfAdjoint.star_eq, (hp i).1.isIdempotentElem.eq]
  have h2 := ht.star_mul_self_nonneg (hp i).2.1
  rw [h1] at h2
  have h3 := ht.re_pos_of_isStarProjection (hp i).2.1 (hp i).1 (hp i).2.2.1
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set c : ℂ := (Fintype.card ι : ℂ)⁻¹ * ∑ j, τ (entry v j j (p i)) with hc
  have hcre : c = ((c.re : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
    · rw [Complex.ofReal_im]
      exact (Complex.nonneg_iff.1 h2).2.symm
  refine ⟨Fintype.card ι * c.re, mul_pos hcard h3, ?_⟩
  have e : ∑ j, τ₁ (q i j j) = ((Fintype.card ι * c.re : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← hcre, hc, Complex.ofReal_natCast, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hτ₁, ← entry_ofMatrix hv (q i) j j, hq]
  rw [← e]
  exact (hP i).2.2

end Decomposition

end MatrixAmplification
