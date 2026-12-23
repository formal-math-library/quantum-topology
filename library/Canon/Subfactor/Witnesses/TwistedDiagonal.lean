import Canon.Subfactor.Witnesses.MatrixHyperfinite
import Canon.Subfactor.Witnesses.SymmetricWreath

/-!
# A subfactor of index four twisted by an outer automorphism

For a factor `M₀` of type II₁ and a unitary `U` that normalises it, the map
`x ↦ diag(x, U x U⋆)` embeds `M₀` in the `2 × 2` matrices over `M₀`, with index `4`. When no
power of the automorphism `x ↦ U x U⋆` is inner, this is the classical subfactor of index four
without finite depth.

The inclusion is realised on a Hilbert sum of copies of `H`: the small algebra is the diagonal
copy `diagonal v M₀` of `M₀` with respect to an isometry family `v`, and the large one is the
algebra `matrices (twist v U n) M₀` of the matrices over `M₀` with respect to the family
`v i ∘ (U ^ n i)⋆`, twisted by powers of `U`. In the twisted coordinates the diagonal copy
consists of the diagonal matrices with entries `U ^ n i * x * (U ^ n i)⋆`.

## Main results

* `MatrixAmplification.jonesIndex_diagonal_matrices_twist`: the index is `(card ι) ^ 2`.
* `MatrixAmplification.exists_algEquiv_twist`: conjugation by the diagonal operator of `U` is an
  automorphism `Θ` of the large algebra that preserves the small one, a matrix unit `w`
  intertwines the small algebra with its image under `Θ`, and an entry map `F` shows that the
  tensor powers of `w` over the small algebra do not vanish.
* `MatrixAmplification.exists_algEquiv_twist_dual`: the same automorphism `Θ` with the data on
  the side of the large algebra: the matrix units give a basis of the large algebra over the
  small one that `Θ` fixes, and no power of `Θ` is inner on the large algebra.
* `GroupVonNeumann.eq_zero_of_forall_mul_eq_mul_conj`: conjugation by a left translation outside
  a subgroup `Λ` is not inner on `L(Λ)`, under a condition of infinite conjugacy classes.
* `GroupVonNeumann.exists_twist_groupVN_dual`,
  `GroupVonNeumann.exists_twist_groupVN_valAffine_dual`: the example given by a normal subgroup
  of the affine group of the rational line and the homothety of ratio `2`, with the data on both
  sides; `GroupVonNeumann.exists_twist_groupVN`, `GroupVonNeumann.exists_twist_groupVN_valAffine`
  keep the side of the small algebra only.
-/

open scoped ENNReal
open ContinuousLinearMap

namespace MatrixAmplification

section Twist

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {v : ι → H →L[ℂ] K} {U : H →L[ℂ] H} {M₀ : VonNeumannAlgebra H}

/-- The powers of a unitary operator are unitary. -/
theorem star_pow_mul_pow (hU : star U * U = 1) (hU' : U * star U = 1) (k : ℕ) :
    star (U ^ k) * U ^ k = 1 ∧ U ^ k * star (U ^ k) = 1 :=
  pow_mem (show U ∈ unitary (H →L[ℂ] H) from ⟨hU, hU'⟩) k

/-- If conjugation by `U` maps `M₀` into itself, so does conjugation by the powers of `U`. -/
theorem pow_mul_mul_star_pow_mem (hM₀ : ∀ x ∈ M₀, U * x * star U ∈ M₀) (k : ℕ)
    {x : H →L[ℂ] H} (hx : x ∈ M₀) : U ^ k * x * star (U ^ k) ∈ M₀ := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have h : U ^ (k + 1) * x * star (U ^ (k + 1)) = U * (U ^ k * x * star (U ^ k)) * star U := by
      rw [show star (U ^ (k + 1)) = star (U ^ k) * star U by rw [pow_succ', star_mul], pow_succ']
      simp only [mul_assoc]
    rw [h]
    exact hM₀ _ ih

/-- If conjugation by the adjoint of `U` maps `M₀` into itself, so does conjugation by the
adjoints of the powers of `U`. -/
theorem star_pow_mul_mul_pow_mem (hM₀' : ∀ x ∈ M₀, star U * x * U ∈ M₀) (k : ℕ)
    {x : H →L[ℂ] H} (hx : x ∈ M₀) : star (U ^ k) * x * U ^ k ∈ M₀ := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have h : star (U ^ (k + 1)) * x * U ^ (k + 1) = star U * (star (U ^ k) * x * U ^ k) * U := by
      rw [show star (U ^ (k + 1)) = star U * star (U ^ k) by rw [pow_succ, star_mul], pow_succ]
      simp only [mul_assoc]
    rw [h]
    exact hM₀' _ ih

/-- The isometry family `v` twisted by powers of an operator `U` on `H`: the isometry `v i` is
composed with the adjoint of `U ^ n i`. With respect to the twisted family, the diagonal operator
with all entries `x` has the entries `U ^ n i * x * (U ^ n i)⋆` on the diagonal. -/
noncomputable def twist (v : ι → H →L[ℂ] K) (U : H →L[ℂ] H) (n : ι → ℕ) (i : ι) : H →L[ℂ] K :=
  v i ∘L star (U ^ n i)

omit [Fintype ι] [DecidableEq ι] in
/-- The adjoint of a twisted isometry. -/
theorem adjoint_twist (n : ι → ℕ) (i : ι) :
    ContinuousLinearMap.adjoint (twist v U n i) =
      (U ^ n i) ∘L ContinuousLinearMap.adjoint (v i) := by
  unfold twist
  rw [adjoint_comp, star_eq_adjoint, adjoint_adjoint]

/-- Twisting an isometry family by the powers of a unitary operator gives an isometry family. -/
theorem isIsometryFamily_twist (hv : IsIsometryFamily v) (hU : star U * U = 1)
    (hU' : U * star U = 1) (n : ι → ℕ) : IsIsometryFamily (twist v U n) := by
  constructor
  · intro i j
    ext ξ
    rw [adjoint_twist]
    show (U ^ n i) (ContinuousLinearMap.adjoint (v i) (v j (star (U ^ n j) ξ))) = _
    rw [hv.adjoint_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl]
      exact congrArg (fun A : H →L[ℂ] H => A ξ) (star_pow_mul_pow hU hU' (n i)).2
    · rw [if_neg hij, if_neg hij, map_zero, zero_apply]
  · ext η
    rw [sum_apply, one_apply_eq_self, ← hv.sum_apply η]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [adjoint_twist, hv.sum_apply η]
    show v i (star (U ^ n i) ((U ^ n i) (ContinuousLinearMap.adjoint (v i) η))) = _
    exact congrArg (fun A : H →L[ℂ] H => v i (A (ContinuousLinearMap.adjoint (v i) η)))
      (star_pow_mul_pow hU hU' (n i)).1

omit [Fintype ι] [DecidableEq ι] in
/-- The matrix entries with respect to the twisted family. -/
theorem entry_twist (n : ι → ℕ) (i j : ι) (T : K →L[ℂ] K) :
    entry (twist v U n) i j T = U ^ n i * entry v i j T * star (U ^ n j) := by
  ext ξ
  rw [entry_apply, adjoint_twist]
  rfl

/-- The matrix entries of a product with a diagonal operator on the left. -/
theorem entry_diag_mul (hv : IsIsometryFamily v) (i j : ι) (a : H →L[ℂ] H) (T : K →L[ℂ] K) :
    entry v i j (diag v a * T) = a * entry v i j T := by
  ext ξ
  rw [entry_apply, mul_apply_eq_comp, adjoint_diag_apply hv]
  rfl

/-- The matrix entries of a product with a diagonal operator on the right. -/
theorem entry_mul_diag (hv : IsIsometryFamily v) (i j : ι) (T : K →L[ℂ] K) (b : H →L[ℂ] H) :
    entry v i j (T * diag v b) = entry v i j T * b := by
  ext ξ
  rw [entry_apply, mul_apply_eq_comp, diag_apply hv]
  rfl

/-- The diagonal copy of `M₀` with respect to an isometry family is contained in the matrices
over `M₀` with respect to the family twisted by the powers of a unitary that normalises `M₀`. -/
theorem diagonal_le_matrices_twist (hv : IsIsometryFamily v) [Nonempty ι] (hU : star U * U = 1)
    (hU' : U * star U = 1) (hM₀ : ∀ x ∈ M₀, U * x * star U ∈ M₀) (n : ι → ℕ) :
    diagonal v M₀ ≤ matrices (twist v U n) M₀ := by
  intro T hT
  obtain ⟨x, hx, rfl⟩ := (mem_diagonal_iff hv).mp hT
  rw [mem_matrices_iff (isIsometryFamily_twist hv hU hU' n)]
  intro i j
  rw [entry_twist, entry_diag hv]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    exact pow_mul_mul_star_pow_mem hM₀ _ hx
  · rw [if_neg hij, mul_zero, zero_mul]
    exact zero_mem _

/-- The action of a matrix unit of the twisted family on the range of `v k`. -/
theorem unit_twist_apply (hv : IsIsometryFamily v) (n : ι → ℕ) (i j k : ι) (ξ : H) :
    unit (twist v U n) i j (v k ξ) =
      if j = k then v i (star (U ^ n i) ((U ^ n j) ξ)) else 0 := by
  show twist v U n i (ContinuousLinearMap.adjoint (twist v U n j) (v k ξ)) = _
  rw [adjoint_twist]
  show v i (star (U ^ n i) ((U ^ n j) (ContinuousLinearMap.adjoint (v j) (v k ξ)))) = _
  rw [hv.adjoint_apply]
  by_cases hjk : j = k
  · rw [if_pos hjk, if_pos hjk]
  · rw [if_neg hjk, if_neg hjk, map_zero, map_zero, map_zero]

/-- **A dual basis for the twisted inclusion.** The matrix units of the twisted family form a
finite dual basis of the matrices over `M₀`, with respect to the twisted family, as a left module
over the diagonal copy of `M₀` with respect to the original family. -/
theorem isDualBasis_twist (hv : IsIsometryFamily v) [Nonempty ι] (hU : star U * U = 1)
    (hU' : U * star U = 1) (hM₀' : ∀ x ∈ M₀, star U * x * U ∈ M₀) (n : ι → ℕ) {m : ℕ}
    (φ : Fin m ≃ ι × ι) :
    VonNeumannAlgebra.IsDualBasis (diagonal v M₀) (matrices (twist v U n) M₀)
      (fun k => unit (twist v U n) (φ k).1 (φ k).2)
      (fun k T => diag v (entry v (φ k).1 (φ k).2 T * star (U ^ n (φ k).2) * U ^ n (φ k).1)) := by
  have hv' := isIsometryFamily_twist hv hU hU' n
  have hp := star_pow_mul_pow hU hU'
  refine ⟨fun k => unit_mem_matrices hv' M₀ _ _, fun k T hT => ?_, fun k S _ T _ => ?_,
    fun k a ha T _ => ?_, fun T _ => ?_⟩
  · have h : entry v (φ k).1 (φ k).2 T * star (U ^ n (φ k).2) * U ^ n (φ k).1 =
        star (U ^ n (φ k).1) * entry (twist v U n) (φ k).1 (φ k).2 T * U ^ n (φ k).1 := by
      rw [entry_twist]
      simp only [← mul_assoc]
      rw [(hp (n (φ k).1)).1, one_mul]
    show diag v (entry v (φ k).1 (φ k).2 T * star (U ^ n (φ k).2) * U ^ n (φ k).1) ∈ _
    rw [h]
    exact (mem_diagonal_iff hv).mpr
      ⟨_, star_pow_mul_mul_pow_mem hM₀' _ ((mem_matrices_iff hv').mp hT _ _), rfl⟩
  · show diag v (entry v (φ k).1 (φ k).2 (S + T) * star (U ^ n (φ k).2) * U ^ n (φ k).1) = _
    rw [entry_add, add_mul, add_mul, diag_add hv]
  · obtain ⟨x, -, rfl⟩ := (mem_diagonal_iff hv).mp ha
    show diag v (entry v (φ k).1 (φ k).2 (diag v x * T) * star (U ^ n (φ k).2) * U ^ n (φ k).1) =
      diag v x * diag v (entry v (φ k).1 (φ k).2 T * star (U ^ n (φ k).2) * U ^ n (φ k).1)
    rw [entry_diag_mul hv, diag_mul hv]
    simp only [mul_assoc]
  · rw [φ.sum_comp (fun p : ι × ι => diag v (entry v p.1 p.2 T * star (U ^ n p.2) * U ^ n p.1) *
      unit (twist v U n) p.1 p.2), Fintype.sum_prod_type]
    refine hv.ext fun l ξ => ?_
    rw [hv.apply_eq_sum_entry T l ξ, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_apply, Finset.sum_eq_single l]
    · rw [mul_apply_eq_comp, unit_twist_apply hv, if_pos rfl, diag_apply hv]
      have h : entry v i l T * star (U ^ n l) * U ^ n i * star (U ^ n i) * U ^ n l =
          entry v i l T := by
        rw [mul_assoc (entry v i l T * star (U ^ n l)), (hp (n i)).2, mul_one, mul_assoc,
          (hp (n l)).1, mul_one]
      exact congrArg (fun A : H →L[ℂ] H => v i (A ξ)) h
    · intro j _ hjl
      rw [mul_apply_eq_comp, unit_twist_apply hv, if_neg hjl, map_zero]
    · intro h
      exact absurd (Finset.mem_univ l) h

/-- **The index of the twisted inclusion.** For an algebra `M₀` with a trace and a unitary `U`
that normalises it, the index of the diagonal copy of `M₀` inside the `ι × ι` matrices over `M₀`
with respect to the family twisted by powers of `U` is `(card ι) ^ 2`. -/
theorem jonesIndex_diagonal_matrices_twist (hv : IsIsometryFamily v) [Nonempty ι]
    (hU : star U * U = 1) (hU' : U * star U = 1) (hM₀ : ∀ x ∈ M₀, U * x * star U ∈ M₀)
    (hM₀' : ∀ x ∈ M₀, star U * x * U ∈ M₀) (n : ι → ℕ) (hτ : ∃ τ₀, M₀.IsTrace τ₀) :
    VonNeumannAlgebra.jonesIndex (diagonal v M₀) (matrices (twist v U n) M₀)
      = (Fintype.card ι : ℝ≥0∞) ^ 2 := by
  obtain ⟨τ₀, hτ₀⟩ := hτ
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hι : Nonempty ι := ⟨i₀⟩
  have hp := star_pow_mul_pow hU hU'
  have h := VonNeumannAlgebra.jonesIndex_eq_of_isDualBasis
    (diagonal_le_matrices_twist hv hU hU' hM₀ n) ⟨_, isTrace_diagonal hv i₀ hτ₀⟩
    (isDualBasis_twist hv hU hU' hM₀' n (Fintype.equivFin (ι × ι)).symm)
    ((Fintype.card ι : ℝ) ^ 2) ?_
  · rw [h, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · intro τ hτ
    have key : ∀ i j : ι,
        diag v (entry v i j (unit (twist v U n) i j) * star (U ^ n j) * U ^ n i) = 1 := by
      intro i j
      have h1 : entry v i j (unit (twist v U n) i j) = star (U ^ n i) * U ^ n j := by
        ext ξ
        rw [entry_apply, unit_twist_apply hv, if_pos rfl, hv.adjoint_apply, if_pos rfl]
        rfl
      rw [h1, mul_assoc (star (U ^ n i)), (hp (n j)).2, mul_one, (hp (n i)).1, diag_one hv]
    simp_rw [key, hτ.map_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod]
    push_cast
    ring

/-- For `n i₁ = n i₀ + 1`, the matrix unit of the twisted family at `(i₁, i₀)` is the matrix unit
of the original family followed by the diagonal operator of `U⋆`. -/
theorem unit_twist_of_succ (hv : IsIsometryFamily v) (hU : star U * U = 1) (hU' : U * star U = 1)
    {n : ι → ℕ} {i₀ i₁ : ι} (hn : n i₁ = n i₀ + 1) :
    unit (twist v U n) i₁ i₀ = unit v i₁ i₀ * diag v (star U) := by
  refine hv.ext fun k ξ => ?_
  rw [unit_twist_apply hv, mul_apply_eq_comp, diag_apply hv, unit_apply hv]
  by_cases hk : i₀ = k
  · rw [if_pos hk, if_pos hk]
    have h : star (U ^ n i₁) * U ^ n i₀ = star U := by
      rw [hn, pow_succ, star_mul, mul_assoc, (star_pow_mul_pow hU hU' (n i₀)).1, mul_one]
    exact congrArg (fun A : H →L[ℂ] H => v i₁ (A ξ)) h
  · rw [if_neg hk, if_neg hk]

/-- A unitary commutes with the adjoints of its powers. -/
theorem self_mul_star_pow (hU : star U * U = 1) (hU' : U * star U = 1) (k : ℕ) :
    U * star (U ^ k) = star (U ^ k) * U := by
  have hp := star_pow_mul_pow hU hU' k
  calc U * star (U ^ k) = star (U ^ k) * U ^ k * (U * star (U ^ k)) := by rw [hp.1, one_mul]
    _ = star (U ^ k) * (U ^ k * U) * star (U ^ k) := by simp only [mul_assoc]
    _ = star (U ^ k) * (U * U ^ k) * star (U ^ k) := by rw [(Commute.pow_self U k).eq]
    _ = star (U ^ k) * U * (U ^ k * star (U ^ k)) := by simp only [mul_assoc]
    _ = star (U ^ k) * U := by rw [hp.2, mul_one]

/-- A diagonal operator of the original family acts on the range of a twisted isometry through
the conjugate of its entry by the corresponding power of `U`. -/
theorem diag_apply_twist (hv : IsIsometryFamily v) (hU : star U * U = 1) (hU' : U * star U = 1)
    (n : ι → ℕ) (y : H →L[ℂ] H) (k : ι) (ξ : H) :
    diag v y (twist v U n k ξ) = twist v U n k ((U ^ n k * y * star (U ^ n k)) ξ) := by
  show diag v y (v k (star (U ^ n k) ξ)) =
    v k (star (U ^ n k) ((U ^ n k * y * star (U ^ n k)) ξ))
  rw [diag_apply hv]
  have h : star (U ^ n k) * (U ^ n k * y * star (U ^ n k)) = y * star (U ^ n k) := by
    rw [← mul_assoc, ← mul_assoc, (star_pow_mul_pow hU hU' (n k)).1, one_mul]
  exact congrArg (fun A : H →L[ℂ] H => v k (A ξ)) h.symm

/-- The diagonal operator of `U` is the same for the original and for the twisted family. -/
theorem diag_twist_self (hv : IsIsometryFamily v) (hU : star U * U = 1) (hU' : U * star U = 1)
    (n : ι → ℕ) : diag (twist v U n) U = diag v U := by
  have hv' := isIsometryFamily_twist hv hU hU' n
  refine hv'.ext fun k ξ => ?_
  rw [diag_apply hv', diag_apply_twist hv hU hU']
  have h : U ^ n k * U * star (U ^ n k) = U := by
    rw [(Commute.pow_self U (n k)).eq, mul_assoc, (star_pow_mul_pow hU hU' (n k)).2, mul_one]
  rw [h]

/-- The matrix units of the twisted family commute with the diagonal operator of `U`. -/
theorem unit_twist_mul_diag (hv : IsIsometryFamily v) (hU : star U * U = 1)
    (hU' : U * star U = 1) (n : ι → ℕ) (i j : ι) :
    unit (twist v U n) i j * diag v U = diag v U * unit (twist v U n) i j := by
  rw [← diag_twist_self hv hU hU' n]
  exact unit_mul_diag (isIsometryFamily_twist hv hU hU' n) i j U

/-- The twisted matrix entries of the conjugate of an operator by the diagonal operator of
`U`. -/
theorem entry_twist_diag_mul_mul_star_diag (hv : IsIsometryFamily v) (hU : star U * U = 1)
    (hU' : U * star U = 1) (n : ι → ℕ) (i j : ι) (T : K →L[ℂ] K) :
    entry (twist v U n) i j (diag v U * T * star (diag v U)) =
      U * entry (twist v U n) i j T * star U := by
  have hv' := isIsometryFamily_twist hv hU hU' n
  rw [← diag_twist_self hv hU hU' n, star_diag, entry_mul_diag hv', entry_diag_mul hv']

/-- Conjugation by the diagonal operator of a unitary that normalises `M₀` maps the matrices over
`M₀`, with respect to the twisted family, into themselves. -/
theorem diag_mul_mul_diag_star_mem_matrices_twist (hv : IsIsometryFamily v) (hU : star U * U = 1)
    (hU' : U * star U = 1) (hM₀ : ∀ x ∈ M₀, U * x * star U ∈ M₀) (n : ι → ℕ) {T : K →L[ℂ] K}
    (hT : T ∈ matrices (twist v U n) M₀) :
    diag v U * T * star (diag v U) ∈ matrices (twist v U n) M₀ := by
  have hv' := isIsometryFamily_twist hv hU hU' n
  rw [mem_matrices_iff hv'] at hT ⊢
  intro i j
  rw [entry_twist_diag_mul_mul_star_diag hv hU hU']
  exact hM₀ _ (hT i j)

/-- Conjugation by the adjoint of the diagonal operator of a unitary that normalises `M₀` maps
the matrices over `M₀`, with respect to the twisted family, into themselves. -/
theorem star_diag_mul_mul_diag_mem_matrices_twist (hv : IsIsometryFamily v) (hU : star U * U = 1)
    (hU' : U * star U = 1) (hM₀' : ∀ x ∈ M₀, star U * x * U ∈ M₀) (n : ι → ℕ) {T : K →L[ℂ] K}
    (hT : T ∈ matrices (twist v U n) M₀) :
    star (diag v U) * T * diag v U ∈ matrices (twist v U n) M₀ := by
  have hv' := isIsometryFamily_twist hv hU hU' n
  rw [mem_matrices_iff hv'] at hT ⊢
  intro i j
  rw [← diag_twist_self hv hU hU' n, star_diag, entry_mul_diag hv', entry_diag_mul hv']
  exact hM₀' _ (hT i j)

/-- Conjugation by a unitary operator `V` that normalises the von Neumann algebra `M`, as an
automorphism of the algebra of the operators of `M`. -/
noncomputable def conjAlgEquiv (M : VonNeumannAlgebra K) (V : K →L[ℂ] K) (hV : star V * V = 1)
    (hV' : V * star V = 1) (h₁ : ∀ T ∈ M, V * T * star V ∈ M)
    (h₂ : ∀ T ∈ M, star V * T * V ∈ M) : ↥M.toSubalgebra ≃ₐ[ℂ] ↥M.toSubalgebra where
  toFun T := ⟨V * T.1 * star V, h₁ T.1 T.2⟩
  invFun T := ⟨star V * T.1 * V, h₂ T.1 T.2⟩
  left_inv T := Subtype.ext (by
    show star V * (V * T.1 * star V) * V = T.1
    rw [← mul_assoc, ← mul_assoc, hV, one_mul, mul_assoc, hV, mul_one])
  right_inv T := Subtype.ext (by
    show V * (star V * T.1 * V) * star V = T.1
    rw [← mul_assoc, ← mul_assoc, hV', one_mul, mul_assoc, hV', mul_one])
  map_mul' S T := Subtype.ext (by
    show V * (S.1 * T.1) * star V = V * S.1 * star V * (V * T.1 * star V)
    rw [mul_assoc (V * S.1) (star V), ← mul_assoc (star V), ← mul_assoc (star V), hV, one_mul]
    simp only [mul_assoc])
  map_add' S T := Subtype.ext (by
    show V * (S.1 + T.1) * star V = V * S.1 * star V + V * T.1 * star V
    rw [mul_add, add_mul])
  commutes' c := Subtype.ext (by
    show V * (algebraMap ℂ (K →L[ℂ] K) c) * star V = algebraMap ℂ (K →L[ℂ] K) c
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, hV'])

/-- **The twisted diagonal inclusion.** Let `U` be a unitary operator that normalises `M₀`, let
`N` be the diagonal copy of `M₀` with respect to an isometry family `v` and `M` the matrices over
`M₀` with respect to the family twisted by the powers `U ^ n i`, with `n i₁ = n i₀ + 1` for two
indices: in the twisted coordinates, `N` consists of the diagonal matrices with entries
`U ^ n i * x * (U ^ n i)⋆`, for `x` in `M₀`. Then conjugation by the diagonal operator of `U` is
an automorphism `Θ` of `M` that maps `N` onto itself, the matrix unit `w` at `(i₁, i₀)` satisfies
`a w = w Θ(a)` for `a` in `N`, and the map `F` that sends `T` to the diagonal operator of `U`
times the entry of `T` at `(i₁, i₀)` satisfies `F (a T) = Θ(a) F(T)`, `F (T a) = F(T) a` and
`F w = 1`. If no `y ≠ 0` in `M₀` has `x y = y U ^ d x (U ^ d)⋆` for all `x` in `M₀`, for
`d ≥ 1`, then no `b ≠ 0` in `N` has `a b = b Θ^d(a)` for all `a` in `N`. -/
theorem exists_algEquiv_twist (hv : IsIsometryFamily v) [Nonempty ι] (hU : star U * U = 1)
    (hU' : U * star U = 1) (hM₀ : ∀ x ∈ M₀, U * x * star U ∈ M₀)
    (hM₀' : ∀ x ∈ M₀, star U * x * U ∈ M₀) {n : ι → ℕ} {i₀ i₁ : ι} (hn : n i₁ = n i₀ + 1)
    (hout : ∀ d : ℕ, d ≠ 0 → ∀ y ∈ M₀,
      (∀ x ∈ M₀, x * y = y * (U ^ d * x * star (U ^ d))) → y = 0) :
    ∃ (Θ : ↥(matrices (twist v U n) M₀).toSubalgebra ≃ₐ[ℂ]
        ↥(matrices (twist v U n) M₀).toSubalgebra)
      (w : ↥(matrices (twist v U n) M₀).toSubalgebra)
      (F : ↥(matrices (twist v U n) M₀).toSubalgebra →ₗ[ℂ]
        ↥(matrices (twist v U n) M₀).toSubalgebra),
      (∀ a ∈ Subalgebra.comap (matrices (twist v U n) M₀).toSubalgebra.val
          (diagonal v M₀).toSubalgebra,
        Θ a ∈ Subalgebra.comap (matrices (twist v U n) M₀).toSubalgebra.val
          (diagonal v M₀).toSubalgebra) ∧
      (∀ a ∈ Subalgebra.comap (matrices (twist v U n) M₀).toSubalgebra.val
          (diagonal v M₀).toSubalgebra,
        Θ.symm a ∈ Subalgebra.comap (matrices (twist v U n) M₀).toSubalgebra.val
          (diagonal v M₀).toSubalgebra) ∧
      (∀ a ∈ Subalgebra.comap (matrices (twist v U n) M₀).toSubalgebra.val
          (diagonal v M₀).toSubalgebra, a * w = w * Θ a) ∧
      (∀ a ∈ Subalgebra.comap (matrices (twist v U n) M₀).toSubalgebra.val
          (diagonal v M₀).toSubalgebra, ∀ m, F (a * m) = Θ a * F m) ∧
      (∀ a ∈ Subalgebra.comap (matrices (twist v U n) M₀).toSubalgebra.val
          (diagonal v M₀).toSubalgebra, ∀ m, F (m * a) = F m * a) ∧
      F w = 1 ∧
      ∀ d : ℕ, d ≠ 0 → ∀ b ∈ Subalgebra.comap (matrices (twist v U n) M₀).toSubalgebra.val
          (diagonal v M₀).toSubalgebra,
        (∀ a ∈ Subalgebra.comap (matrices (twist v U n) M₀).toSubalgebra.val
          (diagonal v M₀).toSubalgebra, a * b = b * (⇑Θ)^[d] a) → b = 0 := by
  have hv' := isIsometryFamily_twist hv hU hU' n
  have hp := star_pow_mul_pow hU hU'
  have hV : star (diag v U) * diag v U = 1 := by rw [star_diag, diag_mul hv, hU, diag_one hv]
  have hV' : diag v U * star (diag v U) = 1 := by rw [star_diag, diag_mul hv, hU', diag_one hv]
  have hle := diagonal_le_matrices_twist (M₀ := M₀) hv hU hU' hM₀ n
  -- the automorphism
  let Θ := conjAlgEquiv (matrices (twist v U n) M₀) (diag v U) hV hV'
    (fun T hT => diag_mul_mul_diag_star_mem_matrices_twist hv hU hU' hM₀ n hT)
    (fun T hT => star_diag_mul_mul_diag_mem_matrices_twist hv hU hU' hM₀' n hT)
  have hΘ : ∀ T : ↥(matrices (twist v U n) M₀).toSubalgebra,
      ((Θ T : ↥(matrices (twist v U n) M₀).toSubalgebra) : K →L[ℂ] K) =
        diag v U * T.1 * star (diag v U) := fun T => rfl
  have hΘdiag : ∀ (T : ↥(matrices (twist v U n) M₀).toSubalgebra) (x : H →L[ℂ] H),
      T.1 = diag v x → ((Θ T : ↥(matrices (twist v U n) M₀).toSubalgebra) : K →L[ℂ] K) =
        diag v (U * x * star U) := by
    intro T x hT
    rw [hΘ, hT, star_diag, diag_mul hv, diag_mul hv]
  have hiter : ∀ (d : ℕ) (T : ↥(matrices (twist v U n) M₀).toSubalgebra) (x : H →L[ℂ] H),
      T.1 = diag v x →
        (((⇑Θ)^[d] T : ↥(matrices (twist v U n) M₀).toSubalgebra) : K →L[ℂ] K) =
          diag v (U ^ d * x * star (U ^ d)) := by
    intro d T x hT
    induction d with
    | zero => simpa using hT
    | succ d ih =>
      rw [Function.iterate_succ_apply', hΘdiag _ _ ih]
      congr 1
      rw [show star (U ^ (d + 1)) = star (U ^ d) * star U by rw [pow_succ', star_mul], pow_succ']
      simp only [mul_assoc]
  -- the entry map
  have hentry : ∀ T ∈ matrices (twist v U n) M₀, U * entry v i₁ i₀ T ∈ M₀ := by
    intro T hT
    have h1 : U * entry v i₁ i₀ T =
        star (U ^ n i₀) * entry (twist v U n) i₁ i₀ T * U ^ n i₀ := by
      rw [entry_twist, hn]
      have h2 : star (U ^ n i₀) * U ^ (n i₀ + 1) = U := by
        rw [pow_succ', ← mul_assoc]
        have h3 : ∀ k, U ^ k * U = U * U ^ k := fun k =>
          (pow_succ U k).symm.trans (pow_succ' U k)
        rw [mul_assoc, ← h3, ← mul_assoc, (hp (n i₀)).1, one_mul]
      calc U * entry v i₁ i₀ T
          = star (U ^ n i₀) * U ^ (n i₀ + 1) * entry v i₁ i₀ T *
              (star (U ^ n i₀) * U ^ n i₀) := by rw [h2, (hp (n i₀)).1, mul_one]
        _ = _ := by simp only [mul_assoc]
    rw [h1]
    exact star_pow_mul_mul_pow_mem hM₀' _ ((mem_matrices_iff hv').mp hT _ _)
  let F : ↥(matrices (twist v U n) M₀).toSubalgebra →ₗ[ℂ]
      ↥(matrices (twist v U n) M₀).toSubalgebra :=
    { toFun := fun T => ⟨diag v (U * entry v i₁ i₀ T.1),
        hle ((mem_diagonal_iff hv).mpr ⟨_, hentry T.1 T.2, rfl⟩)⟩
      map_add' := fun S T => Subtype.ext (by
        show diag v (U * entry v i₁ i₀ (S.1 + T.1)) =
          diag v (U * entry v i₁ i₀ S.1) + diag v (U * entry v i₁ i₀ T.1)
        rw [entry_add, mul_add, diag_add hv])
      map_smul' := fun c T => Subtype.ext (by
        show diag v (U * entry v i₁ i₀ (c • T.1)) = c • diag v (U * entry v i₁ i₀ T.1)
        rw [entry_smul, mul_smul_comm, diag_smul hv]) }
  have hF : ∀ T : ↥(matrices (twist v U n) M₀).toSubalgebra,
      ((F T : ↥(matrices (twist v U n) M₀).toSubalgebra) : K →L[ℂ] K) =
        diag v (U * entry v i₁ i₀ T.1) := fun T => rfl
  refine ⟨Θ, ⟨unit (twist v U n) i₁ i₀, unit_mem_matrices hv' M₀ i₁ i₀⟩, F, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx, hax⟩ : ∃ x ∈ M₀, a.1 = diag v x := (mem_diagonal_iff hv).mp ha
    exact (mem_diagonal_iff hv).mpr ⟨_, hM₀ x hx, hΘdiag a x hax⟩
  · intro a ha
    obtain ⟨x, hx, hax⟩ : ∃ x ∈ M₀, a.1 = diag v x := (mem_diagonal_iff hv).mp ha
    refine (mem_diagonal_iff hv).mpr ⟨_, hM₀' x hx, ?_⟩
    show star (diag v U) * a.1 * diag v U = _
    rw [hax, star_diag, diag_mul hv, diag_mul hv]
  · intro a ha
    obtain ⟨x, hx, hax⟩ : ∃ x ∈ M₀, a.1 = diag v x := (mem_diagonal_iff hv).mp ha
    apply Subtype.ext
    show a.1 * unit (twist v U n) i₁ i₀ = unit (twist v U n) i₁ i₀ * (Θ a).1
    rw [hΘdiag a x hax, hax, unit_twist_of_succ hv hU hU' hn, ← mul_assoc,
      ← unit_mul_diag hv, mul_assoc, mul_assoc, diag_mul hv, diag_mul hv]
    congr 2
    rw [← mul_assoc, ← mul_assoc, hU, one_mul]
  · intro a ha m
    obtain ⟨x, hx, hax⟩ : ∃ x ∈ M₀, a.1 = diag v x := (mem_diagonal_iff hv).mp ha
    apply Subtype.ext
    show diag v (U * entry v i₁ i₀ (a.1 * m.1)) = (Θ a).1 * diag v (U * entry v i₁ i₀ m.1)
    rw [hΘdiag a x hax, hax, entry_diag_mul hv, diag_mul hv]
    congr 1
    simp only [mul_assoc]
    rw [← mul_assoc (star U), hU, one_mul]
  · intro a ha m
    obtain ⟨x, hx, hax⟩ : ∃ x ∈ M₀, a.1 = diag v x := (mem_diagonal_iff hv).mp ha
    apply Subtype.ext
    show diag v (U * entry v i₁ i₀ (m.1 * a.1)) = diag v (U * entry v i₁ i₀ m.1) * a.1
    rw [hax, entry_mul_diag hv, diag_mul hv, mul_assoc]
  · apply Subtype.ext
    show diag v (U * entry v i₁ i₀ (unit (twist v U n) i₁ i₀)) = 1
    rw [unit_twist_of_succ hv hU hU' hn, entry_mul_diag hv, entry_unit hv, if_pos ⟨rfl, rfl⟩,
      one_mul, hU', diag_one hv]
  · intro d hd b hb hcomm
    obtain ⟨y, hy, hby⟩ : ∃ y ∈ M₀, b.1 = diag v y := (mem_diagonal_iff hv).mp hb
    have hy0 : y = 0 := by
      refine hout d hd y hy fun x hx => ?_
      have h1 := congrArg (Subtype.val : ↥(matrices (twist v U n) M₀).toSubalgebra → K →L[ℂ] K)
        (hcomm ⟨diag v x, hle ((mem_diagonal_iff hv).mpr ⟨x, hx, rfl⟩)⟩
          ((mem_diagonal_iff hv).mpr ⟨x, hx, rfl⟩))
      have h2 : diag v x * b.1 = b.1 * diag v (U ^ d * x * star (U ^ d)) := by
        rw [← hiter d ⟨diag v x, hle ((mem_diagonal_iff hv).mpr ⟨x, hx, rfl⟩)⟩ x rfl]
        exact h1
      rw [hby, diag_mul hv, diag_mul hv] at h2
      exact diag_injective hv h2
    apply Subtype.ext
    show b.1 = 0
    rw [hby, hy0]
    unfold diag
    simp

/-- **The twisted diagonal inclusion, from the side of the large algebra.** In the situation of
`exists_algEquiv_twist`, let `e i j` be the matrix units of the twisted family. With `w` the unit
`e i₁ i₀`, `p = e i₀ i₁`, `b i = e i i₀`, `d i = e i₁ i` and `c j i m` the element of the small
algebra `N` whose entry is the twisted entry `(j, i)` of `m`, conjugated by `(U ^ n i₀)⋆`, the
large algebra `M` satisfies: `m b i = ∑ j, b j c j i m`, `∑ i, c j i m d i = d j Θ(m)`,
`Θ(a) p = p a` for `a` in `N`, the automorphism `Θ` fixes the units and commutes with `c j i`,
`p w p = p` and `∑ i, b i p d i = 1`. If no `y ≠ 0` in `M₀` has `x y = y U ^ e x (U ^ e)⋆` for
all `x` in `M₀`, for `e ≥ 1`, then no power `Θ^e`, `e ≥ 1`, is inner on `M`: no `x ≠ 0` in `M`
has `a x = x Θ^e(a)` for all `a` in `M`. -/
theorem exists_algEquiv_twist_dual (hv : IsIsometryFamily v) [Nonempty ι] (hU : star U * U = 1)
    (hU' : U * star U = 1) (hM₀ : ∀ x ∈ M₀, U * x * star U ∈ M₀)
    (hM₀' : ∀ x ∈ M₀, star U * x * U ∈ M₀) {n : ι → ℕ} {i₀ i₁ : ι} (hn : n i₁ = n i₀ + 1)
    (hout : ∀ d : ℕ, d ≠ 0 → ∀ y ∈ M₀,
      (∀ x ∈ M₀, x * y = y * (U ^ d * x * star (U ^ d))) → y = 0) :
    ∃ (Θ : ↥(matrices (twist v U n) M₀).toSubalgebra ≃ₐ[ℂ]
        ↥(matrices (twist v U n) M₀).toSubalgebra)
      (w p : ↥(matrices (twist v U n) M₀).toSubalgebra)
      (b d : ι → ↥(matrices (twist v U n) M₀).toSubalgebra)
      (c : ι → ι → ↥(matrices (twist v U n) M₀).toSubalgebra →
        ↥(matrices (twist v U n) M₀).toSubalgebra),
      (∀ a ∈ Subalgebra.comap (matrices (twist v U n) M₀).toSubalgebra.val
          (diagonal v M₀).toSubalgebra,
        Θ a ∈ Subalgebra.comap (matrices (twist v U n) M₀).toSubalgebra.val
          (diagonal v M₀).toSubalgebra) ∧
      (∀ a ∈ Subalgebra.comap (matrices (twist v U n) M₀).toSubalgebra.val
          (diagonal v M₀).toSubalgebra, a * w = w * Θ a) ∧
      (∀ j i m, c j i m ∈ Subalgebra.comap (matrices (twist v U n) M₀).toSubalgebra.val
          (diagonal v M₀).toSubalgebra) ∧
      (∀ m i, m * b i = ∑ j, b j * c j i m) ∧
      (∀ m j, ∑ i, c j i m * d i = d j * Θ m) ∧
      (∀ j i m, Θ (c j i m) = c j i (Θ m)) ∧
      (∀ a ∈ Subalgebra.comap (matrices (twist v U n) M₀).toSubalgebra.val
          (diagonal v M₀).toSubalgebra, Θ a * p = p * a) ∧
      (∀ i, Θ (b i) = b i) ∧ (∀ i, Θ (d i) = d i) ∧ Θ w = w ∧ Θ p = p ∧ p * w * p = p ∧
      ∑ i, b i * p * d i = 1 ∧
      ∀ e : ℕ, e ≠ 0 → ∀ x : ↥(matrices (twist v U n) M₀).toSubalgebra,
        (∀ a : ↥(matrices (twist v U n) M₀).toSubalgebra, a * x = x * (⇑Θ)^[e] a) → x = 0 := by
  have hv' := isIsometryFamily_twist hv hU hU' n
  have hp := star_pow_mul_pow hU hU'
  have hV : star (diag v U) * diag v U = 1 := by rw [star_diag, diag_mul hv, hU, diag_one hv]
  have hV' : diag v U * star (diag v U) = 1 := by rw [star_diag, diag_mul hv, hU', diag_one hv]
  have hle := diagonal_le_matrices_twist (M₀ := M₀) hv hU hU' hM₀ n
  have he := unit_mem_matrices hv' M₀
  have hunits := isMatrixUnits_unit hv'
  let Θ := conjAlgEquiv (matrices (twist v U n) M₀) (diag v U) hV hV'
    (fun T hT => diag_mul_mul_diag_star_mem_matrices_twist hv hU hU' hM₀ n hT)
    (fun T hT => star_diag_mul_mul_diag_mem_matrices_twist hv hU hU' hM₀' n hT)
  have hΘ : ∀ T : ↥(matrices (twist v U n) M₀).toSubalgebra,
      ((Θ T : ↥(matrices (twist v U n) M₀).toSubalgebra) : K →L[ℂ] K) =
        diag v U * T.1 * star (diag v U) := fun T => rfl
  have hΘdiag : ∀ (T : ↥(matrices (twist v U n) M₀).toSubalgebra) (x : H →L[ℂ] H),
      T.1 = diag v x → ((Θ T : ↥(matrices (twist v U n) M₀).toSubalgebra) : K →L[ℂ] K) =
        diag v (U * x * star U) := by
    intro T x hT
    rw [hΘ, hT, star_diag, diag_mul hv, diag_mul hv]
  have hΘunit : ∀ (T : ↥(matrices (twist v U n) M₀).toSubalgebra) (i j : ι),
      T.1 = unit (twist v U n) i j → Θ T = T := by
    intro T i j hT
    apply Subtype.ext
    rw [hΘ, hT, ← unit_twist_mul_diag hv hU hU', mul_assoc, hV', mul_one]
  have hconj : ∀ (k : ℕ) (y : H →L[ℂ] H),
      U ^ k * (star (U ^ k) * y * U ^ k) * star (U ^ k) = y := by
    intro k y
    simp only [← mul_assoc]
    rw [(hp k).2, one_mul, mul_assoc, (hp k).2, mul_one]
  let c : ι → ι → ↥(matrices (twist v U n) M₀).toSubalgebra →
      ↥(matrices (twist v U n) M₀).toSubalgebra := fun j i m =>
    ⟨diag v (star (U ^ n i₀) * entry (twist v U n) j i m.1 * U ^ n i₀),
      hle ((mem_diagonal_iff hv).mpr
        ⟨_, star_pow_mul_mul_pow_mem hM₀' _ ((mem_matrices_iff hv').mp m.2 j i), rfl⟩)⟩
  have hc : ∀ j i (m : ↥(matrices (twist v U n) M₀).toSubalgebra),
      ((c j i m : ↥(matrices (twist v U n) M₀).toSubalgebra) : K →L[ℂ] K) =
        diag v (star (U ^ n i₀) * entry (twist v U n) j i m.1 * U ^ n i₀) := fun _ _ _ => rfl
  refine ⟨Θ, ⟨unit (twist v U n) i₁ i₀, he i₁ i₀⟩, ⟨unit (twist v U n) i₀ i₁, he i₀ i₁⟩,
    fun i => ⟨unit (twist v U n) i i₀, he i i₀⟩, fun i => ⟨unit (twist v U n) i₁ i, he i₁ i⟩, c,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i => hΘunit _ i i₀ rfl, fun i => hΘunit _ i₁ i rfl,
    hΘunit _ i₁ i₀ rfl, hΘunit _ i₀ i₁ rfl, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx, hax⟩ : ∃ x ∈ M₀, a.1 = diag v x := (mem_diagonal_iff hv).mp ha
    exact (mem_diagonal_iff hv).mpr ⟨_, hM₀ x hx, hΘdiag a x hax⟩
  · intro a ha
    obtain ⟨x, hx, hax⟩ : ∃ x ∈ M₀, a.1 = diag v x := (mem_diagonal_iff hv).mp ha
    apply Subtype.ext
    show a.1 * unit (twist v U n) i₁ i₀ = unit (twist v U n) i₁ i₀ * (Θ a).1
    rw [hΘdiag a x hax, hax, unit_twist_of_succ hv hU hU' hn, ← mul_assoc,
      ← unit_mul_diag hv, mul_assoc, mul_assoc, diag_mul hv, diag_mul hv]
    congr 2
    rw [← mul_assoc, ← mul_assoc, hU, one_mul]
  · intro j i m
    exact (mem_diagonal_iff hv).mpr
      ⟨_, star_pow_mul_mul_pow_mem hM₀' _ ((mem_matrices_iff hv').mp m.2 j i), rfl⟩
  · intro m i
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    show m.1 * unit (twist v U n) i i₀ = ∑ j, unit (twist v U n) j i₀ *
      diag v (star (U ^ n i₀) * entry (twist v U n) j i m.1 * U ^ n i₀)
    refine hv'.ext fun k ξ => ?_
    rw [mul_apply_eq_comp, unit_apply hv', sum_apply]
    by_cases hk : i₀ = k
    · subst hk
      rw [if_pos rfl, hv'.apply_eq_sum_entry m.1 i ξ]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_apply_eq_comp, diag_apply_twist hv hU hU', unit_apply hv', if_pos rfl, hconj]
    · rw [if_neg hk, map_zero]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [mul_apply_eq_comp, diag_apply_twist hv hU hU', unit_apply hv', if_neg hk]
  · intro m j
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    show ∑ i, diag v (star (U ^ n i₀) * entry (twist v U n) j i m.1 * U ^ n i₀) *
      unit (twist v U n) i₁ i = unit (twist v U n) i₁ j * (Θ m).1
    refine hv'.ext fun k ξ => ?_
    have hR : (unit (twist v U n) i₁ j * (Θ m).1) (twist v U n k ξ) =
        twist v U n i₁ ((U * entry (twist v U n) j k m.1 * star U) ξ) := by
      rw [mul_apply_eq_comp, hv'.apply_eq_sum_entry (Θ m).1 k ξ, map_sum,
        Finset.sum_eq_single j]
      · rw [unit_apply hv', if_pos rfl, hΘ, entry_twist_diag_mul_mul_star_diag hv hU hU']
      · intro l _ hl
        rw [unit_apply hv', if_neg (Ne.symm hl)]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [hR, sum_apply, Finset.sum_eq_single k]
    · rw [mul_apply_eq_comp, unit_apply hv', if_pos rfl, diag_apply_twist hv hU hU']
      have h : U ^ n i₁ * (star (U ^ n i₀) * entry (twist v U n) j k m.1 * U ^ n i₀) *
          star (U ^ n i₁) = U * entry (twist v U n) j k m.1 * star U := by
        rw [hn, pow_succ', star_mul]
        calc U * U ^ n i₀ * (star (U ^ n i₀) * entry (twist v U n) j k m.1 * U ^ n i₀) *
              (star (U ^ n i₀) * star U)
            = U * (U ^ n i₀ * (star (U ^ n i₀) * entry (twist v U n) j k m.1 * U ^ n i₀) *
                star (U ^ n i₀)) * star U := by simp only [mul_assoc]
          _ = _ := by rw [hconj]
      rw [h]
    · intro i _ hi
      rw [mul_apply_eq_comp, unit_apply hv', if_neg hi, map_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  · intro j i m
    apply Subtype.ext
    rw [hΘdiag _ _ (hc j i m), hc, hΘ, entry_twist_diag_mul_mul_star_diag hv hU hU']
    congr 1
    have h1 := self_mul_star_pow hU hU' (n i₀)
    have h2 : U ^ n i₀ * star U = star U * U ^ n i₀ := by
      have h := congrArg star h1
      rwa [star_mul, star_mul, star_star] at h
    calc U * (star (U ^ n i₀) * entry (twist v U n) j i m.1 * U ^ n i₀) * star U
        = U * star (U ^ n i₀) * entry (twist v U n) j i m.1 * (U ^ n i₀ * star U) := by
          simp only [mul_assoc]
      _ = star (U ^ n i₀) * U * entry (twist v U n) j i m.1 * (star U * U ^ n i₀) := by
          rw [h1, h2]
      _ = _ := by simp only [mul_assoc]
  · intro a ha
    obtain ⟨x, hx, hax⟩ : ∃ x ∈ M₀, a.1 = diag v x := (mem_diagonal_iff hv).mp ha
    apply Subtype.ext
    show (Θ a).1 * unit (twist v U n) i₀ i₁ = unit (twist v U n) i₀ i₁ * a.1
    rw [hΘdiag a x hax, hax]
    refine hv'.ext fun k ξ => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, unit_apply hv', diag_apply_twist hv hU hU',
      unit_apply hv']
    by_cases hk : i₁ = k
    · subst hk
      rw [if_pos rfl, if_pos rfl, diag_apply_twist hv hU hU']
      have h : U ^ n i₀ * (U * x * star U) * star (U ^ n i₀) =
          U ^ n i₁ * x * star (U ^ n i₁) := by
        rw [hn, pow_succ, star_mul]
        simp only [mul_assoc]
      rw [h]
    · rw [if_neg hk, if_neg hk, map_zero]
  · apply Subtype.ext
    show unit (twist v U n) i₀ i₁ * unit (twist v U n) i₁ i₀ * unit (twist v U n) i₀ i₁ =
      unit (twist v U n) i₀ i₁
    rw [hunits.mul_same, hunits.mul_same]
  · apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    show ∑ i, unit (twist v U n) i i₀ * unit (twist v U n) i₀ i₁ * unit (twist v U n) i₁ i = 1
    rw [← hunits.2.1]
    exact Finset.sum_congr rfl fun i _ => by rw [hunits.mul_same, hunits.mul_same]
  · intro e he0 x hx
    have hΘdiag' : ∀ (T : ↥(matrices (twist v U n) M₀).toSubalgebra) (t : H →L[ℂ] H),
        T.1 = diag (twist v U n) t →
          ((Θ T : ↥(matrices (twist v U n) M₀).toSubalgebra) : K →L[ℂ] K) =
            diag (twist v U n) (U * t * star U) := by
      intro T t hT
      rw [hΘ, hT, ← diag_twist_self hv hU hU' n, star_diag, diag_mul hv', diag_mul hv']
    have hiter : ∀ (e : ℕ) (T : ↥(matrices (twist v U n) M₀).toSubalgebra) (t : H →L[ℂ] H),
        T.1 = diag (twist v U n) t →
          (((⇑Θ)^[e] T : ↥(matrices (twist v U n) M₀).toSubalgebra) : K →L[ℂ] K) =
            diag (twist v U n) (U ^ e * t * star (U ^ e)) := by
      intro e T t hT
      induction e with
      | zero => simpa using hT
      | succ e ih =>
        rw [Function.iterate_succ_apply', hΘdiag' _ _ ih]
        congr 1
        rw [show star (U ^ (e + 1)) = star (U ^ e) * star U by rw [pow_succ', star_mul],
          pow_succ']
        simp only [mul_assoc]
    have hcomm : ∀ i j, unit (twist v U n) i j * x.1 = x.1 * unit (twist v U n) i j := by
      intro i j
      have h1 := hx ⟨unit (twist v U n) i j, he i j⟩
      rw [Function.iterate_fixed (hΘunit _ i j rfl) e] at h1
      exact congrArg Subtype.val h1
    have hxd := eq_diag_of_comm hv' i₀ hcomm
    have hy0 : entry (twist v U n) i₀ i₀ x.1 = 0 := by
      refine hout e he0 _ ((mem_matrices_iff hv').mp x.2 i₀ i₀) fun z hz => ?_
      have h1 := congrArg Subtype.val (hx ⟨diag (twist v U n) z, diag_mem_matrices hv' hz⟩)
      have h2 : diag (twist v U n) z * x.1 =
          x.1 * diag (twist v U n) (U ^ e * z * star (U ^ e)) := by
        rw [← hiter e ⟨diag (twist v U n) z, diag_mem_matrices hv' hz⟩ z rfl]
        exact h1
      rw [hxd, diag_mul hv', diag_mul hv'] at h2
      exact diag_injective hv' h2
    apply Subtype.ext
    show x.1 = 0
    rw [hxd, hy0]
    unfold diag
    simp

end Twist

end MatrixAmplification

namespace GroupVonNeumann

section Twist

variable {G : Type*} [Group G]

/-- The powers of a left translation are the left translations by the powers. -/
theorem leftRegular_pow (g : G) (d : ℕ) : leftRegular G g ^ d = leftRegular G (g ^ d) := by
  induction d with
  | zero => rw [pow_zero, pow_zero, leftRegular_one]
  | succ d ih => rw [pow_succ, pow_succ, leftRegular_mul, ih]

/-- A left translation is an isometry. -/
theorem star_leftRegular_mul_self (g : G) : star (leftRegular G g) * leftRegular G g = 1 := by
  rw [star_leftRegular, ← leftRegular_mul, inv_mul_cancel, leftRegular_one]

/-- A left translation is a coisometry. -/
theorem leftRegular_mul_star_self (g : G) : leftRegular G g * star (leftRegular G g) = 1 := by
  rw [star_leftRegular, ← leftRegular_mul, mul_inv_cancel, leftRegular_one]

/-- Conjugation by a left translation outside `Λ` is not inner on `L(Λ)`, when every nontrivial
element of `G` has infinitely many conjugates under `Λ`: an element `y` of `L(Λ)` with
`x y = y λ_s x λ_s⋆` for all `x` in `L(Λ)`, where `s ∉ Λ`, is zero. -/
theorem eq_zero_of_forall_mul_eq_mul_conj (Λ : Subgroup G)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) {s : G} (hs : s ∉ Λ)
    {y : GroupL2 G →L[ℂ] GroupL2 G} (hy : y ∈ groupVN Λ)
    (h : ∀ x ∈ groupVN Λ, x * y = y * (leftRegular G s * x * star (leftRegular G s))) :
    y = 0 := by
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_comm Λ hICC (z := y * leftRegular G s)
    (fun g => by
      rw [mul_assoc, leftRegular_mul_rightRegular, ← mul_assoc,
        mul_rightRegular_of_mem_groupVN hy g, mul_assoc])
    (fun k hk => by
      have h1 := h (leftRegular G k) (leftRegular_mem_groupVN hk)
      rw [← mul_assoc, h1]
      simp only [mul_assoc]
      rw [star_leftRegular_mul_self, mul_one])
  have hy' : y = c • leftRegular G s⁻¹ := by
    have h1 : y = y * leftRegular G s * star (leftRegular G s) := by
      rw [mul_assoc, leftRegular_mul_star_self, mul_one]
    rw [h1, hc, smul_mul_assoc, one_mul, star_leftRegular]
  have hs' : s⁻¹ ∉ Λ := fun h1 => hs (inv_inv s ▸ Λ.inv_mem h1)
  have h0 := apply_delta_one_eq_zero_of_notMem hy hs'
  rw [hy', smul_apply, leftRegular_delta, mul_one] at h0
  have hc0 : c = 0 := by
    have h2 : (c • (delta s⁻¹ : GroupL2 G)) s⁻¹ = c := by
      rw [lp.coeFn_smul, Pi.smul_apply, delta_apply_self, smul_eq_mul, mul_one]
    rw [← h2, h0]
  rw [hy', hc0, zero_smul]

end Twist

section Affine

/-- The subgroups `valAffine n` of the affine group of the rational line are normal: the ratio
of an affine map is invariant under conjugation. -/
instance valAffine_normal (n : ℕ) : (valAffine n).Normal := by
  refine ⟨fun σ hσ g => ?_⟩
  rw [mem_valAffine_iff] at hσ ⊢
  rw [affine_linear_mul, affine_linear_mul, affine_linear_inv, mul_comm, ← mul_assoc,
    inv_mul_cancel₀ (affine_linear_ne_zero g), one_mul]
  exact hσ

/-- The nontrivial powers of the homothety of centre `0` and ratio `2` are not in `valAffine 0`:
the `2`-adic valuation of the ratio `2 ^ d` is `d`. -/
theorem homothety_two_pow_notMem_valAffine {d : ℕ} (hd : d ≠ 0) :
    AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (Units.mk0 2 two_ne_zero) ^ d ∉ valAffine 0 := by
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    have h := padicValRat.self (p := 2) one_lt_two
    exact_mod_cast h
  rw [← map_pow, mem_valAffine_iff, homothety_zero_linear, Units.val_pow_eq_pow_val,
    Units.val_mk0, padicValRat.pow, h2, mul_one, Nat.cast_zero, zero_dvd_iff]
  exact_mod_cast hd

/-- The subgroup `valAffine 0` is not trivial: it contains the translation by `1`. -/
theorem exists_mem_valAffine_ne_one : ∃ g ∈ valAffine 0, g ≠ 1 :=
  ⟨AffineEquiv.constVAdd ℚ ℚ 1, constVAdd_mem_valAffine 0 1, fun h => by
    have h1 := congrArg (fun τ : ℚ ≃ᵃ[ℚ] ℚ => τ 0) h
    simp at h1⟩

/-- Conjugation by a left translation maps the von Neumann algebra of a normal subgroup into
itself, in the form with the adjoint. -/
theorem leftRegular_mul_mul_star_mem {G : Type*} [Group G] (Λ : Subgroup G) [Λ.Normal] (t : G)
    {x : GroupL2 G →L[ℂ] GroupL2 G} (hx : x ∈ groupVN Λ) :
    leftRegular G t * x * star (leftRegular G t) ∈ groupVN Λ ∧
      star (leftRegular G t) * x * leftRegular G t ∈ groupVN Λ := by
  refine ⟨?_, ?_⟩
  · rw [star_leftRegular]
    exact leftRegular_mul_mul_leftRegular_inv_mem Λ t hx
  · have h := leftRegular_mul_mul_leftRegular_inv_mem Λ t⁻¹ hx
    rwa [inv_inv, ← star_leftRegular] at h

/-- If no power `t ^ d`, `d ≥ 1`, lies in `Λ`, then no power of the conjugation by `λ_t` is inner
on `L(Λ)`, when every nontrivial element of the group has infinitely many conjugates under
`Λ`. -/
theorem eq_zero_of_forall_mul_eq_mul_pow_conj {G : Type*} [Group G] (Λ : Subgroup G)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) {t : G}
    (ht : ∀ d : ℕ, d ≠ 0 → t ^ d ∉ Λ) (d : ℕ) (hd : d ≠ 0)
    {y : GroupL2 G →L[ℂ] GroupL2 G} (hy : y ∈ groupVN Λ)
    (h : ∀ x ∈ groupVN Λ, x * y = y * (leftRegular G t ^ d * x * star (leftRegular G t ^ d))) :
    y = 0 := by
  rw [leftRegular_pow] at h
  exact eq_zero_of_forall_mul_eq_mul_conj Λ hICC (ht d hd) hy h

/-- **A twisted diagonal subfactor of index four.** Let `Λ` be a nontrivial normal subgroup of
`G` such that every nontrivial element of `G` has infinitely many conjugates under `Λ`, and let
`t` be an element of `G` none of whose powers `t ^ d`, `d ≥ 1`, lies in `Λ`. Let `N` be the
diagonal copy of `L(Λ)` on the sum of two copies of `ℓ²(G)` and `M` the `2 × 2` matrices over
`L(Λ)` with respect to the coordinates twisted by `1` and `λ_t`: in these coordinates `N`
consists of the matrices `diag(x, λ_t x λ_t⋆)`. Then `N ≤ M` are factors of type II₁ with
`[M : N] = 4`, and:

* there are an automorphism `Θ` of `M` that maps `N` onto itself, an element `w` of `M` with
  `a w = w Θ(a)` for `a` in `N`, and a linear map `F` on `M` with `F (a m) = Θ(a) F(m)`,
  `F (m a) = F(m) a` and `F w = 1`, such that no power `Θ^d`, `d ≥ 1`, is inner on `N`: no
  `b ≠ 0` in `N` has `a b = b Θ^d(a)` for all `a` in `N`;
* there are an automorphism `Θ` of `M` that maps `N` into itself, elements `w`, `p`, `b i`,
  `d i` of `M` and maps `c j i` from `M` to `N` such that `a w = w Θ(a)` and `Θ(a) p = p a` for
  `a` in `N`, `m b i = ∑ j, b j c j i m` and `∑ i, c j i m d i = d j Θ(m)` for `m` in `M`, the
  automorphism `Θ` fixes `w`, `p`, `b i`, `d i` and commutes with `c j i`, `p w p = p` and
  `∑ i, b i p d i = 1`, and no power `Θ^e`, `e ≥ 1`, is inner on `M`: no `x ≠ 0` in `M` has
  `a x = x Θ^e(a)` for all `a` in `M`. -/
theorem exists_twist_groupVN_dual {G : Type*} [Group G] (Λ : Subgroup G) [Λ.Normal]
    (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) (t : G)
    (ht : ∀ d : ℕ, d ≠ 0 → t ^ d ∉ Λ) :
    ∃ N M : VonNeumannAlgebra (PiLp 2 (fun _ : Fin 2 => GroupL2 G)),
      N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ VonNeumannAlgebra.jonesIndex N M = 4 ∧
      (∃ (Θ : ↥M.toSubalgebra ≃ₐ[ℂ] ↥M.toSubalgebra) (w : ↥M.toSubalgebra)
        (F : ↥M.toSubalgebra →ₗ[ℂ] ↥M.toSubalgebra),
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
          Θ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
          Θ.symm a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, a * w = w * Θ a) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ m,
          F (a * m) = Θ a * F m) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ m,
          F (m * a) = F m * a) ∧
        F w = 1 ∧
        ∀ d : ℕ, d ≠ 0 → ∀ b ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
          (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
            a * b = b * (⇑Θ)^[d] a) → b = 0) ∧
      ∃ (Θ : ↥M.toSubalgebra ≃ₐ[ℂ] ↥M.toSubalgebra) (w p : ↥M.toSubalgebra)
        (b d : Fin 2 → ↥M.toSubalgebra)
        (c : Fin 2 → Fin 2 → ↥M.toSubalgebra → ↥M.toSubalgebra),
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
          Θ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, a * w = w * Θ a) ∧
        (∀ j i m, c j i m ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
        (∀ m i, m * b i = ∑ j, b j * c j i m) ∧
        (∀ m j, ∑ i, c j i m * d i = d j * Θ m) ∧
        (∀ j i m, Θ (c j i m) = c j i (Θ m)) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, Θ a * p = p * a) ∧
        (∀ i, Θ (b i) = b i) ∧ (∀ i, Θ (d i) = d i) ∧ Θ w = w ∧ Θ p = p ∧ p * w * p = p ∧
        ∑ i, b i * p * d i = 1 ∧
        ∀ e : ℕ, e ≠ 0 → ∀ x : ↥M.toSubalgebra,
          (∀ a : ↥M.toSubalgebra, a * x = x * (⇑Θ)^[e] a) → x = 0 := by
  have hv := MatrixAmplification.isIsometryFamily_summand (Fin 2) (GroupL2 G)
  have hU := star_leftRegular_mul_self t
  have hU' := leftRegular_mul_star_self t
  have hΛ : (groupVN Λ).IsIIOneFactor := isIIOneFactor_groupVN Λ hne fun g _ hg => hICC g hg
  have hM₀ : ∀ x ∈ groupVN Λ, leftRegular G t * x * star (leftRegular G t) ∈ groupVN Λ :=
    fun x hx => (leftRegular_mul_mul_star_mem Λ t hx).1
  have hM₀' : ∀ x ∈ groupVN Λ, star (leftRegular G t) * x * leftRegular G t ∈ groupVN Λ :=
    fun x hx => (leftRegular_mul_mul_star_mem Λ t hx).2
  refine ⟨MatrixAmplification.diagonal (MatrixAmplification.summand (Fin 2) (GroupL2 G))
      (groupVN Λ),
    MatrixAmplification.matrices (MatrixAmplification.twist
      (MatrixAmplification.summand (Fin 2) (GroupL2 G)) (leftRegular G t) fun i => (i : ℕ))
      (groupVN Λ),
    MatrixAmplification.isIIOneFactor_diagonal hv hΛ,
    MatrixAmplification.isIIOneFactor_matrices
      (MatrixAmplification.isIsometryFamily_twist hv hU hU' _) hΛ,
    MatrixAmplification.diagonal_le_matrices_twist hv hU hU' hM₀ _, ?_,
    MatrixAmplification.exists_algEquiv_twist hv hU hU' hM₀ hM₀' (i₀ := 0) (i₁ := 1) rfl
      fun d hd y hy h => eq_zero_of_forall_mul_eq_mul_pow_conj Λ hICC ht d hd hy h,
    MatrixAmplification.exists_algEquiv_twist_dual hv hU hU' hM₀ hM₀' (i₀ := 0) (i₁ := 1) rfl
      fun d hd y hy h => eq_zero_of_forall_mul_eq_mul_pow_conj Λ hICC ht d hd hy h⟩
  rw [MatrixAmplification.jonesIndex_diagonal_matrices_twist hv hU hU' hM₀ hM₀' _ hΛ.2.2,
    Fintype.card_fin]
  norm_num

/-- **A twisted diagonal subfactor of index four**, with the data on the side of the small
algebra only: the first half of `GroupVonNeumann.exists_twist_groupVN_dual`. -/
theorem exists_twist_groupVN {G : Type*} [Group G] (Λ : Subgroup G) [Λ.Normal]
    (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) (t : G)
    (ht : ∀ d : ℕ, d ≠ 0 → t ^ d ∉ Λ) :
    ∃ N M : VonNeumannAlgebra (PiLp 2 (fun _ : Fin 2 => GroupL2 G)),
      N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ VonNeumannAlgebra.jonesIndex N M = 4 ∧
      ∃ (Θ : ↥M.toSubalgebra ≃ₐ[ℂ] ↥M.toSubalgebra) (w : ↥M.toSubalgebra)
        (F : ↥M.toSubalgebra →ₗ[ℂ] ↥M.toSubalgebra),
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
          Θ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
          Θ.symm a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, a * w = w * Θ a) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ m,
          F (a * m) = Θ a * F m) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ m,
          F (m * a) = F m * a) ∧
        F w = 1 ∧
        ∀ d : ℕ, d ≠ 0 → ∀ b ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
          (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
            a * b = b * (⇑Θ)^[d] a) → b = 0 := by
  obtain ⟨N, M, hN, hM, hNM, hidx, h, -⟩ := exists_twist_groupVN_dual Λ hne hICC t ht
  exact ⟨N, M, hN, hM, hNM, hidx, h⟩

/-- **A subfactor of index four twisted by an outer automorphism.** In the affine group of the
rational line let `Λ` be the normal subgroup of the maps `x ↦ a x + b` whose ratio `a` has
`2`-adic valuation `0`, and let `t` be the homothety of centre `0` and ratio `2`. The diagonal
copy `N` of `L(Λ)` in the `2 × 2` matrices `M` over `L(Λ)`, twisted by conjugation with `λ_t` in
the second coordinate, is a subfactor of type II₁ of index `4` with the twisting data of
`GroupVonNeumann.exists_twist_groupVN_dual`, on the side of `N` and on the side of `M`. -/
theorem exists_twist_groupVN_valAffine_dual :
    ∃ N M : VonNeumannAlgebra (PiLp 2 (fun _ : Fin 2 => GroupL2 (ℚ ≃ᵃ[ℚ] ℚ))),
      N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ VonNeumannAlgebra.jonesIndex N M = 4 ∧
      (∃ (Θ : ↥M.toSubalgebra ≃ₐ[ℂ] ↥M.toSubalgebra) (w : ↥M.toSubalgebra)
        (F : ↥M.toSubalgebra →ₗ[ℂ] ↥M.toSubalgebra),
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
          Θ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
          Θ.symm a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, a * w = w * Θ a) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ m,
          F (a * m) = Θ a * F m) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ m,
          F (m * a) = F m * a) ∧
        F w = 1 ∧
        ∀ d : ℕ, d ≠ 0 → ∀ b ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
          (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
            a * b = b * (⇑Θ)^[d] a) → b = 0) ∧
      ∃ (Θ : ↥M.toSubalgebra ≃ₐ[ℂ] ↥M.toSubalgebra) (w p : ↥M.toSubalgebra)
        (b d : Fin 2 → ↥M.toSubalgebra)
        (c : Fin 2 → Fin 2 → ↥M.toSubalgebra → ↥M.toSubalgebra),
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
          Θ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, a * w = w * Θ a) ∧
        (∀ j i m, c j i m ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
        (∀ m i, m * b i = ∑ j, b j * c j i m) ∧
        (∀ m j, ∑ i, c j i m * d i = d j * Θ m) ∧
        (∀ j i m, Θ (c j i m) = c j i (Θ m)) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, Θ a * p = p * a) ∧
        (∀ i, Θ (b i) = b i) ∧ (∀ i, Θ (d i) = d i) ∧ Θ w = w ∧ Θ p = p ∧ p * w * p = p ∧
        ∑ i, b i * p * d i = 1 ∧
        ∀ e : ℕ, e ≠ 0 → ∀ x : ↥M.toSubalgebra,
          (∀ a : ↥M.toSubalgebra, a * x = x * (⇑Θ)^[e] a) → x = 0 :=
  exists_twist_groupVN_dual (valAffine 0) exists_mem_valAffine_ne_one (infinite_conj_valAffine 0)
    (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (Units.mk0 2 two_ne_zero))
    fun _ hd => homothety_two_pow_notMem_valAffine hd

/-- **A subfactor of index four twisted by an outer automorphism**, with the data on the side of
the small algebra only: the first half of `GroupVonNeumann.exists_twist_groupVN_valAffine_dual`,
for the same pair of algebras. -/
theorem exists_twist_groupVN_valAffine :
    ∃ N M : VonNeumannAlgebra (PiLp 2 (fun _ : Fin 2 => GroupL2 (ℚ ≃ᵃ[ℚ] ℚ))),
      N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ VonNeumannAlgebra.jonesIndex N M = 4 ∧
      ∃ (Θ : ↥M.toSubalgebra ≃ₐ[ℂ] ↥M.toSubalgebra) (w : ↥M.toSubalgebra)
        (F : ↥M.toSubalgebra →ₗ[ℂ] ↥M.toSubalgebra),
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
          Θ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
          Θ.symm a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, a * w = w * Θ a) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ m,
          F (a * m) = Θ a * F m) ∧
        (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ m,
          F (m * a) = F m * a) ∧
        F w = 1 ∧
        ∀ d : ℕ, d ≠ 0 → ∀ b ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
          (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra,
            a * b = b * (⇑Θ)^[d] a) → b = 0 :=
  exists_twist_groupVN (valAffine 0) exists_mem_valAffine_ne_one (infinite_conj_valAffine 0)
    (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (Units.mk0 2 two_ne_zero))
    fun _ hd => homothety_two_pow_notMem_valAffine hd

end Affine

end GroupVonNeumann
