import Canon.Skein.Cluster.Ensemble.Mutation.Sanity

noncomputable section

namespace ClusterAlgebra.Feed.MutationSanity.WrongReading

open ClusterAlgebra.Feed.MutationSanity Module

/-- The opposite sign convention for (34): `e_a ↦ e_a + [−ε_ak]₊ e_k` (`a ≠ k`),
`e_k ↦ −e_k`. -/
def flipX (k : Fin 2) : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
  (b2.mutate k).toFeedLattice.basis.constr ℤ fun a =>
    if a = k then -b2.toFeedLattice.basis k
    else b2.toFeedLattice.basis a + max (-b2.ε a k) 0 • b2.toFeedLattice.basis k

/-- The opposite sign convention for (35): `f_k ↦ −f_k + ∑_j [ε_kj]₊ f_j`, `f_a ↦ f_a`. -/
def flipDual (k : Fin 2) :
    (b2.mutate k).toFeedLattice.dualLattice →ₗ[ℤ] b2.toFeedLattice.dualLattice :=
  (b2.mutate k).toFeedLattice.quasidualBasis.constr ℤ fun a =>
    if a = k then -b2.toFeedLattice.quasidualBasis k +
      ∑ j, max (b2.ε k j) 0 • b2.toFeedLattice.quasidualBasis j
    else b2.toFeedLattice.quasidualBasis a

/-- `e_k ↦ e_k` in place of `e_k ↦ −e_k`; `e_a ↦ e_a + [ε_ak]₊ e_k` (`a ≠ k`). -/
def keepX (k : Fin 2) : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
  (b2.mutate k).toFeedLattice.basis.constr ℤ fun a =>
    if a = k then b2.toFeedLattice.basis k
    else b2.toFeedLattice.basis a + max (b2.ε a k) 0 • b2.toFeedLattice.basis k

/-- The statement of `basisChange_pairing_b2`, for the flipped reading: it holds. -/
theorem flip_pairing (k a b : Fin 2) :
    (flipDual k ((b2.mutate k).toFeedLattice.quasidualBasis a) : (Fin 2 → ℤ) →ₗ[ℤ] ℚ)
        (flipX k ((b2.mutate k).toFeedLattice.basis b)) =
      if a = b then ((b2.d a : ℤ) : ℚ)⁻¹ else 0 := by
  simp only [flipDual, flipX, Basis.constr_basis]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [quasidualBasis_coe, quasidual_basis, b2L_d, b2_d, b2_ε, Fin.sum_univ_two, max_def]

/-- The statement of `basisChangeX_isometry_b2`, for the flipped reading: it holds. -/
theorem flip_isometry (k a b : Fin 2) :
    b2.toFeedLattice.form (flipX k ((b2.mutate k).toFeedLattice.basis a))
        (flipX k ((b2.mutate k).toFeedLattice.basis b)) =
      (b2.mutate k).toFeedLattice.form ((b2.mutate k).toFeedLattice.basis a)
        ((b2.mutate k).toFeedLattice.basis b) := by
  simp only [flipX, Basis.constr_basis]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [Feed.toFeedLattice, Feed.mutate, b2, Fin.sum_univ_two, max_def]

/-- The statement of `basisChangeX_table_b2`, for the flipped reading: it fails. -/
theorem flip_not_table :
    ¬ ∀ k a : Fin 2, flipX k ((b2.mutate k).toFeedLattice.basis a) =
      (![![![-1, 0], ![0, 1]], ![![1, 2], ![0, -1]]] : Fin 2 → Fin 2 → Fin 2 → ℤ) k a := by
  intro h
  have h1 := congrFun (h 1 0) 1
  simp [flipX, Feed.toFeedLattice, b2_ε, Pi.basisFun_apply] at h1

/-- The statement of `basisChangeDual_table_b2`, for the flipped reading: it fails. -/
theorem flipDual_not_table :
    ¬ ∀ k a b : Fin 2, (flipDual k ((b2.mutate k).toFeedLattice.quasidualBasis a) :
        (Fin 2 → ℤ) →ₗ[ℤ] ℚ) (b2.toFeedLattice.basis b) =
      (![![![-1, 0], ![0, 1 / 2]], ![![1, 0], ![1, -1 / 2]]] : Fin 2 → Fin 2 → Fin 2 → ℚ)
        k a b := by
  intro h
  have h1 := h 1 1 0
  simp [flipDual, quasidualBasis_coe, quasidual_basis, b2_ε, Fin.sum_univ_two] at h1

/-- The statement of `mutationIsoX_b2` on the Hopf algebra map, for `keepX`: it holds. -/
theorem keep_row :
    AddMonoidAlgebra.mapDomain (keepX 1)
        (AddMonoidAlgebra.of' ℤ _ ((b2.mutate 1).toFeedLattice.basis 0)) =
      AddMonoidAlgebra.of' ℤ _ (b2.toFeedLattice.basis 0) *
        AddMonoidAlgebra.of' ℤ _ (b2.toFeedLattice.basis 1) ^ 2 := by
  have h : keepX 1 ((b2.mutate 1).toFeedLattice.basis 0) =
      b2.toFeedLattice.basis 0 + (b2.toFeedLattice.basis 1 + b2.toFeedLattice.basis 1) := by
    simp only [keepX, Basis.constr_basis]
    funext j
    fin_cases j <;> simp [Feed.toFeedLattice, b2_ε, Pi.basisFun_apply]
  simp only [AddMonoidAlgebra.of'_apply]
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow, two_nsmul,
    AddMonoidAlgebra.single_mul_single, h, one_pow, one_mul]

/-- The statement of `mutationIsoX_inv_b2` on the Hopf algebra map, for `keepX`: it fails. -/
theorem keep_not_inv_row :
    AddMonoidAlgebra.mapDomain (keepX 1)
        (AddMonoidAlgebra.of' ℤ _ ((b2.mutate 1).toFeedLattice.basis 1)) *
      AddMonoidAlgebra.of' ℤ _ (b2.toFeedLattice.basis 1) ≠ 1 := by
  simp only [AddMonoidAlgebra.of'_apply]
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, one_mul,
    AddMonoidAlgebra.one_def]
  intro h
  have h1 := congrFun ((AddMonoidAlgebra.single_left_inj one_ne_zero).1 h) 1
  simp [keepX, Feed.toFeedLattice, Pi.basisFun_apply] at h1

end ClusterAlgebra.Feed.MutationSanity.WrongReading
