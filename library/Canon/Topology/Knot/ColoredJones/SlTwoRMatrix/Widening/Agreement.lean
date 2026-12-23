import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix

open scoped TensorProduct

open Module

namespace QuantumSlTwo

variable (K : Type*) [Field K]

/-- The product basis of `V(c 0) ⊗ ⋯ ⊗ V(c (m-1))` is the basis used in the source: its vector at
`p` is `e_{p 0} ⊗ ⋯ ⊗ e_{p (m-1)}`, with `e_i = weightBasis K n i` the basis of `V(n)`. This
matches the tensor product basis written in the source (the last factor read as `e_{b_m}`).
See more: garoufalidis-le-q-holonomic, §3.1, unnumbered (in proof of Theorem 3). -/
theorem tensorBasis.apply_eq_tprod_weightBasis {m : ℕ} (c : Fin m → ℕ) (p : ∀ j, Fin (c j)) :
    tensorBasis K c p = ⨂ₜ[K] j, weightBasis K (c j) (p j) :=
  Basis.piTensorProduct_apply _ p

/-- The dimension of `V(c 0) ⊗ ⋯ ⊗ V(c (m-1))` is the product `∏ j, c j` of the dimensions,
as stated in the source.
See more: garoufalidis-le-q-holonomic, §3.1, unnumbered (in proof of Theorem 3). -/
theorem TensorRep.finrank_eq_prod {m : ℕ} (c : Fin m → ℕ) :
    finrank K (TensorRep K c) = ∏ j, c j := by
  rw [finrank_eq_card_basis (tensorBasis K c), Fintype.card_pi]
  simp

/-- `V(c 0) ⊗ ⋯ ⊗ V(c (m-1))` has a basis indexed by the tuples `a : ∀ j, Fin (c j)` whose vector
at `a` is `e_{a 0} ⊗ ⋯ ⊗ e_{a (m-1)}`, and so its dimension is `∏ j, c j`. This is the basis and
dimension described in the source, with `n_1, …, n_m` numbered `c 0, …, c (m-1)`.
See more: garoufalidis-le-q-holonomic, §3.1, unnumbered (in proof of Theorem 3). -/
theorem TensorRep.exists_basis_tprod_weightBasis_and_finrank {m : ℕ} (c : Fin m → ℕ) :
    (∃ B : Basis (∀ j, Fin (c j)) K (TensorRep K c),
      ∀ a, B a = ⨂ₜ[K] j, weightBasis K (c j) (a j)) ∧
    finrank K (TensorRep K c) = ∏ j, c j :=
  ⟨⟨tensorBasis K c, tensorBasis.apply_eq_tprod_weightBasis K c⟩, TensorRep.finrank_eq_prod K c⟩

/-- Within the range of the basis, `matrixCoord A a b` is the entry of the matrix of `A` in the
bases `tensorBasis K c` and `tensorBasis K c'`, with the upper index `b` (the output) as the row
and the lower index `a` (the input) as the column. This is how the source defines the matrix
coefficients of `A` in these bases.
See more: garoufalidis-le-q-holonomic, §3.1, unnumbered (in proof of Theorem 3). -/
theorem matrixCoord.eq_toMatrix {m : ℕ} {c c' : Fin m → ℕ} (A : TensorRep K c →ₗ[K] TensorRep K c')
    (a : ∀ j, Fin (c j)) (b : ∀ j, Fin (c' j)) :
    matrixCoord K A (fun j => a j) (fun j => b j) =
      LinearMap.toMatrix (tensorBasis K c) (tensorBasis K c') A b a := by
  rw [matrixCoord, dif_pos ⟨fun j => (a j).isLt, fun j => (b j).isLt⟩]

/-- The defining relation of the source holds for `matrixCoord` and only for it: a family `x b`,
`b j < c' j`, satisfies `A(e_{a 0} ⊗ ⋯) = ∑_b x b · e_{b 0} ⊗ ⋯` if and only if every `x b` is
`matrixCoord A a b`. In the source, the image of a basis vector under `A` is expanded as such a
sum (a sum over `b_1 < n'_1, …, b_m < n'_m`; the last factor read as `e_{b_m}`).
See more: garoufalidis-le-q-holonomic, §3.1, unnumbered (in proof of Theorem 3). -/
theorem matrixCoord.tprod_eq_sum_iff {m : ℕ} {c c' : Fin m → ℕ}
    (A : TensorRep K c →ₗ[K] TensorRep K c') (a : ∀ j, Fin (c j)) (x : (∀ j, Fin (c' j)) → K) :
    A (⨂ₜ[K] j, weightBasis K (c j) (a j)) =
        ∑ b : ∀ j, Fin (c' j), x b • (⨂ₜ[K] j, weightBasis K (c' j) (b j)) ↔
      ∀ b : ∀ j, Fin (c' j), x b = matrixCoord K A (fun j => a j) (fun j => b j) := by
  simp_rw [← tensorBasis.apply_eq_tprod_weightBasis]
  constructor
  · intro h b
    rw [matrixCoord.eq_toMatrix, LinearMap.toMatrix_apply, h, Basis.repr_sum_self]
  · intro h
    conv_lhs => rw [← (tensorBasis K c').sum_repr (A (tensorBasis K c a))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h b, matrixCoord.eq_toMatrix, LinearMap.toMatrix_apply]

/-- Outside the range of the basis, that is when some `a j ≥ c j` or some `b j ≥ c' j`,
`matrixCoord A a b` is `0`. The source only defines entries for indices in range, at basis
vectors of `V(n_1) ⊗ ⋯ ⊗ V(n_m)`; the value `0` elsewhere is a convention of this library.
See more: garoufalidis-le-q-holonomic, §3.1, unnumbered (in proof of Theorem 3). -/
theorem matrixCoord.eq_zero_of_not_lt {m : ℕ} {c c' : Fin m → ℕ}
    (A : TensorRep K c →ₗ[K] TensorRep K c') (a b : Fin m → ℕ)
    (h : (∃ j, c j ≤ a j) ∨ ∃ j, c' j ≤ b j) :
    matrixCoord K A a b = 0 := by
  rw [matrixCoord, dif_neg]
  rintro ⟨ha, hb⟩
  rcases h with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact absurd (ha j) (not_lt.mpr hj)
  · exact absurd (hb j) (not_lt.mpr hj)

/-- The zero extension of `matrixCoord` is not the extension of the entries of `B₊` given by the
source's formula: at `n₁ = n₂ = 1` and `(a, b, c, d) = (1, 0, 0, 1)`, off the range `a < n₁`,
`d < n₁`, the formula gives the entry `f₊(1, 1; 1, 0, 0) δ_{0,0} = 1`, while `matrixCoord` of
every operator on `V(1) ⊗ V(1)` at the input `(1, 0)` and the output `(0, 1)` is `0`.
See more: garoufalidis-le-q-holonomic, §3.1, unnumbered (prose before Lemma 3.1). -/
theorem matrixCoord.eq_zero_ne_braidingCoeff_one_one :
    fPlus 1 1 1 0 0 = 1 ∧ braidingCoeff true 1 1 1 0 0 1 = 1 ∧
      ∀ (c' : Fin 2 → ℕ) (A : TensorRep (RatFunc ℚ) ![1, 1] →ₗ[RatFunc ℚ] TensorRep _ c'),
        matrixCoord _ A ![1, 0] ![0, 1] = 0 := by
  have hf : fPlus 1 1 1 0 0 = 1 := by simp [fPlus, qBinom, qFalling]
  refine ⟨hf, ?_, fun c' A => matrixCoord.eq_zero_of_not_lt _ A _ _ (Or.inl ⟨0, by simp⟩)⟩
  simpa [braidingCoeff] using hf

/-- The operator `τ(σ₁) = B₊(1, 1)` on `V(1) ⊗ V(1)` has `matrixCoord` equal to `0` at the input
`(1, 0)` and the output `(0, 1)`, while the entry `(B₊(1, 1))^{0,1}_{1,0}` given by the source's
formula is `1`.
See more: garoufalidis-le-q-holonomic, §3.1, unnumbered (prose before Lemma 3.1). -/
theorem matrixCoord.braidGenerator_one_one_eq_zero_ne_braidingCoeff :
    matrixCoord _ (braidGenerator ![1, 1] 0 true) ![1, 0] ![0, 1] = 0 ∧
      braidingCoeff true 1 1 1 0 0 1 = 1 :=
  ⟨matrixCoord.eq_zero_ne_braidingCoeff_one_one.2.2 _ _,
    matrixCoord.eq_zero_ne_braidingCoeff_one_one.2.1⟩

end QuantumSlTwo
