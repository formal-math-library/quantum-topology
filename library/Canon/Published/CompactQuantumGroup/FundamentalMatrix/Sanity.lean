/-
Tests for `Canon.Published.CompactQuantumGroup.FundamentalMatrix`.
-/
import Canon.Lemmas.Links.CompactQuantumGroup.FundamentalMatrix
import Canon.Lemmas.QuantumGroup.FinitePoints
import Canon.Published.CompactQuantumGroup.CorepMatrix.Sanity
import Canon.Published.CompactQuantumGroup.FundamentalMatrix
import Canon.QuantumGroup.Woronowicz
import Canon.QuantumGroup.Woronowicz.Witnesses.UnitaryEntries

/-!
# Tests of fundamental matrices

* The fundamental matrices are the unitary corepresentations with an invertible transpose, and their
  entries generate the C*-algebra of the quantum group.
* The matrix of a compact matrix quantum group is fundamental, and so is the matrix of the
  permutation representation of a symmetric group.
* Not fundamental are the matrix of generators of Brown's algebra, whose transpose is not
  invertible, a representation that is not unitary, a unitary matrix that is no corepresentation and
  the matrices over the zero algebra.
-/

namespace Published.CompactQuantumGroup.FundamentalMatrixTests

universe u

open CStarMinTensor FinitePoints Links.FundamentalMatrix CorepMatrixSanity

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- The fundamental matrices are the finite-dimensional unitary corepresentations whose transpose is
invertible. -/
theorem isFundamentalMatrix_iff_isUnitaryCorepMatrix [Nontrivial A] {n : ℕ}
    (v : Matrix (Fin n) (Fin n) A) :
    IsFundamentalMatrix Δ v ↔
      CompactMatrixQuantumGroup.IsUnitaryCorepMatrix Δ v ∧ IsUnit v.transpose := by
  rw [isFundamentalMatrix_iff, isUnitaryCorepMatrix_iff, and_assoc]

/-- The fundamental matrix of a compact matrix quantum group. -/
theorem isFundamentalMatrix_fund {n : ℕ} (G : CompactMatrixQuantumGroup n) :
    IsFundamentalMatrix G.comul G.fund :=
  isFundamentalMatrix_iff.2 ⟨G.fund_mem_unitary, G.comul_fund, G.isUnit_transpose⟩

/-- A fundamental matrix whose entries generate the C*-algebra makes it a compact matrix quantum
group. -/
theorem isCompactMatrixQuantumGroup [Nontrivial A] {n : ℕ} (hn : 0 < n)
    {v : Matrix (Fin n) (Fin n) A} (hv : IsFundamentalMatrix Δ v)
    (hd : Dense (StarAlgebra.adjoin ℂ (Set.range fun p : Fin n × Fin n => v p.1 p.2) : Set A)) :
    IsCompactMatrixQuantumGroup Δ v :=
  have h := isFundamentalMatrix_iff.1 hv
  ⟨hn, inferInstance, hd, h.2.1, Unitary.isUnit_coe (U := ⟨v, h.1⟩), h.2.2⟩

/-- The C*-algebra of the quantum group is the one that the entries generate. -/
theorem range_eq {n : ℕ} (G : CompactMatrixQuantumGroup n) (f : G.carrier →⋆ₐ[ℂ] A)
    (hf : Function.Injective f) :
    f.range = (StarAlgebra.adjoin ℂ
      (Set.range fun p : Fin n × Fin n => G.fund.map f p.1 p.2)).topologicalClosure := by
  have hc := (NonUnitalStarAlgHom.isometry f hf).isClosedEmbedding
  refine le_antisymm ?_ (StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_)
    hc.isClosed_range)
  · rintro _ ⟨a, rfl⟩
    refine closure_mono ?_ (image_closure_subset_closure_image hc.continuous
      ⟨a, G.dense_adjoin a, rfl⟩)
    rintro _ ⟨b, hb, rfl⟩
    refine (StarAlgebra.adjoin_le (S := (StarAlgebra.adjoin ℂ _).comap f) ?_ : _ ≤ _) hb
    rintro _ ⟨p, rfl⟩
    exact StarAlgebra.subset_adjoin ℂ _ ⟨p, rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨G.fund p.1 p.2, rfl⟩

/-- The permutation matrices make the functions on a symmetric group a compact matrix quantum
group. -/
theorem isFundamentalMatrix_permMatrix (n : ℕ) :
    IsFundamentalMatrix (comul fun g h : Equiv.Perm (Fin n) => g * h) (permMatrix n) := by
  have h1 : permMatrix n * (permMatrix n).transpose = 1 := by
    ext i j g
    simp only [Matrix.mul_apply, Matrix.transpose_apply, permMatrix, Finset.sum_apply, Pi.mul_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (g.symm j)]
    · by_cases h : i = j <;> simp [h, Matrix.one_apply]
      exact fun h' => h h'.symm
    · intro k _ hk
      rw [if_neg fun h => hk (by rw [← h, g.symm_apply_apply])]
    · simp
  have h2 : (permMatrix n).transpose * permMatrix n = 1 := by
    ext i j g
    simp only [Matrix.mul_apply, Matrix.transpose_apply, permMatrix, Finset.sum_apply, Pi.mul_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (g j)]
    · by_cases h : i = j <;> simp [h, Matrix.one_apply]
    · intro k _ hk
      rw [if_neg fun h => hk h.symm]
    · simp
  have hs : star (permMatrix n) = (permMatrix n).transpose := by
    ext i j g
    by_cases h : g i = j <;> simp [permMatrix, Matrix.star_apply, h]
  exact isFundamentalMatrix_iff.2 ⟨Unitary.mem_iff.2 ⟨by rw [hs, h2], by rw [hs, h1]⟩,
    isCorepMatrix_permMatrix n, isUnit_iff_exists.2 ⟨_, h2, h1⟩⟩

/-- The unitary matrix of generators of Brown's algebra is a corepresentation, but it is not
fundamental. -/
theorem exists_not_isFundamentalMatrix :
    ∃ (A : Type) (_ : CStarAlgebra A) (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A)
      (v : Matrix (Fin 2) (Fin 2) A), v ∈ unitary (Matrix (Fin 2) (Fin 2) A) ∧ IsCorepMatrix Δ v ∧
        ¬ IsFundamentalMatrix Δ v :=
  ⟨UnitaryEntries.BrownAlgebra, inferInstance, UnitaryEntries.comul, UnitaryEntries.u,
    UnitaryEntries.u_mem_unitary, UnitaryEntries.comul_u, fun h =>
      UnitaryEntries.not_isUnit_transpose (conditions h).2.2⟩

/-- The representation of the group of two elements by a matrix of order two that is not unitary is
not fundamental. -/
theorem not_isFundamentalMatrix_of_not_unitary :
    ¬ IsFundamentalMatrix (FinitePoints.comul xor)
      (Matrix.of fun i j b =>
        (bif b then !![1, 1; 0, -1] else 1 : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
  intro h
  have := congrFun (congrFun (congrFun (Unitary.mem_iff.1 (conditions h).1).1 0) 1) true
  simp [Matrix.mul_apply, Matrix.star_apply] at this

/-- The sign of the group of two elements is not fundamental for the operation "and" in place of the
multiplication of the group. -/
theorem not_isFundamentalMatrix_and :
    ¬ IsFundamentalMatrix (FinitePoints.comul and)
      (Matrix.of fun _ _ b => bif b then -1 else 1 : Matrix (Fin 1) (Fin 1) (Bool → ℂ)) := by
  intro h
  have := congrFun (congrFun ((isCorepMatrix_comul_iff _ _).1 (conditions h).2.1 true false) 0) 0
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Fin.sum_univ_one] at this
  norm_num at this

/-- No matrix over the zero algebra is fundamental. -/
theorem not_isFundamentalMatrix_of_subsingleton [Subsingleton A] {n : ℕ}
    (v : Matrix (Fin n) (Fin n) A) : ¬ IsFundamentalMatrix Δ v := by
  rintro ⟨G, f, hf, -⟩
  exact zero_ne_one (hf (Subsingleton.elim (f 0) (f 1)))

end Published.CompactQuantumGroup.FundamentalMatrixTests
