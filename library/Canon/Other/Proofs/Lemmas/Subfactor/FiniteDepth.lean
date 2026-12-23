import Canon.Other.Proofs.Subfactor.StandardInvariant
import Canon.Other.Proofs.Lemmas.Subfactor.FiniteGraphNorm
import Canon.Other.Proofs.Lemmas.Subfactor.GraphSequence
import Canon.Other.Proofs.Lemmas.Subfactor.RowFiniteDimensional
import Canon.Other.Proofs.Lemmas.Subfactor.TowerRowData
import Canon.Other.Proofs.Lemmas.Subfactor.TowerUniqueness
import Canon.Other.Proofs.Lemmas.Subfactor.IndexExistence
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

/-!
# The index in finite depth

In finite depth the squared norm of the principal graph is the index. The norm of a finite graph
is an eigenvalue of an integer matrix, so the index is then an algebraic integer; subfactors of
transcendental index have finite index without having finite depth.

## Main results

* `Canon.Subfactor.JonesTower.graphNorm_principalGraph_sq_eq`
* `Canon.Subfactor.exists_isIntegral_index_eq`
* `Canon.Subfactor.exists_hasFiniteIndex_infinite_principalGraph`
-/

open scoped ENNReal ComplexOrder

universe u v

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

/-- A real eigenvalue of the adjacency matrix of a finite graph is an algebraic integer. -/
theorem PointedGraph.isIntegral_of_eigenvalue (G : PointedGraph.{v}) [Fintype G.V] {r : ℝ}
    {f : G.V → ℝ} (hf : f ≠ 0) (h : ∀ x, ∑ y, (G.mult x y : ℝ) * f y = r * f x) :
    IsIntegral ℤ r := by
  classical
  set A : Matrix G.V G.V ℤ := Matrix.of fun x y => (G.mult x y : ℤ)
  refine ⟨A.charpoly, A.charpoly_monic, ?_⟩
  rw [← Polynomial.eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨f, hf, ?_⟩
  ext x
  simp [Matrix.mulVec, dotProduct, A, Matrix.diagonal_apply, Matrix.scalar_apply, sub_mul,
    Finset.sum_sub_distrib, h x]

namespace JonesTower

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} (T : N.JonesTower)

theorem graphNorm_principalGraph_sq_eq [Finite T.principalGraph.V] :
    T.principalGraph.graphNorm ^ 2 = N.index := by
  have := T.finiteDimensional_evenRow
  have : Finite (Subfactor.principalPart (A := T.evenRow)
      (fun k => T.commutantProj (Nat.zero_le k)) (fun k => T.commutantIncl (Nat.zero_le k))
      (T.isMinimalProjection_one 0)).V := ‹Finite T.principalGraph.V›
  refine (T.isRowData_evenRow.graphNorm_sq_eq (T.isMinimalProjection_one 0)).trans ?_
  rw [inv_inv, ENNReal.ofReal_toReal T.hasFiniteIndex]

end JonesTower

/-- The index of a subfactor with a finite principal graph is an algebraic integer. -/
theorem exists_isIntegral_index_eq {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]
    [IIOneFactor M] {N : Subfactor M} (T : N.JonesTower) [Finite T.principalGraph.V] :
    ∃ a : ℝ, IsIntegral ℤ a ∧ N.index = ENNReal.ofReal a := by
  cases nonempty_fintype T.principalGraph.V
  obtain ⟨r, hr, ⟨f, hf, hfr⟩, -⟩ := T.principalGraph.exists_graphNorm_eq_isGreatest
  have hi := T.principalGraph.isIntegral_of_eigenvalue hf hfr
  rw [← T.graphNorm_principalGraph_sq_eq, hr]
  rcases le_total 0 r with h | h
  · exact ⟨r ^ 2, hi.pow 2, (ENNReal.ofReal_pow h 2).symm⟩
  · exact ⟨0, isIntegral_zero, by simp [ENNReal.ofReal_of_nonpos h]⟩

/-- Some subfactor of finite index has an infinite principal graph in every tower: one of
transcendental index. -/
theorem exists_hasFiniteIndex_infinite_principalGraph :
    ∃ (M : Type) (_ : CStarAlgebra M) (_ : FiniteVonNeumannAlgebra M) (_ : IIOneFactor M)
      (N : Subfactor M), N.HasFiniteIndex ∧ ∀ T : N.JonesTower, ¬ Finite T.principalGraph.V := by
  set l := liouvilleNumber 2
  have hl : Transcendental ℤ l := by
    simpa using transcendental_liouvilleNumber (m := 2) le_rfl
  have h0 : 0 ≤ l := tsum_nonneg fun _ => by positivity
  obtain ⟨M, i₁, i₂, i₃, N, hN⟩ := exists_index_eq_of_four_le (r := ENNReal.ofReal (4 + l))
    (by rw [← ENNReal.ofReal_ofNat 4]; exact ENNReal.ofReal_le_ofReal (by linarith))
  refine ⟨M, i₁, i₂, i₃, N, by simp [HasFiniteIndex, hN], fun T _ => ?_⟩
  obtain ⟨a, ha, h⟩ := exists_isIntegral_index_eq T
  rw [hN] at h
  have hla : 4 + l = a := by
    rcases le_total 0 a with h' | h'
    · exact (ENNReal.ofReal_eq_ofReal_iff (by linarith) h').1 h
    · rw [ENNReal.ofReal_of_nonpos h', ENNReal.ofReal_eq_zero] at h
      linarith
  refine hl ?_
  have : IsIntegral ℤ l := by
    have h4 : IsIntegral ℤ (4 : ℝ) := by simpa using isIntegral_algebraMap (R := ℤ) (A := ℝ) (x :=
        4)
    simpa [← hla] using ha.sub h4
  exact this.isAlgebraic

end Canon.Subfactor
