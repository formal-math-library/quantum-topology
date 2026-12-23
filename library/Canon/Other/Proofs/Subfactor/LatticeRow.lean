import Canon.Other.Proofs.Subfactor.LambdaLattice
import Canon.Other.Proofs.Subfactor.PrincipalGraph

/-!
# The rows of a standard λ-lattice

The algebras `A i (i + k)` of a row, with their inclusions, Jones projections and traces.

## Main definitions

* `Canon.Subfactor.StandardLambdaLattice.row`, `rowIncl`, `rowProj`, `rowTr`
-/

noncomputable section

open scoped ComplexOrder

namespace Canon.Subfactor.StandardLambdaLattice

variable (L : StandardLambdaLattice) (i : ℕ)

/-- The algebra `A i (i + k)`, the `k`-th one of the row `i`, as a type. -/
abbrev row (k : ℕ) : Type := L.alg i (i + k)

/-- The inclusion of one algebra of a row in the next. -/
def rowIncl (k : ℕ) : L.row i k →⋆ₐ[ℂ] L.row i (k + 1) :=
  StarSubalgebra.inclusion (L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _))

/-- The inclusion of `A 0 j` in `A 0 (j + 1)`, with the row index `0` left out. -/
def rowInclusion (j : ℕ) : L.alg 0 j →⋆ₐ[ℂ] L.alg 0 (j + 1) :=
  StarSubalgebra.inclusion (L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _))

/-- The Jones projections along a row: `e_{i+k+1}` in `A i (i + k + 2)`. -/
def rowProj (k : ℕ) : L.row i (k + 2) :=
  ⟨L.proj (i + k), L.alg_mono _ _ _ _ (Nat.le_add_right i k) le_rfl (L.proj_mem (i + k))⟩

/-- The trace along a row. -/
def rowTr (k : ℕ) : L.row i k →ₗ[ℂ] ℂ :=
  L.tr.comp (L.alg i (i + k)).toSubalgebra.val.toLinearMap

theorem one_ne_zero : (1 : L.Alg) ≠ 0 := fun h => by
  simpa [h] using L.tr_one

theorem isMinimalProjection_one : IsMinimalProjection (1 : L.row i 0) := by
  refine ⟨.one _, fun h => L.one_ne_zero (congrArg Subtype.val h), fun q hq _ => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, algebraMap ℂ L.Alg c = q.1 := by
    exact StarSubalgebra.mem_bot.1 ((SetLike.ext_iff.1 (L.alg_eq_bot i (i + 0) le_rfl) q.1).1 q.2)
  have h2 : algebraMap ℂ L.Alg (c * c) = algebraMap ℂ L.Alg c := by
    rw [map_mul, hc]
    exact congrArg Subtype.val hq.isIdempotentElem.eq
  have hinj : Function.Injective (algebraMap ℂ L.Alg) := fun a b hab => by
    have := congrArg L.tr hab
    simpa [Algebra.algebraMap_eq_smul_one, L.tr_one] using this
  rcases eq_or_ne c 0 with rfl | h0
  · exact Or.inl (Subtype.ext (by simp [← hc]))
  · have : c = 1 := mul_left_cancel₀ h0 ((hinj h2).trans (mul_one c).symm)
    exact Or.inr (Subtype.ext (by simp [← hc, this]))

end Canon.Subfactor.StandardLambdaLattice

end
