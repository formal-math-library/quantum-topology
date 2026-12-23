import Canon.Other.Proofs.Lemmas.Subfactor.TowerBasis

/-!
# Each algebra of a Jones tower is spanned by the products `a e b`

The elements of `P_{n+2}` are finite sums of products `a e b` with `a`, `b` in `P_{n+1}`, and the
expectation onto `P_{n+1}` sends `a e b` to `λ a b`.

## Main results

* `Canon.Subfactor.JonesTower.exists_sum_incl_mul_proj`
* `Canon.Subfactor.JonesTower.condExp_sub_incl_proj_incl`
-/

universe u

namespace Canon.Subfactor.JonesTower

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} (T : N.JonesTower)

/-- Each algebra of a tower consists of the sums of the `a e b`, with `a`, `b` one level down. -/
theorem exists_sum_incl_mul_proj (n : ℕ) (y : T.obj (n + 2)) :
    ∃ (m : ℕ) (a b : Fin m → T.obj (n + 1)),
      y = ∑ k, T.incl (n + 1) (a k) * T.proj n * T.incl (n + 1) (b k) := by
  obtain ⟨m, b, hb⟩ := T.exists_fin_basis n
  choose a ha using fun k => (T.isBasicConstruction n).exists_mul_proj_eq_of_hasFiniteIndex
    (T.hasFiniteIndex_sub n) (y * T.incl (n + 1) (b k))
  refine ⟨m, a, fun k => star (b k), ?_⟩
  conv_lhs => rw [← mul_one y, ← hb, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, ← mul_assoc, ha]

theorem condExp_sub_proj (n : ℕ) :
    ((T.sub (n + 1)).condExp (T.proj n) : T.obj (n + 2)) = ((N.index.toReal⁻¹ : ℝ) : ℂ) • 1 :=
  IsBasicConstruction.condExp_proj (T.tr_incl (n + 1)) (T.coe_sub (n + 1)) (T.tr_incl_mul_proj n)

/-- The expectation one level down of `a e b`. -/
theorem condExp_sub_incl_proj_incl (n : ℕ) (a b : T.obj (n + 1)) :
    ((T.sub (n + 1)).condExp (T.incl (n + 1) a * T.proj n * T.incl (n + 1) b) : T.obj (n + 2)) =
      ((N.index.toReal⁻¹ : ℝ) : ℂ) • T.incl (n + 1) (a * b) := by
  have hmem : ∀ z, T.incl (n + 1) z ∈ T.sub (n + 1) := fun z => by
    rw [← SetLike.mem_coe, T.coe_sub]; exact ⟨z, rfl⟩
  have h1 := congrArg Subtype.val
    ((T.sub (n + 1)).condExp_mul_right (T.incl (n + 1) a * T.proj n) ⟨_, hmem b⟩)
  have h2 := congrArg Subtype.val ((T.sub (n + 1)).condExp_mul_left ⟨_, hmem a⟩ (T.proj n))
  simp only [MulMemClass.coe_mul] at h1 h2
  rw [h1, h2, T.condExp_sub_proj, mul_smul_comm, mul_one, smul_mul_assoc, map_mul]

end Canon.Subfactor.JonesTower
