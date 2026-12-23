/-
The defining representation of the quantum group of `sl(n)`.
-/
import Canon.RepresentationTheory.QuantumGroup.Forms.UqAt
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.IntervalCases

/-!
# The defining representation of `U_q(sl(n))`

For a unit `q` of a commutative ring `k` and a rank `n`, the quantum group of `sl(n + 1)`, that is
`QuantumGroup.UqAt (CartanMatrix.A n) 1 q`, acts on `k^{n + 1}` with basis `e_0, …, e_n`: the
generators `E_i`, `F_i` act as the Chevalley generators of `sl(n + 1)` do in its defining
representation, `E_i e_{i+1} = e_i` and `F_i e_i = e_{i+1}`, and `K_i` is diagonal,
`K_i e_j = q^(δ_{i,j} - δ_{i+1,j}) e_j`.

## Main definitions

* `QuantumGroup.slDefiningWeight`: the eigenvalue of `K_i` on `e_j`.
* `QuantumGroup.slDefiningMatrix`: the matrices of the generators.
* `QuantumGroup.slDefiningRep`: the representation, an algebra map into the endomorphisms of
  `Fin (n + 1) → k`.

The values on the basis, the highest weight vector `e_0` of weight `ϖ₁`, the irreducibility over
a field and the comparison with the defining representation of the Lie algebra `sl(n + 1)` are
proved in `Canon.RepresentationTheory.QuantumGroup.Forms.DefiningRep.Sanity`.
-/

noncomputable section

universe u

namespace QuantumGroup

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The eigenvalue `q^(δ_{i,j} - δ_{i+1,j})` of `K_i` on the basis vector `e_j` of the defining
representation: `q` for `j = i`, `q⁻¹` for `j = i + 1` and `1` otherwise. -/
def slDefiningWeight (q : kˣ) (i : Fin n) (j : Fin (n + 1)) : kˣ :=
  q ^ ((if j = i.castSucc then 1 else 0) - (if j = i.succ then 1 else 0) : ℤ)

/-- The matrices by which the generators of `U_q(sl(n + 1))` act on `k^{n + 1}` in the basis
`e_0, …, e_n`: `E_i` has the single entry `1` in row `i`, column `i + 1`, `F_i` the single entry
`1` in row `i + 1`, column `i`, and `K_i`, `K_i⁻¹` are diagonal with the entries
`slDefiningWeight q i j` and their inverses. -/
def slDefiningMatrix (q : kˣ) : Gen (Fin n) → Matrix (Fin (n + 1)) (Fin (n + 1)) k
  | .E i => Matrix.single i.castSucc i.succ 1
  | .F i => Matrix.single i.succ i.castSucc 1
  | .K i => Matrix.diagonal fun j => (slDefiningWeight q i j : k)
  | .Kinv i => Matrix.diagonal fun j => ((slDefiningWeight q i j)⁻¹ : kˣ)

private theorem single_mul_single_eq_ite {m : ℕ} (a b c d : Fin m) (x y : k) :
    Matrix.single a b x * Matrix.single c d y =
      if b = c then Matrix.single a d (x * y) else 0 := by
  split_ifs with h
  · subst h
    simp
  · exact Matrix.single_mul_single_of_ne x a b c h y

private theorem diagonal_mul_single {m : ℕ} (v : Fin m → k) (a b : Fin m) (x : k) :
    Matrix.diagonal v * Matrix.single a b x = Matrix.single a b (v a * x) := by
  ext c d
  simp only [Matrix.diagonal_mul, Matrix.single_apply]
  split_ifs with h <;> simp_all

private theorem single_mul_diagonal {m : ℕ} (v : Fin m → k) (a b : Fin m) (x : k) :
    Matrix.single a b x * Matrix.diagonal v = Matrix.single a b (x * v b) := by
  ext c d
  simp only [Matrix.mul_diagonal, Matrix.single_apply]
  split_ifs with h <;> simp_all

/-- The matrices `slDefiningMatrix q` satisfy the defining relations of `U_q(sl(n + 1))`. -/
theorem slDefiningMatrix_rel (q : kˣ) ⦃x y : FreeAlgebra k (Gen (Fin n))⦄
    (r : UqAt.Rel (CartanMatrix.A n) 1 q x y) :
    FreeAlgebra.lift k (slDefiningMatrix q) x = FreeAlgebra.lift k (slDefiningMatrix q) y := by
  cases r with
  | K_Kinv i =>
    simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, slDefiningMatrix,
      Matrix.diagonal_mul_diagonal, Units.mul_inv, Matrix.diagonal_one]
  | Kinv_K i =>
    simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, slDefiningMatrix,
      Matrix.diagonal_mul_diagonal, Units.inv_mul, Matrix.diagonal_one]
  | K_K i j =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, slDefiningMatrix, Matrix.diagonal_mul_diagonal,
      mul_comm]
  | K_E i j =>
    simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, slDefiningMatrix,
      diagonal_mul_single, single_mul_diagonal, Matrix.smul_single, Pi.one_apply, pow_one,
      smul_eq_mul, mul_one, one_mul, ← Units.val_mul]
    congr 2
    rw [slDefiningWeight, slDefiningWeight, ← zpow_add]
    congr 1
    simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  | K_F i j =>
    simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, slDefiningMatrix,
      diagonal_mul_single, single_mul_diagonal, Matrix.smul_single, Pi.one_apply, pow_one,
      smul_eq_mul, mul_one, one_mul, ← Units.val_mul]
    congr 2
    rw [slDefiningWeight, slDefiningWeight, ← zpow_add]
    congr 1
    simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  | E_F i =>
    simp only [map_mul, map_smul, map_sub, FreeAlgebra.lift_ι_apply, slDefiningMatrix,
      single_mul_single_eq_ite, if_true, Pi.one_apply, pow_one]
    ext a b
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.single_apply,
      slDefiningWeight, smul_eq_mul, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first | omega | simp
  | E_F_ne i j h =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, slDefiningMatrix, single_mul_single_eq_ite,
      Fin.succ_inj, Fin.castSucc_inj, h, Ne.symm h, if_false]
  | serre_E i j h =>
    have hXX : Matrix.single i.castSucc i.succ (1 : k) * Matrix.single i.castSucc i.succ 1 = 0 := by
      rw [single_mul_single_eq_ite, if_neg (fun e => by rw [Fin.ext_iff] at e; simp at e)]
    simp only [serreSum, map_sum, map_smul, map_mul, map_pow, map_zero, FreeAlgebra.lift_ι_apply,
      slDefiningMatrix]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_range] at hr
    by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
    · have hN : (1 - CartanMatrix.A n i j).toNat = 2 := by
        simp only [CartanMatrix.A, Matrix.of_apply, if_neg h, if_pos hadj]
        decide
      have hXYX : Matrix.single i.castSucc i.succ (1 : k) * Matrix.single j.castSucc j.succ 1 *
          Matrix.single i.castSucc i.succ 1 = 0 := by
        simp only [single_mul_single_eq_ite, ite_mul, zero_mul, Fin.ext_iff, Fin.val_succ,
          Fin.val_castSucc]
        split_ifs <;> first | omega | simp
      rw [hN] at hr ⊢
      interval_cases r <;> simp [sq, hXX, hXYX]
    · have hN : (1 - CartanMatrix.A n i j).toNat = 1 := by
        simp only [CartanMatrix.A, Matrix.of_apply, if_neg h, if_neg hadj]
        decide
      have hXY :
          Matrix.single i.castSucc i.succ (1 : k) * Matrix.single j.castSucc j.succ 1 = 0 := by
        rw [single_mul_single_eq_ite,
          if_neg (fun e => by rw [Fin.ext_iff] at e; simp at e; omega)]
      have hYX :
          Matrix.single j.castSucc j.succ (1 : k) * Matrix.single i.castSucc i.succ 1 = 0 := by
        rw [single_mul_single_eq_ite,
          if_neg (fun e => by rw [Fin.ext_iff] at e; simp at e; omega)]
      rw [hN] at hr ⊢
      interval_cases r <;> simp [hXY, hYX]
  | serre_F i j h =>
    have hXX : Matrix.single i.succ i.castSucc (1 : k) * Matrix.single i.succ i.castSucc 1 = 0 := by
      rw [single_mul_single_eq_ite, if_neg (fun e => by rw [Fin.ext_iff] at e; simp at e)]
    simp only [serreSum, map_sum, map_smul, map_mul, map_pow, map_zero, FreeAlgebra.lift_ι_apply,
      slDefiningMatrix]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_range] at hr
    by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
    · have hN : (1 - CartanMatrix.A n i j).toNat = 2 := by
        simp only [CartanMatrix.A, Matrix.of_apply, if_neg h, if_pos hadj]
        decide
      have hXYX : Matrix.single i.succ i.castSucc (1 : k) * Matrix.single j.succ j.castSucc 1 *
          Matrix.single i.succ i.castSucc 1 = 0 := by
        simp only [single_mul_single_eq_ite, ite_mul, zero_mul, Fin.ext_iff, Fin.val_succ,
          Fin.val_castSucc]
        split_ifs <;> first | omega | simp
      rw [hN] at hr ⊢
      interval_cases r <;> simp [sq, hXX, hXYX]
    · have hN : (1 - CartanMatrix.A n i j).toNat = 1 := by
        simp only [CartanMatrix.A, Matrix.of_apply, if_neg h, if_neg hadj]
        decide
      have hXY :
          Matrix.single i.succ i.castSucc (1 : k) * Matrix.single j.succ j.castSucc 1 = 0 := by
        rw [single_mul_single_eq_ite,
          if_neg (fun e => by rw [Fin.ext_iff] at e; simp at e; omega)]
      have hYX :
          Matrix.single j.succ j.castSucc (1 : k) * Matrix.single i.succ i.castSucc 1 = 0 := by
        rw [single_mul_single_eq_ite,
          if_neg (fun e => by rw [Fin.ext_iff] at e; simp at e; omega)]
      rw [hN] at hr ⊢
      interval_cases r <;> simp [hXY, hYX]

/-- The defining representation of the quantum group `U_q(sl(n + 1))`, the quantum deformation
of the defining representation of `sl(n + 1)`: the algebra map from `U_q(sl(n + 1))` to the
endomorphisms of `V = k^{n + 1}` under which, for the basis `e_0, …, e_n` of `V`, the generators
`E_i` and `F_i` act as the Chevalley generators of `sl(n + 1)` do, `E_i e_{i+1} = e_i` and
`E_i e_j = 0` for `j ≠ i + 1`, `F_i e_i = e_{i+1}` and `F_i e_j = 0` for `j ≠ i`, and each `K_i`
acts diagonally, `K_i e_j = q^(δ_{i,j} - δ_{i+1,j}) e_j`.

See more: khovanov-rozansky-matrix-factorizations-i p.102
See more: khovanov-rozansky-matrix-factorizations-i p.102
See more: khovanov-sl3-link-homology p.2
Convention: the rank `n` counts the simple roots: the source's `sl(n)`, `n ≥ 2`, is rank `n - 1` here and its basis is numbered from `0`; `V` is `Fin (n + 1) → k`, the action is the algebra map to its endomorphisms; `k` is any commutative ring, `q` any unit; in rank `0` both are `k`. -/
def slDefiningRep (n : ℕ) (q : kˣ) :
    UqAt (CartanMatrix.A n) 1 q →ₐ[k] Module.End k (Fin (n + 1) → k) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin (n + 1)) (Fin (n + 1)) k ≃ₐ[k] _).toAlgHom.comp <|
    RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (slDefiningMatrix q), slDefiningMatrix_rel q⟩

end QuantumGroup
