import Canon.Other.Proofs.QuantumGroup.CartanDatum

/-!
# Cartan data of the classical types B, C and D

The Cartan data of `so(2n+1)`, `sp(2n)` and, for `n ≥ 4`, `so(2n)` on Mathlib's Cartan
matrices, with the nodes numbered as there: the special end of the diagram is the last one.
-/

noncomputable section

namespace Canon.CartanDatum

/-- The Cartan datum of type `B n`, that of `so(2n+1)`: the last simple root is short.


-/
def typeB (n : ℕ) : CartanDatum (Fin n) where
  a i j := CartanMatrix.B n j i
  d i := if (i : ℕ) + 1 = n then 1 else 2
  d_pos i := by split_ifs <;> norm_num
  a_self i := CartanMatrix.B_diag n i
  a_nonpos i j h := CartanMatrix.B_off_diag_nonpos n j i h.symm
  symmetrizable i j := by
    have hi := i.isLt
    have hj := j.isLt
    simp only [CartanMatrix.B, Matrix.of_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_ofNat,
      Fin.ext_iff]
    split_ifs <;> omega

/-- The Cartan datum of type `C n`, that of `sp(2n)`: the last simple root is long.


-/
def typeC (n : ℕ) : CartanDatum (Fin n) where
  a i j := CartanMatrix.C n j i
  d i := if (i : ℕ) + 1 = n then 2 else 1
  d_pos i := by split_ifs <;> norm_num
  a_self i := CartanMatrix.C_diag n i
  a_nonpos i j h := CartanMatrix.C_off_diag_nonpos n j i h.symm
  symmetrizable i j := by
    have hi := i.isLt
    have hj := j.isLt
    simp only [CartanMatrix.C, Matrix.of_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_ofNat,
      Fin.ext_iff]
    split_ifs <;> omega

/-- The Cartan datum of type `D n` with all symmetrisers one: for `n ≥ 4` that of the simple Lie
algebra `so(2n)`.


-/
def typeD (n : ℕ) : CartanDatum (Fin n) where
  a i j := CartanMatrix.D n i j
  d _ := 1
  d_pos _ := one_pos
  a_self i := CartanMatrix.D_diag n i
  a_nonpos i j h := CartanMatrix.D_off_diag_nonpos n i j h
  symmetrizable i j := by
    simpa using congrFun (congrFun (CartanMatrix.D_transpose n) j) i

end Canon.CartanDatum

end
