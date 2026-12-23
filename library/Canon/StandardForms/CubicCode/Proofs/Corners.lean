import Canon.Quantum.CubicCode.Lattice
import Canon.Quantum.CubicCode.Proofs.StabilizerCode

/-!
# The corner factors of the cubic code on the infinite lattice

The factors of each generator at the eight corners of its cube multiply to the identity.

## Main results

* `StandardForms.CubicCode.sum_corners_inl`: the `X`-type generators.
* `StandardForms.CubicCode.sum_corners_inr`: the `Z`-type generators.
-/

open Quantum Quantum.CubicCode

namespace StandardForms

namespace CubicCode

/-- The bit of the pattern of `A_v` at the site `v + o` is that of `A_0` at `o`. -/
theorem xPattern_corner (v o : Fin 3 → ℤ) (j : Fin 2) :
    xPattern v (v + o, j) = xPattern 0 (o, j) := by
  rw [← zero_add v, ← xPattern_translate 0 v (0 + v + o, j)]
  simp

/-- The bit of the pattern of `B_v` at the site `v - o` is that of `B_0` at `-o`. -/
theorem zPattern_corner (v o : Fin 3 → ℤ) (j : Fin 2) :
    zPattern v (v - o, j) = zPattern 0 (-o, j) := by
  rw [← zero_add v, ← zPattern_translate 0 v (0 + v - o, j)]
  simp [sub_eq_add_neg, add_assoc]

/-- The factors of `A_v` at the eight corners of its cube multiply to the identity. -/
theorem sum_corners_inl (v : Fin 3 → ℤ) (j : Fin 2) :
    ∑ a : Fin 3 → Fin 2, generator (Sum.inl v) (v + fun i => ((a i : ℕ) : ℤ), j) = 0 := by
  simp only [generator, Sum.elim_inl, Finsupp.mapRange_apply, xPattern_corner]
  simp only [xPattern, xOffsets, Fin.sum_univ_two, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Finsupp.coe_add, Finsupp.coe_zero, Pi.add_apply,
    Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Finsupp.single_apply]
  revert j
  decide +kernel

/-- The factors of `B_v` at the eight corners of its cube multiply to the identity. -/
theorem sum_corners_inr (v : Fin 3 → ℤ) (j : Fin 2) :
    ∑ a : Fin 3 → Fin 2, generator (Sum.inr v) (v - fun i => ((a i : ℕ) : ℤ), j) = 0 := by
  simp only [generator, Sum.elim_inr, Finsupp.mapRange_apply, zPattern_corner]
  simp only [zPattern, zOffsets, Fin.sum_univ_two, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Finsupp.coe_add, Finsupp.coe_zero, Pi.add_apply,
    Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Finsupp.single_apply]
  revert j
  decide +kernel

end CubicCode

end StandardForms
