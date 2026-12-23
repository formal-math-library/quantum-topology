import Canon.RepresentationTheory.QuantumGroup.ModifiedSLn.SignedSequence

namespace QuantumGroup.SlSimpleRootReading

open QuantumGroup
open scoped Matrix

/-- For every natural `n` and all `i j : Fin (n - 1)`, the `j`-th coordinate of the `i`-th
simple root of `slRootDatum n` is the Cartan matrix entry `CartanMatrix.A (n - 1) j i`: `2` at
`j = i`, `-1` when `i` and `j` are adjacent, `0` otherwise. At `n ≤ 1` there is no index and
the statement is vacuous.
See more: Khovanov–Lauda III, §4.1, unnumbered (equations 4.7-4.9).
Catalogue: qt-def-lusztig-s-modified-quantum-group. -/
theorem slRootDatum_simpleRoot_apply (n : ℕ) (i j : Fin (n - 1)) :
    (slRootDatum n).simpleRoot i j = CartanMatrix.A (n - 1) j i := by
  have hd : CartanMatrix.A (n - 1) j j = 2 := congrFun (CartanMatrix.A_diag _) j
  show (cartanOfGram (CartanMatrix.A (n - 1)))ᵀ j i = _
  rw [Matrix.transpose_apply, cartanOfGram, Matrix.of_apply, hd,
    Int.mul_ediv_cancel_left _ two_ne_zero]
  exact (CartanMatrix.A_isSymm _).apply j i

/-- For every natural `n`, the last index `i : Fin (n - 1)` (`i.val + 1 = n - 1`) and every
weight `l : Fin (n - 1) → ℤ`, the weight `l + α_i` of `slRootDatum n` is `l` with `2` added at
`i`, `1` taken off at the coordinate `j` with `j.val + 2 = n - 1`, and the other coordinates
unchanged. At `n ≤ 1` there is no such `i`; at `n = 2` the middle branch never applies.
See more: Khovanov–Lauda III, §4.1, unnumbered (equations 4.7-4.9).
Catalogue: qt-def-lusztig-s-modified-quantum-group. -/
theorem add_simpleRoot_of_last (n : ℕ) (i : Fin (n - 1)) (hi : i.val + 1 = n - 1)
    (l : Fin (n - 1) → ℤ) :
    l + (slRootDatum n).simpleRoot i =
      fun j => if j = i then l j + 2 else if j.val + 2 = n - 1 then l j - 1 else l j := by
  funext j
  have hj := j.isLt
  rw [Pi.add_apply, slRootDatum_simpleRoot_apply]
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> omega

/-- At `n = 3`, `l = (1, 0)` and the last index `1`, the weight `l + α_1 = (0, 2)` of
`slRootDatum 3` differs from the tuple that puts `l_1 + 2` at the last coordinate and
`l_1 - 1 = -1` at the coordinate before it, that is from `(-1, 2)`: the coordinate before the
last is `l_0 - 1`, not `l_1 - 1`.
See more: Khovanov–Lauda III, §4.1, unnumbered (equations 4.7-4.9).
Catalogue: qt-def-lusztig-s-modified-quantum-group. -/
theorem three_add_simpleRoot_ne_reading :
    (![1, 0] : Fin (3 - 1) → ℤ) + (slRootDatum 3).simpleRoot 1 ≠
      fun j : Fin (3 - 1) =>
        if j.val + 1 = 3 - 1 then (![1, 0] : Fin (3 - 1) → ℤ) 1 + 2
        else if j.val + 2 = 3 - 1 then (![1, 0] : Fin (3 - 1) → ℤ) 1 - 1
        else (![1, 0] : Fin (3 - 1) → ℤ) j := by
  intro h
  have h0 := congrFun h 0
  rw [Pi.add_apply, slRootDatum_simpleRoot_apply] at h0
  simp [CartanMatrix.A] at h0

end QuantumGroup.SlSimpleRootReading
