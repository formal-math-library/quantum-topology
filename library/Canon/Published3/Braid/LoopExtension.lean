import Canon.Braid.Pure
import Canon.Published3.Braid.LoopSemidirect
import Canon.Lemmas.Braid.Combing.Basic
import Canon.Lemmas.Braid.IndexShift
import Canon.Lemmas.Braid.PureGenerators

/-!
# The braids that fix the first end

Number the strands of a braid on `n + 1` strands by `0, …, n`. The braids whose permutation fixes
`0` form a subgroup `B_{1,n}` of `B_{n+1}`. Pulling out the strand `0` maps it onto `B_n`, with
the free group `F_n` of the loops of the strand `0` around the others as kernel, and the braids
on the strands `1, …, n` form a section. So `B_{1,n}` is the semidirect product `F_n ⋊ B_n` of
`Canon.Published3.Braid.LoopSemidirect`.

## Main definitions

* `Published3.Braid.fixingFirst n`: the subgroup `B_{1,n}` of `B_{n+1}`.
* `Published3.Braid.LoopExtension.toBraid n`: the homomorphism `F_n ⋊ B_n →* B_{n+1}` that
  identifies the semidirect product with `B_{1,n}`.
-/

namespace Published3.Braid

open _root_.Braid BraidGroup

/-- The subgroup `B_{1,n}` of `B_{n+1}`: the strands are numbered `0, …, n`, and the subgroup
consists of the braids whose permutation fixes `0`.

See more: birman-brendle-braids-survey p.57 -/
def fixingFirst (n : ℕ) : Subgroup (BraidGroup (n + 1)) :=
  (MulAction.stabilizer (Equiv.Perm (Fin (n + 1))) (0 : Fin (n + 1))).comap (toPerm (n + 1))

/-- A braid on `n` strands, read as a braid on the last `n` of `n + 1` strands: one straight
strand is added in front, and `σ i` becomes `σ (i + 1)`. -/
def afterFirst (n : ℕ) : BraidGroup n →* BraidGroup (n + 1) :=
  lift (fun i => σ ⟨i.val + 1, by omega⟩) (fun _ _ h => σ_comm (Nat.succ_le_succ h))
    (fun _ _ h => σ_braid (congrArg Nat.succ h))

/-- Adding the straight strand in front or at the end gives conjugate braids: the two differ by
the conjugation with `δ = σ (n - 1) * ⋯ * σ 0`, which carries the last strand to the front. -/
theorem afterFirst_eq (n : ℕ) (β : BraidGroup n) :
    afterFirst n β = (dualGarside (n + 1))⁻¹ * inclSucc n β * dualGarside (n + 1) := by
  have h : afterFirst n = (MulAut.conj (dualGarside (n + 1))⁻¹).toMonoidHom.comp (inclSucc n) := by
    refine hom_ext fun i => ?_
    have h1 := dualGarside_mul_σ (n := n + 1) (i := ⟨i.val, by omega⟩) (j := ⟨i.val + 1, by omega⟩)
      rfl
    rw [afterFirst, lift_σ, MonoidHom.comp_apply, inclSucc_σ, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, inv_inv, mul_assoc, ← h1, inv_mul_cancel_left]
  rw [h, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]

/-- The loop `x_j` of the free group as a braid: the strand `0` runs once around the strand
`j + 1` and back. -/
def loopToBraid (n : ℕ) : FreeGroup (Fin n) →* BraidGroup (n + 1) :=
  FreeGroup.lift fun j => PureBraidGroup.A 0 j.succ

/-- The loops of the strand `0` are conjugate, by the same braid `δ`, to the loops of the last
strand. -/
theorem loopToBraid_eq (n : ℕ) (x : FreeGroup (Fin n)) :
    loopToBraid n x =
      (dualGarside (n + 1))⁻¹ * Combing.freeToBraid n x * dualGarside (n + 1) := by
  have h : loopToBraid n =
      (MulAut.conj (dualGarside (n + 1))⁻¹).toMonoidHom.comp (Combing.freeToBraid n) := by
    refine FreeGroup.ext_hom _ _ fun j => ?_
    have h1 := inv_dualGarside_mul_band_mul (Fin.last n) j.castSucc
    have h2 : finRotate (n + 1) j.castSucc = j.succ := finRotate_of_lt j.isLt
    rw [finRotate_last, h2] at h1
    rw [loopToBraid, FreeGroup.lift_apply_of, MonoidHom.comp_apply,
      ← PureBraidGroup.lift_A_last_eq_freeToBraid, FreeGroup.lift_apply_of,
      MulEquiv.coe_toMonoidHom, PureBraidGroup.A_symm j.castSucc, PureBraidGroup.A_eq_band_sq,
      PureBraidGroup.A_eq_band_sq, map_pow, MulAut.conj_apply, inv_inv, h1]
  rw [h, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]

/-- The homomorphism `F_n ⋊ B_n →* B_{n+1}` that identifies the semidirect product with the
subgroup `B_{1,n}`. The strands of a braid in `B_{n+1}` are numbered `0, …, n`. The free generator
`x_j`, `j = 0, …, n - 1`, goes to the pure braid `A 0 (j + 1)`, in which the strand `0` runs once
around the strand `j + 1`, and a braid on `n` strands to the same braid on the strands
`1, …, n`.

See more: birman-brendle-braids-survey p.57
Convention: free generators are counted from 0, so `x_j` belongs to the strand j + 1; the loop of the strand 0 around another one is the pure braid `PureBraidGroup.A`, for which the source's formula (20) holds. -/
def LoopExtension.toBraid (n : ℕ) : LoopExtension n →* BraidGroup (n + 1) :=
  SemidirectProduct.lift (loopToBraid n) (afterFirst n) fun β => by
    refine MonoidHom.ext fun x => ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [loopToBraid_eq, loopToBraid_eq, afterFirst_eq, loopAction,
      ← Combing.inclSucc_mul_freeToBraid]
    group

end Published3.Braid
