/-
The tensor product of a p-DG module and a p-complex.
-/
import Canon.Algebra.PDG.Tensor

/-!
# The tensor product of a p-DG module and a p-complex

The tensor product of a p-DG module `M` over `A` and a p-complex `V` is a p-DG module over `A`, with
the action on the first factor and the differential of the Leibniz rule.  The p-complex may be the
one that underlies a p-DG module over another p-DG algebra `B`.

## Main definitions

* `Published3.PDG.tensor M V`: the p-DG module `M ⊗ V`.
-/

noncomputable section

open TensorProduct

namespace Published3.PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} [Fact p.Prime] [CharP k p]

/-- The **tensor product** `M ⊗ V` of a p-DG module `M` over `A` and a p-complex `V`: the algebra
`A` acts on the first factor, the degrees add, and `∂ (m ⊗ v) = ∂ m ⊗ v + m ⊗ ∂ v`.

Convention: `V` is the p-complex that underlies a p-DG module over any p-DG algebra `B`, and it stands on the right; the source writes `V ⊗ M`. The degree of the differentials is any integer `δ` for the source's `2`.

See more: khovanov-qi-approach-categorification-some p.15 -/
def tensor (M : PDG.Mod A) (V : PDG.Mod B) : PDG.Mod A where
  carrier := M.carrier ⊗[k] V.carrier
  grading := Submodule.tensorGrading M.grading V.grading
  d := TensorProduct.map M.d LinearMap.id + TensorProduct.map LinearMap.id V.d
  isInternal := (M.box V).isInternal
  smul_mem i j a t ha ht := by
    refine Submodule.tensorGrading_induction
      (p := fun t => a • t ∈ Submodule.tensorGrading M.grading V.grading (i + j))
      (by rw [smul_zero]; exact zero_mem _) (fun r s hrs m hm v hv => ?_)
      (fun s t hs ht => by rw [smul_add]; exact add_mem hs ht)
      (fun c t ht => by rw [smul_comm]; exact Submodule.smul_mem _ c ht) ht
    rw [smul_tmul', ← hrs, ← add_assoc]
    exact Submodule.tmul_mem_tensorGrading (M.smul_mem ha hm) hv
  map_mem := (M.box V).map_mem
  leibniz a t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m v =>
      simp only [smul_tmul', LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        M.leibniz, add_tmul, smul_add]
      abel
    | add x y hx hy =>
      simp only [smul_add, map_add, hx, hy]
      abel
  pow_eq_zero := (M.box V).pow_eq_zero

end Published3.PDG
