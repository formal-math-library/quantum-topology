import Canon.Lemmas.Links2.OqSL.PrimitiveVectors
import Canon.Published2.OqSL.PrimitiveVectors
import Canon.QuantumGroup.OqSL.VectorComodule

/-!
# Tests for the primitive vectors of a comodule of `O_q(SL_n)`

The primitive vectors of the vector comodule are the multiples of the first basis vector, and
invariant vectors are primitive.  The primitive vectors are the vectors that the linear forms
`r(-, x i j)` with `j < i` kill, for the universal R-form `r`.
-/

namespace Published2.OqSL.PrimitiveVectorsSanity

open scoped TensorProduct

open QuantumGroup WithConv CategoryTheory

open QuantumGroup.OqSL (x vectorComodule)

universe u w

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ} (hq : q ^ 2 ≠ 1)

/-- The defining property, with the values `⟨E i, m₁⟩` of the pairing. -/
theorem mem_primitiveVectors {M : Comod.{u, u, w} k (OqSL k q n).1} {m : M} :
    m ∈ primitiveVectors hq M ↔
      ∀ i, TensorProduct.rid k M ((slForm hq (Uq.E k q _ i)).ofConv.lTensor M (M.coact m)) = 0 := by
  rw [primitiveVectors, Submodule.mem_iInf]
  rfl

/-- The primitive vectors are the vectors that the linear forms `r(-, x i j)` with `j < i` kill, for
the universal R-form `r`. -/
theorem mem_primitiveVectors_iff {c : k} (hc : c ^ n * (q : k) = 1) {M : FDComod k (OqSL k q n).1}
    {m : M} : m ∈ primitiveVectors hq M.toComod ↔
      ∀ i j, j < i → TensorProduct.rid k M (((rForm hc).flip (x i j)).lTensor M (M.coact m)) = 0 :=
  mem_primitiveVectors_iff_rForm hq hc

/-- Invariant vectors are primitive. -/
theorem mem_primitiveVectors_of_coact {M : Comod.{u, u, w} k (OqSL k q n).1} {m : M}
    (h : M.coact m = m ⊗ₜ 1) : m ∈ primitiveVectors hq M := by
  refine (mem_primitiveVectors hq).2 fun i => ?_
  rw [h, LinearMap.lTensor_tmul, slForm_E_one, TensorProduct.tmul_zero, map_zero]

/-- A map of comodules sends primitive vectors to primitive vectors. -/
theorem map_mem_primitiveVectors {M N : FDComod k (OqSL k q n).1} (f : M ⟶ N) {m : M}
    (h : m ∈ primitiveVectors hq M.toComod) :
    FDComod.Hom.toLinearMap f m ∈ primitiveVectors hq N.toComod := by
  rw [mem_primitiveVectors] at h ⊢
  intro i
  refine (LinearMap.congr_fun (FDComod.act_comm (slForm hq (Uq.E k q _ i)).ofConv f)
    m).symm.trans ?_
  exact (congrArg (FDComod.Hom.toLinearMap f) (h i)).trans (map_zero _)

/-- The primitive vectors of the vector comodule are the multiples of the first basis vector. -/
theorem primitiveVectors_vectorComodule :
    primitiveVectors hq (vectorComodule q (n + 1)).toComod =
      k ∙ (Pi.single 0 1 : Fin (n + 1) → k) := by
  have key (s : Fin (n + 1 - 1)) (v : Fin (n + 1) → k) :
      FDComod.act (slForm hq (Uq.E k q _ s)).ofConv (vectorComodule q (n + 1)) v =
        v (Fin.succ s) • (Pi.single (Fin.castSucc s) 1 : Fin (n + 1) → k) := by
    suffices h : FDComod.act (slForm hq (Uq.E k q _ s)).ofConv (vectorComodule q (n + 1)) =
        (LinearMap.proj (Fin.succ s)).smulRight (Pi.single (Fin.castSucc s) 1 : Fin (n + 1) → k)
      from LinearMap.congr_fun h v
    refine (Pi.basisFun k (Fin (n + 1))).ext fun j => ?_
    rw [Pi.basisFun_apply]
    refine (congrArg (fun t => TensorProduct.rid k _
      ((slForm hq (Uq.E k q _ s)).ofConv.lTensor _ t))
        (OqSL.vectorCoact_single q (n + 1) j)).trans ?_
    simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, slForm_E_x]
    refine (Finset.sum_eq_single (Fin.castSucc s : Fin (n + 1)) (fun i _ hi => by
      rw [if_neg fun h => hi (Fin.ext h.1), zero_smul])
        fun h => absurd (Finset.mem_univ _) h).trans ?_
    rw [LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.single_apply]
    exact congrArg (· • (Pi.single (Fin.castSucc s) 1 : Fin (n + 1) → k))
      (if_congr ⟨fun h => Fin.ext h.2.symm, fun h => ⟨rfl, h ▸ rfl⟩⟩ rfl rfl)
  ext v
  refine (mem_primitiveVectors hq).trans (Iff.trans ?_ Submodule.mem_span_singleton.symm)
  refine (forall_congr' fun i => Eq.congr_left (key i v)).trans ?_
  constructor
  · intro h
    refine ⟨v 0, funext fun j => ?_⟩
    induction j using Fin.cases with
    | zero => simp
    | succ s =>
      have h1 : (Pi.single s.castSucc 1 : Fin (n + 1) → k) ≠ 0 := by simp
      have h0 : v s.succ = 0 := (smul_eq_zero.1 (h s)).resolve_right h1
      simp [h0]
  · rintro ⟨a, rfl⟩ s
    simp

end Published2.OqSL.PrimitiveVectorsSanity
