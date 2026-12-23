import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CorePowers

/-!
# Tensors over the legs of the completed tensor powers of `U_√ℏ`

A family of elements of the first completed power, one for each leg of the `n`-th, gives the product
of their copies in those legs.

## Main definitions

* `Canon.FormalQuantumGroup.legTensor`: the product over the legs, as a multilinear map.

## Main results

* `Canon.FormalQuantumGroup.legTensor_mul`: tensors over the legs multiply leg by leg.
* `Canon.FormalQuantumGroup.legTensor_mulSingle`: a single leg.
-/

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {a : I → I → ℤ} {d : I → kˣ} {n : ℕ}

variable (a d n) in
/-- The product over the legs, as a multilinear map. -/
def legTensor :
    MultilinearMap (PowerSeries k) (fun _ : Fin n ↦ RootPower a d 1) (RootPower a d n) :=
  (MultilinearMap.mkPiAlgebraFin (PowerSeries k) n (RootPower a d n)).compLinearMap
    fun i ↦ (rootPlace a d (singleLeg i)).toLinearMap

theorem legTensor_apply (x : Fin n → RootPower a d 1) :
    legTensor a d n x = (List.ofFn fun i ↦ rootPlace a d (singleLeg i) (x i)).prod := by
  simp [legTensor]

/-- Tensors over the legs multiply leg by leg. -/
theorem legTensor_mul (x y : Fin n → RootPower a d 1) :
    legTensor a d n x * legTensor a d n y = legTensor a d n fun i ↦ x i * y i := by
  rw [legTensor_apply, legTensor_apply, legTensor_apply,
    ← FiniteType.EnvelopingPower.prod_ofFn_mul _ _ fun i j hij ↦ commute_rootPlace hij _ _]
  simp only [map_mul]

/-- Tensors with all legs but one equal to `1`. -/
theorem legTensor_mulSingle (i : Fin n) (u : RootPower a d 1) :
    legTensor a d n (Pi.mulSingle i u) = rootPlace a d (singleLeg i) u := by
  rw [legTensor_apply, List.ofFn_eq_map,
    List.prod_map_eq_pow_single i _ fun j hj _ ↦ by simp [Pi.mulSingle_eq_of_ne hj],
    List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i), pow_one,
    Pi.mulSingle_eq_same]

end Canon.FormalQuantumGroup

end
