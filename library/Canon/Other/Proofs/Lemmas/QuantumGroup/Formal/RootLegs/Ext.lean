import Canon.Other.Proofs.Lemmas.Algebra.CompletedBaseChange
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CorePowers
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreClosure

/-!
# Linear maps out of the completed tensor powers of `U_√ℏ`

The products over the legs span the completed tensor powers topologically, so a linear map out of
one into another is known from its values on them.

## Main statements

* `Canon.FormalQuantumGroup.rootMk_C_tprod`: pure tensors are products over the legs.
* `Canon.FormalQuantumGroup.linearMap_ext_legs`: two linear maps agreeing on them are equal.
* `Canon.FormalQuantumGroup.rootPlace_rootPlace`: placing twice is placing once.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {a : I → I → ℤ} {d : I → kˣ}
  {l m n : ℕ}

/-- A constant pure tensor is the product of its factors in their legs. -/
theorem rootMk_C_tprod (f : Fin n → Free I k) :
    rootMk a d n (C (PiTensorProduct.tprod k f)) =
      (List.ofFn fun i ↦ rootLeg a d i (mk a d (C (f i)))).prod := by
  rw [tprod_eq_prod_single, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
  rw [rootLeg_mk]
  simp only [Function.comp_apply]
  congr 1
  simp [legSeries, mapAlgHom_apply, HAdic.squareParameter_C, -PiTensorProduct.singleAlgHom_apply]

/-- Two linear maps between completed tensor powers of `U_√ℏ` that agree on the products over the
legs agree. -/
theorem linearMap_ext_legs {F G : RootPower a d n →ₗ[PowerSeries k] RootPower a d m}
    (hFG : ∀ g : Fin n → RootPower a d 1,
      F (List.ofFn fun i ↦ rootPlace a d (singleLeg i) (g i)).prod =
        G (List.ofFn fun i ↦ rootPlace a d (singleLeg i) (g i)).prod) : F = G := by
  have hC : ∀ z : ⨂[k] _ : Fin n, Free I k, F (rootMk a d n (C z)) = G (rootMk a d n (C z)) := by
    intro z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c f =>
      rw [show (C (c • PiTensorProduct.tprod k f) :
          PowerSeries (⨂[k] _ : Fin n, Free I k)) = c • C (PiTensorProduct.tprod k f) by
        ext j; simp [coeff_C], map_smul, LinearMap.map_smul_of_tower,
        LinearMap.map_smul_of_tower]
      congr 1
      have := hFG fun i ↦ rootLeg a d 0 (mk a d (C (f i)))
      simpa [rootPlace_rootLeg, rootMk_C_tprod] using this
    | add x y hx hy => simp [map_add, hx, hy]
  ext x
  rw [← sub_eq_zero]
  refine rootPower_eq_zero _ fun N ↦ ?_
  obtain ⟨u, rfl⟩ := rootMk_surjective (a := a) (d := d) x
  obtain ⟨v, hv⟩ := CoreClosure.exists_sub_sum_eq u N
  refine ⟨F (rootMk a d n v) - G (rootMk a d n v), ?_⟩
  rw [sub_eq_iff_eq_add] at hv
  rw [hv, map_add, map_add, map_add, ← X_pow_smul_rootMk, map_smul, map_smul, smul_sub]
  simp only [map_sum]
  rw [Finset.sum_congr rfl fun p _ ↦ show F (rootMk a d n (X ^ p * C (coeff p u))) =
      G (rootMk a d n (X ^ p * C (coeff p u))) by
    rw [← X_pow_smul_rootMk, map_smul, map_smul, hC]]
  abel

/-- Linear maps out of the square agree if they agree on products of two legs. -/
theorem linearMap_ext_pair {F G : RootPower a d 2 →ₗ[PowerSeries k] RootPower a d m}
    (hFG : ∀ x y, F (rootPlace a d (singleLeg 0) x * rootPlace a d (singleLeg 1) y) =
      G (rootPlace a d (singleLeg 0) x * rootPlace a d (singleLeg 1) y)) : F = G :=
  linearMap_ext_legs fun g ↦ by simpa [List.ofFn_succ] using hFG (g 0) (g 1)

/-- Placing twice is placing once. -/
theorem rootPlace_rootPlace (σ : Fin l ↪ Fin m) (τ : Fin m ↪ Fin n) (x : RootPower a d l) :
    rootPlace a d τ (rootPlace a d σ x) = rootPlace a d (σ.trans τ) x := by
  obtain ⟨u, rfl⟩ := rootMk_surjective (a := a) (d := d) x
  simp only [rootPlace_rootMk]
  congr 1
  ext j
  simp only [mapAlgHom_apply, coeff_map, RingHom.coe_coe]
  exact DFunLike.congr_fun (f := (placeLegs τ).comp (placeLegs σ))
    (PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ by
      simp [placeLegs, tensorPowerLift_single, -PiTensorProduct.singleAlgHom_apply]) _

end Canon.FormalQuantumGroup

end
