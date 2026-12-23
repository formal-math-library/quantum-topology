import Canon.Other.Proofs.Lemmas.HopfAlgebra.ConvolutionPrimitive
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AdInvariant.Beads

/-!
# The adjoint action on a tensor power at skew-primitive elements

For `Δ y = y ⊗ 1 + g ⊗ y` the adjoint action of `y` on a tensor power is the sum over the legs of
its adjoint action on one leg, with that of `g` on the legs before it; for `Δ y = y ⊗ g + 1 ⊗ y`
the legs after it carry that of `g`.

## Main statements

* `Canon.LegActions.adjointPowerAct_leftSkew`, `Canon.LegActions.adjointPowerAct_rightSkew`.
-/

noncomputable section

open scoped TensorProduct
open Coalgebra HopfAlgebra WithConv Canon.LegMerge

namespace Canon.LegActions

attribute [-simp] PiTensorProduct.singleAlgHom_apply

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {n : ℕ}

theorem commute_inLeg_self (u : H) (i j : Fin n) :
    Commute (inLeg (k := k) i u) (inLeg j u) := by
  rcases eq_or_ne i j with rfl | h
  · exact Commute.refl _
  · exact commute_inLeg h u u

/-- The adjoint action of a group-like element on some legs is conjugation in them. -/
theorem prod_map_sideAct_apply (u v : H) : ∀ (L : List (Fin n)) (z : ⨂[k] _ : Fin n, H),
    (L.map fun l ↦
      sideAct (k := k) (H := H) (l, true) u * sideAct (k := k) (H := H) (l, false) v).prod z =
      (L.map fun l ↦ inLeg l u).prod * z * (L.map fun l ↦ inLeg l (antipode k v)).prod
  | [], z => by simp
  | l :: L, z => by
    have hc : Commute (inLeg (k := k) l (antipode k v))
        (L.map fun l ↦ inLeg l (antipode k v)).prod :=
      Commute.list_prod_right _ _ fun x hx ↦ by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
        exact commute_inLeg_self _ _ _
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, sideAct_true, sideAct_false,
      prod_map_sideAct_apply u v L z, hc.eq, mul_assoc]

/-- The adjoint action in one leg at an element with coproduct `a ⊗ b + c ⊗ d`. -/
theorem sideConv_apply_of_comul_eq (j : Fin n) {y a b c d : H}
    (hy : comul y = a ⊗ₜ[k] b + c ⊗ₜ[k] d) (z : ⨂[k] _ : Fin n, H) :
    (convAct (sideAct (k := k) (H := H) (j, true)) *
      convAct (sideAct (k := k) (H := H) (j, false))) y z =
      inLeg j a * z * inLeg j (antipode k b) + inLeg j c * z * inLeg j (antipode k d) := by
  rw [convMul_apply_of_comul_eq hy]
  simp [sideAct_true, sideAct_false, mul_assoc]

theorem sideConv_apply_one (j : Fin n) :
    (convAct (sideAct (k := k) (H := H) (j, true)) *
      convAct (sideAct (k := k) (H := H) (j, false))) (1 : H) = 1 := by
  rw [convMul_apply_unit]
  simp

theorem sideConv_apply_groupLike (j : Fin n) {g : H} (hg : comul g = g ⊗ₜ[k] g) :
    (convAct (sideAct (k := k) (H := H) (j, true)) *
      convAct (sideAct (k := k) (H := H) (j, false))) g =
      sideAct (j, true) g * sideAct (j, false) g :=
  convMul_apply_groupLike hg

/-- The adjoint action at an element with coproduct `y ⊗ 1 + g ⊗ y`. -/
theorem adjointPowerAct_leftSkew {y g : H} (hy : comul y = y ⊗ₜ[k] 1 + g ⊗ₜ[k] y)
    (hg : comul g = g ⊗ₜ[k] g) (hε : counit (R := k) y = 0) (z : ⨂[k] _ : Fin n, H) :
    adjointPowerAct n y z = ∑ j, (((List.finRange n).filter (· < j)).map fun l ↦ inLeg l g).prod *
      (inLeg j y * z + inLeg j g * z * inLeg j (antipode k y)) *
      (((List.finRange n).filter (· < j)).map fun l ↦ inLeg l (antipode k g)).prod := by
  rw [adjointPowerAct, ← List.ofFn_eq_map, convProd_apply_leftSkew hy hε _ sideConv_apply_one,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Module.End.mul_apply, List.ofFn_eq_map, ← List.map_take, ← filter_lt_finRange,
    sideConv_apply_groupLike _ hg, prod_map_sideAct_apply, sideConv_apply_of_comul_eq _ hy,
    antipode_one, map_one, mul_one]

/-- The adjoint action at an element with coproduct `y ⊗ g + 1 ⊗ y`. -/
theorem adjointPowerAct_rightSkew {y g : H} (hy : comul y = y ⊗ₜ[k] g + 1 ⊗ₜ[k] y)
    (hg : comul g = g ⊗ₜ[k] g) (hεg : counit (R := k) g = 1) (hε : counit (R := k) y = 0)
    (z : ⨂[k] _ : Fin n, H) :
    adjointPowerAct n y z = ∑ j, (((List.finRange n).filter (j < ·)).map fun l ↦ inLeg l g).prod *
      (inLeg j y * z * inLeg j (antipode k g) + z * inLeg j (antipode k y)) *
      (((List.finRange n).filter (j < ·)).map fun l ↦ inLeg l (antipode k g)).prod := by
  rw [adjointPowerAct, ← List.ofFn_eq_map,
    convProd_apply_rightSkew hy hg hεg hε _ sideConv_apply_one, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Module.End.mul_apply, List.ofFn_eq_map, ← List.map_drop, ← filter_gt_finRange,
    sideConv_apply_groupLike _ hg, prod_map_sideAct_apply, sideConv_apply_of_comul_eq _ hy,
    map_one, one_mul]
  have hc : ∀ (u : H) (v : H), Commute (inLeg (k := k) j u)
      (((List.finRange n).filter (j < ·)).map fun l ↦ inLeg l v).prod := fun u v ↦
    Commute.list_prod_right _ _ fun x hx ↦ by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
      exact commute_inLeg (ne_of_lt (by simpa using (List.mem_filter.1 hl).2)) u v
  simp only [mul_add, add_mul, mul_assoc, ← (hc _ _).eq]
  simp only [← mul_assoc, (hc _ _).eq]

/-- The adjoint action at a primitive element is its commutator in each leg. -/
theorem adjointPowerAct_primitive {y : H} (hy : comul y = y ⊗ₜ[k] 1 + 1 ⊗ₜ[k] y)
    (hε : counit (R := k) y = 0) (z : ⨂[k] _ : Fin n, H) :
    adjointPowerAct n y z = ∑ j, (inLeg j y * z + z * inLeg j (antipode k y)) := by
  rw [adjointPowerAct_leftSkew hy
    (by rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]) hε]
  simp

end Canon.LegActions

end
