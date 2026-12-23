import Canon.Other.Proofs.Lemmas.QuantumGroup.PowerTwist

/-!
# Coloured vectors in a tensor power

A projection on colours of all factors is fixed by the projection on the colour of each factor, so
the inclusion of `L ⊗ Z^{⊗m}` in `Y^{⊗(m+1)}` after it lands in the vectors that have the colour of
`L` at the first place and the given colours at the others.

## Main results

* `Canon.WeightRepresentation.singleSeq_mul_prefixColour`
* `Canon.WeightRepresentation.colouredIncl_comp_powerSingle`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Canon.WeightRepresentation

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {RD : RootDatum D X}
  {k : Type u} [CommRing k] {q : kˣ} {Y L Z : WeightRepresentation RD q}

/-- The projection on colours of all factors is fixed by the projection on each of its colours. -/
theorem singleSeq_mul_prefixColour {C : Type*} (g : C → (Y ⟶ Y)) {m : ℕ} (r : Fin m → C)
    (j : Fin m) (hg : g (r j) ≫ g (r j) = g (r j)) :
    singleSeq (g (r j)) m j * prefixColour g m r = prefixColour g m r := by
  classical
  let Ψ : CategoryTheory.End (Y.tensorPower m) →* Module.End k (⨂[k] _ : Fin m, Y.space) :=
    ((LinearEquiv.conjAlgEquiv k (Y.tensorPowerEquiv m)).toAlgHom.comp
      (endHom (Y.tensorPower m))).toRingHom.toMonoidHom
  have hΨ : Function.Injective Ψ := fun a b h =>
    hom_ext ((Y.tensorPowerEquiv m).conj.injective h)
  let σ : Fin m → Module.End k Y.space := fun i => (g (r i)).toLinearMap
  have hs : ∀ i : Fin m, Ψ (singleSeq (g (r i)) m i) =
      PiTensorProduct.mapMonoidHom (Pi.mulSingle i (σ i)) := fun i => by
    rw [singleSeq, dif_pos i.isLt]
    refine LinearMap.ext fun x => ?_
    refine (LinearMap.congr_fun (tensorPowerEquiv_powerSingle (g (r i)) m i i.isLt) _).trans ?_
    exact congrArg (PiTensorProduct.map _) ((Y.tensorPowerEquiv m).apply_symm_apply x)
  refine hΨ ?_
  rw [map_mul, prefixColour, map_list_prod, List.map_ofFn, hs]
  simp only [Function.comp_def, hs]
  rw [← Function.comp_def PiTensorProduct.mapMonoidHom, ← List.map_ofFn, ← map_list_prod,
    ← map_mul]
  refine congrArg _ (funext fun a => ?_)
  rw [Pi.mul_apply, List.ofFn_eq_map]
  have hprod : ((List.finRange m).map fun i => Pi.mulSingle i (σ i)).prod a = σ a := by
    rw [Pi.list_prod_apply, List.map_map]
    refine (List.prod_map_eq_pow_single a _ fun i hi _ => ?_).trans ?_
    · simp [Pi.mulSingle_eq_of_ne (Ne.symm hi)]
    · simp [List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange a)]
  rw [hprod]
  rcases eq_or_ne a j with rfl | h
  · rw [Pi.mulSingle_eq_same]
    exact congrArg Hom.toLinearMap hg
  · rw [Pi.mulSingle_eq_of_ne h, one_mul]

/-- A morphism that fixes the inclusion of `L` fixes the inclusion of `L ⊗ Z^{⊗m}` at the first
place. -/
theorem prefixIncl_comp_powerSingle_zero {iL : L ⟶ Y} {iZ : Z ⟶ Y} {g : Y ⟶ Y}
    (hg : iL ≫ g = iL) : ∀ m,
    prefixIncl iL iZ m ≫ powerSingle g (m + 1) 0 m.succ_pos = prefixIncl iL iZ m
  | 0 => by
    rw [powerSingle_succ_self]
    refine hom_ext (TensorProduct.ext (LinearMap.ext fun a => LinearMap.ext fun t => ?_))
    exact congrArg (fun y => (1 : k) ⊗ₜ[k] y)
      (congrArg (fun f => f.toLinearMap ((show k from t) • a)) hg)
  | m + 1 => by
    rw [powerSingle_succ g (Nat.succ_pos m)]
    refine hom_ext (TensorProduct.ext (LinearMap.ext fun a => TensorProduct.ext' fun p y => ?_))
    exact congrArg (fun z => z ⊗ₜ[k] iZ.toLinearMap y) (congrArg (fun f => f.toLinearMap (a ⊗ₜ p))
      (prefixIncl_comp_powerSingle_zero hg m))

/-- The inclusion after a projection on colours is fixed by the colour of `L` at the first place
and by each colour at its place. -/
theorem colouredIncl_comp_powerSingle {C : Type*} {iL : L ⟶ Y} {iZ : Z ⟶ Y} {g₀ : Y ⟶ Y}
    {gY : C → (Y ⟶ Y)} {gZ : C → (Z ⟶ Z)} (hg₀ : iL ≫ g₀ = iL)
    (hg : ∀ c, iZ ≫ gY c = gZ c ≫ iZ) (hgZ : ∀ c, gZ c ≫ gZ c = gZ c) {m : ℕ} (r : Fin m → C)
    (a : Fin (m + 1)) :
    ((tensorLeftHom L _ (prefixColour gZ m r) : L.tensor (Z.tensorPower m) ⟶ _) ≫
        prefixIncl iL iZ m) ≫
      powerSingle ((Fin.cons g₀ fun j => gY (r j) : Fin (m + 1) → (Y ⟶ Y)) a) (m + 1) a a.isLt =
      (tensorLeftHom L _ (prefixColour gZ m r) : L.tensor (Z.tensorPower m) ⟶ _) ≫
        prefixIncl iL iZ m := by
  induction a using Fin.cases with
  | zero =>
    rw [Category.assoc]
    exact congrArg (fun f => CategoryStruct.comp
      (tensorLeftHom L _ (prefixColour gZ m r) : L.tensor (Z.tensorPower m) ⟶ _) f)
      (prefixIncl_comp_powerSingle_zero hg₀ m)
  | succ j =>
    simp only [Fin.cons_succ, Fin.val_succ]
    rw [Category.assoc, prefixIncl_comp_powerSingle (hg _) m j j.isLt, ← Category.assoc]
    have h := congrArg (tensorLeftHom L (Z.tensorPower m))
      (singleSeq_mul_prefixColour gZ r j (hgZ _))
    rw [map_mul, singleSeq, dif_pos j.isLt] at h
    exact congrArg (fun f => CategoryStruct.comp f (prefixIncl iL iZ m)) h

end Canon.WeightRepresentation

end
