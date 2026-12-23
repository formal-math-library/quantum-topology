import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.DualPair

/-!
# The dual of a module `V_α`

The last coordinate of `V_α` has the weight of the highest vector of `V_(-α)` and is killed by `E`.
Its lowered vectors are non-zero multiples of all the coordinates, so the dual is `V_(-α)`.

## Main results

* `Canon.UnrolledWeightModule.nonempty_highestWeightModule_neg_iso_dual`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup
open HopfAlgebra (antipode)

variable {r : ℕ} [r.AtLeastTwo]

/-- **The dual of `V_α` is `V_(-α)`.** -/
theorem nonempty_highestWeightModule_neg_iso_dual (α : ℂ) :
    Nonempty (highestWeightModule r (-α) ≅
      ((highestWeightModule r α)ᘁ : UnrolledWeightModule r)) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by have := NeZero.pos r; omega⟩
  let V : UnrolledWeightModule r := (highestWeightModule r α)ᘁ
  let φ : Module.Dual ℂ (Fin r → ℂ) := LinearMap.proj (⟨m, by omega⟩ : Fin r)
  have hmr : (m : ℂ) = r - 1 := by rw [hm]; push_cast; ring
  have hH : (hwDualAction r α H φ) = hwWeight r (-α) (0 : ℕ) • φ := by
    refine (Pi.basisFun ℂ (Fin r)).ext fun j => ?_
    rw [Pi.basisFun_apply, hwDualAction_apply, antipode_H, map_neg, LinearMap.neg_apply,
      hwAction_H, hwDiag_single, map_neg, map_smul, LinearMap.smul_apply, LinearMap.proj_apply]
    by_cases h : j = (⟨m, by omega⟩ : Fin r)
    · subst h
      simp only [Pi.single_eq_same, smul_eq_mul, hwWeight]
      push_cast
      linear_combination (2 : ℂ) * hmr
    · simp [Pi.single_eq_of_ne' h]
  have hE : hwDualAction r α E φ = 0 := by
    refine (Pi.basisFun ℂ (Fin r)).ext fun ⟨j, hj⟩ => ?_
    rw [Pi.basisFun_apply, hwDualAction_apply]
    obtain _ | j := j
    · rw [hwAction_antipode_E_single_zero, map_zero]; rfl
    · rw [hwAction_antipode_E_single_succ j hj, map_smul]
      simp [φ, Fin.ext_iff, show m ≠ j by omega]
  have hw : (φ : V.obj) ∈ weightSpace V.obj (hwWeight r (-α) (0 : ℕ)) := mem_weightSpace.2 hH
  let f : highestWeightModule r (-α) ⟶ V := highestMap (φ : V.obj) hw hE
  -- the lowered vectors
  let ψ : Fin r → Module.Dual ℂ (Fin r → ℂ) := fun i => hwDualAction r α (F ^ (i : ℕ)) φ
  have hne : ∀ i j (h : i + j = m),
      φ (hwAction r α (antipode ℂ (F ^ i)) (Pi.single ⟨j, by omega⟩ 1)) ≠ 0 := by
    intro i
    induction i with
    | zero => intro j h; obtain rfl : j = m := by omega
              simp [φ, HopfAlgebra.antipode_one]
    | succ i ih =>
      intro j h
      rw [pow_succ', HopfAlgebra.antipode_mul_antidistrib, map_mul, Module.End.mul_apply,
        hwAction_antipode_F_single j (by omega), map_smul, map_smul]
      exact mul_ne_zero (neg_ne_zero.2 (Complex.exp_ne_zero _)) (ih (j + 1) (by omega))
  have hzero : ∀ (i j : Fin r), (i : ℕ) + j ≠ m → ψ i (Pi.single j 1) = 0 := fun i j h => by
    have e : φ (hwAction r α (antipode ℂ (F ^ (i : ℕ))) (hwAction r α (antipode ℂ H)
        (Pi.single j 1))) = hwWeight r (-α) (i : ℕ) * ψ i (Pi.single j 1) := by
      have hi := mem_weightSpace.1 (F_pow_mem_weightSpace hw (i : ℕ))
      rw [show hwWeight r (-α) (0 : ℕ) - 2 * (i : ℕ) = hwWeight r (-α) (i : ℕ) by
        simp [hwWeight]] at hi
      exact LinearMap.congr_fun (show hwDualAction r α H (ψ i) = hwWeight r (-α) (i : ℕ) • ψ i
        from hi) (Pi.single j 1)
    rw [antipode_H, map_neg, LinearMap.neg_apply, hwAction_H, hwDiag_single, map_neg, map_smul,
      map_neg, map_smul] at e
    change -(hwWeight r α j * ψ i (Pi.single j 1)) = _ at e
    have e' : (-hwWeight r α j - hwWeight r (-α) (i : ℕ)) * ψ i (Pi.single j 1) = 0 := by
      linear_combination e
    refine (mul_eq_zero.1 e').resolve_left fun q => h ?_
    have q' : ((i : ℕ) : ℂ) + ((j : ℕ) : ℂ) = (m : ℂ) := by
      simp only [hwWeight] at q
      linear_combination q / 2 - hmr
    exact_mod_cast q'
  have hf : ∀ x : Fin r → ℂ, (linearMap f x : Module.Dual ℂ (Fin r → ℂ)) = ∑ i, x i • ψ i := by
    intro x
    conv_lhs => rw [← (Pi.basisFun ℂ (Fin r)).sum_repr x]
    refine (map_sum (linearMap f) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (map_smul (linearMap f) _ _).trans ?_
    rw [Pi.basisFun_apply, Pi.basisFun_repr]
    exact congrArg (x i • ·) (highestMap_single _ hw hE i)
  have hinj : Function.Injective (linearMap f) := by
    refine (injective_iff_map_eq_zero (linearMap f)).2 fun (x : Fin r → ℂ) hx => funext fun i => ?_
    let j : Fin r := ⟨m - i, by omega⟩
    have e : (∑ k, x k • ψ k : Module.Dual ℂ (Fin r → ℂ)) (Pi.single j 1) = 0 := by
      rw [← hf x]
      exact LinearMap.congr_fun (show (linearMap f x : Module.Dual ℂ (Fin r → ℂ)) = 0 from hx) _
    rw [LinearMap.sum_apply, Finset.sum_eq_single i (fun k _ hk => by
      rw [LinearMap.smul_apply, hzero k j fun h => hk (Fin.ext (by simp only [j] at h; omega)),
        smul_zero]) (by simp)] at e
    exact (mul_eq_zero.1 e).resolve_right (hne i (m - i) (by omega))
  let e := (linearMap f).linearEquivOfInjective hinj
    (show Module.finrank ℂ (Fin r → ℂ) = Module.finrank ℂ (Module.Dual ℂ (Fin r → ℂ)) from
      Subspace.dual_finrank_eq.symm)
  have he : ∀ x, e x = linearMap f x := fun _ => rfl
  refine ⟨{ hom := f
            inv := ObjectProperty.homMk ⟨FGModuleCat.ofHom e.symm.toLinearMap, fun u =>
              LinearMap.ext fun y => e.injective ?_⟩
            hom_inv_id := eq_of_linearMap_eq (LinearMap.ext fun x => e.symm_apply_apply x)
            inv_hom_id := eq_of_linearMap_eq (LinearMap.ext fun y => e.apply_symm_apply y) }⟩
  show e (e.symm (V.obj.action u y)) = e ((highestWeightModule r (-α)).obj.action u (e.symm y))
  rw [e.apply_symm_apply, he, linearMap_comm, ← he, e.apply_symm_apply]

end Canon.UnrolledWeightModule
