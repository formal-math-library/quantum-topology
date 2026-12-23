/-
The R-matrix of the small quantum group of sl₂ belongs to one of the two coproducts only.
-/
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Rep

/-!
# The handedness of `R_ζ`

Replacing the coproduct by its flip destroys the intertwining property of `R_ζ`.  The proof reads
the second tensor factor on the highest weight vector of `V_1`, where `E` is `0` and `K` is `ζ`.

## Main results

* `QuantumGroup.SmallSlTwo.rMatrix_mul_comm_comul_ne`: `R_ζ Δᵒᵖ(E) ≠ Δ(E) R_ζ` for `ℓ > 1`.
-/

noncomputable section

open TensorProduct

universe u

namespace QuantumGroup

namespace SmallSlTwo

attribute [local instance] isSmallRoot

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ)
  [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- The coefficient at `v_0` of the image of `v_0` in `V_1`. -/
def highestCoeff (hℓ : 1 < ℓ) : SmallSlTwo ζ ℓ →ₗ[k] k :=
  LinearMap.proj 0 ∘ₗ LinearMap.applyₗ (Pi.single (0 : Fin 2) (1 : k)) ∘ₗ
    (simpleRep ζ ℓ 1 hℓ).toLinearMap

/-- A two-tensor read on `v_0` of `V_1` in its second factor. -/
def readHighest (hℓ : 1 < ℓ) : SmallSlTwo ζ ℓ ⊗[k] SmallSlTwo ζ ℓ →ₗ[k] SmallSlTwo ζ ℓ :=
  (TensorProduct.rid k (SmallSlTwo ζ ℓ)).toLinearMap ∘ₗ
    (highestCoeff ζ ℓ hℓ).lTensor (SmallSlTwo ζ ℓ)

/-- The value of `readHighest` on a pure tensor. -/
theorem readHighest_tmul (hℓ : 1 < ℓ) (a b : SmallSlTwo ζ ℓ) :
    readHighest ζ ℓ hℓ (a ⊗ₜ b) = highestCoeff ζ ℓ hℓ b • a := by
  simp [readHighest]

/-- If `b` has `v_0` as an eigenvector, the reading is multiplicative against `a ⊗ b`. -/
theorem readHighest_mul_tmul (hℓ : 1 < ℓ) {b : SmallSlTwo ζ ℓ} {c : k}
    (hb : simpleRep ζ ℓ 1 hℓ b (Pi.single 0 1) = c • Pi.single 0 1) (a : SmallSlTwo ζ ℓ)
    (X : SmallSlTwo ζ ℓ ⊗[k] SmallSlTwo ζ ℓ) :
    readHighest ζ ℓ hℓ (X * (a ⊗ₜ b)) =
      readHighest ζ ℓ hℓ X * readHighest ζ ℓ hℓ (a ⊗ₜ b) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  | tmul x y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, readHighest_tmul, readHighest_tmul, readHighest_tmul,
      smul_mul_smul_comm]
    congr 1
    simp [highestCoeff, map_mul, hb, mul_comm]

/-- The reading is multiplicative against `R_ζ`. -/
theorem readHighest_mul_rMatrix (hℓ : 1 < ℓ) (X : SmallSlTwo ζ ℓ ⊗[k] SmallSlTwo ζ ℓ) :
    readHighest ζ ℓ hℓ (X * rMatrix ζ ℓ) =
      readHighest ζ ℓ hℓ X * readHighest ζ ℓ hℓ (rMatrix ζ ℓ) := by
  let P : SmallSlTwo ζ ℓ ⊗[k] SmallSlTwo ζ ℓ → Prop := fun Y =>
    ∀ X, readHighest ζ ℓ hℓ (X * Y) = readHighest ζ ℓ hℓ X * readHighest ζ ℓ hℓ Y
  have hmul : ∀ Y Z, P Y → P Z → P (Y * Z) := fun Y Z hY hZ X => by
    rw [← mul_assoc, hZ, hY, hZ, mul_assoc]
  have hsmul : ∀ (c : k) Y, P Y → P (c • Y) := fun c Y hY X => by
    rw [mul_smul_comm, map_smul, map_smul, hY, mul_smul_comm]
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → SmallSlTwo ζ ℓ ⊗[k] SmallSlTwo ζ ℓ),
      (∀ i ∈ s, P (f i)) → P (∑ i ∈ s, f i) := fun s f hf X => by
    rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => hf i hi X
  have hK : ∀ j, simpleRep ζ ℓ 1 hℓ (K ζ ℓ ^ j) (Pi.single 0 1) =
      (ζ : k) ^ j • Pi.single 0 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_smul, simpleRep_K_single, smul_smul]
      congr 1
      simp [pow_succ]
  have hE : ∀ m, ∃ c : k, simpleRep ζ ℓ 1 hℓ (E ζ ℓ ^ m) (Pi.single 0 1) = c • Pi.single 0 1 := by
    intro m
    induction m with
    | zero => exact ⟨1, by simp⟩
    | succ m ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨0, ?_⟩
      rw [pow_succ', map_mul, Module.End.mul_apply, hc, map_smul, zero_smul,
        show simpleRep ζ ℓ 1 hℓ (E ζ ℓ) (Pi.single 0 1) = 0 from
          simpleRep_E_single_zero ζ ℓ 1 hℓ, smul_zero]
  exact hmul _ _ (hsum _ _ fun m _ => hsmul _ _ fun X =>
      readHighest_mul_tmul ζ ℓ hℓ (hE m).choose_spec _ X)
    (hsmul _ _ (hsum _ _ fun i _ => hsum _ _ fun j _ => hsmul _ _ fun X =>
      readHighest_mul_tmul ζ ℓ hℓ (hK j) _ X)) X

/-- For `ℓ > 1`, `R_ζ Δᵒᵖ(E) ≠ Δ(E) R_ζ`: the source's R-matrix intertwines `Δ` with `Δᵒᵖ` and
not `Δᵒᵖ` with `Δ`. -/
theorem rMatrix_mul_comm_comul_ne (hℓ : 1 < ℓ) :
    rMatrix ζ ℓ * TensorProduct.comm k _ _ (Coalgebra.comul (R := k) (E ζ ℓ)) ≠
      Coalgebra.comul (R := k) (E ζ ℓ) * rMatrix ζ ℓ := by
  intro h
  have hR := (isUniversalRMatrix ζ ℓ).mul_comul (E ζ ℓ)
  obtain ⟨R', hR'⟩ := (isUniversalRMatrix ζ ℓ).isUnit.exists_left_inv
  rw [comul_E, map_add, TensorProduct.comm_tmul, TensorProduct.comm_tmul] at h hR
  set d := readHighest ζ ℓ hℓ (rMatrix ζ ℓ) with hd
  have h1 : simpleRep ζ ℓ 1 hℓ (1 : SmallSlTwo ζ ℓ) (Pi.single 0 1) =
      (1 : k) • Pi.single 0 1 := by simp
  have hE : simpleRep ζ ℓ 1 hℓ (E ζ ℓ) (Pi.single 0 1) = (0 : k) • Pi.single 0 1 := by
    rw [zero_smul]; exact simpleRep_E_single_zero ζ ℓ 1 hℓ
  have hK : simpleRep ζ ℓ 1 hℓ (K ζ ℓ) (Pi.single 0 1) = (ζ : k) • Pi.single 0 1 := by
    rw [simpleRep_K_single]; simp
  have hval : readHighest ζ ℓ hℓ (E ζ ℓ ⊗ₜ K ζ ℓ) = (ζ : k) • E ζ ℓ ∧
      readHighest ζ ℓ hℓ ((1 : SmallSlTwo ζ ℓ) ⊗ₜ E ζ ℓ) = 0 ∧
      readHighest ζ ℓ hℓ (K ζ ℓ ⊗ₜ E ζ ℓ) = 0 ∧
      readHighest ζ ℓ hℓ (E ζ ℓ ⊗ₜ (1 : SmallSlTwo ζ ℓ)) = E ζ ℓ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp [readHighest_tmul, highestCoeff, hE, hK]
  have e1 := congrArg (readHighest ζ ℓ hℓ) h
  have e2 := congrArg (readHighest ζ ℓ hℓ) hR
  simp only [mul_add, add_mul, map_add, readHighest_mul_rMatrix,
    readHighest_mul_tmul ζ ℓ hℓ hK, readHighest_mul_tmul ζ ℓ hℓ hE,
    readHighest_mul_tmul ζ ℓ hℓ h1] at e1 e2
  simp only [← hd, hval.1, hval.2.1, hval.2.2.1, hval.2.2.2, mul_zero, zero_mul, add_zero,
    zero_add, mul_smul_comm, smul_mul_assoc] at e1 e2
  have h0 : d * E ζ ℓ = 0 := by
    have e : ((ζ : k) ^ 2 - 1) • (d * E ζ ℓ) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero, pow_two, ← smul_smul, e2, ← e1]
    exact (smul_eq_zero.1 e).resolve_left
      (sub_ne_zero.2 ((isPrimitiveRoot_sq ζ ℓ).ne_one hℓ))
  have hd' : (readHighest ζ ℓ hℓ) R' * d = 1 := by
    rw [hd, ← readHighest_mul_rMatrix ζ ℓ hℓ, hR', Algebra.TensorProduct.one_def,
      readHighest_tmul]
    simp [highestCoeff]
  have hE0 : E ζ ℓ = 0 := by rw [← one_mul (E ζ ℓ), ← hd', mul_assoc, h0, mul_zero]
  have h2 := congrFun (LinearMap.congr_fun (congrArg (simpleRep ζ ℓ 1 hℓ) hE0)
    (Pi.single 1 1)) 0
  rw [simpleRep_E_apply, map_zero] at h2
  simp [eWeight, balancedInt] at h2

end SmallSlTwo

end QuantumGroup

end
