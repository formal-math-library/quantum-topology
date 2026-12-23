import Canon.Other.Proofs.Lemmas.QuantumGroup.TwistedShapovalovNondegenerate

/-!
# Uniqueness of the Shapovalov form of a tensor product

A system of sesquilinear forms on the tensor products of highest weight modules with `τ u` adjoint
to `u`, preserved on tensoring with a highest weight vector and equal to one on no factors, is
given by the quasi-R-matrix.
-/

noncomputable section

open TensorProduct MulOpposite

namespace Canon.QuantumGroup.HighestWeightTensor

universe u

variable {I : Type u} (D : CartanDatum I)

/-- The defining properties determine the whole system of forms. -/
theorem eq_quasiRTwistedForm_of_adjoint
    (β : ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ), HighestWeightTensor D n
      →ₛₗ[(barQ : RatFunc ℚ →+* RatFunc ℚ)] HighestWeightTensor D n →ₗ[RatFunc ℚ] RatFunc ℚ)
    (h0 : ∀ n : Fin 0 → I → ℕ, β n (empty D n 1) (empty D n 1) = 1)
    (hτ : ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ) (u : QuantumGroup D.rootLattice qVar)
      (v w : HighestWeightTensor D n), β n (u • v) w = β n v ((tau D.rootLattice u).unop • w))
    (hiso : ∀ {m : ℕ} (n : Fin (m + 1) → I → ℕ) (x y : HighestWeightTensor D (Fin.init n)),
      β n (snoc D n (x ⊗ₜ highestWeightVector D (n (Fin.last m))))
          (snoc D n (y ⊗ₜ highestWeightVector D (n (Fin.last m)))) = β (Fin.init n) x y) :
    ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ), β n = quasiRTwistedForm D n := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro n
    refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
    obtain ⟨a, rfl⟩ := (empty D n).surjective v
    obtain ⟨b, rfl⟩ := (empty D n).surjective w
    have e : ∀ c : RatFunc ℚ, empty D n c = c • empty D n 1 := fun c => by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [quasiRTwistedForm_empty, e a, e b, map_smul, map_smulₛₗ]
    simp [h0, mul_comm]
  | succ m ihm =>
    intro n
    have key : ∀ (z : List (Option I)) (x : HighestWeightTensor D (Fin.init n)),
        β n (snoc D n (x ⊗ₜ highestWeightVector D (n (Fin.last m)))) (standardVector D n z) =
          quasiRTwistedForm D n (snoc D n (x ⊗ₜ highestWeightVector D (n (Fin.last m))))
            (standardVector D n z) := by
      intro z
      induction z using List.reverseRecOn with
      | nil => simp [standardVector_eq_zero n (z := []) (by simp)]
      | append_singleton z s ih =>
        intro x
        cases s with
        | none => rw [standardVector_append_none, hiso,
          quasiRTwistedForm_tmul_highestWeightVector, ihm]
        | some i =>
          set u : QuantumGroup D.rootLattice qVar :=
            (((qVar ^ D.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
              (E i * (K (-D.rootLattice.root i) : QuantumGroup D.rootLattice qVar)) with hu
          have hF : (tau D.rootLattice u).unop = F i := by
            rw [hu, tau_smul, map_mul, unop_mul, tau_E, tau_K, unop_op, unop_op, neg_neg,
              mul_smul_comm, ← mul_assoc, K_mul_K_neg, one_mul, smul_smul,
              show barQ (((qVar ^ D.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
                ((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) by simp, Units.mul_inv, one_smul]
          have hx : ∃ x' : HighestWeightTensor D (Fin.init n),
              u • snoc D n (x ⊗ₜ highestWeightVector D (n (Fin.last m))) =
                snoc D n (x' ⊗ₜ highestWeightVector D (n (Fin.last m))) := by
            rw [hu, smul_assoc, mul_smul, K_smul_snoc, K_smul_highestWeightVector, tmul_smul,
              map_smul, smul_comm (E i : QuantumGroup D.rootLattice qVar), E_smul_snoc,
              E_smul_highestWeightVector, tmul_zero, map_zero, add_zero, ← map_smul, ← map_smul,
              smul_tmul', smul_tmul']
            exact ⟨_, rfl⟩
          obtain ⟨x', hx'⟩ := hx
          rw [standardVector_append_some, ← hF, ← hτ, ← quasiRTwistedForm_smul, hx', ih]
    have main : ∀ (z : List (Option I)) (w : HighestWeightTensor D n),
        β n (standardVector D n z) w = quasiRTwistedForm D n (standardVector D n z) w := by
      intro z
      induction z using List.reverseRecOn with
      | nil => simp [standardVector_eq_zero n (z := []) (by simp)]
      | append_singleton z s ih =>
        cases s with
        | some i => intro w; rw [standardVector_append_some, hτ, quasiRTwistedForm_smul, ih]
        | none =>
          intro w
          rw [standardVector_append_none]
          exact LinearMap.congr_fun
            (LinearMap.ext_on_range (span_standardVector n) fun z' => key z' _) w
    exact LinearMap.ext_on_range (span_standardVector n) fun z => LinearMap.ext (main z)

end Canon.QuantumGroup.HighestWeightTensor

end
