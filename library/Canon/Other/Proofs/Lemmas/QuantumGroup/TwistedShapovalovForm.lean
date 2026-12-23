import Canon.Other.Proofs.Lemmas.QuantumGroup.QuasiRMatrix.Intertwining
import Canon.Other.Proofs.QuantumGroup.TwistedShapovalovForm

/-!
# The twisted Shapovalov form is τ-Hermitian

`τ u` is adjoint to `u` for the q-Shapovalov form and for its twist by the iterated quasi-R-matrix
on a tensor product, and tensoring with a highest weight vector is an isometric embedding.
-/

noncomputable section

open TensorProduct MulOpposite

namespace Canon.QuantumGroup

universe u

variable {I : Type u} {D : CartanDatum I}

/-- Adjointness for `τ` is inherited from the generators. -/
lemma tau_adjoint_of_generators {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
    [Module (QuantumGroup D.rootLattice qVar) V]
    [IsScalarTower (RatFunc ℚ) (QuantumGroup D.rootLattice qVar) V]
    (β : V →ₛₗ[(barQ : RatFunc ℚ →+* RatFunc ℚ)] V →ₗ[RatFunc ℚ] RatFunc ℚ)
    (hE : ∀ i v w, β ((E i : QuantumGroup D.rootLattice qVar) • v) w =
      β v ((tau D.rootLattice (E i)).unop • w))
    (hF : ∀ i v w, β ((F i : QuantumGroup D.rootLattice qVar) • v) w =
      β v ((tau D.rootLattice (F i)).unop • w))
    (hK : ∀ γ v w, β ((K γ : QuantumGroup D.rootLattice qVar) • v) w =
      β v ((tau D.rootLattice (K γ)).unop • w))
    (u : QuantumGroup D.rootLattice qVar) (v w : V) :
    β (u • v) w = β v ((tau D.rootLattice u).unop • w) := by
  induction u using induction_generators generalizing v w with
  | algebraMap r => simp [tau_algebraMap, algebraMap_smul]
  | E i => exact hE i v w
  | F i => exact hF i v w
  | K γ => exact hK γ v w
  | mul a b ha hb => rw [mul_smul, ha, hb, map_mul, unop_mul, mul_smul]
  | add a b ha hb => simp [add_smul, ha, hb]

variable {n : I → ℕ}

/-- `τ u` is adjoint to `u` for the q-Shapovalov form. -/
theorem shapovalovForm_smul (u : QuantumGroup D.rootLattice qVar)
    (v w : HighestWeightModule D n) :
    shapovalovForm D n (u • v) w = shapovalovForm D n v ((tau D.rootLattice u).unop • w) := by
  obtain ⟨a, rfl⟩ := HighestWeightModule.mk_surjective v
  rw [← map_smul, smul_eq_mul, shapovalovForm_mk, shapovalovForm_mk, map_mul, unop_mul, mul_smul]

/-- Pairing with `v_λ` is taking its coefficient. -/
lemma shapovalovForm_highestWeightVector_left (w : HighestWeightModule D n) :
    shapovalovForm D n (highestWeightVector D n) w = highestCoefficient D n w := by
  simp [highestWeightVector, shapovalovForm_mk]

/-- The highest weight vector has norm one. -/
@[simp] lemma shapovalovForm_highestWeightVector :
    shapovalovForm D n (highestWeightVector D n) (highestWeightVector D n) = 1 := by
  simp [shapovalovForm_highestWeightVector_left, highestCoefficient]

namespace HighestWeightTensor

variable {m : ℕ} {n : Fin (m + 1) → I → ℕ}

/-- The form on the empty product. -/
lemma quasiRTwistedForm_empty {n : Fin 0 → I → ℕ} (a b : RatFunc ℚ) :
    quasiRTwistedForm D n (empty D n a) (empty D n b) = barQ a * b := rfl

/-- The action on a product is the pair action of the opposite comultiplication. -/
lemma smul_snoc_eq_pairAction (u : QuantumGroup D.rootLattice qVar)
    (z : HighestWeightTensor D (Fin.init n) ⊗[RatFunc ℚ] HighestWeightModule D (n (Fin.last m))) :
    u • snoc D n z = snoc D n (pairAction (action D (Fin.init n)) (n (Fin.last m))
      (Algebra.TensorProduct.comm (RatFunc ℚ) _ _ (comulHom D.rootLattice qVar u)) z) := rfl

variable (D n) in
/-- The product of the twisted form of all factors but the last with the form of the last, as a
functional in the second argument for a product in the first. -/
def productFunctional (x : HighestWeightTensor D (Fin.init n))
    (a : HighestWeightModule D (n (Fin.last m))) :
    HighestWeightTensor D (Fin.init n) ⊗[RatFunc ℚ] HighestWeightModule D (n (Fin.last m))
      →ₗ[RatFunc ℚ] RatFunc ℚ :=
  LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ) ∘ₗ
    TensorProduct.map (quasiRTwistedForm D (Fin.init n) x) (shapovalovForm D (n (Fin.last m)) a)

/-- The value of the product functional on a pure tensor. -/
@[simp] lemma productFunctional_tmul (x y : HighestWeightTensor D (Fin.init n))
    (a b : HighestWeightModule D (n (Fin.last m))) :
    productFunctional D n x a (y ⊗ₜ b) =
      quasiRTwistedForm D (Fin.init n) x y * shapovalovForm D (n (Fin.last m)) a b := rfl

/-- The form on a product is the product functional after `Θ`. -/
lemma quasiRTwistedForm_snoc (x : HighestWeightTensor D (Fin.init n))
    (a : HighestWeightModule D (n (Fin.last m)))
    (z : HighestWeightTensor D (Fin.init n) ⊗[RatFunc ℚ] HighestWeightModule D (n (Fin.last m))) :
    quasiRTwistedForm D n (snoc D n (x ⊗ₜ a)) (snoc D n z) =
      productFunctional D n x a
        (quasiRMatrixAction (action D (Fin.init n)) (n (Fin.last m)) z) := by
  have h : ∀ t : HighestWeightTensor D (Fin.init n) ⊗[RatFunc ℚ]
      HighestWeightModule D (n (Fin.last m)), factorwiseForm D n (snoc D n (x ⊗ₜ a))
        (snoc D n ((iteratedQuasiRMatrix D (Fin.init n)).rTensor _ t)) =
      productFunctional D n x a t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul y b => rfl
  exact h _

/-- Adjoints in both factors give an adjoint for the product functional. -/
lemma productFunctional_comp_pairAction
    {u v : QuantumGroup D.rootLattice qVar}
    (hu : ∀ x y, quasiRTwistedForm D (Fin.init n) (u • x) y =
      quasiRTwistedForm D (Fin.init n) x ((tau D.rootLattice u).unop • y))
    (x : HighestWeightTensor D (Fin.init n)) (a : HighestWeightModule D (n (Fin.last m))) :
    productFunctional D n (u • x) (v • a) = productFunctional D n x a ∘ₗ
      pairAction (action D (Fin.init n)) (n (Fin.last m))
        ((tau D.rootLattice u).unop ⊗ₜ (tau D.rootLattice v).unop) :=
  TensorProduct.ext' fun y b => by
    simp only [LinearMap.comp_apply, pairAction_tmul, productFunctional_tmul, hu,
      shapovalovForm_smul, ← smul_def (n := Fin.init n)]

/-- Intertwining identities multiply. -/
lemma quasiRMatrixAction_comp_smul_mul
    {A A' B B' : QuantumGroup D.rootLattice qVar ⊗[RatFunc ℚ] QuantumGroup D.rootLattice qVar}
    {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
    {ρ : QuantumGroup D.rootLattice qVar →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) M} {k : I → ℕ}
    (hA : quasiRMatrixAction ρ k ∘ₗ pairAction ρ k A = pairAction ρ k A' ∘ₗ quasiRMatrixAction ρ k)
    (hB : quasiRMatrixAction ρ k ∘ₗ pairAction ρ k B = pairAction ρ k B' ∘ₗ quasiRMatrixAction ρ k)
    (c : RatFunc ℚ) :
    quasiRMatrixAction ρ k ∘ₗ pairAction ρ k (c • (A * B)) =
      pairAction ρ k (c • (A' * B')) ∘ₗ quasiRMatrixAction ρ k := by
  rw [map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp, map_mul, map_mul,
    Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hA,
    LinearMap.comp_assoc, hB, LinearMap.comp_assoc]

/-- The form is τ-Hermitian at an element whose comultiplication is a sum of two products moved
across the form as its bar conjugate. -/
private lemma adjoint_step {u₁ v₁ u₂ v₂ u : QuantumGroup D.rootLattice qVar}
    (hadj : ∀ u x y, quasiRTwistedForm D (Fin.init n) (u • x) y =
      quasiRTwistedForm D (Fin.init n) x ((tau D.rootLattice u).unop • y))
    (hsplit : ∀ x y, u • snoc D n (x ⊗ₜ y) =
      snoc D n ((u₁ • x) ⊗ₜ (v₁ • y)) + snoc D n ((u₂ • x) ⊗ₜ (v₂ • y)))
    (hΘ : quasiRMatrixAction (action D (Fin.init n)) (n (Fin.last m)) ∘ₗ
        pairAction (action D (Fin.init n)) (n (Fin.last m))
          (Algebra.TensorProduct.comm (RatFunc ℚ) _ _
            (comulHom D.rootLattice qVar (tau D.rootLattice u).unop)) =
      pairAction (action D (Fin.init n)) (n (Fin.last m))
          ((tau D.rootLattice u₁).unop ⊗ₜ (tau D.rootLattice v₁).unop +
            (tau D.rootLattice u₂).unop ⊗ₜ (tau D.rootLattice v₂).unop) ∘ₗ
        quasiRMatrixAction (action D (Fin.init n)) (n (Fin.last m)))
    (t : HighestWeightTensor D n) (w : HighestWeightTensor D n) :
    quasiRTwistedForm D n (u • t) w =
      quasiRTwistedForm D n t ((tau D.rootLattice u).unop • w) := by
  obtain ⟨t, rfl⟩ := (snoc D n).surjective t
  obtain ⟨z, rfl⟩ := (snoc D n).surjective w
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, smul_add, LinearMap.add_apply, hs, ht]
  | tmul x a =>
    rw [hsplit, map_add, LinearMap.add_apply, quasiRTwistedForm_snoc,
      quasiRTwistedForm_snoc, smul_snoc_eq_pairAction, quasiRTwistedForm_snoc,
      productFunctional_comp_pairAction (hadj _), productFunctional_comp_pairAction (hadj _),
      LinearMap.comp_apply, LinearMap.comp_apply, ← map_add, ← LinearMap.add_apply, ← map_add]
    exact congrArg _ (LinearMap.congr_fun hΘ z).symm

/-- `τ u` is adjoint to `u` for the twisted form. -/
theorem quasiRTwistedForm_smul : ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ)
    (u : QuantumGroup D.rootLattice qVar) (v w : HighestWeightTensor D n),
    quasiRTwistedForm D n (u • v) w =
      quasiRTwistedForm D n v ((tau D.rootLattice u).unop • w)
  | 0, n => by
    refine tau_adjoint_of_generators _ (fun i v w => ?_) (fun i v w => ?_) fun γ v w => ?_ <;>
    · obtain ⟨a, rfl⟩ := (empty D n).surjective v
      obtain ⟨b, rfl⟩ := (empty D n).surjective w
      simp [smul_empty, quasiRTwistedForm_empty, counitHom_E, counitHom_F, counitHom_K, Ki_eq]
  | m + 1, n => by
    have hadj := quasiRTwistedForm_smul (Fin.init n)
    refine tau_adjoint_of_generators _ (fun i v w => ?_) (fun i v w => ?_) fun γ v w => ?_
    · refine adjoint_step hadj (u₁ := E i) (v₁ := 1) (u₂ := Ki i) (v₂ := E i)
        (fun x y => by rw [E_smul_snoc, one_smul]) ?_ v w
      convert quasiRMatrixAction_comp_smul_mul (quasiRMatrixAction_comp_K _ _
        (-D.rootLattice.root i)) (quasiRMatrixAction_comp_F (action D (Fin.init n))
          (n (Fin.last m)) i) (((qVar ^ D.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) using 3
      · simp [comulHom_F, comulHom_K D.rootLattice qVar, add_comm]
      · simp [mul_add, Ki_eq, smul_add, smul_tmul']
    · refine adjoint_step hadj (u₁ := F i) (v₁ := K (-D.rootLattice.root i)) (u₂ := 1) (v₂ := F i)
        (fun x y => by rw [F_smul_snoc, one_smul]) ?_ v w
      convert quasiRMatrixAction_comp_smul_mul (quasiRMatrixAction_comp_K _ _
        (D.rootLattice.root i)) (quasiRMatrixAction_comp_E (action D (Fin.init n))
          (n (Fin.last m)) i) (((qVar ^ D.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) using 3
      · simp [comulHom_E, comulHom_K D.rootLattice qVar, Ki_eq, add_comm]
      · simp [mul_add, Ki_eq, smul_add, smul_tmul']
    · obtain ⟨t, rfl⟩ := (snoc D n).surjective v
      obtain ⟨z, rfl⟩ := (snoc D n).surjective w
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, smul_add, LinearMap.add_apply, hs, ht]
      | tmul x a =>
        rw [K_smul_snoc, quasiRTwistedForm_snoc, smul_snoc_eq_pairAction,
          quasiRTwistedForm_snoc, productFunctional_comp_pairAction (hadj _),
          LinearMap.comp_apply]
        refine congrArg _ ?_
        simp only [tau_K, unop_op, comulHom_K D.rootLattice qVar, Algebra.TensorProduct.comm_tmul]
        exact (LinearMap.congr_fun (quasiRMatrixAction_comp_K _ _ (-γ)) z).symm

variable (D) in
/-- Tensoring with the last highest weight vector is an isometric embedding. -/
theorem quasiRTwistedForm_tmul_highestWeightVector (n : Fin (m + 1) → I → ℕ)
    (x y : HighestWeightTensor D (Fin.init n)) :
    quasiRTwistedForm D n (snoc D n (x ⊗ₜ highestWeightVector D (n (Fin.last m))))
        (snoc D n (y ⊗ₜ highestWeightVector D (n (Fin.last m)))) =
      quasiRTwistedForm D (Fin.init n) x y := by
  simp [quasiRTwistedForm_snoc]

end HighestWeightTensor

end Canon.QuantumGroup

end
