/-
The presentation of the small quantum group of sl₂ by E, F, K against the quotient of U_q(sl₂).
-/
import Canon.Models.QuantumSl2.SmallPBW
import Canon.QuantumGroup.SmallSlTwo
import Canon.Lemmas.Hopf.BialgHomAntipode
import Mathlib.RingTheory.Bialgebra.Equiv

/-!
# `u_ζ(sl₂)` as a quotient of `U_q(sl₂)`

The algebra `QuantumGroup.SmallSlTwo ζ ℓ`, presented by `E`, `F`, `K`, is the quotient
`UqSl2.SmallU ζ ℓ` of `U_q(sl₂)` by `E ^ ℓ`, `F ^ ℓ`, `K ^ ℓ - 1`, as a bialgebra.  The theorem
of Poincaré, Birkhoff and Witt of the latter gives the dimension `ℓ³`.

## Main definitions

* `QuantumGroup.SmallSlTwo.equivQuotient`: the equivalence of bialgebras.

## Main results

* `QuantumGroup.SmallSlTwo.finrank_eq`: the dimension is `ℓ³`.
-/

noncomputable section

open TensorProduct

universe u

namespace QuantumGroup

namespace SmallSlTwo

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ)

section Bridge

variable [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- An odd order gives the root-of-unity condition of `U_q(sl₂)`. -/
theorem isSmallRoot : UqSl2.IsSmallRoot ζ ℓ :=
  ⟨order_pos ℓ, isPrimitiveRoot_sq ζ ℓ⟩

attribute [local instance] isSmallRoot

open UqSl2 (toSmall gen)

omit hζ in
/-- The class of `K⁻¹` of `U_q(sl₂)` is the power `K ^ (ℓ - 1)` of the class of `K`. -/
theorem toSmall_Kinv : toSmall ζ ℓ (gen .Kinv) = toSmall ζ ℓ (gen .K) ^ (ℓ - 1) := by
  have h1 : toSmall ζ ℓ (gen .Kinv) * toSmall ζ ℓ (gen .K) = 1 := by
    rw [← map_mul, UqSl2.Kinv_mul_K, map_one]
  have h2 : toSmall ζ ℓ (gen .K) * toSmall ζ ℓ (gen .K) ^ (ℓ - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (order_pos ℓ), ← map_pow, UqSl2.Small.toSmall_K_pow]
  exact left_inv_eq_right_inv h1 h2

omit hodd in
/-- For a primitive root of order `> 1` with odd order, `ζ ≠ ζ⁻¹`; for order `1` both `E` and
`F` vanish. -/
theorem sub_inv_ne_zero_or [Fact (Odd ℓ)] : (ζ : k) - (ζ : k)⁻¹ ≠ 0 ∨ ℓ = 1 := by
  rcases Nat.lt_or_ge 1 ℓ with h1 | h1
  · refine Or.inl fun h => (isPrimitiveRoot_sq ζ ℓ).ne_one h1 ?_
    rw [sq]
    nth_rw 1 [sub_eq_zero.mp h]
    exact inv_mul_cancel₀ ζ.ne_zero
  · exact Or.inr (by have := order_pos ℓ; omega)

/-- The map from `u_ζ(sl₂)` to the quotient of `U_q(sl₂)`. -/
def toQuotient : SmallSlTwo ζ ℓ →ₐ[k] UqSl2.SmallU ζ ℓ :=
  lift (toSmall ζ ℓ (gen .E)) (toSmall ζ ℓ (gen .F)) (toSmall ζ ℓ (gen .K))
    (by rw [← map_pow, UqSl2.Small.toSmall_K_pow])
    (by rw [← map_pow, UqSl2.Small.toSmall_E_pow])
    (by rw [← map_pow, UqSl2.Small.toSmall_F_pow])
    (by rw [← map_mul, UqSl2.K_mul_E, map_smul, map_mul, Units.val_pow_eq_pow_val])
    (by rw [← map_mul, UqSl2.K_mul_F, map_smul, map_mul, zpow_neg, Units.val_inv_eq_inv_val,
      zpow_ofNat, Units.val_pow_eq_pow_val])
    (by
      rw [← toSmall_Kinv, ← map_mul (toSmall ζ ℓ), ← map_mul (toSmall ζ ℓ),
        ← map_sub (toSmall ζ ℓ), ← map_sub (toSmall ζ ℓ)]
      rcases sub_inv_ne_zero_or ζ ℓ with hd | rfl
      · rw [← UqSl2.E_F_comm, Units.val_inv_eq_inv_val, map_smul, inv_smul_smul₀ hd]
      · have hE : toSmall ζ 1 (gen .E : UqSl2.U ζ) = 0 := by
          simpa using UqSl2.Small.toSmall_E_pow (q := ζ) (ℓ := 1)
        have hK : toSmall ζ 1 (gen .K : UqSl2.U ζ) = 1 := by
          simpa using UqSl2.Small.toSmall_K_pow (q := ζ) (ℓ := 1)
        have hKi : toSmall ζ 1 (gen .Kinv : UqSl2.U ζ) = 1 := by
          rw [toSmall_Kinv, Nat.sub_self, pow_zero]
        simp [hE, hK, hKi])

/-- The images of the four generators of `U_q(sl₂)` in `u_ζ(sl₂)`. -/
def quotientGen : UqSl2.Gen → SmallSlTwo ζ ℓ
  | .E => E ζ ℓ
  | .F => F ζ ℓ
  | .K => K ζ ℓ
  | .Kinv => K ζ ℓ ^ (ℓ - 1)

/-- The generators of `u_ζ(sl₂)` satisfy the relations of `U_q(sl₂)`. -/
theorem quotientGen_rel ⦃x y : FreeAlgebra k UqSl2.Gen⦄ (h : UqSl2.Rel ζ x y) :
    FreeAlgebra.lift k (quotientGen ζ ℓ) x = FreeAlgebra.lift k (quotientGen ζ ℓ) y := by
  cases h
  · simp [quotientGen, K_mul_K_pow]
  · simp [quotientGen, K_pow_mul_K]
  · simp [quotientGen, K_mul_E]
  · simp [quotientGen, K_mul_F, zpow_neg]
  · simp only [map_smul, map_sub, map_mul, FreeAlgebra.lift_ι_apply, quotientGen,
      Units.val_inv_eq_inv_val, E_mul_F_sub]
    rcases sub_inv_ne_zero_or ζ ℓ with hd | rfl
    · rw [smul_inv_smul₀ hd]
    · have hK : K ζ 1 = 1 := by simpa using K_pow ζ 1
      simp [hK]

/-- The map from `U_q(sl₂)` to `u_ζ(sl₂)`. -/
def ofUqHom : UqSl2.U ζ →ₐ[k] SmallSlTwo ζ ℓ :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (quotientGen ζ ℓ), quotientGen_rel ζ ℓ⟩

/-- The map `ofUqHom` on a generator. -/
@[simp] theorem ofUqHom_gen (g : UqSl2.Gen) : ofUqHom ζ ℓ (gen g) = quotientGen ζ ℓ g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The map from `U_q(sl₂)` kills the extra relations of the small quantum group. -/
theorem ofUqHom_rel ⦃x y : UqSl2.U ζ⦄ (h : UqSl2.SmallRel ζ ℓ x y) :
    ofUqHom ζ ℓ x = ofUqHom ζ ℓ y := by
  cases h <;> simp [quotientGen, E_pow, F_pow, K_pow]

/-- The map from the quotient of `U_q(sl₂)` to `u_ζ(sl₂)`. -/
def ofQuotient : UqSl2.SmallU ζ ℓ →ₐ[k] SmallSlTwo ζ ℓ :=
  RingQuot.liftAlgHom k ⟨ofUqHom ζ ℓ, ofUqHom_rel ζ ℓ⟩

/-- The map `ofQuotient` on the class of a generator. -/
@[simp] theorem ofQuotient_gen (g : UqSl2.Gen) :
    ofQuotient ζ ℓ (toSmall ζ ℓ (gen g)) = quotientGen ζ ℓ g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (ofUqHom_gen ζ ℓ g)

/-- The two presentations give the same algebra. -/
def algEquivQuotient : SmallSlTwo ζ ℓ ≃ₐ[k] UqSl2.SmallU ζ ℓ :=
  AlgEquiv.ofAlgHom (toQuotient ζ ℓ) (ofQuotient ζ ℓ)
    (UqSl2.Small.smallAlgHom_ext fun g => by
      cases g <;> simp [toQuotient, quotientGen, toSmall_Kinv])
    (algHom_ext ζ ℓ (by simp [toQuotient, quotientGen]) (by simp [toQuotient, quotientGen])
      (by simp [toQuotient, quotientGen]))

/-- The equivalence sends `E` to the class of `E`. -/
@[simp] theorem algEquivQuotient_E : algEquivQuotient ζ ℓ (E ζ ℓ) = toSmall ζ ℓ (gen .E) :=
  lift_E ..

/-- The equivalence sends `F` to the class of `F`. -/
@[simp] theorem algEquivQuotient_F : algEquivQuotient ζ ℓ (F ζ ℓ) = toSmall ζ ℓ (gen .F) :=
  lift_F ..

/-- The equivalence sends `K` to the class of `K`. -/
@[simp] theorem algEquivQuotient_K : algEquivQuotient ζ ℓ (K ζ ℓ) = toSmall ζ ℓ (gen .K) :=
  lift_K ..

/-- The coproduct of `u_ζ(sl₂)` at `E`. -/
theorem comul_E : Coalgebra.comul (R := k) (E ζ ℓ) = E ζ ℓ ⊗ₜ K ζ ℓ + 1 ⊗ₜ E ζ ℓ :=
  lift_E ..

/-- The coproduct of `u_ζ(sl₂)` at `F`. -/
theorem comul_F :
    Coalgebra.comul (R := k) (F ζ ℓ) = F ζ ℓ ⊗ₜ 1 + (K ζ ℓ ^ (ℓ - 1)) ⊗ₜ F ζ ℓ :=
  lift_F ..

/-- The coproduct of `u_ζ(sl₂)` at `K`. -/
theorem comul_K : Coalgebra.comul (R := k) (K ζ ℓ) = K ζ ℓ ⊗ₜ K ζ ℓ :=
  lift_K ..

/-- The counit of `u_ζ(sl₂)` at `E`. -/
theorem counit_E : Coalgebra.counit (R := k) (E ζ ℓ) = 0 := lift_E ..

/-- The counit of `u_ζ(sl₂)` at `F`. -/
theorem counit_F : Coalgebra.counit (R := k) (F ζ ℓ) = 0 := lift_F ..

/-- The counit of `u_ζ(sl₂)` at `K`. -/
theorem counit_K : Coalgebra.counit (R := k) (K ζ ℓ) = 1 := lift_K ..

/-- The antipode of `u_ζ(sl₂)` at `E`. -/
theorem antipode_E :
    HopfAlgebra.antipode k (E ζ ℓ) = -(E ζ ℓ * K ζ ℓ ^ (ℓ - 1)) :=
  congrArg MulOpposite.unop (lift_E ..)

/-- The antipode of `u_ζ(sl₂)` at `F`. -/
theorem antipode_F : HopfAlgebra.antipode k (F ζ ℓ) = -(K ζ ℓ * F ζ ℓ) :=
  congrArg MulOpposite.unop (lift_F ..)

/-- The antipode of `u_ζ(sl₂)` at `K`. -/
theorem antipode_K : HopfAlgebra.antipode k (K ζ ℓ) = K ζ ℓ ^ (ℓ - 1) :=
  congrArg MulOpposite.unop (lift_K ..)

/-- The equivalence of the two presentations is one of bialgebras. -/
def equivQuotient : SmallSlTwo ζ ℓ ≃ₐc[k] UqSl2.SmallU ζ ℓ :=
  BialgEquiv.ofAlgEquiv (algEquivQuotient ζ ℓ)
    (algHom_ext ζ ℓ (by simp [counit_E, UqSl2.Small.counit_toSmall_gen, UqSl2.counitGen])
      (by simp [counit_F, UqSl2.Small.counit_toSmall_gen, UqSl2.counitGen])
      (by simp [counit_K, UqSl2.Small.counit_toSmall_gen, UqSl2.counitGen]))
    (algHom_ext ζ ℓ
      (by simp [comul_E, UqSl2.Small.comul_toSmall_gen, UqSl2.comulGen])
      (by simp [comul_F, UqSl2.Small.comul_toSmall_gen, UqSl2.comulGen, toSmall_Kinv])
      (by simp [comul_K, UqSl2.Small.comul_toSmall_gen, UqSl2.comulGen]))

/-- The equivalence of bialgebras is `algEquivQuotient` as a function. -/
@[simp] theorem equivQuotient_apply (x : SmallSlTwo ζ ℓ) :
    equivQuotient ζ ℓ x = algEquivQuotient ζ ℓ x := rfl

/-- `u_ζ(sl₂)` is finite-dimensional. -/
theorem module_finite : Module.Finite k (SmallSlTwo ζ ℓ) :=
  Module.Finite.equiv (algEquivQuotient ζ ℓ).symm.toLinearEquiv

/-- **Poincaré–Birkhoff–Witt**: the dimension of `u_ζ(sl₂)` is `ℓ³`. -/
theorem finrank_eq : Module.finrank k (SmallSlTwo ζ ℓ) = ℓ ^ 3 := by
  rw [(algEquivQuotient ζ ℓ).toLinearEquiv.finrank_eq, UqSl2.finrank_smallU]

end Bridge

end SmallSlTwo

end QuantumGroup

end
