import Canon.Published.Quantization.EnvelopingTwist
import Canon.Lemmas.DrinfeldCategory.TwistPackageOpForm.Comul
import Canon.Lemmas.Lie.LegPair
import Canon.Lemmas.Lie.TensorPower

/-!
# Properties of the twisted enveloping algebra
-/

namespace Published.Quantization

open UniversalEnvelopingAlgebra
open scoped TensorProduct

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

/-! ### The comultiplication -/

/-- The formula `J⁻¹ Δ(x) J`. -/
theorem twistedComul_apply
    (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (x : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    twistedComul k g J x = J⁻¹.val * PowerSeries.map (comul k g).toRingHom x * J.val :=
  rfl

/-- The twist by `1` leaves the comultiplication as it is. -/
theorem twistedComul_one (x : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    twistedComul k g 1 x = PowerSeries.map (comul k g).toRingHom x := by
  rw [twistedComul_apply, inv_one, Units.val_one, one_mul, mul_one]

/-- Twisting by a product is twisting by its factors, one after the other. -/
theorem twistedComul_mul (J K : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (x : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    twistedComul k g (J * K) x = K⁻¹.val * twistedComul k g J x * K.val := by
  simp only [twistedComul_apply, mul_inv_rev, Units.val_mul, mul_assoc]

/-- The coefficient of `ℏ`: for `J = 1 + ℏ r + ⋯` the twisted comultiplication of `a` in `U(g)` is
`Δ(a) + ℏ (Δ(a) r - r Δ(a)) + ⋯`. -/
theorem coeff_one_twistedComul
    (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hJ : PowerSeries.constantCoeff J.val = 1) (a : UniversalEnvelopingAlgebra k g) :
    PowerSeries.coeff 1 (twistedComul k g J (PowerSeries.C a)) =
      comul k g a * PowerSeries.coeff 1 J.val - PowerSeries.coeff 1 J.val * comul k g a := by
  have h0 := PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one J hJ
  have h1 := PowerSeries.coeff_one_inv_of_constantCoeff_eq_one J hJ
  rw [twistedComul_apply, PowerSeries.map_C, PowerSeries.coeff_mul,
    Finset.Nat.antidiagonal_succ, Finset.sum_cons]
  simp [hJ, h0, h1]
  abel

/-! ### The R-matrix -/

variable [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- The twist by `1` leaves an R-matrix as it is. -/
theorem twistedRMatrix_one (R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) :
    twistedRMatrix k g 1 R = R := by
  rw [twistedRMatrix, inv_one, Units.val_one, map_one, one_mul, mul_one]

omit [Algebra ℚ k] in
/-- Twisting by a product is twisting by its factors, one after the other. -/
theorem twistedRMatrix_mul
    (J K : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) :
    twistedRMatrix k g (J * K) R = twistedRMatrix k g K (twistedRMatrix k g J R) := by
  simp only [twistedRMatrix, mul_inv_rev, Units.val_mul, map_mul, mul_assoc]

omit [Algebra ℚ k] in
/-- The comultiplication of an element commutes with the invariants of the tensor square. -/
theorem comul_commute_of_mem_invariants {z : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g}
    (hz : z ∈ invariants k g 2) (a : UniversalEnvelopingAlgebra k g) : Commute z (comul k g a) := by
  have h := lift_mem_of_forall_mem (legSum k g 2 Finset.univ) (Subalgebra.centralizer k {z})
    (fun x => by
      rw [Subalgebra.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff.1 hy]
      exact (Subalgebra.mem_centralizer_iff k).1 hz _ ⟨x, rfl⟩ |>.symm) a
  exact (Subalgebra.mem_centralizer_iff k).1 h z rfl

omit [Algebra ℚ k] in
/-- When the coefficients of `R` are invariant, so that `R` exchanges the factors of `Δ`, the
twisted R-matrix exchanges those of the twisted comultiplication: `R^J Δ_J(x) = Δ_J(x)₂₁ R^J`. -/
theorem twistedRMatrix_mul_twistedComul
    (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    {R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hR : ∀ n, PowerSeries.coeff n R ∈ invariants k g 2)
    (x : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    twistedRMatrix k g J R * twistedComul k g J x =
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
        (twistedComul k g J x) * twistedRMatrix k g J R := by
  have h1 : Commute R (PowerSeries.map (comul k g).toRingHom x) := by
    ext n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun p _ => (comul_commute_of_mem_invariants k g
      (hR p.2) (PowerSeries.coeff p.1 x)).eq
  have h2 : PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom J.val *
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom J⁻¹.val = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [twistedComul_apply, twistedRMatrix, map_mul, map_mul, map_legs_swap_map_comul]
  simp only [mul_assoc]
  rw [← mul_assoc J.val J⁻¹.val, Units.mul_inv, one_mul, ← mul_assoc (PowerSeries.map _ J.val), h2,
    one_mul, ← mul_assoc R, h1.eq]
  simp only [mul_assoc]

/-- For an invariant tensor `t` the twist of `exp(ℏ t / 2)` exchanges the factors of the twisted
comultiplication. -/
theorem twistedRMatrix_expHalf_mul_twistedComul
    (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) {t : g ⊗[k] g}
    (ht : ∀ x : g, ⁅x, t⁆ = 0) (x : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    twistedRMatrix k g J (expHalf k g t) * twistedComul k g J x =
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
        (twistedComul k g J x) * twistedRMatrix k g J (expHalf k g t) :=
  twistedRMatrix_mul_twistedComul k g J (fun n => coeff_expHalf_mem_invariants k g ht n) x

omit [Algebra ℚ k] in
/-- Exchanging the two factors of the tensor square exchanges those of a tensor in `g ⊗ g`. -/
theorem legs_swap_legPair (t : g ⊗[k] g) :
    legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding (legPair k g 2 0 1 t) =
      legPair k g 2 0 1 (TensorProduct.comm k g g t) := by
  rw [legs_apply_legPair]
  change legPair k g 2 1 0 t = _
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.comm_tmul, legPair_tmul, legPair_tmul]
    exact (legι_commute k g 2 (by decide) a b).eq
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]

/-- The coefficient of `ℏ` in the R-matrix: for a tensor `r` in `g ⊗ g`, the symmetric tensor
`t = r + r₂₁` and `J = 1 + ℏ r / 2 + ⋯`, the R-matrix is `1 + ℏ r + ⋯`. -/
theorem coeff_one_twistedRMatrix
    (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hJ : PowerSeries.constantCoeff J.val = 1) (r : g ⊗[k] g)
    (hr : PowerSeries.coeff 1 J.val = algebraMap ℚ k (1 / 2) • legPair k g 2 0 1 r) :
    PowerSeries.coeff 1 (twistedRMatrix k g J (expHalf k g (r + TensorProduct.comm k g g r))) =
      legPair k g 2 0 1 r := by
  have h0 := PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one J hJ
  have h1 := PowerSeries.coeff_one_inv_of_constantCoeff_eq_one J hJ
  have c : PowerSeries.constantCoeff (PowerSeries.map
      (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom J⁻¹.val) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_one]
  have e : PowerSeries.constantCoeff (expHalf k g (r + TensorProduct.comm k g g r)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_expHalf]
  have hhalf : algebraMap ℚ k (1 / 2) + algebraMap ℚ k (1 / 2) = 1 := by
    rw [← map_add, add_halves, map_one]
  rw [twistedRMatrix,
    PowerSeries.coeff_one_mul_of_constantCoeff_eq_one (by rw [map_mul, c, e, mul_one]) hJ,
    PowerSeries.coeff_one_mul_of_constantCoeff_eq_one c e, PowerSeries.coeff_map, h1, hr,
    coeff_one_expHalf, map_neg]
  change -(legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding (_ • _)) + _ + _ = _
  rw [map_smul, legs_swap_legPair, map_add, smul_add]
  calc _ = (algebraMap ℚ k (1 / 2) + algebraMap ℚ k (1 / 2)) • legPair k g 2 0 1 r := by
        rw [add_smul]; abel
    _ = _ := by rw [hhalf, one_smul]

/-! ### Abelian Lie algebras -/

omit [Algebra ℚ k] in
/-- For an abelian Lie algebra, the tensors in `g ⊗ g` commute in the tensor square of `U(g)`. -/
theorem commute_legPair_of_isLieAbelian [IsLieAbelian g] (r s : g ⊗[k] g) :
    Commute (legPair k g 2 0 1 r) (legPair k g 2 0 1 s) := by
  have h (i j : Fin 2) (x y : g) : Commute (legι k g 2 i x) (legι k g 2 j y) := by
    have e := legι_commutator k g 2 i j x y
    rw [trivial_lie_zero, map_zero, ite_self] at e
    exact sub_eq_zero.1 e
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      rw [legPair_tmul, legPair_tmul]
      exact ((h 0 0 a c).mul_right (h 0 1 a d)).mul_left ((h 1 0 b c).mul_right (h 1 1 b d))
    | add s₁ s₂ h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
  | add r₁ r₂ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂

/-- For an abelian Lie algebra, a tensor `r` and the series `J = exp(ℏ r / 2)`, the R-matrix for
`t = r + r₂₁` is `exp(ℏ r)`. -/
theorem twistedRMatrix_of_isLieAbelian [IsLieAbelian g]
    (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) (r : g ⊗[k] g)
    (hJ : J.val = expHalf k g r) :
    twistedRMatrix k g J (expHalf k g (r + TensorProduct.comm k g g r)) = expHalf k g (r + r) := by
  have h1 : J⁻¹.val = expHalf k g (-r) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hJ, expHalf_mul_neg])
  have h2 : PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
      (expHalf k g (-r)) = expHalf k g (-TensorProduct.comm k g g r) := by
    ext n
    rw [PowerSeries.coeff_map, coeff_expHalf, coeff_expHalf]
    change legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding (_ • _) = _
    rw [map_smul, map_pow, legs_swap_legPair, map_neg]
  have h3 (s s' : g ⊗[k] g) : expHalf k g s * expHalf k g s' = expHalf k g (s + s') := by
    rw [expHalf_eq_halfExp, expHalf_eq_halfExp, expHalf_eq_halfExp, map_add,
      PowerSeries.halfExp_add k (commute_legPair_of_isLieAbelian k g s s')]
  rw [twistedRMatrix, h1, h2, hJ, h3, h3]
  congr 1
  abel

/-! ### An example that is not commutative -/

omit [Algebra ℚ k] in
/-- The value of a representation on a tensor `a ⊗ b`, with `1` as a third factor. -/
theorem tensorRep₃_legs_legPair {M : Type*} [Ring M] [Algebra k M]
    (ρ : UniversalEnvelopingAlgebra k g →ₐ[k] M) (a b : g) :
    tensorRep₃ ρ (legs k g Fin.castSuccEmb (legPair k g 2 0 1 (a ⊗ₜ[k] b))) =
      ρ (ι k a) ⊗ₜ[k] (ρ (ι k b) ⊗ₜ[k] (1 : M)) := by
  rw [legs_apply_legPair, legPair_tmul, map_mul]
  change tensorRep₃ ρ (legι k g 3 0 a) * tensorRep₃ ρ (legι k g 3 1 b) = _
  rw [tensorRep₃_legι_zero, tensorRep₃_legι_one, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, one_mul]

/-- In the tensor square of `U(𝔤𝔩₂)` the tensors `E₁₂ ⊗ E₁₁` and `E₁₁ ⊗ E₁₂` differ. -/
theorem legPair_single_ne :
    legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 1
        (Matrix.single 0 1 1 ⊗ₜ[ℚ] Matrix.single 0 0 1) ≠
      legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 1
        (Matrix.single 0 0 1 ⊗ₜ[ℚ] Matrix.single 0 1 1) := by
  intro h
  have h1 := congrArg (fun z => tensorRep₃ (lift ℚ (LieHom.id :
    Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ)) (legs ℚ _ Fin.castSuccEmb z)) h
  simp only [tensorRep₃_legs_legPair, lift_ι_apply, LieHom.id_apply] at h1
  have h2 := congrArg (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ 0 0)
    (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ 0 1)
      (Matrix.entryLinearMap ℚ ℚ 0 0))) h1
  simp at h2

/-- For `𝔤𝔩₂` and a series `J = 1 + ℏ (h ⊗ e) + ⋯`, where `h = E₁₁` and `e = E₁₂`, the coefficient
of `ℏ` in the twisted comultiplication of `h` is `h ⊗ e`. -/
theorem coeff_one_twistedComul_single
    (J : (PowerSeries (⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ
      (Matrix (Fin 2) (Fin 2) ℚ)))ˣ) (hJ : PowerSeries.constantCoeff J.val = 1)
    (hJ1 : PowerSeries.coeff 1 J.val = legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 1
      (Matrix.single 0 0 1 ⊗ₜ[ℚ] Matrix.single 0 1 1)) :
    PowerSeries.coeff 1 (twistedComul ℚ (Matrix (Fin 2) (Fin 2) ℚ) J
        (PowerSeries.C (ι ℚ (Matrix.single 0 0 1)))) =
      legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 1
        (Matrix.single 0 0 1 ⊗ₜ[ℚ] Matrix.single 0 1 1) := by
  have hc : comul ℚ (Matrix (Fin 2) (Fin 2) ℚ) (ι ℚ (Matrix.single 0 0 1)) =
      diag ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 (Matrix.single 0 0 1) := lift_ι_apply ℚ _ _
  have h2 : ⁅(Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ),
      (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ)⁆ = Matrix.single 0 1 1 := by
    rw [Ring.lie_def]
    simp
  rw [coeff_one_twistedComul _ _ J hJ, hJ1, hc, diag_mul_legPair_sub,
    TensorProduct.LieModule.lie_tmul_right, lie_self, h2, TensorProduct.zero_tmul, zero_add]

/-- For `𝔤𝔩₂` there is a twist whose comultiplication is not symmetric. -/
theorem exists_twistedComul_not_symmetric :
    ∃ J : (PowerSeries (⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ
        (Matrix (Fin 2) (Fin 2) ℚ)))ˣ,
      PowerSeries.map (legs ℚ (Matrix (Fin 2) (Fin 2) ℚ)
          (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
          (twistedComul ℚ (Matrix (Fin 2) (Fin 2) ℚ) J
            (PowerSeries.C (ι ℚ (Matrix.single 0 0 1)))) ≠
        twistedComul ℚ (Matrix (Fin 2) (Fin 2) ℚ) J
          (PowerSeries.C (ι ℚ (Matrix.single 0 0 1))) := by
  obtain ⟨J, hJ, hJ1⟩ := PowerSeries.exists_unit_coeff_one_eq
    (legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 1
      (Matrix.single 0 0 1 ⊗ₜ[ℚ] Matrix.single 0 1 1))
  refine ⟨J, fun hs => legPair_single_ne ?_⟩
  have h3 := congrArg (PowerSeries.coeff 1) hs
  rw [PowerSeries.coeff_map, coeff_one_twistedComul_single J hJ hJ1] at h3
  rw [← h3, ← TensorProduct.comm_tmul, ← legs_swap_legPair]
  rfl

/-- For `𝔤𝔩₂`, the tensor `r = h ⊗ e` and a series `J = 1 + ℏ r / 2 + ⋯`, the R-matrix for
`t = r + r₂₁` is `1 + ℏ r + ⋯`. -/
theorem coeff_one_twistedRMatrix_single
    (J : (PowerSeries (⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ
      (Matrix (Fin 2) (Fin 2) ℚ)))ˣ) (hJ : PowerSeries.constantCoeff J.val = 1)
    (hJ1 : PowerSeries.coeff 1 J.val = (1 / 2 : ℚ) • legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 1
      (Matrix.single 0 0 1 ⊗ₜ[ℚ] Matrix.single 0 1 1)) :
    PowerSeries.coeff 1 (twistedRMatrix ℚ (Matrix (Fin 2) (Fin 2) ℚ) J (expHalf ℚ _
        (Matrix.single 0 0 1 ⊗ₜ[ℚ] Matrix.single 0 1 1 +
          Matrix.single 0 1 1 ⊗ₜ[ℚ] Matrix.single 0 0 1))) =
      legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 1
        (Matrix.single 0 0 1 ⊗ₜ[ℚ] Matrix.single 0 1 1) :=
  coeff_one_twistedRMatrix ℚ _ J hJ _ hJ1

end Published.Quantization
