import Canon.Lemmas.DrinfeldCategory.TwistAssociatorAxioms
import Canon.Lemmas.Links2.EnvelopingAssociator.QuasitriangularPair
import Canon.Lemmas.Links2.TwistHexagons
import Canon.Published.Quantization.EnvelopingTwist.Sanity
import Canon.Published2.EnvelopingTwist

/-!
# Tests for the R-matrices and twists of an enveloping algebra

The twist that takes an associator `Φ` to `1` carries the quasitriangular quasi-Hopf algebra
`U(g)[[ℏ]]` to a quasitriangular Hopf algebra and back. The main example is the twist of
Reshetikhin for two commuting elements of `g`.
-/

noncomputable section

namespace Published2.EnvelopingTwist.Sanity

open scoped TensorProduct
open Published.Quantization UniversalEnvelopingAlgebra EnvelopingAssociator

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Series in `ℏ` over the `n`-th tensor power of `U(g)`. -/
private abbrev Series (k : Type*) [CommRing k] (g : Type*) [LieRing g] [LieAlgebra k g] (n : ℕ) :=
  PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)

section Twist

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- Property. The twisted coproduct `Δ^J` is coassociative exactly when the series
`(id ⊗ Δ)(J) J₂₃ J₁₂⁻¹ (Δ ⊗ id)(J)⁻¹`, which the twist by `J` sends to `1`, is invariant. -/
theorem coassoc_iff (J : (Series k g 2)ˣ) :
    (∀ a, PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom J⁻¹.val *
          PowerSeries.map (comulAt k g 0).toRingHom (twistedComul k g J a) *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom J.val =
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom J⁻¹.val *
          PowerSeries.map (comulAt k g 1).toRingHom (twistedComul k g J a) *
          PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom J.val) ↔
      ∀ n, PowerSeries.coeff n (twistAssociator k g J⁻¹) ∈ invariants k g 3 := by
  rw [← forall_commute_comul_iff]
  refine forall_congr' fun a => ?_
  have h := conj_eq_conj_iff
    (a := PowerSeries.map (comulAt k g 0).toRingHom J.val *
      PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom J.val)
    (a' := PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom J⁻¹.val *
      PowerSeries.map (comulAt k g 0).toRingHom J⁻¹.val)
    (b := PowerSeries.map (comulAt k g 1).toRingHom J.val *
      PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom J.val)
    (b' := PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom J⁻¹.val *
      PowerSeries.map (comulAt k g 1).toRingHom J⁻¹.val)
    (c := PowerSeries.map (comulAt k g 0).toRingHom (PowerSeries.map (comul k g).toRingHom a))
    (by rw [mul_assoc, PowerSeries.map_mul_map_inv_mul, PowerSeries.map_mul_map_inv])
    (by rw [mul_assoc, PowerSeries.map_inv_mul_map_mul, PowerSeries.map_inv_mul_map])
    (by rw [mul_assoc, PowerSeries.map_mul_map_inv_mul, PowerSeries.map_mul_map_inv])
    (by rw [mul_assoc, PowerSeries.map_inv_mul_map_mul, PowerSeries.map_inv_mul_map])
  rw [twistAssociator, inv_inv]
  simp only [twistedComul_apply, map_mul, map_comulAt_map_comul, mul_assoc] at h ⊢
  exact h

/-- Property. The series `R` exchanges the two factors of the twisted coproduct `Δ^J` exactly when
the twisted R-matrix `J₂₁ R J⁻¹` is invariant. -/
theorem comul_op_iff (J : (Series k g 2)ˣ) (R : Series k g 2) :
    (∀ a, R * twistedComul k g J a =
        PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
          (twistedComul k g J a) * R) ↔
      ∀ n, PowerSeries.coeff n (twistedRMatrix k g J⁻¹ R) ∈ invariants k g 2 := by
  constructor
  · intro h n
    rw [invariants, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨x, rfl⟩
    refine (PowerSeries.commute_C_iff_forall_coeff.mp ?_ n).eq
    have hx := h (PowerSeries.C (ι k x))
    simp only [twistedComul_apply, map_mul, map_swap_map_comul] at hx
    rw [map_comul_C] at hx
    have e : twistedRMatrix k g J⁻¹ R * PowerSeries.C (diag k g 2 x) =
        PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom J.val *
          (R * (J⁻¹.val * PowerSeries.C (diag k g 2 x) * J.val)) *
            J⁻¹.val := by
      rw [twistedRMatrix, inv_inv]
      simp only [mul_assoc]
      rw [Units.mul_inv, mul_one]
    refine Eq.symm (e.trans ?_)
    rw [hx, twistedRMatrix, inv_inv]
    simp only [mul_assoc]
    rw [PowerSeries.map_mul_map_inv_mul]
  · intro h a
    have e := twistedRMatrix_mul_twistedComul k g J h a
    rwa [← twistedRMatrix_mul, inv_mul_cancel, twistedRMatrix, inv_one, Units.val_one, map_one,
      one_mul, mul_one] at e

/-- Relation to the library's quasitriangular twists, for the coproduct `F Δ F⁻¹`: they are the
same pairs, with `F = J⁻¹`. -/
theorem isQuasitriangularTwist_iff (J R : (Series k g 2)ˣ) :
    IsQuasitriangularTwist k g J R ↔
      UniversalEnvelopingAlgebra.IsQuasitriangularTwist k g J⁻¹ R.val := by
  have hop : ∀ F : (Series k g 2)ˣ, twistBraiding k g F R.val = twistedRMatrix k g F R := by
    intro F
    rw [twistBraiding, twistedRMatrix, legs_swap_two]
  constructor
  · intro h
    refine ⟨(coeff_inv h.coeff_zero).1, fun i => ?_, h.coeff_zero_rMatrix,
      (coassoc_iff J).1 h.coassoc, ?_, ?_, ?_⟩
    · have := PowerSeries.map_inv_eq_of_map_eq (counitAt k g i).toRingHom (u := J) (v := 1)
        (by rw [h.counit i, Units.val_one])
      rwa [inv_one, Units.val_one] at this
    · rw [hop]
      exact (comul_op_iff J R).1 h.comul_op
    · rw [inv_inv]
      exact h.comul_fst
    · rw [inv_inv]
      exact h.comul_snd
  · intro h
    have h0 := (coeff_inv h.coeff_zero).1
    rw [inv_inv] at h0
    refine ⟨h0, h.coeff_zero_rMatrix, fun i => ?_, (coassoc_iff J).2 h.invariant, ?_, ?_, ?_⟩
    · have := PowerSeries.map_inv_eq_of_map_eq (counitAt k g i).toRingHom (u := J⁻¹) (v := 1)
        (by rw [h.counit i, Units.val_one])
      rwa [inv_one, Units.val_one, inv_inv] at this
    · refine (comul_op_iff J R).2 ?_
      rw [← hop]
      exact h.invariant_rMatrix
    · have := h.comul_fst
      rwa [inv_inv] at this
    · have := h.comul_snd
      rwa [inv_inv] at this

/-- Relation to quasi-Hopf algebras. Suppose that the twist `J` takes the associator `Φ` to `1` and
the R-matrix `R'` to `R`. Then `U(g)[[ℏ]]` is a quasitriangular Hopf algebra with the twisted
coproduct `Δ^J` and the R-matrix `R` exactly when it is a quasitriangular quasi-Hopf algebra with
the coproduct `Δ`, the associator `Φ` and the R-matrix `R'`. -/
theorem isQuasitriangularTwist_iff_isQuasitriangularPair (J R R' : (Series k g 2)ˣ)
    (Φ : (Series k g 3)ˣ)
    (hJ : PowerSeries.coeff 0 J.val = 1)
    (hε : ∀ i, PowerSeries.map (counitAt k g i).toRingHom J.val = 1)
    (hΦ : twistedAssociator k g J Φ = 1) (hR : R.val = twistedRMatrix k g J R') :
    IsQuasitriangularTwist k g J R ↔ IsQuasitriangularPair k g R'.val Φ := by
  have hΦ' : Φ.val = twistAssociator k g J⁻¹ :=
    (twistAssociator_eq_of_twistedAssociator_inv J⁻¹ (by rwa [inv_inv])).symm
  have hR' : R'.val = twistedRMatrix k g J⁻¹ R := by
    rw [hR, ← twistedRMatrix_mul, mul_inv_cancel, twistedRMatrix, inv_one, Units.val_one, map_one,
      one_mul, mul_one]
  have hR'' : R'.val = twistBraiding k g J⁻¹ R := by
    rw [hR', twistBraiding, twistedRMatrix, legs_swap_two]
  have hJ0 := (coeff_inv hJ).1
  have hc : PowerSeries.coeff 0 R.val = PowerSeries.coeff 0 R'.val := by
    rw [hR, twistedRMatrix, coeff_zero_mul, coeff_zero_mul, PowerSeries.coeff_map, hJ0, hJ, map_one,
      one_mul, mul_one]
  constructor
  · intro h
    have hi : ∀ n, PowerSeries.coeff n R'.val ∈ invariants k g 2 := by
      rw [hR']
      exact (comul_op_iff J R).1 h.comul_op
    have hΦi : ∀ n, PowerSeries.coeff n (twistAssociator k g J⁻¹) ∈ invariants k g 3 :=
      (coassoc_iff J).1 h.coassoc
    have hh := hexagons_iff J⁻¹ R R' Φ hΦ' hR'' hi
    rw [inv_inv] at hh
    have hε' : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
        J⁻¹.val = 1 := fun i => by
      have := PowerSeries.map_inv_eq_of_map_eq (counitAt k g i).toRingHom (u := J) (v := 1)
        (by rw [hε i, Units.val_one])
      rwa [inv_one, Units.val_one] at this
    exact ⟨hc ▸ h.coeff_zero_rMatrix, hi, by rw [hΦ']; exact coeff_zero_twistAssociator J⁻¹ hJ0,
      by rw [hΦ']; exact hΦi, by rw [hΦ']; exact map_counitAt_twistAssociator J⁻¹ hε' 1,
      by rw [hΦ']; exact pentagon_twistAssociator J⁻¹ hΦi, hh.1.2 h.comul_fst, hh.2.2 h.comul_snd⟩
  · intro h
    have hh := hexagons_iff J⁻¹ R R' Φ hΦ' hR'' h.invariant_rMatrix
    rw [inv_inv] at hh
    exact ⟨hJ, hc ▸ h.coeff_zero_rMatrix, hε, (coassoc_iff J).2 (hΦ' ▸ h.invariant),
      (comul_op_iff J R).2 (hR' ▸ h.invariant_rMatrix), hh.1.1 h.hexagon_left,
      hh.2.1 h.hexagon_right⟩

end Twist

section Examples

variable {k : Type*} [CommRing k] [Algebra ℚ k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- The series `exp(ℏ t / 2)` as an invertible series. -/
private def expUnit (t : g ⊗[k] g) : (Series k g 2)ˣ :=
  ⟨expHalf k g t, expHalf k g (-t), expHalf_mul_neg k g t, expHalf_neg_mul k g t⟩

/-- Example, Reshetikhin's twist. For two commuting elements `a` and `b` of `g` the series
`J = exp(ℏ a ⊗ b / 2)` is a twist with `Δ^J` coassociative, and the R-matrix is
`J₂₁⁻¹ J = exp(ℏ (a ⊗ b - b ⊗ a) / 2)`. -/
theorem isQuasitriangularTwist_expUnit {a b : g} (hab : ⁅a, b⁆ = 0) :
    IsQuasitriangularTwist k g (expUnit (a ⊗ₜ[k] b)) (expUnit (a ⊗ₜ[k] b - b ⊗ₜ[k] a)) := by
  refine (isQuasitriangularTwist_iff_isQuasitriangularPair (expUnit (a ⊗ₜ[k] b)) _ 1 1
    (coeff_zero_expHalf k g _) ?_ ?_ ?_).2 (isQuasitriangularPair_one_one k g)
  · intro i
    change PowerSeries.map _ (expHalf k g _) = 1
    rw [expHalf_eq_halfExp, PowerSeries.map_halfExp, counitAt_legPair, PowerSeries.halfExp_zero]
  · change PowerSeries.map _ (expHalf k g _) * PowerSeries.map _ (expHalf k g _) * _ *
      PowerSeries.map _ (expHalf k g _) * PowerSeries.map _ (expHalf k g _) = 1
    have hc := commute_legPair (k := k) hab 3
    rw [map_legs_expHalf, map_legs_expHalf, expHalf_eq_halfExp, expHalf_eq_halfExp,
      PowerSeries.map_halfExp, PowerSeries.map_halfExp, comulAt_one_apply_legPair,
      comulAt_zero_apply_legPair, Units.val_one, mul_one]
    simp only [map_neg]
    change PowerSeries.halfExp k (-legPair k g 3 1 2 (a ⊗ₜ b)) * _ * _ *
      PowerSeries.halfExp k (legPair k g 3 0 1 (a ⊗ₜ b)) = 1
    rw [mul_assoc, ← PowerSeries.halfExp_add k ((hc 0 2 0 1).add_left (hc 1 2 0 1)),
      ← PowerSeries.halfExp_add k
        ((hc 1 2 0 1).neg_right.add_right (hc 1 2 0 2).neg_right).neg_left]
    refine Eq.trans ?_ (PowerSeries.halfExp_neg_mul k (legPair k g 3 0 2 (a ⊗ₜ b) +
      legPair k g 3 1 2 (a ⊗ₜ b) + legPair k g 3 0 1 (a ⊗ₜ b)))
    congr 2
    abel
  · change expHalf k g _ = PowerSeries.map _ (expHalf k g _) * 1 * expHalf k g _
    have hab' := commute_legι (k := k) hab 2
    rw [map_legs_expHalf, expHalf_eq_halfExp, expHalf_eq_halfExp, mul_one]
    change _ = PowerSeries.halfExp k (legPair k g 2 1 0 (-(a ⊗ₜ b))) * _
    rw [legPair_comm k g 2 (zero_ne_one), map_neg, TensorProduct.comm_tmul, map_neg, map_sub,
      ← PowerSeries.halfExp_add k, neg_add_eq_sub]
    rw [legPair_tmul, legPair_tmul]
    have haa := commute_legι (k := k) (lie_self a) 2
    have hbb := commute_legι (k := k) (lie_self b) 2
    exact (((hab' 0 0).symm.mul_right (hbb 0 1)).mul_left
      ((haa 1 0).mul_right (hab' 1 1))).neg_left

omit [Algebra ℚ k] in
/-- Non-example. The series `1 + ℏ` is no R-matrix of `U(g)[[ℏ]]`, for any twisted coproduct. -/
theorem not_isQuasitriangularTwist [Nontrivial k] (J R : (Series k g 2)ˣ)
    (hR : R.val = 1 + PowerSeries.X) : ¬ IsQuasitriangularTwist k g J R := fun h => by
  have h1 := h.comul_fst
  simp only [hR, map_add, map_one, PowerSeries.map_X] at h1
  rw [mul_assoc, ((Commute.one_left _).add_left (PowerSeries.commute_X _).symm).eq, ← mul_assoc,
    PowerSeries.map_inv_mul_map, one_mul] at h1
  have h2 := congrArg (PowerSeries.coeff 1) h1
  rw [coeff_one_mul] at h2
  simp at h2
  exact one_ne_zero_tensorPower 3 h2

/-- Non-example. Over `ℤ/4` let `g` be the Lie algebra with one basis vector `x`. An invertible
series `1 + 2 x ⊗ x`, constant in `ℏ`, is neither the twist nor the R-matrix of a quasitriangular
Hopf algebra that deforms `U(g)`. -/
theorem not_isQuasitriangularTwist_constant
    (u : (PowerSeries (⨂[ZMod 4] (_ : Fin 2), UniversalEnvelopingAlgebra (ZMod 4) (ZMod 4)))ˣ)
    (hu : u.val = PowerSeries.C (1 + (2 : ZMod 4) •
      (legι (ZMod 4) (ZMod 4) 2 0 1 * legι (ZMod 4) (ZMod 4) 2 1 1))) :
    ¬ IsQuasitriangularTwist (ZMod 4) (ZMod 4) u 1 ∧
      ¬ IsQuasitriangularTwist (ZMod 4) (ZMod 4) 1 u := by
  have h : PowerSeries.coeff 0 u.val ≠ 1 := fun h => by
    rw [hu, PowerSeries.coeff_zero_C] at h
    have h1 := congrArg (tensorChar 2 (fun _ => (LinearMap.id : ZMod 4 →ₗ[ZMod 4] _))
      (fun i x y => by rw [Ring.lie_def, mul_comm, sub_self, map_zero])) h
    rw [map_add, map_smul, map_mul, tensorChar_legι, tensorChar_legι, map_one] at h1
    simp only [LinearMap.id_apply, mul_one, smul_eq_mul] at h1
    exact absurd h1 (by decide)
  exact ⟨fun h1 => h h1.coeff_zero, fun h1 => h h1.coeff_zero_rMatrix⟩

/-- Non-example. Let `g` have the basis vector `x`. The series `R = exp(ℏ x ⊗ x² / 2)` satisfies
`(Δ ⊗ id)(R) = R₁₃ R₂₃` but not `(id ⊗ Δ)(R) = R₁₃ R₁₂`, and so it is no R-matrix of `U(g)[[ℏ]]`. -/
theorem not_isQuasitriangularTwist_halfExp (R : (Series ℚ ℚ 2)ˣ)
    (hR : R.val = PowerSeries.halfExp ℚ (legι ℚ ℚ 2 0 1 * legι ℚ ℚ 2 1 1 ^ 2)) :
    ¬ IsQuasitriangularTwist ℚ ℚ 1 R := fun h => by
  have h1 := congrArg (PowerSeries.coeff 1) h.comul_snd
  rw [inv_one, Units.val_one, map_one, one_mul, mul_one, hR, PowerSeries.map_halfExp,
    PowerSeries.map_halfExp, PowerSeries.map_halfExp, coeff_one_mul, map_mul, map_pow,
    comulAt_one_legι_zero, comulAt_one_legι_one] at h1
  simp only [PowerSeries.coeff_halfExp, map_mul, map_pow, legs_apply_legι] at h1
  have h2 := congrArg (tensorChar 3 (fun _ => (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) fun i x y => by
    rw [Ring.lie_def, mul_comm, sub_self, map_zero]) h1
  simp only [map_add, map_smul, map_mul, map_pow, tensorChar_legι] at h2
  norm_num at h2

/-- Non-example. For the matrix `h = E₁₁` in `𝔤𝔩₂` the series `R = exp(ℏ h ⊗ h / 2)` satisfies both
coproduct rules, but it does not exchange the factors of the coproduct of `E₁₂`, and so it is no
R-matrix of `U(𝔤𝔩₂)[[ℏ]]`. -/
theorem not_isQuasitriangularTwist_expHalf (R : (Series ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2)ˣ)
    (hR : R.val = expHalf ℚ _ (Matrix.single 0 0 1 ⊗ₜ Matrix.single 0 0 1)) :
    ¬ IsQuasitriangularTwist ℚ (Matrix (Fin 2) (Fin 2) ℚ) 1 R := fun h => by
  have h1 := congrArg (PowerSeries.coeff 1)
    (h.comul_op (PowerSeries.C (ι ℚ (Matrix.single 0 1 1))))
  rw [twistedComul_one, map_swap_map_comul, map_comul_C, hR, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_C_mul, coeff_one_expHalf, smul_mul_assoc, mul_smul_comm] at h1
  have h2 := sub_eq_zero.2 ((smul_right_inj (by norm_num)).1 h1).symm
  have h3 : ⁅(Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ),
      (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ)⁆ = -Matrix.single 0 1 1 := by
    rw [Ring.lie_def]
    simp
  rw [diag_mul_legPair_sub, TensorProduct.LieModule.lie_tmul_right, h3] at h2
  have h4 := congrArg (fun z => tensorRep₃ (lift ℚ (LieHom.id :
    Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ)) (legs ℚ _ Fin.castSuccEmb z)) h2
  simp only [map_add, tensorRep₃_legs_legPair, lift_ι_apply, LieHom.id_apply, map_zero] at h4
  have h5 := congrArg (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ 0 0)
    (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ 0 1)
      (Matrix.entryLinearMap ℚ ℚ 0 0))) h4
  simp at h5

end Examples

end Published2.EnvelopingTwist.Sanity

end
