import Canon.Skein.Cluster.FockGoncharov.ClusterComplex.Transport


noncomputable section

namespace ClusterEnsemble.Seed

open MvPolynomial

variable {I : Type} [Fintype I] [DecidableEq I] (s : Seed I)


section XIndependence

omit [Fintype I] in
theorem injective_aeval_xMutation_of_away (k : I) (ε : Matrix I I ℚ) (L : Type*) [CommRing L]
    [Algebra (MvPolynomial I ℤ) L] [IsLocalization.Away (X k * (1 + X k) : MvPolynomial I ℤ) L] :
    Function.Injective (aeval (R := ℤ) (xMutation (FractionRing (MvPolynomial I ℤ)) k
      (ε, fun j => algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X j)))) := by
  classical
  have hQ : (X k * (1 + X k) : MvPolynomial I ℤ) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval fun _ => (1 : ℤ)) h0
    simp at this
  have hRL : Function.Injective (algebraMap (MvPolynomial I ℤ) L) :=
    IsLocalization.injective L (M := Submonoid.powers (X k * (1 + X k) : MvPolynomial I ℤ))
      (powers_le_nonZeroDivisors_of_noZeroDivisors hQ)
  have hQu : IsUnit (algebraMap (MvPolynomial I ℤ) L (X k) *
      algebraMap (MvPolynomial I ℤ) L (1 + X k)) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨U, hU⟩ : ∃ U : Lˣ, (U : L) = algebraMap (MvPolynomial I ℤ) L (X k) :=
    ⟨_, IsUnit.unit_spec (isUnit_of_mul_isUnit_left hQu)⟩
  obtain ⟨V, hV⟩ : ∃ V : Lˣ, (V : L) = algebraMap (MvPolynomial I ℤ) L (1 + X k) :=
    ⟨_, IsUnit.unit_spec (isUnit_of_mul_isUnit_right hQu)⟩
  have hVU : (V : L) = 1 + U := by
    rw [hV, hU, map_add, map_one]
  obtain ⟨g, hg⟩ : ∃ g : ℤ → Lˣ, ∀ z, g z = if 0 < z then (U⁻¹ * V) ^ (-z) else V ^ (-z) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨e0, e0Xk, e0X⟩ : ∃ e0 : (I → ℤ) → MvPolynomial I ℤ →+* L,
      (∀ z, e0 z (X k) = ((U⁻¹ : Lˣ) : L)) ∧
      ∀ z j, j ≠ k → e0 z (X j) = algebraMap (MvPolynomial I ℤ) L (X j) * (g (z j) : L) :=
    ⟨fun z => (aeval fun j => if j = k then ((U⁻¹ : Lˣ) : L)
      else algebraMap (MvPolynomial I ℤ) L (X j) * (g (z j) : L)).toRingHom,
      fun z => by
        change aeval _ (X k) = _
        rw [aeval_X, if_pos rfl],
      fun z j hj => by
        change aeval _ (X j) = _
        rw [aeval_X, if_neg hj]⟩
  have e0V : ∀ z, e0 z (1 + X k) = ((U⁻¹ * V : Lˣ) : L) := fun z => by
    rw [map_add, map_one, e0Xk, Units.val_mul, hVU, mul_add, mul_one, Units.inv_mul]
    exact add_comm _ _
  have hunit : ∀ z, IsUnit (e0 z (X k * (1 + X k))) := fun z => by
    rw [map_mul, e0Xk, e0V]
    exact (U⁻¹ * (U⁻¹ * V)).isUnit
  obtain ⟨E, hE⟩ : ∃ E : (I → ℤ) → L →+* L,
      ∀ z r, E z (algebraMap (MvPolynomial I ℤ) L r) = e0 z r :=
    ⟨fun z => IsLocalization.Away.lift _ (hunit z), fun z =>
      IsLocalization.Away.lift_eq _ (hunit z)⟩
  have hEu : ∀ z (u : Lˣ), E z (u : L) = ((Units.map (E z).toMonoidHom u : Lˣ) : L) :=
    fun z u => (Units.coe_map _ u).symm
  have hEU : ∀ z, Units.map (E z).toMonoidHom U = U⁻¹ := fun z => Units.ext (by
    rw [← hEu, hU, hE, e0Xk])
  have hEV : ∀ z, Units.map (E z).toMonoidHom V = U⁻¹ * V := fun z => Units.ext (by
    rw [← hEu, hV, hE, e0V])
  have hEg : ∀ z w, Units.map (E z).toMonoidHom (g w) * g (-w) = 1 := fun z w => by
    rw [hg, hg]
    by_cases hw : 0 < w
    · have hw' : ¬ 0 < -w := by omega
      simp only [if_pos hw, if_neg hw', map_zpow, map_mul, map_inv, hEU, hEV, inv_inv,
        mul_inv_cancel_left, neg_neg]
      rw [← zpow_add, neg_add_cancel, zpow_zero]
    · by_cases hw' : 0 < -w
      · simp only [if_neg hw, if_pos hw', map_zpow, hEV, neg_neg]
        rw [← zpow_add, neg_add_cancel, zpow_zero]
      · have h0 : w = 0 := by omega
        subst h0
        simp
  have hEE : ∀ z, (E (-z)).comp (E z) = RingHom.id L := fun z => by
    refine IsLocalization.ringHom_ext (Submonoid.powers (X k * (1 + X k) : MvPolynomial I ℤ))
      (MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int
        ((((E (-z)).comp (E z)).comp (algebraMap (MvPolynomial I ℤ) L)).comp C)
        (((RingHom.id L).comp (algebraMap (MvPolynomial I ℤ) L)).comp C)) r) fun j => ?_)
    simp only [RingHom.comp_apply, RingHom.id_apply]
    by_cases hj : j = k
    · subst hj
      rw [hE, e0Xk, hEu, map_inv, hEU, inv_inv, hU]
    · rw [hE, e0X z j hj, map_mul, hE, e0X (-z) j hj, mul_assoc, hEu, ← Units.val_mul,
        Pi.neg_apply, mul_comm (g _), hEg, Units.val_one, mul_one]
  have hxF : IsUnit (algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ))
      (X k * (1 + X k))) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _
      (IsFractionRing.injective (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)))).2 hQ)
  obtain ⟨lF, hlF⟩ : ∃ lF : L →+* FractionRing (MvPolynomial I ℤ), ∀ r,
      lF (algebraMap (MvPolynomial I ℤ) L r) =
        algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) r :=
    ⟨IsLocalization.Away.lift _ hxF, IsLocalization.Away.lift_eq _ hxF⟩
  have hlFinj : Function.Injective lF := by
    refine (injective_iff_map_eq_zero lF).2 fun a ha => ?_
    obtain ⟨⟨r, m⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (X k * (1 + X k) : MvPolynomial I ℤ)) a
    have e := congrArg lF (IsLocalization.mk'_spec L r m)
    rw [map_mul, ha, zero_mul, hlF] at e
    have hr : r = 0 := IsFractionRing.injective (MvPolynomial I ℤ)
      (FractionRing (MvPolynomial I ℤ)) (by rw [← e, map_zero])
    simp [hr]
  have hx0 : algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X k) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial I ℤ)
      (FractionRing (MvPolynomial I ℤ)))).2 (X_ne_zero k)
  have hlu : ∀ u : Lˣ,
      lF (u : L) = ((Units.map lF.toMonoidHom u : (FractionRing (MvPolynomial I ℤ))ˣ) : _) :=
    fun u => (Units.coe_map _ u).symm
  have hlU : ((Units.map lF.toMonoidHom U : (FractionRing (MvPolynomial I ℤ))ˣ) :
      FractionRing (MvPolynomial I ℤ)) =
        algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X k) := by
    rw [← hlu, hU, hlF]
  have hlV : ((Units.map lF.toMonoidHom V : (FractionRing (MvPolynomial I ℤ))ˣ) :
      FractionRing (MvPolynomial I ℤ)) =
        1 + algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X k) := by
    rw [← hlu, hV, hlF, map_add, map_one]
  have hlg : ∀ w, lF (g w : L) =
      (1 + algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X k) ^ (-w.sign)) ^
        (-w) := fun w => by
    rw [hlu, hg]
    by_cases hw : 0 < w
    · simp only [if_pos hw, map_zpow, map_mul, map_inv, Units.val_zpow_eq_zpow_val,
        Units.val_mul, Units.val_inv_eq_inv_val, hlU, hlV, Int.sign_eq_one_of_pos hw]
      congr 1
      rw [zpow_neg_one, mul_add, mul_one, inv_mul_cancel₀ hx0]
      exact add_comm _ _
    · by_cases hw' : w < 0
      · simp only [if_neg hw, map_zpow, Units.val_zpow_eq_zpow_val, hlV,
          Int.sign_eq_neg_one_of_neg hw', neg_neg, zpow_one]
      · have h0 : w = 0 := by omega
        subst h0
        simp
  have hcomp : ∀ p, aeval (R := ℤ) (xMutation (FractionRing (MvPolynomial I ℤ)) k
      (ε, fun j => algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X j))) p
      = lF (E (fun a => ⌊ε a k⌋) (algebraMap (MvPolynomial I ℤ) L p)) := by
    intro p
    let F1 := (aeval (R := ℤ) (xMutation (FractionRing (MvPolynomial I ℤ)) k
      (ε, fun j => algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ))
        (X j)))).toRingHom
    let G1 := lF.comp ((E fun a => ⌊ε a k⌋).comp (algebraMap (MvPolynomial I ℤ) L))
    have h := MvPolynomial.ringHom_ext (f := F1) (g := G1)
      (fun r => RingHom.congr_fun (RingHom.ext_int (F1.comp C) (G1.comp C)) r) fun j => ?_
    · exact RingHom.congr_fun h p
    · simp only [F1, G1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, RingHom.comp_apply]
      by_cases hj : j = k
      · subst hj
        rw [hE, e0Xk, hlu, map_inv, Units.val_inv_eq_inv_val, hlU]
        simp [xMutation]
      · rw [hE, e0X _ j hj, map_mul, hlF, hlg]
        simp [xMutation, hj]
  intro p q hpq
  rw [hcomp, hcomp] at hpq
  have hEinj : Function.Injective (E fun a => ⌊ε a k⌋) :=
    Function.LeftInverse.injective (g := E (-fun a => ⌊ε a k⌋))
      fun y => RingHom.congr_fun (hEE _) y
  exact hRL (hEinj (hlFinj hpq))

omit [Fintype I] in
theorem injective_aeval_xMutation (k : I) (ε : Matrix I I ℚ) :
    Function.Injective (aeval (R := ℤ) (xMutation (FractionRing (MvPolynomial I ℤ)) k
      (ε, fun j => algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X j)))) :=
  injective_aeval_xMutation_of_away k ε (Localization.Away (X k * (1 + X k) : MvPolynomial I ℤ))

theorem injective_aeval_genericX (w : s.Simplex) :
    Function.Injective (aeval (R := ℤ) fun j => s.genericXAssignment w j) := by
  refine s.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_right
    (p := fun w => Function.Injective (aeval (R := ℤ) fun j => s.genericXAssignment w j)) w ?_
    fun w k ih => ?_
  · have hf : (fun j => s.genericXAssignment 1 j) = fun j =>
        algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X j) :=
      funext s.genericXAssignment_spec.1.2
    show Function.Injective (aeval (R := ℤ) fun j => s.genericXAssignment 1 j)
    rw [hf]
    intro p q h
    rw [aeval_algebraMap_X, aeval_algebraMap_X] at h
    exact IsFractionRing.injective _ _ h
  · rw [CoxeterMatrix.toCoxeterSystem_simple]
    set ψ := IsFractionRing.lift (K := FractionRing (MvPolynomial I ℤ)) ih
    have hψ : ∀ p, ψ (algebraMap _ _ p) = aeval (fun j => s.genericXAssignment w j) p :=
      IsFractionRing.lift_algebraMap ih
    have hX := s.genericXAssignment_spec.1.1
    have hcomp : ∀ p, aeval (R := ℤ) (fun j => s.genericXAssignment
        (w * s.mutationCoxeterMatrix.simple k) j) p =
        ψ (aeval (R := ℤ) (xMutation (FractionRing (MvPolynomial I ℤ)) (k : I)
          (s.exchangeMatrixAt w, fun j =>
            algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X j))) p) := by
      intro p
      let F1 := (aeval (R := ℤ) (fun j => s.genericXAssignment
          (w * s.mutationCoxeterMatrix.simple k) j)).toRingHom
      let G1 := ψ.comp (aeval (R := ℤ) (xMutation (FractionRing (MvPolynomial I ℤ)) (k : I)
          (s.exchangeMatrixAt w, fun j =>
            algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X j)))).toRingHom
      have h := MvPolynomial.ringHom_ext (f := F1) (g := G1)
        (fun r => RingHom.congr_fun (RingHom.ext_int (F1.comp C) (G1.comp C)) r) fun j => ?_
      · exact RingHom.congr_fun h p
      · simp only [F1, G1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
          RingHom.comp_apply]
        rw [hX.2 w k j]
        simp only [xMutation]
        split_ifs with hj
        · rw [map_inv₀, hψ, aeval_X]
        · rw [map_mul, map_zpow₀, map_add, map_one, map_zpow₀, hψ, hψ, aeval_X, aeval_X]
    intro p q hpq
    rw [hcomp, hcomp] at hpq
    exact injective_aeval_xMutation (k : I) (s.exchangeMatrixAt w) (RingHom.injective ψ hpq)

theorem exists_specialisationX (d : s.exchangeStabilizer) :
    ∃ ψ : FractionRing (MvPolynomial I ℤ) →+* FractionRing (MvPolynomial I ℤ), ∀ j,
      ψ (algebraMap _ _ (X (R := ℤ) j)) =
        s.genericXAssignment (transportSimplex d 1) (decorationPerm d j) :=
  ⟨(IsFractionRing.lift (K := FractionRing (MvPolynomial I ℤ))
      (s.injective_aeval_genericX (transportSimplex d 1))).comp
      (relabelField I (decorationPerm d)).toRingHom, fun j => by
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, relabelField_X,
      IsFractionRing.lift_algebraMap]
    exact aeval_X _ _⟩

theorem normal_coordinateStabilizerX :
    (s.coordinateStabilizerX.subgroupOf s.exchangeStabilizer).Normal :=
  normal_coordinateStabilizerX_of fun d =>
    let ⟨ψ, hψ⟩ := s.exists_specialisationX d
    ⟨ψ, transportX_genericXAssignment_eq_map d ψ hψ⟩

theorem normal_coordinateStabilizer :
    (s.coordinateStabilizer.subgroupOf s.exchangeStabilizer).Normal :=
  normal_coordinateStabilizer_of
    (fun d =>
      let ⟨ψ, hψ⟩ := s.exists_specialisationA d
      ⟨ψ, genericAAssignment_comp_transport_eq_map d ψ hψ⟩)
    fun d =>
      let ⟨ψ, hψ⟩ := s.exists_specialisationX d
      ⟨ψ, transportX_genericXAssignment_eq_map d ψ hψ⟩

end XIndependence

end ClusterEnsemble.Seed


namespace ClusterEnsemble.ModularQuotientGroup

open ClusterEnsemble

variable {I : Type} [Fintype I] [DecidableEq I] (s : Seed I)

instance normalA : (s.coordinateStabilizerA.subgroupOf s.exchangeStabilizer).Normal :=
  s.normal_coordinateStabilizerA

instance normalX : (s.coordinateStabilizerX.subgroupOf s.exchangeStabilizer).Normal :=
  s.normal_coordinateStabilizerX

instance normal : (s.coordinateStabilizer.subgroupOf s.exchangeStabilizer).Normal :=
  s.normal_coordinateStabilizer

end ClusterEnsemble.ModularQuotientGroup
