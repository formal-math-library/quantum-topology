import Canon.Skein.Cluster.FockGoncharov.PositiveSpace

/-!
# Elementary positive birational isomorphisms

For `m` in the character group `Λ` of a split torus and a homomorphism `n : Λ → ℤ` with `n m = 0`,
the assignment `X^v ↦ X^v * (1 + X^m) ^ n v` extends to an automorphism of the field of rational
functions of the torus, with the one of `(m, -n)` as inverse. It carries positive functions to
positive functions in both directions.

## Main definitions

* `AlgebraicGeometry.PositiveTorus.elementaryIso`: the positive birational isomorphism of a split
  torus with this pullback.
-/

noncomputable section

namespace AlgebraicGeometry

open AddMonoidAlgebra (single)

section DefinitionObligations

namespace latticeTorus

variable {Λ : Type} [AddCommGroup Λ] {m : Λ} {n : Λ →+ ℤ}

theorem elementaryFactor_ne_zero (m : Λ) : (1 + single m (1 : ℚ)) ≠ 0 := fun h0 => by
  have h := congrArg (AddMonoidAlgebra.lift ℚ ℚ Λ 1) h0
  norm_num [AddMonoidAlgebra.lift_single] at h

/-- The endomorphism `X^v ↦ X^v * (1 + X^m) ^ n v` of the ring of functions with `1 + X^m`
inverted. -/
def elementaryLocHom (h : n m = 0) :
    Localization.Away (1 + single m (1 : ℚ)) →+* Localization.Away (1 + single m (1 : ℚ)) :=
  IsLocalization.Away.lift (1 + single m (1 : ℚ))
    (g := (AddMonoidAlgebra.lift ℚ (Localization.Away (1 + single m (1 : ℚ))) Λ
      ((Units.coeHom (Localization.Away (1 + single m (1 : ℚ)))).comp
        ((Units.map (algebraMap (AddMonoidAlgebra ℚ Λ) (Localization.Away (1 + single m (1 : ℚ))) :
              AddMonoidAlgebra ℚ Λ →* Localization.Away (1 + single m (1 : ℚ)))).comp
            (AddMonoidAlgebra.of ℚ Λ).toHomUnits *
          (zpowersHom (Localization.Away (1 + single m (1 : ℚ)))ˣ
            (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (1 + single m (1 : ℚ)))
              (1 + single m (1 : ℚ))).unit).comp n.toMultiplicative))).toRingHom) (by
    convert IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (1 + single m (1 : ℚ)))
      (1 + single m (1 : ℚ)) using 1
    simp only [map_add, map_one, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AddMonoidAlgebra.lift_single, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.mul_apply,
      AddMonoidHom.coe_toMultiplicative, toAdd_ofAdd, h, ofAdd_zero, mul_one, Units.coeHom_apply,
      Units.coe_map, MonoidHom.coe_toHomUnits, AddMonoidAlgebra.of_apply, MonoidHom.coe_coe,
      one_smul])

theorem elementaryLocHom_algebraMap_single (h : n m = 0) (v : Λ) :
    elementaryLocHom h (algebraMap _ _ (single v (1 : ℚ))) =
      algebraMap _ _ (single v (1 : ℚ)) *
        (((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (1 + single m (1 : ℚ)))
          (1 + single m (1 : ℚ))).unit ^ n v : (Localization.Away (1 + single m (1 : ℚ)))ˣ) :
            Localization.Away (1 + single m (1 : ℚ))) := by
  simp only [elementaryLocHom, map_add, map_one, AlgHom.toRingHom_eq_coe,
    IsLocalization.Away.lift_eq, RingHom.coe_coe, AddMonoidAlgebra.lift_single, MonoidHom.coe_comp,
    Function.comp_apply, MonoidHom.mul_apply, AddMonoidHom.coe_toMultiplicative, toAdd_ofAdd,
    zpowersHom_apply, Units.coeHom_apply, Units.val_mul, Units.coe_map, MonoidHom.coe_toHomUnits,
    AddMonoidAlgebra.of_apply, MonoidHom.coe_coe, one_smul]

private theorem elementaryLocHom_comp {k : Λ →+ ℤ} (h : n m = 0) (hk : k m = 0)
    (hnk : n + k = 0) : (elementaryLocHom h).comp (elementaryLocHom hk) = RingHom.id _ := by
  have hu : Units.map (elementaryLocHom h : Localization.Away (1 + single m (1 : ℚ)) →*
      Localization.Away (1 + single m (1 : ℚ)))
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (1 + single m (1 : ℚ)))
        (1 + single m (1 : ℚ))).unit =
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (1 + single m (1 : ℚ)))
      (1 + single m (1 : ℚ))).unit := Units.ext <| by
    simp only [map_add, map_one, Units.coe_map, IsUnit.unit_spec, MonoidHom.coe_coe,
      elementaryLocHom_algebraMap_single, h, zpow_ofNat, pow_zero, Units.val_one, mul_one]
  refine IsLocalization.ringHom_ext (Submonoid.powers (1 + single m (1 : ℚ)))
    (AddMonoidAlgebra.ringHom_ext' (Subsingleton.elim _ _) (MonoidHom.ext fun v => ?_))
  simp only [MonoidHom.comp_apply, MonoidHom.coe_coe, RingHom.comp_apply,
    AddMonoidAlgebra.of_apply, RingHom.id_apply]
  rw [elementaryLocHom_algebraMap_single hk, map_mul, elementaryLocHom_algebraMap_single h,
    ← MonoidHom.coe_coe (elementaryLocHom h), ← Units.coe_map, map_zpow, hu, mul_assoc,
    ← Units.val_mul, ← zpow_add, ← AddMonoidHom.add_apply, hnk, AddMonoidHom.zero_apply,
    zpow_zero, Units.val_one, mul_one]

variable [Module.Free ℤ Λ]

instance instAlgebraAwayAddMonoidAlgebraRatHAddOfNatSingleCarrierFunctionField (m : Λ) :
    Algebra (Localization.Away (1 + single m (1 : ℚ))) (torusScheme ℚ Λ).functionField :=
  (IsLocalization.Away.lift (S := Localization.Away (1 + single m (1 : ℚ)))
    (1 + single m (1 : ℚ)) (isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (elementaryFactor_ne_zero m)))).toAlgebra

instance (m : Λ) : IsScalarTower (AddMonoidAlgebra ℚ Λ)
    (Localization.Away (1 + single m (1 : ℚ))) (torusScheme ℚ Λ).functionField :=
  IsScalarTower.of_algebraMap_eq fun _ => (IsLocalization.lift_eq _ _).symm

instance (m : Λ) :
    IsFractionRing (Localization.Away (1 + single m (1 : ℚ))) (torusScheme ℚ Λ).functionField :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers (1 + single m (1 : ℚ))) _ _

/-- The automorphism of the field of rational functions that extends `elementaryLocHom`; its
inverse extends the endomorphism of `-n`. -/
def elementaryPullback (h : n m = 0) :
    (torusScheme ℚ Λ).functionField ≃+* (torusScheme ℚ Λ).functionField :=
  IsFractionRing.ringEquivOfRingEquiv (A := Localization.Away (1 + single m (1 : ℚ)))
    (B := Localization.Away (1 + single m (1 : ℚ))) <| RingEquiv.ofRingHom
    (elementaryLocHom h) (elementaryLocHom (n := -n) (by rw [AddMonoidHom.neg_apply, h, neg_zero]))
      (elementaryLocHom_comp _ _ (add_neg_cancel n)) (elementaryLocHom_comp _ _ (neg_add_cancel n))

theorem elementaryPullback_algebraMap (h : n m = 0) (a : AddMonoidAlgebra ℚ Λ) :
    elementaryPullback h (algebraMap _ _ a) =
      algebraMap (Localization.Away (1 + single m (1 : ℚ))) _
        (elementaryLocHom h (algebraMap _ _ a)) ∧
    (elementaryPullback h).symm (algebraMap _ _ a) =
      algebraMap (Localization.Away (1 + single m (1 : ℚ))) _
      (elementaryLocHom (n := -n) (by rw [AddMonoidHom.neg_apply, h, neg_zero])
        (algebraMap _ _ a)) := by
  rw [IsScalarTower.algebraMap_apply (AddMonoidAlgebra ℚ Λ)
    (Localization.Away (1 + single m (1 : ℚ)))]
  exact ⟨IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _⟩

theorem algebraMap_elementaryLocHom {k : Λ →+ ℤ} (hk : k m = 0) (v : Λ) :
    algebraMap (Localization.Away (1 + single m (1 : ℚ))) (torusScheme ℚ Λ).functionField
        (elementaryLocHom hk (algebraMap _ _ (single v (1 : ℚ)))) =
      algebraMap _ _ (single v (1 : ℚ)) * algebraMap _ _ (1 + single m (1 : ℚ)) ^ k v := by
  have hu : algebraMap (Localization.Away (1 + single m (1 : ℚ))) (torusScheme ℚ Λ).functionField
      (((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (1 + single m (1 : ℚ)))
        (1 + single m (1 : ℚ))).unit : (Localization.Away (1 + single m (1 : ℚ)))ˣ) :
          Localization.Away (1 + single m (1 : ℚ))) =
      algebraMap _ _ (1 + single m (1 : ℚ)) := by
    rw [IsUnit.unit_spec, ← IsScalarTower.algebraMap_apply]
  rw [elementaryLocHom_algebraMap_single, map_mul, ← IsScalarTower.algebraMap_apply,
    ← MonoidHom.coe_coe (algebraMap (Localization.Away (1 + single m (1 : ℚ))) _), ← Units.coe_map,
    map_zpow,
    Units.val_zpow_eq_zpow_val, Units.coe_map, MonoidHom.coe_coe, hu]

end latticeTorus

open latticeTorus in
private theorem PositiveTorus.mapsTo_elementary (H : PositiveTorus) {m : H.Λ} {k : H.Λ →+ ℤ}
    (hk : k m = 0) (ψ : (torusScheme ℚ H.Λ).functionField →+* (torusScheme ℚ H.Λ).functionField)
    (hψ : ∀ v : H.Λ, ψ (algebraMap _ _ (single v (1 : ℚ))) =
      algebraMap (Localization.Away (1 + single m (1 : ℚ))) _
        (elementaryLocHom hk (algebraMap _ _ (single v (1 : ℚ))))) :
    Set.MapsTo ψ H.positiveFunctions H.positiveFunctions := by
  have hg : algebraMap _ (torusScheme ℚ H.Λ).functionField (1 + single m (1 : ℚ)) ∈
      H.positiveFunctions :=
    map_mem_positiveRationalFunctions _ (fun w => (H.character w).2)
      (elementaryFactor_ne_zero m) fun v => by
        classical
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.one_def,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply]; split_ifs <;> norm_num
  obtain ⟨h0, hinv⟩ := And.intro (ne_zero_of_mem_positiveRationalFunctions hg)
    (inv_mem_positiveRationalFunctions hg)
  have hψ' : ∀ v : H.Λ, ψ (algebraMap _ _ (single v (1 : ℚ))) ∈ H.positiveFunctions := fun v => by
    rw [hψ, algebraMap_elementaryLocHom]
    refine mul_mem_positiveRationalFunctions (H.character v).2 ?_
    generalize k v = j
    induction j with
    | zero => rw [zpow_zero, ← mul_inv_cancel₀ h0]; exact mul_mem_positiveRationalFunctions hg hinv
    | succ i ih => rw [zpow_add_one₀ h0]; exact mul_mem_positiveRationalFunctions ih hg
    | pred i ih => rw [zpow_sub_one₀ h0]; exact mul_mem_positiveRationalFunctions ih hinv
  rintro f ⟨a, b, ha, hb, ha', hb', e⟩
  let φ := ψ.comp (algebraMap (AddMonoidAlgebra ℚ H.Λ) _)
  have hφb := map_mem_positiveRationalFunctions φ hψ' hb hb'
  have e' : ψ f * φ b = φ a := by simp only [φ, RingHom.comp_apply, ← map_mul, e]
  rw [eq_div_of_mul_eq (ne_zero_of_mem_positiveRationalFunctions hφb) e', div_eq_mul_inv]
  exact mul_mem_positiveRationalFunctions (map_mem_positiveRationalFunctions φ hψ' ha ha')
    (inv_mem_positiveRationalFunctions hφb)

end DefinitionObligations

open latticeTorus in
/-- The **elementary positive birational isomorphism** `μ_(m, n)` of a split torus `H` with
character lattice `Λ`, for `m : Λ` and a homomorphism `n : Λ → ℤ` with `n m = 0`: the positive
birational automorphism whose pullback of rational functions sends the character `X^v` to
`X^v * (1 + X^m) ^ n v`. Its inverse is `μ_(m, -n)`.

See more: fock-goncharov-cluster-ensembles p.17
See more: fock-goncharov-cluster-ensembles p.17
Convention: a birational map of tori is recorded by its pullback on the rational functions over ℚ; positive means that positive rational functions go to positive ones both ways. -/
def PositiveTorus.elementaryIso (H : PositiveTorus) {m : H.Λ} {n : H.Λ →+ ℤ} (h : n m = 0) :
    PositiveBirationalIso H H where
  pullback := elementaryPullback h
  mapsTo_pullback := PositiveTorus.mapsTo_elementary H _ (elementaryPullback h).toRingHom
    fun _ => (elementaryPullback_algebraMap h _).1
  mapsTo_pullback_symm := PositiveTorus.mapsTo_elementary H _ (elementaryPullback h).symm.toRingHom
    fun _ => (elementaryPullback_algebraMap h _).2

end AlgebraicGeometry
