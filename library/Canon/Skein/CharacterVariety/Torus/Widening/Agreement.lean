import Canon.Skein.CharacterVariety.Torus
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section

namespace Skein

namespace TorusCoverRing

open MvPolynomial

/-- The monomials `l^a m^b` (`a, b ≥ 0`) of `ℂ[l, m]`, the set at which the source forms the
ring of fractions. This is the submonoid of `MvPolynomial (Fin 2) ℂ` of products
`X 0 ^ a * X 1 ^ b`.
See more: frohman-gelca-lofaro-a-polynomial, §2.2, unnumbered. -/
def printedMonomials : Submonoid (MvPolynomial (Fin 2) ℂ) where
  carrier := {p | ∃ a b : ℕ, p = X 0 ^ a * X 1 ^ b}
  one_mem' := ⟨0, 0, by simp only [pow_zero, mul_one]⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by ring⟩

/-- The printed form of the coordinate ring of `ℂ* × ℂ*`: the localisation of `ℂ[l, m]` at the
submonoid `printedMonomials` of monomials `l^a m^b`.
See more: frohman-gelca-lofaro-a-polynomial, §2.2, unnumbered. -/
abbrev PrintedRing : Type := Localization printedMonomials

variable {M : Submonoid (MvPolynomial (Fin 2) ℂ)}

/-- In a localisation of `ℂ[l, m]` at a submonoid containing `l m`, the images of `l` and `m`
are units. -/
theorem isUnit_algebraMap_X (hlm : X 0 * X 1 ∈ M) (i : Fin 2) :
    IsUnit (algebraMap (MvPolynomial (Fin 2) ℂ) (Localization M) (X i)) := by
  have h : IsUnit (algebraMap (MvPolynomial (Fin 2) ℂ) (Localization M) (X 0 * X 1)) :=
    IsLocalization.map_units (Localization M) (⟨_, hlm⟩ : M)
  rw [map_mul] at h
  fin_cases i
  · exact isUnit_of_mul_isUnit_left h
  · exact isUnit_of_mul_isUnit_right h

/-- The unit `l` (for `i = 0`) or `m` (for `i = 1`) of a localisation of `ℂ[l, m]` at a
submonoid containing `l m`. -/
def varUnit (hlm : X 0 * X 1 ∈ M) (i : Fin 2) : (Localization M)ˣ :=
  (isUnit_algebraMap_X hlm i).unit

/-- The unit `varUnit hlm i` is the image of the variable `X i`. -/
theorem coe_varUnit (hlm : X 0 * X 1 ∈ M) (i : Fin 2) :
    (varUnit hlm i : Localization M) =
      algebraMap (MvPolynomial (Fin 2) ℂ) (Localization M) (X i) :=
  IsUnit.unit_spec _

/-- The algebra map `ℂ[l^{±1}, m^{±1}] → ℂ[l, m][S⁻¹]`, `l^a m^b ↦ l^a m^b`, for a submonoid
`S` containing `l m`. -/
def toLocalization (hlm : X 0 * X 1 ∈ M) : TorusCoverRing →ₐ[ℂ] Localization M :=
  AddMonoidAlgebra.lift ℂ (Localization M) (ℤ × ℤ)
    { toFun := fun a => ((varUnit hlm 0 ^ a.toAdd.1 * varUnit hlm 1 ^ a.toAdd.2 :
          (Localization M)ˣ) : Localization M)
      map_one' := by
        simp only [toAdd_one, Prod.fst_zero, zpow_zero, Prod.snd_zero, mul_one, Units.val_one]
      map_mul' := fun a b => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, Units.val_mul]; ring }

/-- The value of `toLocalization` on a Laurent monomial: `l^a m^b ↦ l^a m^b`. -/
theorem toLocalization_monomial (hlm : X 0 * X 1 ∈ M) (a b : ℤ) :
    toLocalization hlm (monomial a b) =
      ((varUnit hlm 0 ^ a * varUnit hlm 1 ^ b : (Localization M)ˣ) : Localization M) := by
  simp only [toLocalization, monomial, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk,
    OneHom.coe_mk, toAdd_ofAdd, one_smul]

/-- The Laurent monomial `l^a m^b` is a unit of `ℂ[l^{±1}, m^{±1}]`. -/
theorem isUnit_monomial (a b : ℤ) : IsUnit (monomial a b) :=
  IsUnit.of_mul_eq_one (monomial (-a) (-b)) <| by
    simp only [monomial, AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, add_neg_cancel,
      mul_one]
    rfl

/-- The algebra map `ℂ[l, m] → ℂ[l^{±1}, m^{±1}]`, `l ↦ l`, `m ↦ m`. -/
def ofPoly : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] TorusCoverRing :=
  aeval ![monomial 1 0, monomial 0 1]

/-- `ofPoly` sends the variable `X i` to `l` (for `i = 0`) or `m` (for `i = 1`). -/
theorem ofPoly_X (i : Fin 2) : ofPoly (X i) = ![monomial 1 0, monomial 0 1] i := by
  rw [ofPoly, aeval_X]

/-- Membership in the monomials of `ℂ[l, m]`. -/
theorem mem_printedMonomials (p : MvPolynomial (Fin 2) ℂ) :
    p ∈ printedMonomials ↔ ∃ a b : ℕ, p = X 0 ^ a * X 1 ^ b :=
  Iff.rfl

/-- `ofPoly` sends every monomial `l^a m^b` (`a, b ≥ 0`) to a unit. -/
theorem isUnit_ofPoly (hM : M ≤ printedMonomials) (y : M) :
    IsUnit (ofPoly (y : MvPolynomial (Fin 2) ℂ)) := by
  obtain ⟨a, b, hy⟩ := (mem_printedMonomials _).1 (hM y.2)
  rw [hy, map_mul, map_pow, map_pow, ofPoly_X, ofPoly_X]
  exact ((isUnit_monomial 1 0).pow a).mul ((isUnit_monomial 0 1).pow b)

/-- The algebra map `ℂ[l, m][S⁻¹] → ℂ[l^{±1}, m^{±1}]` extending `l ↦ l`, `m ↦ m`, for a
submonoid `S` of monomials. -/
def ofLocalization (hM : M ≤ printedMonomials) : Localization M →ₐ[ℂ] TorusCoverRing :=
  IsLocalization.liftAlgHom (M := M) (f := ofPoly) (isUnit_ofPoly hM)

/-- `ofLocalization` on the image of a polynomial. -/
theorem ofLocalization_algebraMap (hM : M ≤ printedMonomials) (p : MvPolynomial (Fin 2) ℂ) :
    ofLocalization hM (algebraMap (MvPolynomial (Fin 2) ℂ) (Localization M) p) = ofPoly p := by
  simp only [ofLocalization, IsLocalization.coe_liftAlgHom, AlgHom.toRingHom_eq_coe,
    IsLocalization.lift_eq, RingHom.coe_coe]

/-- `ofLocalization` sends `l` to `single (1, 0) 1` and `m` to `single (0, 1) 1`. -/
theorem ofLocalization_X (hM : M ≤ printedMonomials) (i : Fin 2) :
    ofLocalization hM (algebraMap (MvPolynomial (Fin 2) ℂ) (Localization M) (X i)) =
      ![monomial 1 0, monomial 0 1] i := by
  rw [ofLocalization_algebraMap, ofPoly_X]

/-- The composite `ℂ[l, m][S⁻¹] → ℂ[l^{±1}, m^{±1}] → ℂ[l, m][S⁻¹]` is the identity. -/
theorem toLocalization_comp_ofLocalization (hlm : X 0 * X 1 ∈ M) (hM : M ≤ printedMonomials) :
    (toLocalization hlm).comp (ofLocalization hM) = AlgHom.id ℂ (Localization M) := by
  have h : ((toLocalization hlm).comp (ofLocalization hM)).comp
      (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin 2) ℂ) (Localization M)) =
      IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin 2) ℂ) (Localization M) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', ofLocalization_X]
    fin_cases i
    · have := toLocalization_monomial hlm 1 0
      simp only [zpow_one, zpow_zero, mul_one] at this
      simp [this, coe_varUnit]
    · have := toLocalization_monomial hlm 0 1
      simp only [zpow_one, zpow_zero, one_mul] at this
      simp [this, coe_varUnit]
  refine AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext M ?_)
  exact congrArg AlgHom.toRingHom h

/-- The composite `ℂ[l^{±1}, m^{±1}] → ℂ[l, m][S⁻¹] → ℂ[l^{±1}, m^{±1}]` is the identity. -/
theorem ofLocalization_comp_toLocalization (hlm : X 0 * X 1 ∈ M) (hM : M ≤ printedMonomials) :
    (ofLocalization hM).comp (toLocalization hlm) = AlgHom.id ℂ TorusCoverRing := by
  set T : Multiplicative (ℤ × ℤ) →* TorusCoverRingˣ :=
    (AddMonoidAlgebra.of ℂ (ℤ × ℤ)).toHomUnits with hT
  have hu0 : Units.map (ofLocalization hM : Localization M →* TorusCoverRing)
      (varUnit hlm 0) = T (Multiplicative.ofAdd (1, 0)) := by
    refine Units.ext ?_
    rw [Units.coe_map, MonoidHom.coe_coe, coe_varUnit, ofLocalization_X, hT,
      MonoidHom.coe_toHomUnits, AddMonoidAlgebra.of_apply, toAdd_ofAdd]
    rfl
  have hu1 : Units.map (ofLocalization hM : Localization M →* TorusCoverRing)
      (varUnit hlm 1) = T (Multiplicative.ofAdd (0, 1)) := by
    refine Units.ext ?_
    rw [Units.coe_map, MonoidHom.coe_coe, coe_varUnit, ofLocalization_X, hT,
      MonoidHom.coe_toHomUnits, AddMonoidAlgebra.of_apply, toAdd_ofAdd]
    rfl
  refine AddMonoidAlgebra.algHom_ext (fun m => ?_) (Subsingleton.elim _ _)
  obtain ⟨a, b⟩ := m
  have h := toLocalization_monomial hlm a b
  simp only [monomial] at h
  rw [AlgHom.comp_apply, AlgHom.id_apply, h, ← MonoidHom.coe_coe (ofLocalization hM),
    ← Units.coe_map, map_mul, map_zpow, map_zpow, hu0, hu1, ← map_zpow T, ← map_zpow T,
    ← map_mul T, hT, MonoidHom.coe_toHomUnits, AddMonoidAlgebra.of_apply]
  congr 1
  simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
    Prod.mk_add_mk, add_zero, zero_add]

/-- The algebra equivalence `ℂ[l^{±1}, m^{±1}] ≃ ℂ[l, m][S⁻¹]`, `l^a m^b ↦ l^a m^b`, for a
submonoid `S` of monomials containing `l m`. -/
def equivLocalization (hlm : X 0 * X 1 ∈ M) (hM : M ≤ printedMonomials) :
    TorusCoverRing ≃ₐ[ℂ] Localization M :=
  AlgEquiv.ofAlgHom (toLocalization hlm) (ofLocalization hM)
    (toLocalization_comp_ofLocalization hlm hM) (ofLocalization_comp_toLocalization hlm hM)

/-- `l m` is a monomial. -/
theorem X_mul_X_mem_printedMonomials : X 0 * X 1 ∈ printedMonomials :=
  ⟨1, 1, by simp only [pow_one]⟩

/-- The powers of `l m` are monomials. -/
theorem powers_le_printedMonomials :
    Submonoid.powers (X 0 * X 1 : MvPolynomial (Fin 2) ℂ) ≤ printedMonomials := by
  rintro _ ⟨n, rfl⟩
  exact ⟨n, n, mul_pow _ _ _⟩

/-- The algebra equivalence of `ℂ[l^{±1}, m^{±1}]` with the printed ring of fractions of
`ℂ[l, m]` at the monomials in `l` and `m`, sending `l^a m^b` to `l^a m^b`. -/
def equivPrintedRing : TorusCoverRing ≃ₐ[ℂ] PrintedRing :=
  equivLocalization X_mul_X_mem_printedMonomials le_rfl

/-- The algebra equivalence of `ℂ[l^{±1}, m^{±1}]` with the localisation of `ℂ[l, m]` at
`l m`, sending `l^a m^b` to `l^a m^b`. -/
def equivLocalizationAway :
    TorusCoverRing ≃ₐ[ℂ] Localization.Away (X 0 * X 1 : MvPolynomial (Fin 2) ℂ) :=
  equivLocalization (Submonoid.mem_powers _) powers_le_printedMonomials

/-- The dictionary: `single (a, b) 1 ↦ l^a m^b` under the equivalence with the ring of
fractions at the monomials, `l^a m^b` being the product of integer powers of the units `l`,
`m`. -/
theorem equivPrintedRing_single (a b : ℤ) :
    equivPrintedRing (AddMonoidAlgebra.single (a, b) 1) =
      ((varUnit X_mul_X_mem_printedMonomials 0 ^ a *
        varUnit X_mul_X_mem_printedMonomials 1 ^ b : PrintedRingˣ) : PrintedRing) :=
  toLocalization_monomial _ a b

/-- The dictionary: `single (a, b) 1 ↦ l^a m^b` under the equivalence with the localisation at
`l m`. -/
theorem equivLocalizationAway_single (a b : ℤ) :
    equivLocalizationAway (AddMonoidAlgebra.single (a, b) 1) =
      ((varUnit (Submonoid.mem_powers _) 0 ^ a * varUnit (Submonoid.mem_powers _) 1 ^ b :
        (Localization.Away (X 0 * X 1 : MvPolynomial (Fin 2) ℂ))ˣ) : Localization.Away _) :=
  toLocalization_monomial _ a b

/-- `ℂ[l^{±1}, m^{±1}]` is `ℂ`-algebra isomorphic to the ring of fractions of `ℂ[l, m]` with
respect to the monomials in `l` and `m`, with `monomial 1 0` going to `l` and `monomial 0 1`
going to `m`. -/
theorem exists_algEquiv_printedRing :
    ∃ e : TorusCoverRing ≃ₐ[ℂ] PrintedRing,
      e (monomial 1 0) = algebraMap (MvPolynomial (Fin 2) ℂ) PrintedRing (X 0) ∧
        e (monomial 0 1) = algebraMap (MvPolynomial (Fin 2) ℂ) PrintedRing (X 1) := by
  refine ⟨equivPrintedRing, ?_, ?_⟩
  · have h := equivPrintedRing_single 1 0
    simp only [zpow_one, zpow_zero, mul_one] at h
    simpa [monomial, coe_varUnit] using h
  · have h := equivPrintedRing_single 0 1
    simp only [zpow_one, zpow_zero, one_mul] at h
    simpa [monomial, coe_varUnit] using h

/-- `ℂ[l^{±1}, m^{±1}]` is `ℂ`-algebra isomorphic to the localisation of `ℂ[l, m]` at `l m`,
by an equivalence sending `single (1, 0) 1` to `l` and `single (0, 1) 1` to `m`. -/
theorem exists_algEquiv_localizationAway :
    ∃ e : TorusCoverRing ≃ₐ[ℂ] Localization.Away (X 0 * X 1 : MvPolynomial (Fin 2) ℂ),
      e (AddMonoidAlgebra.single (1, 0) 1) =
          algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.Away (X 0 * X 1)) (X 0) ∧
        e (AddMonoidAlgebra.single (0, 1) 1) =
          algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.Away (X 0 * X 1)) (X 1) := by
  refine ⟨equivLocalizationAway, ?_, ?_⟩
  · have h := equivLocalizationAway_single 1 0
    simp only [zpow_one, zpow_zero, mul_one] at h
    simpa [coe_varUnit] using h
  · have h := equivLocalizationAway_single 0 1
    simp only [zpow_one, zpow_zero, one_mul] at h
    simpa [coe_varUnit] using h

end TorusCoverRing

end Skein
