import Canon.Skein.Cluster.FockGoncharov.PositiveSpace.Sanity

noncomputable section

namespace PositiveSpaceSanity

open CategoryTheory AlgebraicGeometry

namespace Scale

/-- `ℚ[x^{±1}] → ℚ[x^{±1}]`, `x^n ↦ cⁿ xⁿ`. -/
def scaleHom (c : ℚˣ) : AddMonoidAlgebra ℚ ℤ →+* AddMonoidAlgebra ℚ ℤ :=
  AddMonoidAlgebra.liftNCRingHom AddMonoidAlgebra.singleZeroRingHom
    { toFun := fun n => AddMonoidAlgebra.single n.toAdd ((c ^ n.toAdd : ℚˣ) : ℚ)
      map_one' := by
        change AddMonoidAlgebra.single (0 : ℤ) ((c ^ (0 : ℤ) : ℚˣ) : ℚ) = 1
        rw [zpow_zero, Units.val_one, AddMonoidAlgebra.one_def]
      map_mul' := fun x y => by
        change AddMonoidAlgebra.single (x.toAdd + y.toAdd)
          ((c ^ (x.toAdd + y.toAdd) : ℚˣ) : ℚ) = _
        rw [zpow_add, Units.val_mul]
        exact (AddMonoidAlgebra.single_mul_single ..).symm }
    (fun _ _ => Commute.all _ _)

theorem scaleHom_single (c : ℚˣ) (n : ℤ) (a : ℚ) :
    scaleHom c (AddMonoidAlgebra.single n a) = AddMonoidAlgebra.single n (a * (c ^ n : ℚˣ)) := by
  rw [scaleHom, AddMonoidAlgebra.liftNCRingHom_single]
  change AddMonoidAlgebra.single 0 a * AddMonoidAlgebra.single n ((c ^ n : ℚˣ) : ℚ) = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add]

theorem scaleHom_comp (c d : ℚˣ) : (scaleHom c).comp (scaleHom d) = scaleHom (c * d) := by
  refine AddMonoidAlgebra.ringHom_ext (fun b => ?_) (fun a => ?_)
  · rw [RingHom.comp_apply, scaleHom_single, scaleHom_single, scaleHom_single]
    simp only [zpow_zero, Units.val_one, mul_one]
  · rw [RingHom.comp_apply, scaleHom_single, scaleHom_single, scaleHom_single, mul_zpow,
      Units.val_mul, one_mul, one_mul, mul_comm]

theorem scaleHom_one : scaleHom 1 = RingHom.id _ := by
  refine AddMonoidAlgebra.ringHom_ext (fun b => ?_) (fun a => ?_)
  · rw [scaleHom_single, one_zpow, Units.val_one, mul_one]
    rfl
  · rw [scaleHom_single, one_zpow, Units.val_one, mul_one]
    rfl

/-- `x ↦ c x` on `ℚ(x)`. -/
def fieldScale (c : ℚˣ) : (torusScheme ℚ ℤ).functionField ≃+* (torusScheme ℚ ℤ).functionField :=
  IsFractionRing.ringEquivOfRingEquiv (A := AddMonoidAlgebra ℚ ℤ) (B := AddMonoidAlgebra ℚ ℤ)
    (RingEquiv.ofRingHom (scaleHom c) (scaleHom c⁻¹)
      (by rw [scaleHom_comp, mul_inv_cancel, scaleHom_one])
      (by rw [scaleHom_comp, inv_mul_cancel, scaleHom_one]))

theorem fieldScale_algebraMap (c : ℚˣ) (a : AddMonoidAlgebra ℚ ℤ) :
    fieldScale c (algebraMap _ _ a) = algebraMap _ _ (scaleHom c a) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ a

theorem fieldScale_fieldScale (c d : ℚˣ) (f : (torusScheme ℚ ℤ).functionField) :
    fieldScale c (fieldScale d f) = fieldScale (c * d) f := by
  have h : (fieldScale c).toRingHom.comp (fieldScale d).toRingHom =
      (fieldScale (c * d)).toRingHom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (AddMonoidAlgebra ℚ ℤ)) ?_
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      fieldScale_algebraMap]
    rw [← RingHom.comp_apply (scaleHom c), scaleHom_comp]
  exact RingHom.congr_fun h f

theorem fieldScale_one (f : (torusScheme ℚ ℤ).functionField) : fieldScale 1 f = f := by
  have h : (fieldScale 1).toRingHom = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (AddMonoidAlgebra ℚ ℤ)) ?_
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      fieldScale_algebraMap, scaleHom_one, RingHom.id_apply]
  exact RingHom.congr_fun h f

theorem single_mem (n : ℤ) {a : ℚ} (ha : 0 < a) :
    algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
      (AddMonoidAlgebra.single n a) ∈ latticeTorus.positiveRationalFunctions ℤ := by
  classical
  refine latticeTorus.map_mem_positiveRationalFunctions _ (fun v => (Shift.H1.character v).2)
    (AddMonoidAlgebra.single_ne_zero.mpr ha.ne') fun w => ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> linarith

theorem mapsTo_fieldScale (c : ℚˣ) (hc : 0 < (c : ℚ)) :
    Set.MapsTo (fieldScale c) (latticeTorus.positiveRationalFunctions ℤ)
      (latticeTorus.positiveRationalFunctions ℤ) := by
  rintro f ⟨a, b, ha, hb, ha', hb', h⟩
  let φ := (fieldScale c).toRingHom.comp (algebraMap (AddMonoidAlgebra ℚ ℤ) _)
  have hφ : ∀ v, φ (.single v 1) ∈ latticeTorus.positiveRationalFunctions ℤ := fun v => by
    simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      fieldScale_algebraMap, scaleHom_single, one_mul]
    exact single_mem v (by rw [Units.val_zpow_eq_zpow_val]; exact zpow_pos hc v)
  have hφb := latticeTorus.map_mem_positiveRationalFunctions φ hφ hb hb'
  have e : fieldScale c f * φ b = φ a := by
    simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      ← map_mul, h]
  rw [eq_div_of_mul_eq (latticeTorus.ne_zero_of_mem_positiveRationalFunctions hφb) e,
    div_eq_mul_inv]
  exact latticeTorus.mul_mem_positiveRationalFunctions
    (latticeTorus.map_mem_positiveRationalFunctions φ hφ ha ha')
    (latticeTorus.inv_mem_positiveRationalFunctions hφb)

/-- `x ↦ c x` of `𝔾_m`, `c > 0`, an isomorphism of `Pos`. -/
def scaleIso (c : ℚˣ) (hc : 0 < (c : ℚ)) : PositiveBirationalIso Shift.H1 Shift.H1 where
  pullback := fieldScale c
  mapsTo_pullback := mapsTo_fieldScale c hc
  mapsTo_pullback_symm := fun f hf => by
    have e : (fieldScale c).symm f = fieldScale c⁻¹ f := by
      rw [RingEquiv.symm_apply_eq, fieldScale_fieldScale, mul_inv_cancel, fieldScale_one]
    rw [e]
    exact mapsTo_fieldScale c⁻¹ (by rw [Units.val_inv_eq_inv_val]; exact inv_pos.mpr hc) hf

/-- The unit `2`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

theorem two_pow_pos (k : ℤ) : 0 < ((two ^ k : ℚˣ) : ℚ) := by
  rw [Units.val_zpow_eq_zpow_val]
  exact zpow_pos (by norm_num [two]) k

/-- The one-object groupoid with automorphism group `ℤ`. -/
def Zinf : Type := Unit

instance : Groupoid Zinf where
  Hom _ _ := ℤ
  id _ := (0 : ℤ)
  comp a b := (a + b : ℤ)
  id_comp a := zero_add (a : ℤ)
  comp_id a := add_zero (a : ℤ)
  assoc a b c := add_assoc (a : ℤ) b c
  inv a := (-a : ℤ)
  inv_comp a := neg_add_cancel (a : ℤ)
  comp_inv a := add_neg_cancel (a : ℤ)

instance : IsConnected Zinf :=
  IsConnected.of_induct (j₀ := ()) fun _ h0 _ _ => h0

/-- `𝔾_m` with `ℤ` acting by `x ↦ 2^k x`. -/
def scaleSpace : PositiveSpace.{0} where
  G := Zinf
  ψ :=
    { obj := fun _ => (Shift.H1 : PositiveTorus.Birational)
      map := fun {_ _} (k : ℤ) => scaleIso (two ^ k) (two_pow_pos k)
      map_id := fun _ => PositiveBirationalIso.ext (RingEquiv.ext fun f => by
        change fieldScale (two ^ (0 : ℤ)) f = f
        rw [zpow_zero, fieldScale_one])
      map_comp := fun {_ _ _} (k l : ℤ) => PositiveBirationalIso.ext (RingEquiv.ext fun f => by
        change fieldScale (two ^ (k + l)) f = fieldScale (two ^ k) (fieldScale (two ^ l) f)
        rw [fieldScale_fieldScale, zpow_add]) }

/-- The object of `Zinf`. -/
def pt : Zinf := ()

/-- `x` is universally Laurent over `ℚ` on `scaleSpace`. -/
theorem x_mem_universallyLaurent :
    algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
      (AddMonoidAlgebra.single 1 1) ∈ scaleSpace.universallyLaurent pt := by
  refine Subring.mem_iInf.mpr fun β => Subring.mem_iInf.mpr fun k => Subring.mem_comap.mpr ?_
  exact RingHom.mem_range.mpr ⟨scaleHom (two ^ (show ℤ from k)) (AddMonoidAlgebra.single 1 1),
    (fieldScale_algebraMap _ _).symm⟩

/-- No `q F`, `F ∈ L(scaleSpace)`, equals `x`. -/
theorem x_ne_rat_mul (q : ℚ) (F' : (torusScheme ℚ ℤ).functionField)
    (hF' : F' ∈ scaleSpace.universallyLaurentInt pt) :
    algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
        (AddMonoidAlgebra.single 1 1) ≠
      algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
        (AddMonoidAlgebra.single 0 q) * F' := by
  intro e
  have hinj := IsFractionRing.injective (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
  have hq : q ≠ 0 := by
    rintro rfl
    rw [AddMonoidAlgebra.single_zero, map_zero, zero_mul] at e
    exact AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero (hinj (e.trans (map_zero _).symm))
  have hc : algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
      (AddMonoidAlgebra.single 0 q) ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (AddMonoidAlgebra.single_ne_zero.mpr hq)
  have hF : F' = algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
      (AddMonoidAlgebra.single 1 q⁻¹) := by
    have e2 : algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
          (AddMonoidAlgebra.single 0 q) *
        algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
          (AddMonoidAlgebra.single 1 q⁻¹) =
        algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
          (AddMonoidAlgebra.single 1 1) := by
      rw [← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_inv_cancel₀ hq]
    exact mul_left_cancel₀ hc (e.symm.trans e2.symm)
  have hint : ∀ k : ℤ, ∃ z : ℤ, q⁻¹ * ((two ^ k : ℚˣ) : ℚ) = z := by
    intro k
    have h := Subring.mem_iInf.mp (Subring.mem_iInf.mp hF' pt) (show pt ⟶ pt from k)
    obtain ⟨p, hp⟩ := Subring.mem_comap.mp h
    let p' : AddMonoidAlgebra ℤ ℤ := p
    have hp' : algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) p') = fieldScale (two ^ k) F' := hp
    rw [hF, fieldScale_algebraMap, scaleHom_single] at hp'
    have e1 := congrArg (fun y : AddMonoidAlgebra ℚ ℤ => y.coeff 1) (hinj hp')
    simp only [AddMonoidAlgebra.coeff_mapRingHom, eq_intCast, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, zpow_one] at e1
    exact ⟨p'.coeff 1, e1.symm⟩
  set m := ⌈|q⁻¹|⌉₊
  obtain ⟨z, hz⟩ := hint (-(m : ℤ))
  have h2 : ((two ^ (-(m : ℤ)) : ℚˣ) : ℚ) = ((2 : ℚ) ^ m)⁻¹ := by
    rw [Units.val_zpow_eq_zpow_val, zpow_neg, zpow_natCast]
    rfl
  rw [h2] at hz
  have hpow : (0 : ℚ) < 2 ^ m := by positivity
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, mul_eq_zero] at hz
    rcases hz with h | h
    · exact inv_ne_zero hq h
    · exact inv_ne_zero hpow.ne' h
  have hq' : q⁻¹ = z * 2 ^ m := by
    rw [← hz, mul_assoc, inv_mul_cancel₀ hpow.ne', mul_one]
  have habs : |q⁻¹| = |(z : ℚ)| * 2 ^ m := by
    rw [hq', abs_mul, abs_of_pos hpow]
  have h1 : (1 : ℚ) ≤ |(z : ℚ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz0
  have hm : (m : ℚ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have hle : |q⁻¹| ≤ m := Nat.le_ceil _
  nlinarith

end Scale

/-- The `ℚ`-form is in general larger than `L(X) ⊗ ℚ` (every element of the image of
`L(X) ⊗ ℚ` is one `q F`, by a common denominator): on `𝔾_m` with `ℤ` acting by `x ↦ 2^k x`
(positive, with positive inverse), `x` is universally Laurent over `ℚ` (`ψ_k^* x = 2^k x`), but
`x` is no `q F` with `q ∈ ℚ` and `F ∈ L(X)`: that would need `2^k / q ∈ ℤ` for every `k ∈ ℤ`.
Catalogue: qt-con-prescheme-of-a-positive-space-and-its-ring-of-universally-la. -/
theorem exists_mem_universallyLaurent_ne_rat_mul :
    ∃ (X : PositiveSpace.{0}) (α : X.G) (F : (torusScheme ℚ (X.ψ.obj α).Λ).functionField),
      F ∈ X.universallyLaurent α ∧
      ∀ (q : ℚ) (F' : (torusScheme ℚ (X.ψ.obj α).Λ).functionField),
        F' ∈ X.universallyLaurentInt α →
          F ≠ algebraMap (AddMonoidAlgebra ℚ (X.ψ.obj α).Λ) _ (AddMonoidAlgebra.single 0 q) * F' :=
  ⟨Scale.scaleSpace, Scale.pt,
    algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
      (AddMonoidAlgebra.single 1 1),
    Scale.x_mem_universallyLaurent, Scale.x_ne_rat_mul⟩

end PositiveSpaceSanity
