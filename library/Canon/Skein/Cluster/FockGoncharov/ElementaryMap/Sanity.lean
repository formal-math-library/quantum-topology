import Canon.Skein.Cluster.FockGoncharov.ElementaryMap

noncomputable section

namespace AlgebraicGeometry.ElementaryMapSanity

open latticeTorus

/-- The character `X^v ∈ ℚ[Λ]`. -/
local notation "𝕏" v:max => AddMonoidAlgebra.single v (1 : ℚ)
/-- `g = 1 + X^m ∈ ℚ[Λ]`. -/
local notation "𝕘" m:max => (1 + AddMonoidAlgebra.single m (1 : ℚ))

/-- The lattice `ℤ²`. -/
abbrev L2 : Type := Fin 2 →₀ ℤ

/-- The function field `ℚ(x, y)` of `𝔾_m²`. -/
abbrev K2 : Type := (torusScheme ℚ L2).functionField

/-- The character `X^v` of `𝔾_m²` in `ℚ(x, y)`. -/
local notation "𝕂" v:max =>
  algebraMap (AddMonoidAlgebra ℚ L2) K2 (AddMonoidAlgebra.single v (1 : ℚ))

/-- `e₀ = (1, 0)`. -/
abbrev e0 : L2 := Finsupp.single 0 1

/-- `e₁ = (0, 1)`. -/
abbrev e1 : L2 := Finsupp.single 1 1

/-- The first coordinate `c₀ : ℤ² → ℤ`. -/
abbrev c0 : L2 →+ ℤ := Finsupp.applyAddHom 0

/-- The second coordinate `c₁ : ℤ² → ℤ`. -/
abbrev c1 : L2 →+ ℤ := Finsupp.applyAddHom 1

/-- The split torus `𝔾_m` (lattice `ℤ`). -/
abbrev gm : PositiveTorus := { Λ := ℤ }

/-- `c₁(e₀) = 0`. -/
theorem c1_e0 : c1 e0 = 0 := by
  show (Finsupp.single (0 : Fin 2) (1 : ℤ)) 1 = 0; exact Finsupp.single_eq_of_ne (by decide)

/-- `c₁(e₁) = 1`. -/
theorem c1_e1 : c1 e1 = 1 := by
  show (Finsupp.single (1 : Fin 2) (1 : ℤ)) 1 = 1; exact Finsupp.single_eq_same

/-- `c₀(e₀) = 1`. -/
theorem c0_e0 : c0 e0 = 1 := by
  show (Finsupp.single (0 : Fin 2) (1 : ℤ)) 0 = 1; exact Finsupp.single_eq_same

/-- `c₀(e₁) = 0`. -/
theorem c0_e1 : c0 e1 = 0 := by
  show (Finsupp.single (1 : Fin 2) (1 : ℤ)) 0 = 0; exact Finsupp.single_eq_of_ne (by decide)

/-- Ring maps out of `ℚ(Λ)` to a field agreeing on every `X^v` are equal (used by
`elementaryPullback_zero` and `elementaryIso_neg_trans`).
See more: fock-goncharov-cluster-ensembles, §2, unnumbered.
Catalogue: qt-con-elementary-positive-birational-isomorphism. -/
theorem ringHom_ext_single {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] {L : Type*} [Field L]
    {f g : (torusScheme ℚ Λ).functionField →+* L}
    (hfg : ∀ v : Λ, f (algebraMap _ _ (𝕏 v)) = g (algebraMap _ _ (𝕏 v))) : f = g :=
  IsFractionRing.ringHom_ext (A := AddMonoidAlgebra ℚ Λ) fun a => RingHom.congr_fun
    (AddMonoidAlgebra.ringHom_ext' (f := f.comp (algebraMap (AddMonoidAlgebra ℚ Λ) _))
      (g := g.comp (algebraMap (AddMonoidAlgebra ℚ Λ) _))
      (Subsingleton.elim _ _) (MonoidHom.ext fun v => by
        simpa only [MonoidHom.comp_apply, MonoidHom.coe_coe, RingHom.comp_apply,
          AddMonoidAlgebra.of_apply] using hfg v.toAdd)) a

/-- On `ℚ[ℤ²][(1 + x)⁻¹]` with `m = e₀`, `n = c₁`, the map sends `y ↦ y(1 + x)`.
Catalogue: qt-con-elementary-positive-birational-isomorphism. -/
theorem elementaryLocHom_rankTwo :
    elementaryLocHom c1_e0 (algebraMap _ _ (𝕏 e1)) = algebraMap _ _ (𝕏 e1 * 𝕘 e0) := by
  rw [elementaryLocHom_algebraMap_single, c1_e1, zpow_one, IsUnit.unit_spec, map_mul]

/-- Agreement: at `n = 0` the map is Mathlib's `IsLocalization.Away.lift` of the localization map
(the identity of `ℚ[Λ][(1 + X^m)⁻¹]`).
Catalogue: qt-con-elementary-positive-birational-isomorphism. -/
theorem elementaryLocHom_zero {Λ : Type} [AddCommGroup Λ] (m : Λ) :
    elementaryLocHom (n := 0) (AddMonoidHom.zero_apply m) =
      IsLocalization.Away.lift (𝕘 m) (g := algebraMap _ (Localization.Away (𝕘 m)))
        (IsLocalization.Away.algebraMap_isUnit _) := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (𝕘 m))
    (AddMonoidAlgebra.ringHom_ext' (Subsingleton.elim _ _) (MonoidHom.ext fun v => ?_))
  simp [elementaryLocHom_algebraMap_single]

/-- On `ℚ(x, y)` with `m = e₀`, `n = c₁`, the pullback sends `y ↦ y(1 + x)`.
Catalogue: qt-con-elementary-positive-birational-isomorphism. -/
theorem elementaryPullback_rankTwo : elementaryPullback c1_e0 (𝕂 e1) = 𝕂 e1 * (1 + 𝕂 e0) := by
  rw [(elementaryPullback_algebraMap _ _).1, algebraMap_elementaryLocHom, c1_e1, zpow_one, map_add,
    map_one]

/-- The inverse is the map at `−n`, `y ↦ y(1 + x)⁻¹`.
Catalogue: qt-con-elementary-positive-birational-isomorphism. -/
theorem elementaryPullback_symm_rankTwo :
    (elementaryPullback c1_e0).symm (𝕂 e1) = 𝕂 e1 * (1 + 𝕂 e0)⁻¹ := by
  rw [(elementaryPullback_algebraMap _ _).2, algebraMap_elementaryLocHom, AddMonoidHom.neg_apply,
    c1_e1, zpow_neg_one, map_add, map_one]

/-- Agreement: at `n = 0` the pullback is Mathlib's `IsFractionRing.ringEquivOfRingEquiv` of the
identity of `ℚ[Λ]` (the identity of `ℚ(Λ)`).
Catalogue: qt-con-elementary-positive-birational-isomorphism. -/
theorem elementaryPullback_zero {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] (m : Λ) :
    elementaryPullback (n := 0) (AddMonoidHom.zero_apply m) =
      IsFractionRing.ringEquivOfRingEquiv (A := AddMonoidAlgebra ℚ Λ) (B := AddMonoidAlgebra ℚ Λ)
        (K := (torusScheme ℚ Λ).functionField) (L := (torusScheme ℚ Λ).functionField)
        (RingEquiv.refl _) := by
  rw [IsFractionRing.ringEquivOfRingEquiv_refl]
  refine RingEquiv.toRingHom_injective (ringHom_ext_single fun v => ?_)
  change elementaryPullback (AddMonoidHom.zero_apply m) (algebraMap _ _ (𝕏 v)) =
    algebraMap (AddMonoidAlgebra ℚ Λ) _ (𝕏 v)
  rw [(elementaryPullback_algebraMap _ _).1, algebraMap_elementaryLocHom, AddMonoidHom.zero_apply,
    zpow_zero, mul_one]

/-- Test: on `𝔾_m²` with `m = e₀`, `n = c₁`, the iso is `x ↦ x`, `y ↦ y(1 + x)`.
Catalogue: qt-con-elementary-positive-birational-isomorphism. -/
theorem elementaryIso_rankTwo :
    ((PositiveTorus.standard 2).elementaryIso c1_e0).pullback (𝕂 e0) = 𝕂 e0 ∧
      ((PositiveTorus.standard 2).elementaryIso c1_e0).pullback (𝕂 e1) = 𝕂 e1 * (1 + 𝕂 e0) := by
  refine ⟨?_, elementaryPullback_rankTwo⟩
  change elementaryPullback c1_e0 (𝕂 e0) = 𝕂 e0
  rw [(elementaryPullback_algebraMap _ _).1, algebraMap_elementaryLocHom, c1_e0, zpow_zero,
    mul_one]

/-- Test (the roles of `m` and `n` exchanged): with `m = e₁`, `n = c₀`, `x ↦ x(1 + y)`, a positive
birational iso, unlike `x ↦ x + y`.
Catalogue: qt-con-elementary-positive-birational-isomorphism. -/
theorem elementaryIso_rankTwo_x :
    ((PositiveTorus.standard 2).elementaryIso c0_e1).pullback (𝕂 e0) = 𝕂 e0 * (1 + 𝕂 e1) := by
  change elementaryPullback c0_e1 (𝕂 e0) = _
  rw [(elementaryPullback_algebraMap _ _).1, algebraMap_elementaryLocHom, c0_e0, zpow_one, map_add,
    map_one]

/-- The iso at `−n` followed by the iso at `n` is the identity,
`ψ_n^* ∘ ψ_{−n}^* = id`.
Catalogue: qt-con-elementary-positive-birational-isomorphism. -/
theorem elementaryIso_neg_trans (H : PositiveTorus) {m : H.Λ} {n : H.Λ →+ ℤ} (h : n m = 0)
    (h' : (-n) m = 0) :
    (H.elementaryIso h').pullback.trans (H.elementaryIso h).pullback = RingEquiv.refl _ := by
  have hne : algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField (𝕘 m) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (elementaryFactor_ne_zero m)
  have hg : elementaryPullback h (algebraMap _ _ (𝕘 m)) = algebraMap _ _ (𝕘 m) := by
    rw [map_add, map_one, map_add, map_one, (elementaryPullback_algebraMap h _).1,
      algebraMap_elementaryLocHom, h, zpow_zero, mul_one]
  refine RingEquiv.toRingHom_injective (ringHom_ext_single fun v => ?_)
  change elementaryPullback h (elementaryPullback h' (algebraMap _ _ (𝕏 v))) = algebraMap _ _ (𝕏 v)
  rw [(elementaryPullback_algebraMap h' _).1, algebraMap_elementaryLocHom, map_mul, map_zpow₀, hg,
    (elementaryPullback_algebraMap h _).1, algebraMap_elementaryLocHom, mul_assoc,
    ← zpow_add₀ hne, AddMonoidHom.neg_apply, add_neg_cancel, zpow_zero, mul_one]

/-- Degenerate `m = 0` (`g = 1 + X^0 = 2`): on `𝔾_m` with `n = id`, `X ↦ 2X`.
Catalogue: qt-con-elementary-positive-birational-isomorphism. -/
theorem elementaryIso_gm_zero :
    (gm.elementaryIso (m := (0 : ℤ)) (n := AddMonoidHom.id ℤ) rfl).pullback
        (algebraMap (AddMonoidAlgebra ℚ ℤ) _ (𝕏 (1 : ℤ))) =
      algebraMap (AddMonoidAlgebra ℚ ℤ) _ (𝕏 (1 : ℤ)) * 2 := by
  change elementaryPullback (m := (0 : ℤ)) (n := AddMonoidHom.id ℤ) rfl _ = _
  rw [(elementaryPullback_algebraMap _ _).1, algebraMap_elementaryLocHom, AddMonoidHom.id_apply,
    zpow_one, map_add, map_one, ← AddMonoidAlgebra.one_def, map_one, one_add_one_eq_two]

end AlgebraicGeometry.ElementaryMapSanity
