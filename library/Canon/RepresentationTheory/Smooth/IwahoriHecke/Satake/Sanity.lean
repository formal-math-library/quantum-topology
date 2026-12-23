import Canon.RepresentationTheory.Smooth.IwahoriHecke.Satake
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open HopfAlgebra AlgebraicGeometry WithConv
open scoped Classical

namespace IwahoriHeckeSatakeSanity

section Helpers

variable {G : Type*} [Group G]

/-- `g` as an element of the submonoid `⊤`. -/
def top (g : G) : (⊤ : Submonoid G) := ⟨g, Submonoid.mem_top g⟩

@[simp] theorem top_coe (g : G) : ((top g : (⊤ : Submonoid G)) : G) = g := rfl

/-- Double cosets of a finite group form a finite type (helper instance). -/
instance instFiniteHeckeCoset [Finite G] (Δ : Submonoid G) (Γ : Subgroup G) :
    Finite (HeckeCoset Δ Γ Γ) :=
  Quotient.finite _

theorem heckeCoset_mk_eq_iff {Δ : Submonoid G} {Γ : Subgroup G} (x y : Δ) :
    HeckeCoset.mk Γ Γ x = HeckeCoset.mk Γ Γ y ↔ ∃ a ∈ Γ, ∃ b ∈ Γ, (y : G) = a * x * b := by
  unfold HeckeCoset.mk
  exact Quotient.eq.trans DoubleCoset.rel_iff

theorem mk_bot_iff {Δ : Submonoid G} (x y : Δ) :
    HeckeCoset.mk (⊥ : Subgroup G) ⊥ x = HeckeCoset.mk ⊥ ⊥ y ↔ (x : G) = y := by
  rw [heckeCoset_mk_eq_iff]
  constructor
  · rintro ⟨a, ha, b, hb, e⟩
    rw [Subgroup.mem_bot] at ha hb
    rw [e, ha, hb, one_mul, mul_one]
  · intro e
    exact ⟨1, one_mem _, 1, one_mem _, by rw [e, one_mul, mul_one]⟩

theorem mk_top_eq_one_iff (Γ : Subgroup G) (g : G) :
    HeckeCoset.mk Γ Γ (top g) = HeckeCoset.mk Γ Γ (top 1) ↔ g ∈ Γ := by
  rw [heckeCoset_mk_eq_iff]
  constructor
  · rintro ⟨a, ha, b, hb, e⟩
    have : g = a⁻¹ * b⁻¹ := by
      calc g = a⁻¹ * (a * g * b) * b⁻¹ := by group
        _ = a⁻¹ * b⁻¹ := by rw [top_coe, top_coe] at e; rw [← e]; group
    rw [this]
    exact mul_mem (inv_mem ha) (inv_mem hb)
  · intro h
    exact ⟨g⁻¹, inv_mem h, 1, one_mem _, by simp only [top_coe, inv_mul_cancel, mul_one]⟩

theorem toFun_single_top {Γ : Subgroup G} (D : HeckeCoset (⊤ : Submonoid G) Γ Γ) (g : G) :
    HeckeCosetModule.toFun (HeckeCosetModule.of (Finsupp.single D (1 : ℤ))) g =
      if HeckeCoset.mk Γ Γ (top g) = D then 1 else 0 := by
  rw [HeckeCosetModule.toFun, dif_pos (Submonoid.mem_top g), HeckeCosetModule.of_apply,
    Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

theorem out_mk_bot (a : G) : (QuotientGroup.mk a : G ⧸ (⊥ : Subgroup G)).out = a := by
  have h := QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk a : G ⧸ (⊥ : Subgroup G)))
  rw [Subgroup.mem_bot, inv_mul_eq_one] at h
  exact h

end Helpers

section HeckeRingMul

variable {G : Type*} [Group G]

/-- Test (for `Γ = 1` the Hecke ring is the group ring): in the Hecke ring of the trivial
subgroup of a finite group, `[a] * [b] = [ab]`. Fails for the opposite convolution order, which
gives `[ba]`.
Catalogue: nt-def-hecke-algebra-4. -/
theorem mul_single_bot [Finite G] (a b : G) :
    HeckeRing.mul (HeckeCosetModule.of (Finsupp.single (HeckeCoset.mk ⊥ ⊥ (top a)) (1 : ℤ)))
        (HeckeCosetModule.of (Finsupp.single (HeckeCoset.mk ⊥ ⊥ (top b)) 1)) =
      HeckeCosetModule.of (Finsupp.single (HeckeCoset.mk (⊥ : Subgroup G) ⊥ (top (a * b))) 1) := by
  ext D
  unfold HeckeRing.mul
  dsimp only
  rw [dif_pos (Set.toFinite _)]
  simp only [HeckeCosetModule.of_apply, Finsupp.ofSupportFinite_coe,
    Subgroup.sphericalConvolution, toFun_single_top, mk_bot_iff, top_coe]
  set ξ := Quotient.out (s := HeckeCoset.setoid (⊤ : Submonoid G) ⊥ ⊥) D with hξ
  have hD : HeckeCoset.mk ⊥ ⊥ ξ = D := Quotient.out_eq D
  rw [finsum_eq_single _ (QuotientGroup.mk a : G ⧸ (⊥ : Subgroup G)) ?_]
  · rw [out_mk_bot, if_pos rfl, one_mul, Finsupp.single_apply]
    refine if_congr ?_ rfl rfl
    rw [← hD, mk_bot_iff, top_coe, inv_mul_eq_iff_eq_mul, eq_comm]
  · intro y hy
    rw [if_neg, zero_mul]
    intro h
    apply hy
    rw [← h, QuotientGroup.out_eq']

/-- Normalisation `vol(Γ) = 1`: `1_Γ * 1_Γ = 1_Γ` in the Hecke ring of any subgroup `Γ` of a
finite group. Fails for the convolution summed over `G` rather than `G/Γ` (which gives
`|Γ| · 1_Γ`).
Catalogue: nt-def-hecke-algebra-4. -/
theorem mul_single_one_one [Finite G] (Γ : Subgroup G) :
    HeckeRing.mul (HeckeCosetModule.of (Finsupp.single (HeckeCoset.mk Γ Γ (top 1)) (1 : ℤ)))
        (HeckeCosetModule.of (Finsupp.single (HeckeCoset.mk Γ Γ (top 1)) 1)) =
      HeckeCosetModule.of (Finsupp.single (HeckeCoset.mk Γ Γ (top (1 : G))) 1) := by
  ext D
  unfold HeckeRing.mul
  dsimp only
  rw [dif_pos (Set.toFinite _)]
  simp only [HeckeCosetModule.of_apply, Finsupp.ofSupportFinite_coe,
    Subgroup.sphericalConvolution, toFun_single_top, mk_top_eq_one_iff]
  set ξ := Quotient.out (s := HeckeCoset.setoid (⊤ : Submonoid G) Γ Γ) D with hξ
  have hD : HeckeCoset.mk Γ Γ ξ = D := Quotient.out_eq D
  have h1 : (QuotientGroup.mk (1 : G) : G ⧸ Γ).out ∈ Γ := by
    simpa only [mul_one, inv_mem_iff] using
      QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk (1 : G) : G ⧸ Γ))
  rw [finsum_eq_single _ (QuotientGroup.mk 1 : G ⧸ Γ) ?_]
  · rw [if_pos h1, one_mul, Finsupp.single_apply]
    refine if_congr ?_ rfl rfl
    rw [Subgroup.mul_mem_cancel_left _ (inv_mem h1), ← hD, eq_comm]
    exact (mk_top_eq_one_iff Γ (ξ : G)).symm
  · intro y hy
    rw [if_neg, zero_mul]
    intro h
    apply hy
    rw [← QuotientGroup.out_eq' y]
    exact QuotientGroup.eq.mpr (by simpa only [mul_one, inv_mem_iff] using inv_mem h)

end HeckeRingMul

/-- `𝔾_m = Spec ℤ[T, T⁻¹]`. -/
abbrev Gm := LaurentPolynomial ℤ

/-- The value `g(T)` of a point `g ∈ 𝔾_m(R)`. -/
def ev {R : Type*} [CommRing R] {_ : Algebra ℤ R} (g : Points ℤ Gm R) : R :=
  (g : WithConv (Gm →ₐ[ℤ] R)).ofConv (LaurentPolynomial.T 1)

theorem ev_injective {R : Type*} [CommRing R] {_ : Algebra ℤ R} :
    Function.Injective (fun g : Points ℤ Gm R => ev g) := fun _ _ h =>
  Units.ext (WithConv.ofConv_injective
    (AddMonoidAlgebra.algHom_ext' (MonoidHom.ext_mint h) (Subsingleton.elim _ _)))

theorem ev_pointsMap {R S : Type*} [CommRing R] {_ : Algebra ℤ R} [CommRing S] {_ : Algebra ℤ S}
    (φ : R →ₐ[ℤ] S) (g : Points ℤ Gm R) : ev (pointsMap ℤ Gm φ g) = φ (ev g) :=
  rfl

theorem ev_comap_counit {R : Type*} [CommRing R] {_ : Algebra ℤ R} (h : Points ℤ ℤ R) :
    ev (Points.comap ℤ (Bialgebra.counitBialgHom ℤ Gm) R h) = 1 := by
  show (h : WithConv (ℤ →ₐ[ℤ] R)).ofConv (Bialgebra.counitBialgHom ℤ Gm (LaurentPolynomial.T 1)) = 1
  rw [show Bialgebra.counitBialgHom ℤ Gm (LaurentPolynomial.T 1) = 1 from
    LaurentPolynomial.counit_T 1, map_one]

/-- The point `T ↦ u` of `𝔾_m(R)`. -/
def pt {R : Type*} [CommRing R] {_ : Algebra ℤ R} (u : Rˣ) : Points ℤ Gm R :=
  Points.ofAlgHom ℤ Gm (AddMonoidAlgebra.lift ℤ R ℤ
    { toFun := fun n => ((u ^ n.toAdd : Rˣ) : R)
      map_one' := by simp only [toAdd_one, zpow_ofNat, pow_zero, Units.val_one]
      map_mul' := fun a b => by simp only [toAdd_mul, zpow_add, Units.val_mul] })

theorem ev_pt {R : Type*} [CommRing R] {inst : Algebra ℤ R} (u : Rˣ) :
    @ev R _ inst (@pt R _ inst u) = u := by
  change AddMonoidAlgebra.lift ℤ R ℤ _ (LaurentPolynomial.T 1) = _
  rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single, Algebra.smul_def, map_one, one_mul]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zpow_ofNat, pow_one]

theorem pt_neg_one_not_mem_standardIwahori :
    pt (-1 : ℚˣ) ∉ standardIwahoriSubgroup ℤ Gm ℚ (Ideal.span {3})
      (Bialgebra.counitBialgHom ℤ Gm) := by
  rintro ⟨g, ⟨h, hh⟩, hgq⟩
  have e1 := congrArg ev hgq
  rw [ev_pointsMap, ev_pt, Algebra.ofId_apply, eq_intCast, Units.val_neg, Units.val_one] at e1
  have e1' : ev g = -1 := by exact_mod_cast e1
  have e2 := congrArg ev hh
  rw [ev_pointsMap, e1', ev_comap_counit, Ideal.Quotient.mkₐ_eq_mk,
    ← map_one (Ideal.Quotient.mk (Ideal.span {(3 : ℤ)})), Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at e2
  omega

theorem pt_neg_one_mem_standardIwahori_id (𝔭 : Ideal ℤ) :
    pt (-1 : ℚˣ) ∈ standardIwahoriSubgroup ℤ Gm ℚ 𝔭 (BialgHom.id ℤ Gm) := by
  have hr : (Points.comap ℤ (BialgHom.id ℤ Gm) (ℤ ⧸ 𝔭)).range = ⊤ :=
    MonoidHom.range_eq_top.2 fun g =>
      ⟨g, Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))⟩
  rw [standardIwahoriSubgroup, hr, Subgroup.comap_top]
  refine ⟨pt (-1 : ℤˣ), trivial, ev_injective ?_⟩
  change ev (pointsMap ℤ Gm _ _) = ev (pt _)
  simp only [ev_pointsMap, ev_pt, eq_intCast, Units.val_neg, Units.val_one]
  norm_num

/-- The congruence condition of the Iwahori subgroup is seen by the Iwahori–Hecke algebra: for
`𝔾_m` over `ℤ ⊆ ℚ`, `B = 1` and `𝔭 = (3)`, the basis elements `1_I` and `1_{(-1)I}` differ, since
`-1 ≢ 1 (mod 3)`. In the spherical Hecke algebra (`I` replaced by `G(ℤ) = {±1}`) they coincide.
Catalogue: nt-def-iwahori-hecke-algebra. -/
theorem iwahoriHecke_gm_neg_one_ne :
    (HeckeCosetModule.of (Finsupp.single (HeckeCoset.mk _ _ (top (pt (-1 : ℚˣ)))) (1 : ℤ)) :
        IwahoriHeckeAlgebra ℤ Gm ℚ (Ideal.span {3}) (Bialgebra.counitBialgHom ℤ Gm) ℤ) ≠
      HeckeCosetModule.of (Finsupp.single (HeckeCoset.mk _ _ (top (1 : Points ℤ Gm ℚ))) 1) := by
  intro h
  have h1 := Finsupp.single_left_injective one_ne_zero (HeckeCosetModule.of.injective h)
  obtain ⟨a, ha, b, hb, e⟩ := (heckeCoset_mk_eq_iff _ _).mp h1
  rw [top_coe, top_coe] at e
  apply pt_neg_one_not_mem_standardIwahori
  have hpt : pt (-1 : ℚˣ) = a⁻¹ * b⁻¹ := by
    calc pt (-1 : ℚˣ) = a⁻¹ * (a * pt (-1 : ℚˣ) * b) * b⁻¹ := by group
      _ = a⁻¹ * b⁻¹ := by rw [← e]; group
  rw [hpt]
  exact mul_mem (inv_mem ha) (inv_mem hb)

/-- Degenerate case `B = G`: the Iwahori subgroup is `G(𝒪)` and the Iwahori–Hecke algebra is the
spherical one; for `𝔾_m` over `ℤ ⊆ ℚ`, `1_{(-1)I} = 1_I` since `-1 ∈ G(ℤ)`.
Catalogue: nt-def-iwahori-hecke-algebra. -/
theorem iwahoriHecke_gm_id_neg_one_eq (𝔭 : Ideal ℤ) :
    (HeckeCosetModule.of (Finsupp.single (HeckeCoset.mk _ _ (top (pt (-1 : ℚˣ)))) (1 : ℤ)) :
        IwahoriHeckeAlgebra ℤ Gm ℚ 𝔭 (BialgHom.id ℤ Gm) ℤ) =
      HeckeCosetModule.of (Finsupp.single (HeckeCoset.mk _ _ (top (1 : Points ℤ Gm ℚ))) 1) := by
  congr 2
  refine (heckeCoset_mk_eq_iff _ _).mpr ⟨(pt (-1 : ℚˣ))⁻¹,
    inv_mem (pt_neg_one_mem_standardIwahori_id 𝔭), 1, one_mem _, ?_⟩
  simp only [top_coe, inv_mul_cancel, mul_one]

end IwahoriHeckeSatakeSanity
