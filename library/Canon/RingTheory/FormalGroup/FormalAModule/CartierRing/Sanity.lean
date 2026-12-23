import Canon.RingTheory.FormalGroup.FormalAModule.CartierRing
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section

open IsLocalRing MvPowerSeries InfiniteDimFormalAModule

universe u u' v w

namespace CartierRingSanity

section Cart

variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [Finite (ResidueField A)]
  {K : Type u'} [Field K] [Algebra A K] [IsFractionRing A K] {B : Type v} [CommRing B] [Algebra A B]

/-- Degenerate case: over the zero ring `Cart_A(B)` has at most one element (every curve is `0`).
Catalogue: ht-def-the-ring-cart-a-b-for-formal-a-modules. -/
theorem cartierRing_subsingleton [Subsingleton B] :
    Subsingleton (FormalAModuleCat.CartierRing.{u, u', v, w} A K B) :=
  ⟨fun _ _ ↦ FormalAModuleCat.CartierRing.ext (funext fun _ ↦ funext fun _ ↦ Subtype.ext
    (Curve.ext (funext fun _ ↦ PowerSeries.ext fun _ ↦ Subsingleton.elim _ _)))⟩

/-- Substituting into the zero series gives `0`. -/
theorem subst_zero_series {σ τ R : Type*} [CommRing R] {a : σ → MvPowerSeries τ R}
    (ha : HasSubst a) : (0 : MvPowerSeries σ R).subst a = 0 := by
  rw [← substAlgHom_apply ha, map_zero]

/-- The zero homomorphism `α(X) = 0 : F → G` of formal `A`-modules over `B`. -/
def zeroHom {I J : Type w} (M : InfiniteDimFormalAModule A B I)
    (N : InfiniteDimFormalAModule A B J) : Hom M N where
  toFun _ := 0
  constantCoeff_toFun _ := map_zero _
  hasSubst := HasSubst.zero
  map_add := by
    have hX (k : Fin 2) : HasSubst fun i : I ↦ (X (k, i) : MvPowerSeries (Fin 2 × I) B) :=
      ⟨fun _ ↦ by simp only [constantCoeff_X, IsNilpotent.zero],
        fun d ↦ (HasSubst.X.coeff_zero d).preimage (Prod.mk_right_injective k).injOn⟩
    show (fun _ : J ↦ (0 : MvPowerSeries I B).subst M.law) = subst₂ N.law
      (fun _ ↦ (0 : MvPowerSeries I B).subst fun i ↦ (X (0, i) : MvPowerSeries (Fin 2 × I) B))
      fun _ ↦ (0 : MvPowerSeries I B).subst fun i ↦ (X (1, i) : MvPowerSeries (Fin 2 × I) B)
    simp only [subst_zero_series M.hasSubst_law, subst_zero_series (hX 0),
      subst_zero_series (hX 1)]
    funext j
    have h0 : (fun p : Fin 2 × J ↦ ![(fun _ ↦ 0 : J → MvPowerSeries (Fin 2 × I) B),
        fun _ ↦ 0] p.1 p.2) = 0 := funext fun ⟨k, _⟩ ↦ by fin_cases k <;> rfl
    show 0 = (N.law j).subst _
    rw [h0, subst_zero_of_constantCoeff_zero]
    rw [← coeff_zero_eq_constantCoeff_apply, N.coeff_law j 0 (by rw [map_zero]; exact two_pos),
      map_add, coeff_zero_X, coeff_zero_X, add_zero]
  map_smul a := by
    funext j
    show (0 : MvPowerSeries I B).subst (M.smul a) = (N.smul a j).subst (0 : J → MvPowerSeries I B)
    rw [subst_zero_series (M.hasSubst_smul a),
      subst_zero_of_constantCoeff_zero (N.constantCoeff_smul a j)]

/-- Characterisation (from naturality along the zero homomorphism): every operator of
`𝒞_q(-; B)` fixes the zero curve.
Catalogue: ht-def-the-ring-cart-a-b-for-formal-a-modules. -/
theorem app_zero (Q : FormalAModuleCat.CartierRing.{u, u', v, w} A K B)
    (M : FormalAModuleCat.{w} A B) : (Q.app M 0).1 = 0 := by
  have hmap (δ : M.toModule.Curve B) : (zeroHom M.toModule M.toModule).mapCurve δ = 0 :=
    Curve.ext (funext fun _ ↦ by
      show (map (algebraMap B B) (0 : MvPowerSeries M.Idx B)).subst δ.toFun = 0
      rw [map_zero, subst_zero_series δ.hasSubst])
  have h : (zeroHom M.toModule M.toModule).mapCurve
      (0 : M.toModule.qTypicalCurves K B (Nat.card (ResidueField A))).1 ∈
        M.toModule.qTypicalCurves K B (Nat.card (ResidueField A)) := by
    rw [hmap]; exact zero_mem _
  have e : (⟨_, h⟩ : M.toModule.qTypicalCurves K B (Nat.card (ResidueField A))) = 0 :=
    Subtype.ext (hmap _)
  have key := Q.naturality (zeroHom M.toModule M.toModule) 0 h
  rwa [e, hmap] at key

/-- Agreement with the `A`-module structure of `𝒞_q(F; B)`: `[1] = 1` in `Cart_A(B)`.
Catalogue: ht-con-recovering-the-a-module-structure-on-q-f-b-from-the-embeddin. -/
theorem scalar_one : FormalAModuleCat.CartierRing.scalar (K := K) (B := B) (1 : A) = 1 :=
  FormalAModuleCat.CartierRing.ext (funext fun _ ↦ funext fun γ ↦ one_smul A γ)

/-- Agreement with the `A`-module structure of `𝒞_q(F; B)`: `[0] = 0` in `Cart_A(B)`.
Catalogue: ht-con-recovering-the-a-module-structure-on-q-f-b-from-the-embeddin. -/
theorem scalar_zero : FormalAModuleCat.CartierRing.scalar (K := K) (B := B) (0 : A) = 0 :=
  FormalAModuleCat.CartierRing.ext (funext fun _ ↦ funext fun γ ↦ zero_smul A γ)

/-- Characterisation: `a ↦ [a]` is multiplicative, `[ab] = [a][b]`.
Catalogue: ht-con-recovering-the-a-module-structure-on-q-f-b-from-the-embeddin. -/
theorem scalar_mul (a b : A) : FormalAModuleCat.CartierRing.scalar (K := K) (B := B) (a * b) =
    FormalAModuleCat.CartierRing.scalar a * FormalAModuleCat.CartierRing.scalar b :=
  FormalAModuleCat.CartierRing.ext (funext fun _ ↦ funext fun γ ↦ mul_smul a b γ)

end Cart

section Witt

variable {A : Type u} [CommRing A] {π : A} {q : ℕ} (W : RamifiedWittVectorFunctor.{u, v} A π q)

/-- Test: every ghost component of `ρ(a)` is `a`, `w^A_n(ρ(a)) = a` (not `a^{qⁿ}`).
Catalogue: ht-con-recovering-the-a-module-structure-on-q-f-b-from-the-embeddin. -/
theorem ghost_scalarCoord (B : CommAlgCat.{v} A) (a : A) (n : ℕ) :
    MvPolynomial.aeval (W.scalarCoord B a) (RamifiedWittVector.ghostPolynomial π q n) =
      algebraMap A B a := by
  rw [RamifiedWittVectorFunctor.scalarCoord, ← W.ghost_apply, AlgHom.commutes]

/-- Characterisation: `ρ(a)` is natural in `B`, `φ(ρₙ(a)) = ρₙ(a)` along `φ : B → C`.
Catalogue: ht-con-recovering-the-a-module-structure-on-q-f-b-from-the-embeddin. -/
theorem scalarCoord_map {B C : CommAlgCat.{v} A} (φ : B ⟶ C) (a : A) :
    W.scalarCoord C a = φ.hom ∘ W.scalarCoord B a := by
  rw [RamifiedWittVectorFunctor.scalarCoord, RamifiedWittVectorFunctor.scalarCoord,
    ← W.coord_map φ, (W.toFunctor.map φ).hom.commutes]

end Witt

section Height

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)] (K : Type u') [Field K] [Algebra A K] [IsFractionRing A K]
  {k' : Type v} [Field k'] [PerfectField k'] [Algebra A k'] [Algebra (ResidueField A) k']
  [IsScalarTower A (ResidueField A) k'] {π : A} (hπ : Irreducible π)

/-- Degenerate case: a zero-dimensional formal `A`-module has `A`-height `0`.
Catalogue: ht-def-height-of-a-formal-group-a-height. -/
theorem aHeight_of_dim_zero (F : MvFormalAModule A k' 0) : F.aHeight K hπ = 0 :=
  nonpos_iff_eq_zero.1 (sInf_le ⟨0, ⟨Fin.elim0, fun _ ↦ ⟨Fin.elim0, 0,
    Curve.ext (funext fun i ↦ Fin.elim0 i)⟩, fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩, Nat.cast_zero⟩)

/-- Characterisation: if `[π]𝒞_q(F; k') = 𝒞_q(F; k')` the `A`-height is `0`.
Catalogue: ht-def-height-of-a-formal-group-a-height. -/
theorem aHeight_eq_zero_of_forall_eq_smul {m : ℕ} (F : MvFormalAModule A k' m)
    (hF : ∀ x ∈ F.toInfiniteDimFormalAModule.qTypicalCurves K k' (Nat.card (ResidueField A)),
      ∃ y ∈ F.toInfiniteDimFormalAModule.qTypicalCurves K k' (Nat.card (ResidueField A)),
        x = π • y) : F.aHeight K hπ = 0 := by
  refine nonpos_iff_eq_zero.1 (sInf_le ⟨0, ⟨Fin.elim0, fun x ↦ ?_,
    fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩, Nat.cast_zero⟩)
  obtain ⟨y, hy, e⟩ := hF x.1 x.2
  exact ⟨Fin.elim0, ⟨y, hy⟩, by rw [Fin.sum_univ_zero, sub_zero]; exact e⟩

/-- Non-instance: a q-typical curve outside `[π]𝒞_q(F; k')` forces `A`-height at least `1`.
Catalogue: ht-def-height-of-a-formal-group-a-height. -/
theorem one_le_aHeight {m : ℕ} (F : MvFormalAModule A k' m)
    (γ : F.toInfiniteDimFormalAModule.Curve k')
    (hγ : γ ∈ F.toInfiniteDimFormalAModule.qTypicalCurves K k' (Nat.card (ResidueField A)))
    (hγπ : ∀ y ∈ F.toInfiniteDimFormalAModule.qTypicalCurves K k' (Nat.card (ResidueField A)),
      γ ≠ π • y) : 1 ≤ F.aHeight K hπ := by
  refine le_sInf ?_
  rintro _ ⟨n, ⟨e, hs, -⟩, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨b, y, hy⟩ := hs ⟨γ, hγ⟩
    rw [Fin.sum_univ_zero, sub_zero] at hy
    exact absurd hy (hγπ y.1 y.2)
  · exact_mod_cast hn

end Height

section Dieudonne

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)] {π : A} {q : ℕ} (W : RamifiedWittVectorFunctor.{u, v} A π q)
  (k' : Type v) [Field k'] [PerfectField k'] [Algebra A k'] [Algebra (ResidueField A) k']
  [IsScalarTower A (ResidueField A) k'] (hπ : Irreducible π) (hq : q = Nat.card (ResidueField A))
  (hσ : Function.Bijective (W.frobenius.app (CommAlgCat.of A k')).hom)

/-- `V_q⁻¹ = T⁻¹`, the Hahn series `single (-1) Γ_π`, in `D'_A(k')`. -/
def vInv : W.LocalizedDieudonneAlgebra k' hπ hq hσ :=
  ⟨HahnSeries.single (-1)
    ((RingEquiv.ofBijective _ hσ : RingAut (W.toFunctor.obj (CommAlgCat.of A k'))) :
      W.toFunctor.obj (CommAlgCat.of A k') →+ W.toFunctor.obj (CommAlgCat.of A k')).toIntLinearMap,
    fun n ↦ ⟨if n = -1 then 1 else 0, fun y ↦ by
      rcases eq_or_ne n (-1) with rfl | hn
      · rw [HahnSeries.coeff_single_same]
        simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_coe,
          RingEquiv.coe_ofBijective, Int.reduceNeg, neg_neg, zpow_ofNat, pow_one, ↓reduceIte,
          one_mul]
      · rw [HahnSeries.coeff_single_of_ne hn]
        simp only [LinearMap.zero_apply, zpow_neg, Int.reduceNeg, hn, ↓reduceIte, zero_mul,
          map_zero]⟩⟩

/-- `V_q V_q⁻¹ = 1`. -/
theorem V_mul_vInv :
    (TwistedLaurentSeries.T : W.LocalizedDieudonneAlgebra k' hπ hq hσ) * vInv W k' hπ hq hσ = 1 :=
  Subtype.ext <| by
    change HahnSeries.single 1 _ * HahnSeries.single (-1) _ = HahnSeries.single 0 1
    rw [HahnSeries.single_mul_single, add_neg_cancel]
    exact congrArg _ (LinearMap.ext fun w ↦ (RingEquiv.ofBijective _ hσ).symm_apply_apply w)

/-- `V_q⁻¹ V_q = 1`. -/
theorem vInv_mul_V :
    vInv W k' hπ hq hσ * (TwistedLaurentSeries.T : W.LocalizedDieudonneAlgebra k' hπ hq hσ) = 1 :=
  Subtype.ext <| by
    change HahnSeries.single (-1) _ * HahnSeries.single 1 _ = HahnSeries.single 0 1
    rw [HahnSeries.single_mul_single, neg_add_cancel]
    exact congrArg _ (LinearMap.ext fun w ↦ (RingEquiv.ofBijective _ hσ).apply_symm_apply w)

/-- Characterisation: the calculation rule `x V_q = V_q Γ_π(x)` of `D'_A(k')`.
Catalogue: ht-def-localized-dieudonn-algebra-d-a-k. -/
theorem C_mul_V (x : W.toFunctor.obj (CommAlgCat.of A k')) :
    @Eq (W.LocalizedDieudonneAlgebra k' hπ hq hσ)
      (TwistedLaurentSeries.C x * TwistedLaurentSeries.T)
      (TwistedLaurentSeries.T * TwistedLaurentSeries.C ((W.frobenius.app _).hom x)) :=
  Subtype.ext <| by
    change HahnSeries.single 0 _ * HahnSeries.single 1 _ =
      HahnSeries.single 1 _ * HahnSeries.single 0 _
    rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, zero_add, add_zero]
    refine congrArg _ (LinearMap.ext fun w ↦ ?_)
    show x * (RingEquiv.ofBijective _ hσ).symm w =
      (RingEquiv.ofBijective _ hσ).symm ((RingEquiv.ofBijective _ hσ) x * w)
    rw [map_mul, RingEquiv.symm_apply_apply]

/-- Characterisation: `V_q` is invertible in `D'_A(k')` (the localization at `V_q`).
Catalogue: ht-def-localized-dieudonn-algebra-d-a-k. -/
theorem isUnit_V : @IsUnit (W.LocalizedDieudonneAlgebra k' hπ hq hσ) _ TwistedLaurentSeries.T :=
  ⟨⟨_, _, V_mul_vInv W k' hπ hq hσ, vInv_mul_V W k' hπ hq hσ⟩, rfl⟩

/-- Instance: `V_q ∈ D_A(k')`.
Catalogue: ht-def-dieudonn-algebra-dieudonn-ring. -/
theorem V_mem_dieudonneAlgebra : TwistedLaurentSeries.T ∈ W.dieudonneAlgebra k' hπ hq hσ := by
  intro n
  rcases eq_or_ne n 1 with rfl | hn
  · rw [show (-1 : ℤ).toNat = 0 from rfl, pow_zero]
    exact one_dvd _
  · simp only [TwistedLaurentSeries.coeff, TwistedLaurentSeries.T, HahnSeries.coeff_single_of_ne hn,
      LinearMap.zero_apply, map_zero, dvd_zero]

/-- Instance: `W^A_{q,∞}(k') ⊆ D_A(k')`.
Catalogue: ht-def-dieudonn-algebra-dieudonn-ring. -/
theorem C_mem_dieudonneAlgebra (x : W.toFunctor.obj (CommAlgCat.of A k')) :
    TwistedLaurentSeries.C x ∈ W.dieudonneAlgebra k' hπ hq hσ := by
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [neg_zero, Int.toNat_zero, pow_zero]
    exact one_dvd _
  · simp only [TwistedLaurentSeries.coeff, TwistedLaurentSeries.C, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, HahnSeries.coeff_single_of_ne hn, LinearMap.zero_apply,
      map_zero, dvd_zero]

/-- `f_q = V_q⁻¹π` is the Hahn series `single (-1) (Γ_π⁻¹ ∘ (π * ·))`. -/
theorem f_coe :
    ((vInv W k' hπ hq hσ * TwistedLaurentSeries.C (algebraMap A _ π) :
      W.LocalizedDieudonneAlgebra k' hπ hq hσ) : HahnSeries ℤ _) = HahnSeries.single (-1)
        (((RingEquiv.ofBijective _ hσ : RingAut (W.toFunctor.obj (CommAlgCat.of A k'))) :
          W.toFunctor.obj (CommAlgCat.of A k') →+ W.toFunctor.obj (CommAlgCat.of A k')
          ).toIntLinearMap * LinearMap.mulLeft ℤ (algebraMap A _ π)) := by
  change HahnSeries.single (-1) _ * HahnSeries.single 0 _ = _
  rw [HahnSeries.single_mul_single, add_zero]

/-- Instance: `f_q = V_q⁻¹π ∈ D_A(k')`.
Catalogue: ht-def-dieudonn-algebra-dieudonn-ring. -/
theorem f_mem_dieudonneAlgebra :
    vInv W k' hπ hq hσ * TwistedLaurentSeries.C (algebraMap A _ π) ∈
      W.dieudonneAlgebra k' hπ hq hσ := by
  intro n
  rcases eq_or_ne n (-1) with rfl | hn'
  · have hΦ : (RingEquiv.ofBijective _ hσ).symm
        (algebraMap A (W.toFunctor.obj (CommAlgCat.of A k')) π) = algebraMap A _ π := by
      rw [RingEquiv.symm_apply_eq, RingEquiv.ofBijective_apply, AlgHom.commutes]
    rw [TwistedLaurentSeries.coeff, f_coe, HahnSeries.coeff_single_same]
    simp only [Int.reduceNeg, neg_neg, Int.toNat_one, pow_one, zpow_neg, zpow_ofNat,
      Module.End.mul_apply, LinearMap.mulLeft_apply, mul_one, AddMonoidHom.coe_toIntLinearMap,
      AddMonoidHom.coe_coe, RingEquiv.coe_ofBijective, AlgHom.commutes, RingAut.inv_apply, hΦ,
      dvd_refl]
  · rw [TwistedLaurentSeries.coeff, f_coe, HahnSeries.coeff_single_of_ne hn',
      LinearMap.zero_apply, map_zero]
    exact dvd_zero _

/-- Non-instance: `V_q⁻¹ ∉ D_A(k')`: its `V_q⁻¹`-coefficient `1` is not divisible by `π`, which is
not a unit of `W^A_{q,∞}(k')` (`w₀(π) = π · 1 = 0` in `k'`, `π` being a uniformizer).
Catalogue: ht-def-dieudonn-algebra-dieudonn-ring. -/
theorem vInv_not_mem_dieudonneAlgebra : vInv W k' hπ hq hσ ∉ W.dieudonneAlgebra k' hπ hq hσ := by
  intro h
  have h1 : TwistedLaurentSeries.coeff (vInv W k' hπ hq hσ) (-1) = 1 := by
    change (RingEquiv.ofBijective _ hσ ^ (-1 : ℤ)) ((HahnSeries.single (-1) _ :
      HahnSeries ℤ (Module.End ℤ _)).coeff (-1) 1) = 1
    rw [HahnSeries.coeff_single_same]
    simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, pow_one, AddMonoidHom.coe_toIntLinearMap,
      AddMonoidHom.coe_coe, map_one]
  have hdvd := h (-1)
  rw [h1, show (-(-1 : ℤ)).toNat = 1 from rfl, pow_one] at hdvd
  have hu := isUnit_of_dvd_one hdvd
  have h0 : algebraMap A k' π = 0 := by
    rw [IsScalarTower.algebraMap_apply A (ResidueField A) k', ResidueField.algebraMap_eq,
      (residue_eq_zero_iff π).2 ((mem_maximalIdeal π).2 hπ.not_isUnit), map_zero]
  apply not_isUnit_zero (M₀ := k')
  rw [← h0]
  simpa only [AlgHom.commutes] using hu.map (W.ghost 0 (CommAlgCat.of A k'))

/-- Characterisation: the rules `f_q V_q = π = V_q f_q` of `D_A(k')`.
Catalogue: ht-def-dieudonn-algebra-dieudonn-ring. -/
theorem f_mul_V_eq_V_mul_f :
    vInv W k' hπ hq hσ * TwistedLaurentSeries.C (algebraMap A _ π) * TwistedLaurentSeries.T =
      TwistedLaurentSeries.C (algebraMap A _ π) ∧
    TwistedLaurentSeries.T * (vInv W k' hπ hq hσ * TwistedLaurentSeries.C (algebraMap A _ π)) =
      TwistedLaurentSeries.C (algebraMap A _ π) := by
  refine ⟨?_, by rw [← mul_assoc, V_mul_vInv, one_mul]⟩
  rw [mul_assoc, C_mul_V, (W.frobenius.app _).hom.commutes, ← mul_assoc, vInv_mul_V, one_mul]

end Dieudonne

end CartierRingSanity

namespace CartierRingSanity

/-- The residue field of `ℤ₂` is finite, being `𝔽₂` (`PadicInt.residueField`). -/
instance finiteResidueFieldPadicTwo_prepWitness : Finite (IsLocalRing.ResidueField ℤ_[2]) :=
  Finite.of_equiv _ PadicInt.residueField.symm.toEquiv

/-- The operator `[π] = [2] : γ ↦ [2]_F(γ)` of `Cart_{ℤ₂}(ℤ₂)`, `K = ℚ₂`, index sets in `Type`:
the image of the uniformiser `2` under `ℤ₂ → W^{ℤ₂}_{2,∞}(ℤ₂) ↪ Cart_{ℤ₂}(ℤ₂)`. The residue
field of `ℤ₂` is `𝔽₂`, which is finite (`finiteResidueFieldPadicTwo_prepWitness`).
See more: Hazewinkel, Formal Groups and Applications, (26.3.1)-(26.3.2).
Catalogue: ht-def-the-ring-cart-a-b-for-formal-a-modules. -/
def cartierRingPadicTwo_prepWitness :
    FormalAModuleCat.CartierRing.{0, 0, 0, 0} ℤ_[2] ℚ_[2] ℤ_[2] :=
  haveI := finiteResidueFieldPadicTwo_prepWitness
  FormalAModuleCat.CartierRing.scalar (2 : ℤ_[2])

section CartAction

variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [Finite (ResidueField A)]
  {K : Type u'} [Field K] [Algebra A K] [IsFractionRing A K] {B : Type v} [CommRing B] [Algebra A B]

/-- Characterisation: an operator `Q ∈ Cart_A(B)` acts on the `q`-typical curves `𝒞_q(F; B)`,
where `q = #k` is the cardinality of the residue field `k` of `A` (not on the `p`-typical
curves, `p = char k`, which are the `q`-typical ones only when `k = 𝔽_p`). Catches `Cart_A(B)`
built on the wrong curve group, e.g. `Cart_p` in place of `Cart_A`.
Catalogue: ht-def-the-ring-cart-a-b-for-formal-a-modules. -/
theorem app_mem_qTypicalCurves (Q : FormalAModuleCat.CartierRing.{u, u', v, w} A K B)
    (M : FormalAModuleCat.{w} A B)
    (γ : M.toModule.qTypicalCurves K B (Nat.card (ResidueField A))) :
    (Q.app M γ).1 ∈ M.toModule.qTypicalCurves K B (Nat.card (ResidueField A)) :=
  (Q.app M γ).2

end CartAction

section Reduced

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] {π : A} {q : ℕ}
  {M : Type w} [AddCommGroup M]

/-- Agreement with the source's definition (Hazewinkel §26.3: Definition (26.2.2) with `Cart_p(A)`,
`V_p`, `A` replaced by `Cart_A(B)`, `V_q`, `B`): an abelian group `M` with operators `V_q`, `f_π`,
`⟨b⟩` obeying the calculation rules of `Cart_A(B)` is a `ReducedCartierModule` exactly when the
three conditions of (26.2.2) hold: (i) `V_q` is injective; (ii) `M → lim M/V_qⁿM` is bijective
(`⋂ V_qⁿM = 0`, and every `V_q`-adic Cauchy sequence converges); (iii) `M/V_qM` is a free
`B`-module (of finite rank), `B` acting through the `⟨b⟩`.
Catalogue: ht-def-reduced-cart-a-b-module-and-the-group-of-q-typical-curves-as. -/
theorem reducedCartierModule_agreement (V f : AddMonoid.End M) (t : B →*₀ AddMonoid.End M)
    (hft : ∀ b, f * t b = t (b ^ q) * f) (htV : ∀ b, t b * V = V * t (b ^ q))
    (hfV : ∀ ℓ : ℕ → A,
      (∀ n, MvPolynomial.aeval ℓ (RamifiedWittVector.ghostPolynomial π q n) = π) →
      ∀ (x : M) (N : ℕ), ∃ y, (V ^ N) y = f (V x) -
        ∑ n ∈ Finset.range N, (V ^ n) (t (algebraMap A B (ℓ n)) ((f ^ n) x)))
    (htadd : ∀ Γ : ℕ → MvPolynomial (Fin 2) A,
      (∀ n, MvPolynomial.aeval Γ (RamifiedWittVector.ghostPolynomial π q n) =
        MvPolynomial.X 0 ^ q ^ n + MvPolynomial.X 1 ^ q ^ n) →
      ∀ (b c : B) (x : M) (N : ℕ), ∃ y, (V ^ N) y = t b x + t c x -
        ∑ n ∈ Finset.range N, (V ^ n) (t (MvPolynomial.aeval ![b, c] (Γ n)) ((f ^ n) x))) :
    (∃ D : ReducedCartierModule A B π q M,
        D.verschiebung = V ∧ D.frobenius = f ∧ D.teichmuller = t) ↔
      Function.Injective V ∧
      ((∀ x : M, (∀ n, ∃ y, (V ^ n) y = x) → x = 0) ∧
        ∀ s : ℕ → M, (∀ n, ∃ y, (V ^ n) y = s (n + 1) - s n) →
          ∃ x, ∀ n, ∃ y, (V ^ n) y = x - s n) ∧
      ∃ (h : ℕ) (e : Fin h → M),
        (∀ x, ∃ (b : Fin h → B) (y : M), V y = x - ∑ i, t (b i) (e i)) ∧
        ∀ b : Fin h → B, (∃ y, V y = ∑ i, t (b i) (e i)) → b = 0 := by
  constructor
  · rintro ⟨D, rfl, rfl, rfl⟩
    exact ⟨D.verschiebung_injective, ⟨D.separated, D.complete⟩, D.exists_basis⟩
  · rintro ⟨hi, ⟨hs, hc⟩, hb⟩
    exact ⟨⟨V, f, t, hft, htV, hfV, htadd, hi, hs, hc, hb⟩, rfl, rfl, rfl⟩

end Reduced

end CartierRingSanity

