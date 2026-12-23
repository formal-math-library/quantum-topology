import Canon.RepresentationTheory.GeometricLanglands.Whittaker.SphericalAction
import Canon.RepresentationTheory.GeometricLanglands.Whittaker.SphericalAction.Sanity
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.RepresentationTheory.FDRep
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

noncomputable section

open CategoryTheory MonoidalCategory Opposite

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Whittaker.SphericalAction

section Averaging

variable {k K : Type} [CommRing k] [CommGroup K] (χ : K →* k)

/-- `(H, χ)`-equivariance of a representation: `H` acts through the character `χ`. -/
def eigenProp (H : Subgroup K) : ObjectProperty (Rep.{0} k K) :=
  fun X => ∀ h ∈ H, ∀ v : X, X.ρ h v = χ h • v

theorem eigenProp_anti : Antitone (eigenProp χ) :=
  fun _ _ hHH' _ hX h hh v => hX h (hHH' hh) v

/-- The `χ`-eigen subrepresentation `{v | h • v = χ(h) v, h ∈ H}` (`K`-stable: `K` is
commutative). -/
def eigenSub (H : Subgroup K) (X : Rep.{0} k K) : Subrepresentation X.ρ where
  toSubmodule :=
    { carrier := {v | ∀ h ∈ H, X.ρ h v = χ h • v}
      add_mem' {v w} hv hw h hh := by rw [map_add, hv h hh, hw h hh, smul_add]
      zero_mem' h _ := by rw [map_zero, smul_zero]
      smul_mem' c v hv h hh := by rw [map_smul, hv h hh, smul_comm] }
  apply_mem_toSubmodule g v hv h hh := by
    show X.ρ h (X.ρ g v) = χ h • X.ρ g v
    rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hv h hh,
      map_smul]

/-- `Av_{*,χ} Y`: the `χ`-eigen subrepresentation, `(H, χ)`-equivariant. -/
def eigenObj (H : Subgroup K) (Y : Rep.{0} k K) : (eigenProp χ H).FullSubcategory :=
  ⟨Rep.of (eigenSub χ H Y).toRepresentation, fun h hh v => Subtype.ext (v.2 h hh)⟩

/-- The inclusion of the eigen subrepresentation. -/
def eigenIncl (H : Subgroup K) (Y : Rep.{0} k K) :
    Rep.of (eigenSub χ H Y).toRepresentation ⟶ Y :=
  Rep.ofHom ⟨(eigenSub χ H Y).toSubmodule.subtype, fun _ => rfl⟩

/-- A map out of an `(H, χ)`-equivariant representation lands in the eigen subrepresentation. -/
def eigenLift {H : Subgroup K} {X : Rep.{0} k K} (hX : eigenProp χ H X) {Y : Rep.{0} k K}
    (f : X ⟶ Y) : X ⟶ Rep.of (eigenSub χ H Y).toRepresentation :=
  Rep.ofHom ⟨f.hom.toLinearMap.codRestrict _ fun v h hh => by
      show Y.ρ h (f.hom v) = χ h • f.hom v
      rw [← Rep.hom_comm_apply, hX h hh, map_smul],
    fun g => by ext v; exact Rep.hom_comm_apply f g v⟩

/-- `ι ⊣ Av_{*,χ}`, hom by hom. -/
def eigenHomEquiv (H : Subgroup K) (X : (eigenProp χ H).FullSubcategory) (Y : Rep.{0} k K) :
    ((eigenProp χ H).ι.obj X ⟶ Y) ≃ (X ⟶ eigenObj χ H Y) where
  toFun f := ObjectProperty.homMk (eigenLift χ X.property f)
  invFun g := g.hom ≫ eigenIncl χ H Y
  left_inv f := by rfl
  right_inv g := by ext; rfl

/-- `Av_{*,χ} : Rep(K) → Rep(K)^{H,χ}`, the `χ`-eigen subrepresentation, as a functor. -/
def eigenAv (H : Subgroup K) : Rep.{0} k K ⥤ (eigenProp χ H).FullSubcategory :=
  Adjunction.rightAdjointOfEquiv (G_obj := eigenObj χ H) (eigenHomEquiv χ H)
    (fun _ _ _ _ _ => by ext; rfl)

/-- `ι ⊣ Av_{*,χ}`. -/
def eigenAdj (H : Subgroup K) : (eigenProp χ H).ι ⊣ eigenAv χ H :=
  Adjunction.adjunctionOfEquivRight _ _

/-- `N^n = t^{-n} ℂ[[t]] ⊆ N(K) = ℂ((t))`. -/
def laurentLevel (n : ℕ) : Subgroup (Multiplicative (LaurentSeries ℂ)) :=
  AddSubgroup.toSubgroup
    { carrier := {f | ∀ i : ℕ, n ≤ i → f.coeff (-(i : ℤ) - 1) = 0}
      add_mem' {f g} hf hg i hi := by rw [HahnSeries.coeff_add, hf i hi, hg i hi, add_zero]
      zero_mem' i _ := HahnSeries.coeff_zero
      neg_mem' {f} hf i hi := by rw [HahnSeries.coeff_neg, hf i hi, neg_zero] }

theorem laurentLevel_mono : Monotone laurentLevel :=
  fun _ _ hnm _ hf i hi => hf i (hnm.trans hi)

/-- Every Laurent series has a finite polar part: the `N^n` exhaust `N(K)`. -/
theorem laurentLevel_exhaustive (g : Multiplicative (LaurentSeries ℂ)) :
    ∃ n, g ∈ laurentLevel n := by
  refine ⟨(-(Multiplicative.toAdd g).order).toNat, fun i hi => ?_⟩
  by_cases h0 : Multiplicative.toAdd g = 0
  · rw [h0]; exact HahnSeries.coeff_zero
  · apply HahnSeries.coeff_eq_zero_of_lt_order
    omega

/-- The Whittaker character `χ = exp ∘ Res : N(K) = ℂ((t)) → ℂˣ`, `f ↦ exp(res f)`. -/
def residueCharacter : Multiplicative (LaurentSeries ℂ) →* ℂ where
  toFun f := Complex.exp ((Multiplicative.toAdd f).coeff (-1))
  map_one' := by simp
  map_mul' f g := by simp [HahnSeries.coeff_add, Complex.exp_add]

/-- Instance (GLC II, Kac–Moody FLE, §9.3.3, for `G = SL_2`): `L(N) = ℂ((t))` acting on
`Rep ℂ L(N)`, filtered by `N^n = t^{-n} ℂ[[t]]`, with `χ = exp ∘ Res`; `Av^n_{*,(N,χ)}` is the
`χ`-eigen subrepresentation for `N^n`, right adjoint to the inclusion. -/
def laurentAv :
    FilteredWhittakerAveraging (Rep.{0} ℂ (Multiplicative (LaurentSeries ℂ)))
      (Multiplicative (LaurentSeries ℂ)) ℕ where
  filtration := laurentLevel
  filtration_mono := laurentLevel_mono
  directed := inferInstance
  exhaustive := laurentLevel_exhaustive
  equivariant := eigenProp residueCharacter
  equivariant_anti := eigenProp_anti residueCharacter
  av n := eigenAv residueCharacter (laurentLevel n)
  adj n := eigenAdj residueCharacter (laurentLevel n)

/-- Non-degeneracy: `χ` is non-trivial on `N^1 ∋ t^{-1}` (`χ(t^{-1}) = e`). -/
theorem residueCharacter_single :
    Multiplicative.ofAdd (HahnSeries.single (-1 : ℤ) (1 : ℂ)) ∈ laurentAv.filtration 1 ∧
      residueCharacter (Multiplicative.ofAdd (HahnSeries.single (-1 : ℤ) (1 : ℂ))) =
        Complex.exp 1 := by
  refine ⟨fun i hi => HahnSeries.coeff_single_of_ne ?_, by simp [residueCharacter]⟩
  omega

end Averaging

section Tensor

open MonoidalLeftAction MonoidalRightAction MonoidalOpposite SphericalActionSanity

attribute [local instance] SphericalActionSanity.idRightLinear

variable (C : Type*) [Category C] [MonoidalCategory C]

/-- The identity of a category with a left `C`-action is `C`-linear. -/
@[instance_reducible]
def idLeftLinear (D : Type*) [Category D] [MonoidalLeftAction C D] : (𝟭 D).LeftLinear C where
  μₗ _ _ := 𝟙 _
  δₗ _ _ := 𝟙 _
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _

theorem assocBal_assoc_aux (M S T N : C) :
    (α_ M (S ⊗ T) N).hom =
      (α_ M S T).inv ▷ N ≫ (α_ (M ⊗ S) T N).hom ≫ (α_ M S (T ⊗ N)).hom ≫
        M ◁ (α_ S T N).inv := by
  monoidal

theorem assocBal_unit_aux (M N : C) :
    (α_ M (𝟙_ C) N).hom = (ρ_ M).hom ▷ N ≫ M ◁ (λ_ N).inv := by
  monoidal

/-- (E.38) for `C` acting on itself on both sides: `act = coeff = ⊗`, balanced by the
associator, with identity projections `p = pA = 𝟭` (`p` linear with identity `μᵣ`). -/
def tensorCoefficient :
    WhittakerCoefficient C (curriedTensor C) (assocBal C) (𝟭 C) (𝟭 C) where
  actBal_assoc M S T N := assocBal_assoc_aux C M S T N
  actBal_unit M N := assocBal_unit_aux C M N
  coeff := curriedTensor C
  balancing := assocBal C
  balancing_assoc M S T N := assocBal_assoc_aux C M S T N
  balancing_unit M N := assocBal_unit_aux C M N
  fac := Iso.refl _
  fac_balancing M S N := by
    change (α_ M S N).hom ≫ 𝟙 _ = 𝟙 (M ⊗ S) ▷ N ≫ 𝟙 _ ≫ (α_ M S N).hom
    simp

/-- The Langlands dual group `Ǧ = SL_2(ℂ)` of `G = PGL_2`. -/
abbrev dualSL2 : Type := Matrix.SpecialLinearGroup (Fin 2) ℂ

/-- Instance (GLC II, Kac–Moody FLE, §E.10.5, (E.38)) for `G = PGL_2`: `Sph_G^♥ ≃ Rep(Ǧ)`
(geometric Satake) acts on `D-mod_crit(Gr)^♥` and `Whit_*(G)^♥ ≃ Rep(Ǧ)`
(Frenkel–Gaitsgory–Vilonen) on the right and on `Sph(𝒜) = Sph_G` (`𝒜 = D-mod(Gr_G)`) on the
left; `act` and the coefficient functor are `⊗`, balanced by the associator, with `p`, `pA`
the identifications. `Ǧ = SL_2(ℂ)`. -/
def repCoeff :
    WhittakerCoefficient (Rep.{0} ℂ dualSL2) (curriedTensor (Rep.{0} ℂ dualSL2))
      (assocBal (Rep.{0} ℂ dualSL2)) (𝟭 _) (𝟭 _) :=
  tensorCoefficient (Rep.{0} ℂ dualSL2)

/-- The pairing `⟨M, N⟩ = Hom(𝟙, M ⊗ N)`. -/
abbrev homPairing : C ⥤ C ⥤ Type _ :=
  curriedTensor C ⋙ (Functor.whiskeringRight C C _).obj (coyoneda.obj (op (𝟙_ C)))

variable {C}

theorem homPairing_flip_map_app {N N' : C} (f : N ⟶ N') (M : C) (x : 𝟙_ C ⟶ M ⊗ N) :
    ((homPairing C).flip.map f).app M x = x ≫ M ◁ f := rfl

section Rigid

variable [LeftRigidCategory C]

/-- Every `x : 𝟙 ⟶ M ⊗ N` is `η ≫ h ▷ N` for the coevaluation `η : 𝟙 ⟶ ᘁN ⊗ N`. -/
theorem eq_coevaluation_comp_whiskerRight {M N : C} (x : 𝟙_ C ⟶ M ⊗ N) :
    x = η_ (ᘁN) N ≫ ((λ_ _).inv ≫ (tensorRightHomEquiv (𝟙_ C) (ᘁN) N M).symm x) ▷ N := by
  apply (tensorRightHomEquiv (𝟙_ C) (ᘁN) N M).symm.injective
  rw [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight, Iso.hom_inv_id_assoc]

/-- `η ≫ ᘁN ◁ f` determines `f`. -/
theorem coevaluation_comp_whiskerLeft {N N' : C} (f : N ⟶ N') :
    (ρ_ N).inv ≫ (tensorLeftHomEquiv (𝟙_ C) (ᘁN) N N').symm (η_ (ᘁN) N ≫ (ᘁN) ◁ f) = f := by
  rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft, Iso.inv_hom_id_assoc]

/-- In a left rigid category, `N ↦ Hom(𝟙, - ⊗ N)` is fully faithful (Yoneda through the
coevaluation `𝟙 ⟶ ᘁN ⊗ N`). -/
def homPairingFullyFaithful : (homPairing C).flip.FullyFaithful where
  preimage {N N'} τ :=
    (ρ_ N).inv ≫ (tensorLeftHomEquiv (𝟙_ C) (ᘁN) N N').symm (τ.app (ᘁN) (η_ (ᘁN) N))
  map_preimage {N N'} τ := by
    have hy : η_ (ᘁN) N ≫ (ᘁN) ◁ ((ρ_ N).inv ≫
        (tensorLeftHomEquiv (𝟙_ C) (ᘁN) N N').symm (τ.app (ᘁN) (η_ (ᘁN) N))) =
          τ.app (ᘁN) (η_ (ᘁN) N) := by
      apply (tensorLeftHomEquiv (𝟙_ C) (ᘁN) N N').symm.injective
      rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft, Iso.hom_inv_id_assoc]
    ext M x
    change x ≫ M ◁ _ = τ.app M x
    set h := (λ_ _).inv ≫ (tensorRightHomEquiv (𝟙_ C) (ᘁN) N M).symm x
    have hx : x = η_ (ᘁN) N ≫ h ▷ N := eq_coevaluation_comp_whiskerRight x
    rw [hx, Category.assoc, ← whisker_exchange, ← Category.assoc, hy]
    exact (ConcreteCategory.congr_hom (τ.naturality h) (η_ (ᘁN) N)).symm
  preimage_map f := by
    rw [homPairing_flip_map_app]
    exact coevaluation_comp_whiskerLeft f

end Rigid

variable [BraidedCategory C]

/-- The associativity coherence of `α⁻¹ ≫ β_{S,M}⁻¹ ▷ N`, through `μ_σ = β_{T,S}` for
`σ = mopFunctor C`. -/
theorem pairing_assoc_aux (M S T N : C) :
    (α_ M (S ⊗ T) N).inv ≫ (β_ (S ⊗ T) M).inv ▷ N =
      M ◁ (α_ S T N).hom ≫ ((α_ M S (T ⊗ N)).inv ≫ (β_ S M).inv ▷ (T ⊗ N)) ≫
        ((α_ (S ⊗ M) T N).inv ≫ (β_ T (S ⊗ M)).inv ▷ N) ≫
          ((α_ T S M).inv ≫ (β_ T S).hom ▷ M) ▷ N := by
  have key : (β_ T (S ⊗ M)).inv ≫ (α_ T S M).inv ≫ (β_ T S).hom ▷ M =
      (α_ S M T).hom ≫ S ◁ (β_ T M).inv ≫ (α_ S T M).inv := by
    rw [BraidedCategory.braiding_tensor_right_inv]; simp
  have key' : (β_ T (S ⊗ M)).inv ▷ N ≫ ((α_ T S M).inv ≫ (β_ T S).hom ▷ M) ▷ N =
      ((α_ S M T).hom ≫ S ◁ (β_ T M).inv ≫ (α_ S T M).inv) ▷ N := by
    rw [← comp_whiskerRight, key]
  simp only [Category.assoc]
  rw [key', BraidedCategory.braiding_tensor_left_inv]
  monoidal

variable (C)

/-- `⟨M, S ⊗ N⟩ ≅ ⟨S ⊗ M, N⟩` for `⟨M, N⟩ = Φ(M ⊗ N)`, by `α⁻¹` and `β_{S,M}⁻¹`. -/
def phiPairingIso {V : Type*} [Category V] (Φ : C ⥤ V) :
    bifunctorComp₂₃ (curriedTensor C ⋙ (Functor.whiskeringRight C C V).obj Φ)
        (MonoidalLeftAction.curriedAction C C) ≅
      bifunctorComp₁₂ (mopFunctor C ⋙ unmopFunctor C ⋙
          MonoidalLeftAction.curriedAction C C).flip
        (curriedTensor C ⋙ (Functor.whiskeringRight C C V).obj Φ) :=
  NatIso.ofComponents (fun M => NatIso.ofComponents (fun S =>
    NatIso.ofComponents (fun N => Φ.mapIso ((α_ M S N).symm ≪≫ whiskerRightIso (β_ S M).symm N))
      (fun f => (Φ.map_comp _ _).symm.trans
        ((congrArg Φ.map (pairing_nat_right C M S f)).trans (Φ.map_comp _ _))))
      (fun g => by
        ext N
        exact (Φ.map_comp _ _).symm.trans
          ((congrArg Φ.map (pairing_nat_middle C M g N)).trans (Φ.map_comp _ _))))
    (fun h => by
      ext S N
      exact (Φ.map_comp _ _).symm.trans
        ((congrArg Φ.map (pairing_nat_left C h S N)).trans (Φ.map_comp _ _)))

variable [LeftRigidCategory C]

/-- `C` acting on itself by `⊗` on `Whit_! = Whit_* = C`, self-dual under
`⟨M, N⟩ = Hom(𝟙, M ⊗ N)`, with `σ = mopFunctor C` (anti-monoidal by the braiding) and `Θ = 𝟭`:
`⟨M, S ⊗ N⟩ ≅ ⟨S ⊗ M, N⟩` by associator and braiding. -/
def tensorSphericalAction :
    SphericalWhittakerAction C (mopFunctor C) (homPairing C) (𝟭 C) where
  pairing_fullyFaithful := homPairingFullyFaithful
  pairingIso := phiPairingIso C (coyoneda.obj (op (𝟙_ C)))
  pairingIso_assoc M S T N := by
    let Φ := coyoneda.obj (op (𝟙_ C))
    change Φ.map ((α_ M (S ⊗ T) N).inv ≫ (β_ (S ⊗ T) M).inv ▷ N) =
      Φ.map (M ◁ (α_ S T N).hom) ≫ Φ.map ((α_ M S (T ⊗ N)).inv ≫ (β_ S M).inv ▷ (T ⊗ N)) ≫
        Φ.map ((α_ (S ⊗ M) T N).inv ≫ (β_ T (S ⊗ M)).inv ▷ N) ≫
          Φ.map (((α_ T S M).inv ≫ (β_ T S).hom ▷ M) ▷ N)
    rw [← Φ.map_comp, ← Φ.map_comp, ← Φ.map_comp]
    exact congrArg Φ.map (pairing_assoc_aux M S T N)
  pairingIso_unit M N := by
    let Φ := coyoneda.obj (op (𝟙_ C))
    change Φ.map ((α_ M (𝟙_ C) N).inv ≫ (β_ (𝟙_ C) M).inv ▷ N) =
      Φ.map (M ◁ (λ_ N).hom) ≫ Φ.map (((λ_ M).inv ≫ 𝟙 (𝟙_ C) ⊵ₗ M) ▷ N)
    rw [← Φ.map_comp, tensorPairing_unit, MonoidalLeftAction.id_actionHomLeft]
    exact congrArg (fun f => Φ.map (M ◁ (λ_ N).hom ≫ f ▷ N)) (Category.comp_id (λ_ M).inv).symm
  thetaLinear := idLeftLinear C C

/-- `FDRep ℂ Ǧ` is left rigid (it is braided and right rigid). -/
instance fdRepDualSL2LeftRigid : LeftRigidCategory (FDRep ℂ dualSL2) :=
  BraidedCategory.leftRigidCategoryOfRightRigidCategory

/-- Instance (GLC II, Kac–Moody FLE, §1.5.7, (1.7)) for `G = PGL_2`: `Sph_G^♥ ≃ Rep(Ǧ)`
acting by `⊗` on `Whit_!(G)^♥ ≃ Whit_*(G)^♥ ≃ Rep(Ǧ)` (finite-dimensional representations),
the duality recorded by the pairing `⟨M, N⟩ = Hom_Ǧ(ℂ, M ⊗ N) = (M ⊗ N)^Ǧ`, non-degenerate
(`N ↦ ⟨-, N⟩` fully faithful, `⟨M, N⟩ = Hom_Ǧ(M^∨, N)`), `σ = mopFunctor` (the involution
of §1.5.4, anti-monoidal through the braiding `β_{T,S}`), `Θ = 𝟭`; `⟨M, S ⊗ N⟩ ≅ ⟨S ⊗ M, N⟩`
by associator and braiding. `Ǧ = SL_2(ℂ)`. -/
def repSphAction :
    SphericalWhittakerAction (FDRep ℂ dualSL2) (mopFunctor _)
      (homPairing (FDRep ℂ dualSL2)) (𝟭 _) :=
  tensorSphericalAction (FDRep ℂ dualSL2)

end Tensor

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Whittaker.SphericalAction
