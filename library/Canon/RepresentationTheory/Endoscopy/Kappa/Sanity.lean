import Canon.RepresentationTheory.Endoscopy.Kappa
import Canon.AlgebraicGeometry.Group.Linear.Torus.Sanity
import Canon.NT.Witnesses.AlgebraicGeometry.Group.Reductive.Parabolic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
import Mathlib.Tactic.Group

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.KappaSanity

variable {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable]

variable {H : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(H ⋙ forget GrpCat).IsCorepresentable]
  {TH : ClosedSubgroup H} {TG : ClosedSubgroup G} {e : TH.group ≅ TG.group}
  {t : TH.group.obj (.of K K)}

section TrivialEndoscopy

open TorusExample NT.Witnesses.AlgebraicGeometry.Group.Reductive.Parabolic

variable (K) in
/-- `𝔾_m^1` is linear, through `𝔾_m^1 ≅ 𝔾_m ≅ GL_1` (a faithful representation on `K`). -/
theorem isLinear_splitTorus_one : IsLinear (splitTorus K 1) :=
  ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (gmIsoSplitTorusOne K).inv ≫ (gmIsoGL K).hom,
    ReductiveExample.isClosedEmbedding_of_comp_eq_id _
      ((gmIsoGL K).inv ≫ (gmIsoSplitTorusOne K).hom) (by simp)⟩

end TrivialEndoscopy

end AlgebraicGeometry.AffineGroupScheme.KappaSanity

namespace GaloisCohomology.KappaSanity

variable {Γ 𝒢 : Type*} [Group Γ] [Group 𝒢] (ρ : Γ →* MulAut 𝒢)

/-- For `γ' = γ₀` and the transporter `g = 1`, `a_τ` is the trivial cocycle.
Catalogue: nt-def-cocycle-attached-to-a-stable-conjugacy-class. -/
theorem stableConjugacyCocycle_one (γ₀ : 𝒢) :
    stableConjugacyCocycle ρ (⟨1, by group⟩ : {g : 𝒢 // g⁻¹ * γ₀ * g = γ₀}) = 1 := by
  funext τ
  simp [stableConjugacyCocycle]

/-- Characterisation: for `Γ`-fixed `γ₀, γ'`, `a_τ` centralises `γ₀` (it lies in `T = Z_G(γ₀)`).
Catalogue: nt-def-cocycle-attached-to-a-stable-conjugacy-class. -/
theorem stableConjugacyCocycle_mem_centralizer {γ₀ γ' : 𝒢} (hγ₀ : ∀ σ, ρ σ γ₀ = γ₀)
    (hγ' : ∀ σ, ρ σ γ' = γ') (g : {g : 𝒢 // g⁻¹ * γ₀ * g = γ'}) (τ : Γ) :
    stableConjugacyCocycle ρ g τ ∈ Subgroup.centralizer {γ₀} := by
  obtain ⟨g, hg⟩ := g
  have h1 : γ₀ * g = g * γ' := by rw [← hg]; group
  have h2 : γ₀ * ρ τ g = ρ τ g * γ' := by
    have := congrArg (ρ τ) h1
    rwa [map_mul, map_mul, hγ₀, hγ'] at this
  rw [Subgroup.mem_centralizer_singleton_iff]
  show ρ τ g * g⁻¹ * γ₀ = γ₀ * (ρ τ g * g⁻¹)
  calc ρ τ g * g⁻¹ * γ₀ = ρ τ g * (g⁻¹ * γ₀ * g) * g⁻¹ := by group
    _ = ρ τ g * γ' * g⁻¹ := by rw [hg]
    _ = γ₀ * ρ τ g * g⁻¹ := by rw [← h2]
    _ = γ₀ * (ρ τ g * g⁻¹) := by group

/-- Characterisation: the source's cocycle relation `a_{στ} = σ(a_τ) a_σ`.
Catalogue: nt-def-cocycle-attached-to-a-stable-conjugacy-class. -/
theorem stableConjugacyCocycle_mul {γ₀ γ' : 𝒢} (g : {g : 𝒢 // g⁻¹ * γ₀ * g = γ'}) (σ τ : Γ) :
    stableConjugacyCocycle ρ g (σ * τ) =
      ρ σ (stableConjugacyCocycle ρ g τ) * stableConjugacyCocycle ρ g σ := by
  simp only [stableConjugacyCocycle, map_mul, MulAut.mul_apply, map_inv]
  group

/-- Continuity: `a_τ = 1` for every `τ` fixing `g` (`τ ∈ Gal(F̄/F₁)`, `g ∈ G(F₁)`).
Catalogue: nt-def-cocycle-attached-to-a-stable-conjugacy-class. -/
theorem stableConjugacyCocycle_eq_one_of_fixed {γ₀ γ' : 𝒢} (g : {g : 𝒢 // g⁻¹ * γ₀ * g = γ'})
    {τ : Γ} (hτ : ρ τ g.1 = g.1) : stableConjugacyCocycle ρ g τ = 1 := by
  simp [stableConjugacyCocycle, hτ]

end GaloisCohomology.KappaSanity

namespace Endoscopy.KappaSanity

variable {Γ X : Type*} [Group Γ] [Fintype Γ] [AddCommGroup X] (ρ : Representation ℤ Γ X)

/-- Characterisation: `κ` of the class of `u ∈ ker N` is `s(u)`.
Catalogue: nt-def-endoscopic-character. -/
theorem endoscopicCharacter_mk (s : X →+ Additive ℂˣ) (hs : ∀ (τ : Γ) (u : X), s (ρ τ u) = s u)
    (u : LinearMap.ker ρ.norm) :
    endoscopicCharacter ρ s hs (Submodule.Quotient.mk u) = s u :=
  Submodule.liftQ_apply _ _ _

/-- For trivial endoscopy (`H = G`, `s = 1`) `κ` is the trivial character.
Catalogue: nt-def-endoscopic-character. -/
theorem endoscopicCharacter_zero : endoscopicCharacter ρ 0 (fun _ _ => rfl) = 0 :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

/-- `Γ = ℤˣ = {±1}` acting on `X_* = ℤ` by the sign (`Gal(E/F)` on `X_*` of `U(1)`). -/
abbrev signRep : Representation ℤ ℤˣ ℤ := Representation.ofDistribMulAction ℤ ℤˣ ℤ

/-- `s(x) = (-1)^x`, the element `s = -1` of `Hom(X_*, ℂˣ) = ℂˣ`. -/
def signChar : ℤ →+ Additive ℂˣ where
  toFun x := Additive.ofMul ((-1 : ℂˣ) ^ x)
  map_zero' := by rw [zpow_zero]; rfl
  map_add' a b := by rw [zpow_add]; rfl

/-- `s = -1` is `Γ`-invariant. -/
theorem signChar_invariant (τ : ℤˣ) (x : ℤ) : signChar (signRep τ x) = signChar x := by
  rcases Int.units_eq_one_or τ with rfl | rfl
  · show Additive.ofMul ((-1 : ℂˣ) ^ ((1 : ℤˣ) • x)) = Additive.ofMul ((-1 : ℂˣ) ^ x)
    rw [one_smul]
  · have hx : ((-1 : ℤˣ) • x : ℤ) = -x := by
      show ((-1 : ℤˣ) : ℤ) * x = -x
      simp
    show Additive.ofMul ((-1 : ℂˣ) ^ ((-1 : ℤˣ) • x)) = Additive.ofMul ((-1 : ℂˣ) ^ x)
    rw [hx, zpow_neg, ← inv_zpow, inv_neg_one]

/-- `1 ∈ ker N`, as `N(x) = x + (-x) = 0`. -/
theorem one_mem_ker_norm : (1 : ℤ) ∈ LinearMap.ker signRep.norm := by
  rw [LinearMap.mem_ker, Representation.norm, LinearMap.sum_apply,
    Fintype.sum_eq_add 1 (-1) (by decide)
      (fun x hx => ((Int.units_eq_one_or x).elim hx.1 hx.2).elim)]
  show ((1 : ℤˣ) : ℤ) * 1 + ((-1 : ℤˣ) : ℤ) * 1 = 0
  simp

/-- Test (concrete): for the sign representation of `ℤˣ` on `ℤ` and `s = -1` (the elliptic
endoscopic group `U(1)` of `SL₂`), `κ` sends the generator of `Ĥ⁻¹ = ℤ/2` to `-1`.
Catalogue: nt-def-endoscopic-character. -/
theorem endoscopicCharacter_signRep :
    endoscopicCharacter signRep signChar signChar_invariant
      (Submodule.Quotient.mk ⟨1, one_mem_ker_norm⟩) = Additive.ofMul (-1) := by
  show Additive.ofMul ((-1 : ℂˣ) ^ (1 : ℤ)) = Additive.ofMul (-1)
  rw [zpow_one]

end Endoscopy.KappaSanity

namespace Representation.KappaSanity

open groupHomology

variable {Γ X : Type} [Group Γ] [Fintype Γ] [AddCommGroup X] (ρ : Representation ℤ Γ X)

/-- The Tate complex of `ρ` around degree `-1`, `C₁ → C₀ → C⁰` (`d₁₀`, then `N`). -/
abbrev tateShortComplexNegOne := (tateComplex (Rep.of ρ)).sc' (-2) (-1) 0

/-- `Ĥ⁻¹` of Mathlib is the homology of `tateShortComplexNegOne`, computed as
`ker N̂ ⧸ im d̂`. -/
def tateCohomologyNegOneIso :
    tateCohomology (Rep.of ρ) (-1) ≅ (tateShortComplexNegOne ρ).moduleCatLeftHomologyData.H :=
  (tateComplex (Rep.of ρ)).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp) ≪≫
    (tateShortComplexNegOne ρ).moduleCatHomologyIso

/-- The degree `-1` term `C₀ = (Fin 0 → Γ) →₀ X` of the Tate complex is `X`. -/
abbrev chainsZeroEquiv : (tateShortComplexNegOne ρ).X₂ ≃ₗ[ℤ] X :=
  (chainsIso₀ (Rep.of ρ)).toLinearEquiv

/-- The Tate differential out of degree `-1` is the norm `N`. -/
theorem tateShortComplexNegOne_g_apply (x : X) :
    (tateShortComplexNegOne ρ).g.hom ((chainsZeroEquiv ρ).symm x) =
      (groupCohomology.cochainsIso₀ (Rep.of ρ)).inv.hom (ρ.norm x) := by
  have h : (chainsIso₀ (Rep.of ρ)).hom.hom ((chainsZeroEquiv ρ).symm x) = x :=
    (chainsZeroEquiv ρ).apply_symm_apply x
  change (groupCohomology.cochainsIso₀ (Rep.of ρ)).inv.hom ((Rep.of ρ).norm.toModuleCatHom.hom
    ((chainsIso₀ (Rep.of ρ)).hom.hom ((chainsZeroEquiv ρ).symm x))) = _
  rw [h]
  rfl

/-- The Tate cycles in degree `-1` are `ker N`. -/
theorem map_ker_tateShortComplexNegOne_g :
    (LinearMap.ker (tateShortComplexNegOne ρ).g.hom).map (chainsZeroEquiv ρ).toLinearMap =
      LinearMap.ker ρ.norm := by
  ext x
  rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, LinearMap.mem_ker,
    LinearMap.mem_ker]
  erw [tateShortComplexNegOne_g_apply]
  exact (groupCohomology.cochainsIso₀ (Rep.of ρ)).toLinearEquiv.symm.map_eq_zero_iff

/-- The Tate differential into degree `-1` is `d₁₀`. -/
theorem chainsZeroEquiv_f_apply (y : (tateShortComplexNegOne ρ).X₁) :
    chainsZeroEquiv ρ ((tateShortComplexNegOne ρ).f.hom y) =
      d₁₀ (Rep.of ρ) ((chainsIso₁ (Rep.of ρ)).hom y) :=
  (congrArg (fun h => h.hom y) (comp_d₁₀_eq (Rep.of ρ))).symm

/-- The Tate boundaries in degree `-1` are `I_Γ X`, the span of the `τ v - v`. -/
theorem map_range_tateShortComplexNegOne_f :
    (LinearMap.range (tateShortComplexNegOne ρ).f.hom).map (chainsZeroEquiv ρ).toLinearMap =
      Representation.Coinvariants.ker ρ := by
  refine Eq.trans ?_ (range_d₁₀_eq_coinvariantsKer (Rep.of ρ))
  rw [← LinearMap.range_comp]
  ext x
  simp only [LinearMap.mem_range, LinearMap.coe_comp, Function.comp_apply]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (chainsZeroEquiv_f_apply ρ y).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨(chainsIso₁ (Rep.of ρ)).inv.hom z, ?_⟩
    erw [chainsZeroEquiv_f_apply]
    simp

/-- `ker N̂ ≅ ker N` through `chainsZeroEquiv`. -/
def kerTateNormEquiv :
    LinearMap.ker (tateShortComplexNegOne ρ).g.hom ≃ₗ[ℤ] LinearMap.ker ρ.norm :=
  (chainsZeroEquiv ρ).ofSubmodules _ _ (map_ker_tateShortComplexNegOne_g ρ)

/-- Under `kerTateNormEquiv`, the image of `d̂` is `I_Γ X ∩ ker N`. -/
theorem map_range_moduleCatToCycles :
    (LinearMap.range (tateShortComplexNegOne ρ).moduleCatToCycles).map
        (kerTateNormEquiv ρ).toLinearMap =
      (Representation.Coinvariants.ker ρ).comap (LinearMap.ker ρ.norm).subtype := by
  ext ⟨x, hx⟩
  rw [Submodule.mem_comap, Submodule.subtype_apply, ← map_range_tateShortComplexNegOne_f ρ]
  simp only [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, hw⟩
    exact ⟨_, ⟨w, rfl⟩, congrArg Subtype.val hw⟩
  · rintro ⟨_, ⟨w, rfl⟩, hw⟩
    exact ⟨_, ⟨w, rfl⟩, Subtype.ext hw⟩

/-- The elementary model `Ĥ⁻¹(Γ, X) = ker N ⧸ (I_Γ X ∩ ker N)` agrees with Mathlib's Tate
cohomology in degree `-1`, the homology of `C₁ → C₀ → C⁰` (`d₁₀`, then the Tate norm).
Catalogue: nt-def-endoscopic-character. -/
def tateNegOneEquiv : ρ.tateNegOne ≃ₗ[ℤ] tateCohomology (Rep.of ρ) (-1) :=
  (Submodule.Quotient.equiv (LinearMap.range (tateShortComplexNegOne ρ).moduleCatToCycles)
    ((Representation.Coinvariants.ker ρ).comap (LinearMap.ker ρ.norm).subtype)
    (kerTateNormEquiv ρ) (map_range_moduleCatToCycles ρ)).symm ≪≫ₗ
      (tateCohomologyNegOneIso ρ).symm.toLinearEquiv

/-- Characterisation (agreement with Mathlib): `Representation.tateNegOne ρ` is ℤ-linearly
isomorphic to `tateCohomology (Rep.of ρ) (-1)`, through `tateNegOneEquiv`.
Catalogue: nt-def-endoscopic-character. -/
theorem nonempty_tateNegOne_equiv_tateCohomology :
    Nonempty (ρ.tateNegOne ≃ₗ[ℤ] tateCohomology (Rep.of ρ) (-1)) :=
  ⟨tateNegOneEquiv ρ⟩

end Representation.KappaSanity
