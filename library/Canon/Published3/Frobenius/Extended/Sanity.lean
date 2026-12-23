import Canon.Frobenius.Handle
import Canon.Lemmas.Links3.Frobenius.DiagonalPermutation
import Canon.Published3.Frobenius.Extended
import Canon.Published3.Frobenius.ModuleObject.Sanity

/-!
# Tests for extended Frobenius algebras

* For a Frobenius algebra over a commutative ring, the laws on elements: `φ` is an involutive
  automorphism of the algebra and of the coalgebra, `φ (θ a) = θ a`, and `θ²` is the product of
  the two legs of `Δ (1)`, the first one moved by `φ`.
* Three crosscaps are worth a crosscap and a handle: `θ³ = θ h` for the handle element `h`.
* Values: all structures on the functions on a finite set whose involution permutes the points.
  Each of the four laws is needed here.
* Non-example: the rational dual numbers, with the coefficient of `ε` as counit, have no
  extended structure.
-/

namespace Published3

namespace IsExtendedFrobenius

open CategoryTheory MonoidalCategory TensorProduct

universe u

attribute [local instance] FrobeniusAlgebra.toFrobeniusObj

/-- A commutative Frobenius algebra over a commutative ring is a commutative object. -/
theorem isCommMonObj (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] [Coalgebra k A]
    [FrobeniusAlgebra k A] : IsCommMonObj (ModuleCat.of k A) where
  mul_comm := ModuleCat.hom_ext (TensorProduct.ext' fun a b => mul_comm b a)

attribute [local instance] isCommMonObj

section Modules

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

variable (k) in
/-- The morphism `k ⟶ A` of `k`-modules with `1 ↦ a`. -/
noncomputable abbrev point (a : A) : 𝟙_ (ModuleCat k) ⟶ ModuleCat.of k A :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k A a)

variable [Coalgebra k A] [FrobeniusAlgebra k A]

/-- **Extended Frobenius algebras over a commutative ring**, in terms of elements: `φ` is an
automorphism of the algebra that keeps the counit, `φ² = 1`, every multiple of `θ` is fixed by
`φ`, and `θ²` is the product of the two legs of `Δ (1)`, the first one moved by `φ`. -/
theorem isExtendedFrobenius_iff (φ : A →ₗ[k] A) (θ : A) :
    IsExtendedFrobenius (ModuleCat.ofHom φ) (point k θ) ↔
      (φ 1 = 1 ∧ ∀ a b, φ (a * b) = φ a * φ b) ∧
        (∀ a, Coalgebra.counit (R := k) (φ a) = Coalgebra.counit (R := k) a) ∧
        (∀ a, φ (φ a) = a) ∧ (∀ a, φ (θ * a) = θ * a) ∧
        θ * θ = LinearMap.mul' k A (φ.rTensor A (Coalgebra.comul 1)) := by
  have e : (1 : k) • θ = θ := one_smul k θ
  constructor
  · intro h
    have hφ := h.isFrobeniusHom
    refine ⟨(ModuleCat.isMonHom_ofHom_iff φ).1 hφ.toIsMonHom,
      ((ModuleCat.isComonHom_ofHom_iff φ).1 hφ.toIsComonHom).1,
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 h.involutive), fun a => ?_, ?_⟩
    · have := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 h.crosscap_mul) ((1 : k) ⊗ₜ[k] a)
      change φ (((1 : k) • θ) * a) = ((1 : k) • θ) * a at this
      rwa [e] at this
    · have := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 h.crosscap_sq) (1 : k)
      change ((1 : k) • θ) * ((1 : k) • θ) =
        LinearMap.mul' k A (φ.rTensor A (Coalgebra.comul (algebraMap k A 1))) at this
      rwa [e, map_one] at this
  · rintro ⟨h₁, hc, h₂, h₃, h₄⟩
    refine ⟨FrobeniusAlgebra.isFrobeniusHom_of_algEquiv
        (AlgEquiv.ofLinearEquiv (LinearEquiv.ofInvolutive φ h₂) h₁.1 h₁.2) hc,
      ModuleCat.hom_ext (LinearMap.ext h₂),
      ModuleCat.hom_ext (TensorProduct.ext' fun (r : k) (a : A) => ?_),
      ModuleCat.hom_ext (LinearMap.ext_ring ?_)⟩
    · change φ ((r • θ) * a) = (r • θ) * a
      rw [smul_mul_assoc, map_smul, h₃]
    · change ((1 : k) • θ) * ((1 : k) • θ) =
        LinearMap.mul' k A (φ.rTensor A (Coalgebra.comul (algebraMap k A 1)))
      rwa [e, map_one]

/-- **Three crosscaps are a crosscap and a handle**: `θ³ = θ h`, where `h` is the handle
element. -/
theorem crosscap_cube {φ : A →ₗ[k] A} {θ : A}
    (h : IsExtendedFrobenius (ModuleCat.ofHom φ) (point k θ)) :
    θ * θ * θ = θ * FrobeniusAlgebra.handleElement k A := by
  obtain ⟨⟨-, hm⟩, -, -, h₃, h₄⟩ := (isExtendedFrobenius_iff φ θ).1 h
  have hθ : φ θ = θ := by simpa using h₃ 1
  have hx : ∀ x, θ * φ x = θ * x := fun x => by rw [← h₃ x, hm, hθ]
  have key : ∀ x : A ⊗[k] A, θ * LinearMap.mul' k A (φ.rTensor A x) =
      θ * LinearMap.mul' k A x := by
    intro x
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul x y => simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, ← mul_assoc, hx]
  rw [mul_assoc, h₄, key]
  rfl

end Modules

section Semisimple

open Frobenius.Diagonal

variable {ι k : Type} [Fintype ι] [DecidableEq ι] [CommRing k]

/-- The Frobenius object of the functions on a finite set `ι` with values in `k`, whose counit is
the sum `f ↦ ∑ i, u i * f i`. -/
noncomputable abbrev diagonal (u : ι → kˣ) : FrobeniusObj (ModuleCat.of k (ι → k)) :=
  @FrobeniusAlgebra.toFrobeniusObj k (ι → k) _ _ _ (coalgebra u) (frobeniusAlgebra u)

/-- It is commutative. -/
theorem isCommMonObj_diagonal (u : ι → kˣ) :
    @IsCommMonObj _ _ _ _ (ModuleCat.of k (ι → k)) (diagonal u).toMonObj :=
  @isCommMonObj k (ι → k) _ _ _ (coalgebra u) (frobeniusAlgebra u)

/-- **The extended Frobenius structures on the functions on a finite set** whose involution
permutes the points: the permutation `σ` is an involution that keeps the weights `u i`, and `θ`
vanishes at the points that `σ` moves and is a square root of `(u i)⁻¹` at the others. -/
theorem diagonal_iff [Nontrivial k] (u : ι → kˣ) (σ : Equiv.Perm ι) (θ : ι → k) :
    @IsExtendedFrobenius _ _ _ _ _ (diagonal u) (isCommMonObj_diagonal u)
        (ModuleCat.ofHom (LinearMap.funLeft k k σ)) (point k θ) ↔
      (∀ i, σ (σ i) = i) ∧ (∀ i, u (σ i) = u i) ∧ (∀ i, σ i ≠ i → θ i = 0) ∧
        ∀ i, σ i = i → θ i * θ i * u i = 1 := by
  refine (@isExtendedFrobenius_iff k (ι → k) _ _ _ (coalgebra u) (frobeniusAlgebra u)
    (LinearMap.funLeft k k σ) θ).trans ?_
  have hΔ := mul'_funLeft_comul_one u σ
  constructor
  · rintro ⟨-, h₁, h₂, h₃, h₄⟩
    refine ⟨fun i => ?_, (counit_funLeft_iff u σ).1 h₁, fun i hi => ?_, fun i hi => ?_⟩
    · have := congrFun (h₂ (Pi.single i 1)) i
      by_contra hi
      simp [LinearMap.funLeft_apply, hi] at this
    · have := congrFun (h₃ (Pi.single i 1)) i
      simpa [LinearMap.funLeft_apply, hi] using this.symm
    · rw [show θ i * θ i = _ from congrFun (h₄.trans hΔ) i, if_pos hi, Units.inv_mul]
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨⟨rfl, fun a b => rfl⟩, (counit_funLeft_iff u σ).2 h₂,
      fun a => funext fun i => congrArg a (h₁ i), fun a => funext fun i => ?_,
      (funext fun i => ?_ : θ * θ = _).trans hΔ.symm⟩
    · by_cases hi : σ i = i
      · simp [LinearMap.funLeft_apply, hi]
      · simp [LinearMap.funLeft_apply, h₃ i hi, h₃ (σ i) (fun e => hi (σ.injective e))]
    · by_cases hi : σ i = i
      · simpa [hi] using Units.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans (h₄ i hi))
      · simp [hi, h₃ i hi]

end Semisimple

section DualNumbers

/-- The rational dual numbers are commutative. -/
theorem isCommMonObj_dualNumbers :
    @IsCommMonObj _ _ _ _ (ModuleCat.of ℚ (DualNumber ℚ)) FrobeniusAlgebra.dualNumbers.toMonObj :=
  let := Frobenius.dualNumberCoalgebra ℚ
  have : FrobeniusAlgebra ℚ (DualNumber ℚ) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  isCommMonObj ℚ (DualNumber ℚ)

/-- The rational dual numbers, with the coefficient of `ε` as counit, have no extended Frobenius
structure. -/
theorem not_isExtendedFrobenius_dualNumbers (φ : DualNumber ℚ →ₗ[ℚ] DualNumber ℚ)
    (θ : DualNumber ℚ) :
    ¬ @IsExtendedFrobenius _ _ _ _ _ FrobeniusAlgebra.dualNumbers isCommMonObj_dualNumbers
      (ModuleCat.ofHom φ) (point ℚ θ) := by
  let := Frobenius.dualNumberCoalgebra ℚ
  have : FrobeniusAlgebra ℚ (DualNumber ℚ) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  intro h
  obtain ⟨⟨hu, hm⟩, hc, -, -, h₄⟩ := (isExtendedFrobenius_iff φ θ).1 h
  have h₁ : (φ DualNumber.eps).snd = 1 := hc DualNumber.eps
  have h₂ : (φ DualNumber.eps).fst = 0 := by
    have : φ DualNumber.eps * φ DualNumber.eps = 0 := by
      rw [← hm, DualNumber.eps_mul_eps, map_zero]
    simpa using congrArg TrivSqZeroExt.fst this
  rw [show Coalgebra.comul (R := ℚ) (1 : DualNumber ℚ) = _ from
    FrobeniusAlgebra.dualNumbers_comul_counit.1, map_add, map_add, LinearMap.rTensor_tmul,
    LinearMap.rTensor_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply, hu, one_mul,
    mul_one] at h₄
  have h₅ : θ.fst = 0 := by simpa [h₂] using congrArg TrivSqZeroExt.fst h₄
  have h₆ : (0 : ℚ) = 1 + 1 := by simpa [h₅, h₁] using congrArg TrivSqZeroExt.snd h₄
  norm_num at h₆

end DualNumbers

end IsExtendedFrobenius

end Published3
