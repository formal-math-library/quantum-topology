import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Basic
import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Representation
import Canon.RepresentationTheory.Modular.Lattice
import Mathlib.Algebra.Module.RingHom
import Mathlib.CategoryTheory.Adjunction.Basic


noncomputable section

open CategoryTheory TensorProduct

universe w

namespace QuantumGroup

local notation "𝕧" => ratParam ℚ

def localRingAtOne : Subring (RatFunc ℚ) :=
  Subring.closure (Set.range (algebraMap (Polynomial ℚ) (RatFunc ℚ)) ∪
    {x | ∃ g : Polynomial ℚ, g.eval 1 ≠ 0 ∧ x = (algebraMap _ (RatFunc ℚ) g)⁻¹})

def parabolicPart {k U : Type*} [CommRing k] [Ring U] [Algebra k U] (f : U)
    (U0 Uplus : Subalgebra k U) : Submodule k U :=
  Subalgebra.toSubmodule (Algebra.adjoin k {f}) * Subalgebra.toSubmodule U0 *
    Subalgebra.toSubmodule Uplus

namespace DrinfeldJimbo

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A P C : Matrix ι ι ℤ) (R : Type*) [CommRing R]
  (ζ : Rˣ)

def quasiRCoeff (d : ℤ) : ℕ → RatFunc ℚ
  | 0 => 1
  | n + 1 => -((𝕧 ^ (-(d * n)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
      (((𝕧 ^ d : (RatFunc ℚ)ˣ) : RatFunc ℚ) - ((𝕧 ^ (-d) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) *
      balancedInt (𝕧 ^ d) (n + 1) * quasiRCoeff d n

def rankOneQuasiRMatrix (a : ι) (n : ℕ) :
    DrinfeldJimbo ℚ A P C ⊗[RatFunc ℚ] DrinfeldJimbo ℚ A P C :=
  quasiRCoeff (A a a / 2) n • ((K (-((n : ℤ) • C a)) * balancedDividedPower 𝕧 (A a a / 2) (E a) n)
    ⊗ₜ (balancedDividedPower 𝕧 (A a a / 2) (F a) n * K ((n : ℤ) • C a)))

end DrinfeldJimbo

end QuantumGroup

namespace FractionRing

variable {ι : Type*} (S A : Type*) [CommRing S] [CommRing A] [IsDomain A] [Algebra S A] (h : ι → S)

def rootLocalization : Subalgebra A (FractionRing A) :=
  Algebra.adjoin A (Set.range fun β => (algebraMap A (FractionRing A) (algebraMap S A (h β)))⁻¹)

def rootLocalizationExcept (β : ι) : Subalgebra A (FractionRing A) :=
  Algebra.adjoin A {x | ∃ α, α ≠ β ∧ x = (algebraMap A (FractionRing A) (algebraMap S A (h α)))⁻¹}

def IsRootIntersection : Prop := ⨅ β, rootLocalizationExcept S A h β = ⊥

variable (U0 : Type*) [CommRing U0] [IsDomain U0] (br : ι → ℤ → U0) (p : ℕ)

def wallLocalization : Subalgebra U0 (FractionRing U0) :=
  Algebra.adjoin U0 {x | ∃ α, ∃ j : ℤ, 0 < j ∧ j < p ∧ x = (algebraMap U0 _ (br α j))⁻¹}

def wallLocalizationExcept (β : ι) : Subalgebra U0 (FractionRing U0) :=
  wallLocalization U0 br p ⊔ Algebra.adjoin U0 {x | ∃ α, α ≠ β ∧ x = (algebraMap U0 _ (br α 0))⁻¹}

def wallLocalizationAll : Subalgebra U0 (FractionRing U0) :=
  wallLocalization U0 br p ⊔ Algebra.adjoin U0 (Set.range fun α => (algebraMap U0 _ (br α 0))⁻¹)

def caseOneWall (H : ι → U0) (α : ι) (j : ℤ) : U0 := H α + j

def caseTwoWall {k : Type*} [Field k] [Algebra k U0] (ζ : kˣ) (K : ι → U0ˣ) (d : ι → ℤ) (α : ι)
    (j : ℤ) : U0 :=
  algebraMap k U0 ((((ζ ^ d α : kˣ) : k) - ((ζ ^ (-d α) : kˣ) : k))⁻¹) *
    ((K α : U0) * algebraMap k U0 ((ζ ^ (d α * j) : kˣ) : k) -
      (((K α)⁻¹ : U0ˣ) : U0) * algebraMap k U0 ((ζ ^ (-(d α * j)) : kˣ) : k))

def wallLocalizationCaseOne (H : ι → U0) : Subalgebra U0 (FractionRing U0) :=
  wallLocalization U0 (caseOneWall U0 H) (ringChar U0)

def wallLocalizationExceptCaseOne (H : ι → U0) (β : ι) : Subalgebra U0 (FractionRing U0) :=
  wallLocalizationExcept U0 (caseOneWall U0 H) (ringChar U0) β

def wallLocalizationAllCaseOne (H : ι → U0) : Subalgebra U0 (FractionRing U0) :=
  wallLocalizationAll U0 (caseOneWall U0 H) (ringChar U0)

def wallLocalizationCaseTwo {k : Type*} [Field k] [Algebra k U0] (ζ : kˣ) (K : ι → U0ˣ)
    (d : ι → ℤ) : Subalgebra U0 (FractionRing U0) :=
  wallLocalization U0 (caseTwoWall U0 ζ K d) (orderOf ζ)

def wallLocalizationExceptCaseTwo {k : Type*} [Field k] [Algebra k U0] (ζ : kˣ) (K : ι → U0ˣ)
    (d : ι → ℤ) (β : ι) : Subalgebra U0 (FractionRing U0) :=
  wallLocalizationExcept U0 (caseTwoWall U0 ζ K d) (orderOf ζ) β

def wallLocalizationAllCaseTwo {k : Type*} [Field k] [Algebra k U0] (ζ : kˣ) (K : ι → U0ˣ)
    (d : ι → ℤ) : Subalgebra U0 (FractionRing U0) :=
  wallLocalizationAll U0 (caseTwoWall U0 ζ K d) (orderOf ζ)

end FractionRing

structure DeformedWeightModule {k V U0 A X : Type*} [CommRing k] [Ring V] [Algebra k V]
    [Ring U0] [Algebra k U0] [CommRing A] [Algebra k A] [AddCommMonoid X] [DecidableEq X]
    (𝒱 : X → Submodule k V) (ι0 : U0 →ₐ[k] V) (τ : X → U0 →ₐ[k] U0) (π : U0 →ₐ[k] A) where
  carrier : Type w
  [isAddCommGroup : AddCommGroup carrier] [isModule : Module V carrier]
  [isModuleA : Module A carrier] [smulComm : SMulCommClass V A carrier]
  grading : X → Submodule A carrier
  [decomposition : DirectSum.Decomposition grading] [finite : Module.Finite A carrier]
  smul_mem {μ ν : X} {u : V} {m : carrier} : u ∈ 𝒱 μ → m ∈ grading ν → u • m ∈ grading (μ + ν)
  weight {ν : X} (s : U0) {m : carrier} : m ∈ grading ν → ι0 s • m = π (τ ν s) • m

namespace DeformedWeightModule

attribute [instance] isAddCommGroup isModule isModuleA smulComm decomposition finite

section Generic

variable {k V U0 A X : Type*} [CommRing k] [Ring V] [Algebra k V] [Ring U0] [Algebra k U0]
  [CommRing A] [Algebra k A] [AddCommMonoid X] [DecidableEq X] {𝒱 : X → Submodule k V}
  {ι0 : U0 →ₐ[k] V} {τ : X → U0 →ₐ[k] U0} {π : U0 →ₐ[k] A}

@[ext] structure Hom (M N : DeformedWeightModule.{w} 𝒱 ι0 τ π) where
  hom : M.carrier →ₗ[V] N.carrier
  map_smulA (a : A) (m : M.carrier) : hom (a • m) = a • hom m
  map_grading (ν : X) : ∀ m ∈ M.grading ν, hom m ∈ N.grading ν

instance category : Category (DeformedWeightModule.{w} 𝒱 ι0 τ π) where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun _ _ => rfl, fun _ _ hm => hm⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun a m => by
    simp only [LinearMap.comp_apply, f.map_smulA, g.map_smulA],
    fun ν m hm => g.map_grading ν _ (f.map_grading ν m hm)⟩

variable {V' : Type*} [Ring V'] [Algebra k V'] {𝒱' : X → Submodule k V'} {ι0' : U0 →ₐ[k] V'}

def restrict (f : V' →ₐ[k] V) (hf : ∀ {μ u}, u ∈ 𝒱' μ → f u ∈ 𝒱 μ) (hι : f.comp ι0' = ι0) :
    DeformedWeightModule.{w} 𝒱 ι0 τ π ⥤ DeformedWeightModule.{w} 𝒱' ι0' τ π where
  obj M :=
    letI : Module V' M.carrier := Module.compHom M.carrier f.toRingHom
    { carrier := M.carrier, smulComm := ⟨fun v a m => smul_comm (f v) a m⟩, grading := M.grading
      smul_mem := fun hu hm => M.smul_mem (hf hu) hm
      weight := fun s m hm => by
        show f (ι0' s) • m = _
        rw [← AlgHom.comp_apply, hι]
        exact M.weight s hm }
  map {M N} φ :=
    let g : Hom M N := φ
    letI : Module V' M.carrier := Module.compHom M.carrier f.toRingHom
    letI : Module V' N.carrier := Module.compHom N.carrier f.toRingHom
    Hom.mk (⟨g.hom.toAddHom, fun v m => g.hom.map_smul (f v) m⟩ : M.carrier →ₗ[V'] N.carrier)
      g.map_smulA g.map_grading

structure Induction (f : V' →ₐ[k] V) (hf : ∀ {μ u}, u ∈ 𝒱' μ → f u ∈ 𝒱 μ)
    (hι : f.comp ι0' = ι0) where
  functor : DeformedWeightModule.{w} 𝒱' ι0' τ π ⥤ DeformedWeightModule 𝒱 ι0 τ π
  adj : functor ⊣ restrict f hf hι

end Generic

variable {k A X : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommMonoid X] [DecidableEq X]
  {U : Type*} [Ring U] [Algebra k U] (U0 Uplus : Subalgebra k U) (𝒰 : X → Submodule k U)
  (τ' : X → U0 →ₐ[k] U0) (π' : U0 →ₐ[k] A)

abbrev BorelCategory := DeformedWeightModule.{w} (fun μ => (𝒰 μ).comap (U0 ⊔ Uplus).val.toLinearMap)
  (Subalgebra.inclusion (le_sup_left : U0 ≤ U0 ⊔ Uplus)) τ' π'

abbrev TorusCategory :=
  DeformedWeightModule.{w} (fun μ => (𝒰 μ).comap U0.val.toLinearMap) (AlgHom.id k U0) τ' π'

abbrev InductionToBorel := Induction.{w} (𝒱 := fun μ => (𝒰 μ).comap (U0 ⊔ Uplus).val.toLinearMap)
  (𝒱' := fun μ => (𝒰 μ).comap U0.val.toLinearMap) (τ := τ') (π := π')
  (Subalgebra.inclusion (le_sup_left : U0 ≤ U0 ⊔ Uplus)) (fun h => h) (AlgHom.comp_id _)

abbrev InductionFromBorel := Induction.{w} (𝒱 := 𝒰) (τ := τ') (π := π')
  (𝒱' := fun μ => (𝒰 μ).comap (U0 ⊔ Uplus).val.toLinearMap)
  (ι0' := Subalgebra.inclusion (le_sup_left : U0 ≤ U0 ⊔ Uplus)) (U0 ⊔ Uplus).val (fun h => h)
  (AlgHom.ext fun _ => rfl)

abbrev InductionFromTorus := Induction.{w} (𝒱 := 𝒰) (τ := τ') (π := π')
  (𝒱' := fun μ => (𝒰 μ).comap U0.val.toLinearMap) (ι0' := AlgHom.id k U0) U0.val (fun h => h)
  (AlgHom.comp_id _)

end DeformedWeightModule
