import Canon.RingTheory.HopfAlgebra.Antipode
import Canon.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `LinearMap.IsAntipode`
-/

namespace LinearMap

open Coalgebra TensorProduct WithConv

universe u v

section General

variable (R : Type u) {A : Type v} [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- An antipode is a two-sided inverse of the identity for the convolution product of linear
endomorphisms, which is the library's predicate `Bialgebra.IsAntipode`. -/
theorem isAntipode_iff_bialgebra_isAntipode (S : A →ₗ[R] A) :
    IsAntipode R S ↔ Bialgebra.IsAntipode R S := by
  unfold IsAntipode Bialgebra.IsAntipode
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨WithConv.ofConv_injective h₂, WithConv.ofConv_injective h₁⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨congrArg WithConv.ofConv h₂, congrArg WithConv.ofConv h₁⟩

/-- A bialgebra has at most one antipode. -/
theorem IsAntipode.unique {S T : A →ₗ[R] A} (hS : IsAntipode R S) (hT : IsAntipode R T) :
    S = T := by
  rw [isAntipode_iff_bialgebra_isAntipode] at hS hT
  exact WithConv.toConv_injective (left_inv_eq_right_inv hS.2 hT.1)

/-- On elements: if `Δ a = ∑ xᵢ ⊗ yᵢ` then `∑ S(xᵢ) yᵢ = ε(a) • 1` for an antipode `S`. -/
theorem IsAntipode.sum_apply_mul {S : A →ₗ[R] A} (hS : IsAntipode R S) {ι : Type*}
    (s : Finset ι) (x y : ι → A) {a : A} (ha : comul (R := R) a = ∑ i ∈ s, x i ⊗ₜ[R] y i) :
    ∑ i ∈ s, S (x i) * y i = algebraMap R A (counit (R := R) a) := by
  have h := LinearMap.congr_fun hS.1 a
  simpa [ha, map_sum] using h

/-- On elements: if `Δ a = ∑ xᵢ ⊗ yᵢ` then `∑ xᵢ S(yᵢ) = ε(a) • 1` for an antipode `S`. -/
theorem IsAntipode.sum_mul_apply {S : A →ₗ[R] A} (hS : IsAntipode R S) {ι : Type*}
    (s : Finset ι) (x y : ι → A) {a : A} (ha : comul (R := R) a = ∑ i ∈ s, x i ⊗ₜ[R] y i) :
    ∑ i ∈ s, x i * S (y i) = algebraMap R A (counit (R := R) a) := by
  have h := LinearMap.congr_fun hS.2 a
  simpa [ha, map_sum] using h

/-- An antipode sends a group-like element to a two-sided inverse of it. -/
theorem IsAntipode.apply_mul_of_comul_eq {S : A →ₗ[R] A} (hS : IsAntipode R S) {g : A}
    (hg : comul (R := R) g = g ⊗ₜ[R] g) (hε : counit (R := R) g = 1) :
    S g * g = 1 ∧ g * S g = 1 := by
  have h₁ := LinearMap.congr_fun hS.1 g
  have h₂ := LinearMap.congr_fun hS.2 g
  simp only [LinearMap.comp_apply, hg, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    LinearMap.mul'_apply, hε, Algebra.linearMap_apply, map_one] at h₁ h₂
  exact ⟨h₁, h₂⟩

end General

section Hopf

variable (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- The antipode of a Hopf algebra of Mathlib is an antipode of its bialgebra. -/
theorem isAntipode_antipode : IsAntipode R (HopfAlgebra.antipode R (A := A)) :=
  ⟨HopfAlgebra.mul_antipode_rTensor_comul, HopfAlgebra.mul_antipode_lTensor_comul⟩

variable {R A}

/-- In a Hopf algebra of Mathlib the antipode is the only antipode of the bialgebra. -/
theorem IsAntipode.eq_antipode {S : A →ₗ[R] A} (hS : IsAntipode R S) :
    S = HopfAlgebra.antipode R (A := A) :=
  hS.unique R (isAntipode_antipode R A)

/-- An antipode reverses products: `S (a b) = S b * S a`. -/
theorem IsAntipode.map_mul {S : A →ₗ[R] A} (hS : IsAntipode R S) (a b : A) :
    S (a * b) = S b * S a := by
  rw [hS.eq_antipode]
  exact HopfAlgebra.antipode_mul_antidistrib a b

/-- An antipode fixes the unit. -/
theorem IsAntipode.map_one {S : A →ₗ[R] A} (hS : IsAntipode R S) : S 1 = 1 := by
  rw [hS.eq_antipode]
  exact HopfAlgebra.antipode_one

/-- An antipode commutes with the counit: `ε ∘ S = ε`. -/
theorem IsAntipode.counit_comp {S : A →ₗ[R] A} (hS : IsAntipode R S) :
    counit ∘ₗ S = counit (R := R) (A := A) := by
  rw [hS.eq_antipode]
  exact HopfAlgebra.counit_comp_antipode

end Hopf

section ToHopf

variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [inst : Bialgebra R A]

/-- A bialgebra with an antipode `S`, as a Hopf algebra of Mathlib: the same bialgebra, with `S` as
its antipode. -/
@[reducible] def IsAntipode.toHopfAlgebra {S : A →ₗ[R] A} (hS : IsAntipode R S) :
    HopfAlgebra R A :=
  { inst with
    antipode := S
    mul_antipode_rTensor_comul := hS.1
    mul_antipode_lTensor_comul := hS.2 }

/-- The Hopf algebra made from an antipode `S` has the bialgebra that one started with. -/
theorem IsAntipode.toHopfAlgebra_toBialgebra {S : A →ₗ[R] A} (hS : IsAntipode R S) :
    hS.toHopfAlgebra.toBialgebra = inst :=
  rfl

/-- The Hopf algebra made from an antipode `S` has antipode `S`. -/
theorem IsAntipode.toHopfAlgebra_antipode {S : A →ₗ[R] A} (hS : IsAntipode R S) :
    @HopfAlgebraStruct.antipode R A _ _ hS.toHopfAlgebra.toHopfAlgebraStruct = S :=
  rfl

end ToHopf

section GroupAlgebra

variable (R : Type u) [CommSemiring R] (G : Type v) [Group G]

/-- The group algebra `R[G]`: the linear map with `g ↦ g⁻¹` on the basis of group elements is an
antipode, by a direct computation: `Δ g = g ⊗ g`, `ε g = 1` and `g⁻¹ g = 1 = g g⁻¹`. -/
theorem isAntipode_mapDomain_inv :
    IsAntipode R (MonoidAlgebra.mapDomainLinearMap R R (fun g : G => g⁻¹)) := by
  constructor
  · ext g
    simp [MonoidAlgebra.single_mul_single]
  · ext g
    simp [MonoidAlgebra.single_mul_single]

/-- The group algebra `R[G]`: an antipode sends `r • g` to `r • g⁻¹`. -/
theorem IsAntipode.apply_single {S : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G}
    (hS : IsAntipode R S) (g : G) (r : R) :
    S (MonoidAlgebra.single g r) = MonoidAlgebra.single g⁻¹ r := by
  rw [hS.eq_antipode, MonoidAlgebra.antipode_single, CommSemiring.antipode_eq_id,
    LinearMap.id_apply]

/-- The group algebra `R[G]` has an antipode. -/
theorem exists_isAntipode_monoidAlgebra :
    ∃ S : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G, IsAntipode R S :=
  ⟨_, isAntipode_antipode R (MonoidAlgebra R G)⟩

end GroupAlgebra

section Examples

/-- The identity of the rational group algebra of the cyclic group of order three is no antipode:
a generator is not its own inverse. -/
theorem not_isAntipode_id_cyclic_three :
    ¬ IsAntipode ℚ (LinearMap.id : MonoidAlgebra ℚ (Multiplicative (ZMod 3)) →ₗ[ℚ]
      MonoidAlgebra ℚ (Multiplicative (ZMod 3))) := by
  intro h
  have h1 := h.apply_single ℚ (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1) 1
  rw [LinearMap.id_apply] at h1
  have h2 := congrArg (fun x : MonoidAlgebra ℚ (Multiplicative (ZMod 3)) =>
    x.coeff (Multiplicative.ofAdd 1)) h1
  have hne : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ ≠ Multiplicative.ofAdd (1 : ZMod 3) := by
    decide
  simp [MonoidAlgebra.coeff_single, hne] at h2

/-- The monoid algebra `ℚ[ℕ]` of the additive monoid of natural numbers (a polynomial ring with a
group-like variable) is a bialgebra with no antipode: the variable is group-like and not
invertible. -/
theorem not_exists_isAntipode_monoidAlgebra_nat :
    ¬ ∃ S : MonoidAlgebra ℚ (Multiplicative ℕ) →ₗ[ℚ] MonoidAlgebra ℚ (Multiplicative ℕ),
      IsAntipode ℚ S := by
  rintro ⟨S, hS⟩
  have hx := (hS.apply_mul_of_comul_eq ℚ
    (g := MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : ℚ)) (by simp) (by simp)).1
  have h0 := congrArg (fun x : MonoidAlgebra ℚ (Multiplicative ℕ) => x.coeff 1) hx
  have hz : (S (MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : ℚ)) *
      MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : ℚ)).coeff 1 = 0 :=
    MonoidAlgebra.coeff_mul_single_of_forall_mul_ne _ _ (fun d hd => by
      have := congrArg Multiplicative.toAdd hd
      simp at this)
  simp only [hz, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h0
  exact zero_ne_one h0

end Examples

end LinearMap
