/-
Tests of the twisted Alexander modules and polynomials of groups.
-/
import Canon.TwistedAlexander.Basic.Witnesses.Group
import Canon.Published3.Alexander.GroupPolynomial
import Canon.Published3.TwistedAlexander.Group
import Canon.Published3.TwistedHomology.Aspherical
import Canon.Topology.ThreeManifold.TwistedAlexander
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# Twisted Alexander polynomials of groups, tested

* For a space with a contractible covering space, an Eilenberg-MacLane space, the twisted Alexander
  modules and polynomials are those of its fundamental group.  This is the definition of the
  sources.
* For trivial integral coefficients, the polynomials of degree one are the Alexander polynomials of
  the group, with `t⁻¹` in place of `t`.
* For a representation of the infinite cyclic group on `R` in which the generator acts as `a`, the
  polynomial of degree zero is `a t - 1`.
* For the trefoil group and trivial coefficients, the polynomials of degree one are the unit
  multiples of `t² - t + 1`.
* For the Baumslag-Solitar group `⟨a, s | s a s⁻¹ = a²⟩` the polynomial is `2 t - 1`, and `t - 2` is
  not one.
-/

noncomputable section

namespace Published3.GroupAlexanderSanity

open CategoryTheory LaurentPolynomial TwistedAlexanderB
open scoped LaurentPolynomial

section Space

variable {X E R V : Type} [TopologicalSpace X] [TopologicalSpace E] [ContractibleSpace E]
  {p : E → X} (cov : IsCoveringMap p) {e₀ : E} {x₀ : X} (he : p e₀ = x₀) [CommRing R]
  [AddCommGroup V] [Module R V] (φ : FundamentalGroup X x₀ →* Multiplicative ℤ)
  (α : Representation R (FundamentalGroup X x₀) V) (i : ℕ)

/-- **Eilenberg-MacLane spaces.**  The twisted Alexander modules of a space with a contractible
covering space are those of its fundamental group. -/
def moduleEquiv : TwistedAlexanderB.module φ α i ≃ₗ[R[T;T⁻¹]] groupAlexanderModule φ α i :=
  (asphericalHomologyIso cov he (Rep.of (coefficientRep φ α)) i).toLinearEquiv.symm

include cov he in
/-- The twisted Alexander polynomials of a space with a contractible covering space are those of its
fundamental group. -/
theorem isTwistedAlexanderPolynomial_iff (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ α i Δ ↔ IsGroupTwistedAlexanderPolynomial φ α i Δ :=
  ⟨Module.IsOrderB.map_linearEquiv (moduleEquiv cov he φ α i),
    Module.IsOrderB.map_linearEquiv (moduleEquiv cov he φ α i).symm⟩

/-- The twisted Alexander modules of a space with a contractible covering space are those of its
fundamental group in which the left factor of a product is run first. -/
def concatModuleEquiv (φ : FundamentalGroup.Concat X x₀ →* Multiplicative ℤ)
    (α : Representation R (FundamentalGroup.Concat X x₀) V) :
    TwistedAlexander.module X x₀ α φ i ≃ₗ[R[T;T⁻¹]] groupAlexanderModule φ α i :=
  ((asphericalHomologyIso cov he _ i).symm ≪≫
    groupHomology.mapIso (A := Rep.res (TwistedAlexander.concatEquiv X x₀).toMonoidHom
        (Rep.of (TwistedAlexander.tensorRep α φ))) (B := Rep.of (TwistedAlexander.tensorRep α φ))
      (TwistedAlexander.concatEquiv X x₀) (LinearEquiv.refl _ _) (fun _ => rfl) i).toLinearEquiv

include cov he in
/-- The twisted Alexander polynomials of a space with a contractible covering space are those of its
fundamental group in which the left factor of a product is run first. -/
theorem isPolynomial_iff (φ : FundamentalGroup.Concat X x₀ →* Multiplicative ℤ)
    (α : Representation R (FundamentalGroup.Concat X x₀) V) (Δ : R[T;T⁻¹]) :
    TwistedAlexander.IsPolynomial X x₀ α φ i Δ ↔ IsGroupTwistedAlexanderPolynomial φ α i Δ :=
  ⟨Module.IsOrderB.map_linearEquiv (concatModuleEquiv cov he i φ α),
    Module.IsOrderB.map_linearEquiv (concatModuleEquiv cov he i φ α).symm⟩

end Space

/-- **Trivial coefficients.**  For a surjective homomorphism onto the integers and trivial integral
coefficients, the twisted Alexander polynomials of degree one are the Alexander polynomials of the
group, with `t⁻¹` in place of `t`. -/
theorem isGroupTwistedAlexanderPolynomial_one_iff {G : Type} [Group G] (φ : G →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (Δ : ℤ[T;T⁻¹]) :
    IsGroupTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ ↔
      IsGroupAlexanderPolynomial φ hφ (invert Δ) :=
  TwistedAlexanderB.isGroupPolynomial_one_iff_isOrder_alexanderModule φ hφ Δ

/-- **The infinite cyclic group.**  If the generator acts on `R` as multiplication by `a`, and `φ`
is the identity, then `a t - 1` is a twisted Alexander polynomial of degree zero. -/
theorem isGroupTwistedAlexanderPolynomial_int {R : Type} [CommRing R]
    (α : Representation R (Multiplicative ℤ) R) (a : R)
    (hα : ∀ v : R, α (Multiplicative.ofAdd 1) v = a * v) :
    IsGroupTwistedAlexanderPolynomial (MonoidHom.id (Multiplicative ℤ)) α 0 (C a * T 1 - 1) :=
  TwistedAlexanderB.isGroupPolynomial_zero_int_rankOne α a hα

/-- **The infinite cyclic group, higher degrees.**  The twisted Alexander polynomials of degree at
least two are the units. -/
theorem isGroupTwistedAlexanderPolynomial_int_iff {R V : Type} [CommRing R] [AddCommGroup V]
    [Module R V] (φ : Multiplicative ℤ →* Multiplicative ℤ)
    (ρ : Representation R (Multiplicative ℤ) V) (i : ℕ) (hi : 2 ≤ i) (Δ : R[T;T⁻¹]) :
    IsGroupTwistedAlexanderPolynomial φ ρ i Δ ↔ IsUnit Δ :=
  TwistedAlexanderB.isGroupPolynomial_int_iff_isUnit_of_two_le φ ρ i hi Δ

/-- **The trefoil group** `⟨a, b | a b a = b a b⟩`.  For the class that sends both generators to `1`
and trivial integral coefficients, the twisted Alexander polynomials of degree one are the unit
multiples of `t² - t + 1`, the Alexander polynomial of the trefoil knot. -/
theorem isGroupTwistedAlexanderPolynomial_trefoil_iff
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) (Δ : ℤ[T;T⁻¹]) :
    IsGroupTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ ↔
      Associated Δ (T 2 - T 1 + 1) :=
  TwistedAlexanderB.isGroupPolynomial_trefoil_iff φ hφ Δ

/-- **The direction of the variable.**  For the Baumslag-Solitar group `⟨a, s | s a s⁻¹ = a²⟩`, the
class with `φ(a) = 0` and `φ(s) = 1` and trivial integral coefficients, the twisted Alexander
polynomials of degree one are the unit multiples of `2 t - 1`. -/
theorem isGroupTwistedAlexanderPolynomial_baumslagSolitar_iff
    (φ : PresentedGroup ({FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 0)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (h0 : φ (PresentedGroup.of 0) = 1) (h1 : φ (PresentedGroup.of 1) = Multiplicative.ofAdd 1)
    (Δ : ℤ[T;T⁻¹]) :
    IsGroupTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ ↔
      Associated Δ (2 * T 1 - 1) :=
  TwistedAlexanderB.isGroupPolynomial_baumslagSolitar_iff φ h0 h1 Δ

/-- The image `t - 2` of `2 t - 1` under `t ↦ t⁻¹`, up to a unit, is not a twisted Alexander
polynomial of the Baumslag-Solitar group. -/
theorem not_isGroupTwistedAlexanderPolynomial_baumslagSolitar
    (φ : PresentedGroup ({FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 0)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (h0 : φ (PresentedGroup.of 0) = 1) (h1 : φ (PresentedGroup.of 1) = Multiplicative.ofAdd 1) :
    ¬ IsGroupTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 1 (T 1 - 2) :=
  TwistedAlexanderB.not_isGroupPolynomial_baumslagSolitar_reversed φ h0 h1

end Published3.GroupAlexanderSanity

end
