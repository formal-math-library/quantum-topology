import Canon.Topology.Knot.Khovanov.Frobenius
import Canon.Topology.Knot.Khovanov.Diagram
import Mathlib.CategoryTheory.Monoidal.Action.Basic


noncomputable section

open Set CategoryTheory MonoidalCategory ClosedOrientedManifold
open scoped ContDiff TensorProduct CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe u

local notation "ℝ³" => (ℝ × ℝ) × ℝ

namespace Khovanov


def IsBoundaryFixingIsotopy (h : unitInterval → ℝ³ ≃ₜ ℝ³) : Prop :=
  Continuous (fun p : unitInterval × ℝ³ => h p.1 p.2) ∧ h 0 = Homeomorph.refl _ ∧
    ∀ t y, (y.1.2 = 0 ∨ y.1.2 = 1) → h t y = y


structure MarkedLink where
  n : ℕ
  marked : ℝ → ℝ³
  circle : Fin n → ℝ → ℝ³
  contDiff_marked : ContDiff ℝ ∞ marked
  contDiff_circle : ∀ i, ContDiff ℝ ∞ (circle i)
  periodic_marked : Function.Periodic marked 1
  periodic : ∀ i, Function.Periodic (circle i) 1
  deriv_marked_ne_zero : ∀ t, deriv marked t ≠ 0
  deriv_circle_ne_zero : ∀ i t, deriv (circle i) t ≠ 0
  marked_eq : ∀ s t, marked s = marked t → ∃ k : ℤ, t = s + k
  circle_eq : ∀ i j s t, circle i s = circle j t → i = j ∧ ∃ k : ℤ, t = s + k
  circle_ne_marked : ∀ i s t, circle i s ≠ marked t

def MarkedLink.Isotopic (L L' : MarkedLink) : Prop :=
  ∃ h : unitInterval → ℝ³ ≃ₜ ℝ³, Continuous (fun p : unitInterval × ℝ³ => h p.1 p.2) ∧
    h 0 = Homeomorph.refl _ ∧
    (∃ φ : ℝ ≃ₜ ℝ, (∀ s, φ (s + 1) = φ s + 1) ∧ ∀ s, h 1 (L.marked s) = L'.marked (φ s)) ∧
    ∃ σ : Fin L.n ≃ Fin L'.n, ∀ i, ∃ φ : ℝ ≃ₜ ℝ, (∀ s, φ (s + 1) = φ s + 1) ∧
      ∀ s, h 1 (L.circle i s) = L'.circle (σ i) (φ s)


structure GradedAModule extends GradedModule.{u} where
  [isAModule : Module (DualNumber GroundRing) carrier]
  [isScalarTower : IsScalarTower GroundRing (DualNumber GroundRing) carrier]
  eps_smul_mem : ∀ ⦃j : ℤ⦄ ⦃x : carrier⦄, x ∈ grading j →
    (DualNumber.eps : DualNumber GroundRing) • x ∈ grading (j - 2)

attribute [instance] GradedAModule.isAModule GradedAModule.isScalarTower

namespace GradedAModule

structure HomOfDegree (M N : GradedAModule.{u}) (i : ℤ) extends
    GradedModule.HomOfDegree M.toGradedModule N.toGradedModule i where
  map_eps_smul : ∀ x, toLinearMap ((DualNumber.eps : DualNumber GroundRing) • x) =
    (DualNumber.eps : DualNumber GroundRing) • toLinearMap x

instance category : Category GradedAModule.{u} where
  Hom M N := HomOfDegree M N 0
  id M := ⟨⟨LinearMap.id, fun j x hx => by rw [zero_add]; exact hx⟩, fun _ => rfl⟩
  comp := fun {X Y Z} (f : HomOfDegree X Y 0) (g : HomOfDegree Y Z 0) =>
    ⟨⟨g.toLinearMap ∘ₗ f.toLinearMap, fun j x hx => by
      have h := g.map_mem (f.map_mem hx); rw [zero_add, zero_add] at h; rw [zero_add]; exact h⟩,
      fun x => by
        change g.toLinearMap (f.toLinearMap _) = _ • g.toLinearMap (f.toLinearMap _)
        rw [f.map_eps_smul, g.map_eps_smul]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[inherit_doc category] def homToLinearMap {M N : GradedAModule.{u}} (f : M ⟶ N) :
    M.carrier →ₗ[GroundRing] N.carrier :=
  (show HomOfDegree M N 0 from f).toLinearMap

/-- An object of the category `A-mod`: a graded `A`-module, under a second name, so that the type
can carry the morphisms of `A-mod` (`AllDegrees.category`) beside those of `A-mod₀`. The two
categories have the same objects.

See more: khovanov-lauda-i p.25
See more: lauda-vazirani-crystals p.11 -/
structure AllDegrees : Type (u + 1) where
  toGradedAModule : GradedAModule.{u}

/-- Composing two finite sums of homogeneous homomorphisms of graded `A`-modules gives such a
sum. -/
theorem HomOfDegree.comp_mem_closure {M N P : GradedAModule.{u}}
    {f : M.carrier →ₗ[GroundRing] N.carrier} {g : N.carrier →ₗ[GroundRing] P.carrier}
    (hf : f ∈ AddSubgroup.closure {f | ∃ i, ∃ h : HomOfDegree M N i, h.toLinearMap = f})
    (hg : g ∈ AddSubgroup.closure {g | ∃ i, ∃ h : HomOfDegree N P i, h.toLinearMap = g}) :
    g ∘ₗ f ∈ AddSubgroup.closure {k | ∃ i, ∃ h : HomOfDegree M P i, h.toLinearMap = k} := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨a, φ, rfl⟩ := hf
    induction hg using AddSubgroup.closure_induction with
    | mem g hg =>
      obtain ⟨b, ψ, rfl⟩ := hg
      exact AddSubgroup.subset_closure ⟨b + a, ⟨⟨ψ.toLinearMap ∘ₗ φ.toLinearMap, fun j x hx => by
        rw [add_assoc]; exact ψ.map_mem (φ.map_mem hx)⟩, fun x => by
        change ψ.toLinearMap (φ.toLinearMap _) = _ • ψ.toLinearMap (φ.toLinearMap _)
        rw [φ.map_eps_smul, ψ.map_eps_smul]⟩, rfl⟩
    | zero => rw [LinearMap.zero_comp]; exact zero_mem _
    | add g₁ g₂ _ _ h₁ h₂ => rw [LinearMap.add_comp]; exact add_mem h₁ h₂
    | neg g _ h => rw [LinearMap.neg_comp]; exact neg_mem h
  | zero => rw [LinearMap.comp_zero]; exact zero_mem _
  | add f₁ f₂ _ _ h₁ h₂ => rw [LinearMap.comp_add]; exact add_mem h₁ h₂
  | neg f _ h => rw [LinearMap.comp_neg]; exact neg_mem h

/-- The category `A-mod`. Its objects are the graded `A`-modules. A morphism `M ⟶ N` is a finite
sum of homomorphisms of graded `A`-modules that are homogeneous of arbitrary degrees
(`HomOfDegree`): an element of the subgroup which these generate in the `R`-linear maps `M → N`.
Composition is composition of maps.

See more: khovanov-lauda-i p.25
See more: lauda-vazirani-crystals p.11
Convention: a morphism is its underlying `R`-linear map with the proof that it is such a sum; the negative of a homogeneous map being homogeneous, the generated subgroup is the set of finite sums. -/
instance AllDegrees.category : Category AllDegrees.{u} where
  Hom M N := AddSubgroup.closure {f : M.1.carrier →ₗ[GroundRing] N.1.carrier |
    ∃ i, ∃ h : HomOfDegree M.1 N.1 i, h.toLinearMap = f}
  id M := ⟨LinearMap.id, AddSubgroup.subset_closure
    ⟨0, ⟨⟨LinearMap.id, fun j x hx => by rw [zero_add]; exact hx⟩, fun _ => rfl⟩, rfl⟩⟩
  comp f g := ⟨g.1 ∘ₗ f.1, HomOfDegree.comp_mem_closure f.2 g.2⟩

/-- The underlying `R`-linear map of a morphism of `A-mod`. -/
def AllDegrees.homToLinearMap {M N : AllDegrees.{u}} (f : M ⟶ N) :
    M.1.carrier →ₗ[GroundRing] N.1.carrier :=
  f.1

end GradedAModule

end Khovanov
