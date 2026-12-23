import Canon.Geometry.Hyperbolic.Model
import Canon.Skein.Teichmuller.Higher.Triangulation


noncomputable section

namespace Hyperboloid

def mostlyMinusPairing : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => x 0 * y 0 - x 1 * y 1 - x 2 * y 2)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)



@[simp] theorem mostlyMinusPairing_apply (x y : Fin 3 → ℝ) :
    mostlyMinusPairing x y = x 0 * y 0 - x 1 * y 1 - x 2 * y 2 := rfl


def futureNullCone : Set (Fin 3 → ℝ) := {x | mostlyMinusPairing x x = 0 ∧ 0 < x 0}

def horocycle (x : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {ξ | ξ ∈ (SpaceForm.quadricSheet (-1 : SignType) 2) ∧ mostlyMinusPairing ξ x = 1}

def horoball (x : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {ξ | ξ ∈ (SpaceForm.quadricSheet (-1 : SignType) 2) ∧ mostlyMinusPairing ξ x < 1}

def idealGeodesic (x x' : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  (SpaceForm.quadricSheet (-1 : SignType) 2) ∩ (Submodule.span ℝ {x, x'} : Set (Fin 3 → ℝ))

def IsHorocycleSignedDist (x x' : Fin 3 → ℝ) (r : ℝ) : Prop :=
  ∃ p ∈ horocycle x ∩ idealGeodesic x x', ∃ q ∈ horocycle x' ∩ idealGeodesic x x',
    Real.cosh r = mostlyMinusPairing p q ∧ (0 ≤ r ↔ q ∉ horoball x)

open Classical in
def horocycleSignedDist (x x' : Fin 3 → ℝ) : ℝ :=
  if h : ∃! r, IsHorocycleSignedDist x x' r then h.exists.choose else 0

structure FuchsianAction (π : Type*) [Group π] where
  toHom : π →* (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)
  det_eq_one : ∀ g, LinearMap.det (toHom g : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = 1
  pairing_apply : ∀ g x y, mostlyMinusPairing (toHom g x) (toHom g y) = mostlyMinusPairing x y
  apply_mem : ∀ g, ∀ ξ ∈ (SpaceForm.quadricSheet (-1 : SignType) 2),
    toHom g ξ ∈ (SpaceForm.quadricSheet (-1 : SignType) 2)
  eq_one_of_apply_eq : ∀ g, ∀ ξ ∈ (SpaceForm.quadricSheet (-1 : SignType) 2),
    toHom g ξ = ξ → g = 1
  finite_setOf : ∀ K ⊆ (SpaceForm.quadricSheet (-1 : SignType) 2), IsCompact K →
    {g | (toHom g '' K ∩ K).Nonempty}.Finite

namespace FuchsianAction

variable {π : Type*} [Group π] (ρ : FuchsianAction π)

def cuspVectors : Set (Fin 3 → ℝ) := {x | x ∈ futureNullCone ∧ ∃ g ≠ 1, ρ.toHom g x = x}

structure Decoration where
  vectors : Set (Fin 3 → ℝ)
  subset_cuspVectors : vectors ⊆ ρ.cuspVectors
  existsUnique_smul_mem : ∀ x ∈ ρ.cuspVectors, ∃! t : ℝ, 0 < t ∧ t • x ∈ vectors
  apply_mem : ∀ g, ∀ x ∈ vectors, ρ.toHom g x ∈ vectors

variable {ρ}

open Classical in
def Decoration.vectorOn (d : ρ.Decoration) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if h : ∃ t : ℝ, 0 < t ∧ t • x ∈ d.vectors then h.choose • x else 0

variable (ρ) in
structure IdealTriangulationLift (Γ : TrivalentRibbonGraph) where
  corner : Γ.Vertex → Fin 3 → Fin 3 → ℝ
  corner_mem : ∀ v k, corner v k ∈ ρ.cuspVectors
  pairing_pos : ∀ v k, 0 < mostlyMinusPairing (corner v k) (corner v (k + 1))
  pair_ne : ∀ p, Γ.pair p ≠ p
  exists_glue : ∀ p, Γ.pair p ≠ p → ∃ g, ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
    ρ.toHom g (corner p.1 p.2) = s • corner (Γ.pair p).1 ((Γ.pair p).2 + 1) ∧
    ρ.toHom g (corner p.1 (p.2 + 1)) = t • corner (Γ.pair p).1 (Γ.pair p).2
  cover : ∀ ξ ∈ (SpaceForm.quadricSheet (-1 : SignType) 2), ∃ v g,
    ∃ c : Fin 3 → ℝ, (∀ k, 0 ≤ c k) ∧ ρ.toHom g ξ = ∑ k, c k • corner v k
  eq_of_interior : ∀ v w g (c c' : Fin 3 → ℝ), (∀ k, 0 < c k) → (∀ k, 0 < c' k) →
    ρ.toHom g (∑ k, c k • corner v k) = ∑ k, c' k • corner w k → v = w ∧ g = 1

end FuchsianAction

structure FuchsianAction.IsPuncturedFiniteArea {π : Type*} [Group π] (ρ : FuchsianAction π) :
    Prop where
  fg : Group.FG π
  exists_cuspOrbits : ∃ F : Set (Fin 3 → ℝ), F.Finite ∧ F.Nonempty ∧ F ⊆ ρ.cuspVectors ∧
    ∀ x ∈ ρ.cuspVectors, ∃ g, ∃ y ∈ F, ∃ t : ℝ, 0 < t ∧ ρ.toHom g x = t • y
  exists_idealCover : ∃ D : Set (Fin 3 → Fin 3 → ℝ), D.Finite ∧
    (∀ c ∈ D, ∀ k, c k ∈ ρ.cuspVectors ∧ 0 < mostlyMinusPairing (c k) (c (k + 1))) ∧
    ∀ ξ ∈ (SpaceForm.quadricSheet (-1 : SignType) 2), ∃ c ∈ D, ∃ g,
      ∃ a : Fin 3 → ℝ, (∀ k, 0 ≤ a k) ∧ ρ.toHom g ξ = ∑ k, a k • c k

structure PuncturedFuchsianAction (π : Type*) [Group π] extends FuchsianAction π where
  isPuncturedFiniteArea : toFuchsianAction.IsPuncturedFiniteArea

end Hyperboloid
