/-
Symplectic geometry of complex submanifolds with a Kähler potential.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler

/-!
# Submanifolds with the form of a Kähler potential

A smooth function `Φ` on a complex vector space has the two-form `-ddᶜΦ` with the primitive `-dᶜΦ`.
Where it is positive, `Φ` is a Kähler potential.  Submanifolds of the vector space get the
restricted forms.  For `Φ = ‖y‖² / 4` these are the notions of `EmbeddedKahler`.

## Main definitions

* `KahlerPotential.liouvilleForm Φ`, `KahlerPotential.kahlerForm Φ`.
* `KahlerPotential.IsCompactExactLagrangian Φ Y L`.
* `KahlerPotential.AreHamiltonianIsotopic Φ Y L L'`.
* `KahlerPotential.IsExactSymplectomorphism Φ Y f`, `KahlerPotential.AreHamiltonianIsotopicMaps`.
-/

open EmbeddedKahler Set
open scoped ContDiff

noncomputable section

namespace KahlerPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The one-form `-dᶜΦ` of the function `Φ` at `y`, which is `-dΦ(i v)` on the vector `v`. -/
def liouvilleForm (Φ : E → ℝ) (y v : E) : ℝ :=
  -fderiv ℝ Φ y (Complex.I • v)

/-- The two-form `-ddᶜΦ` of the function `Φ` at `y`: the exterior derivative of the one-form
`-dᶜΦ`.

See more: seidel-smith-link-invariant-symplectic p.21 ; seidel-smith-link-invariant-symplectic p.37 -/
def kahlerForm (Φ : E → ℝ) (y v w : E) : ℝ :=
  fderiv ℝ (fun z => liouvilleForm Φ z w) y v - fderiv ℝ (fun z => liouvilleForm Φ z v) y w

/-- The smooth function `Φ` is a Kähler potential on the vector space: its two-form `-ddᶜΦ` is
positive on `v` and `i v`, for every vector `v ≠ 0`. -/
structure IsKahlerPotential (Φ : E → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ Φ
  pos : ∀ y v, v ≠ 0 → 0 < kahlerForm Φ y v (Complex.I • v)

/-- The subset `Y` of the vector space, which has finite dimension, is a symplectic submanifold for
the form `-ddᶜΦ` of the smooth function `Φ`. -/
structure IsSymplecticSubmanifold (Φ : E → ℝ) (Y : Set E) : Prop where
  finiteDimensional : FiniteDimensional ℂ E
  contDiff : ContDiff ℝ ∞ Φ
  exists_isSubmanifold : ∃ d : ℕ, HigherBord.IsSubmanifold d Y
  nondegenerate : ∀ y ∈ Y, ∀ v ∈ tangent Y y,
    (∀ w ∈ tangent Y y, kahlerForm Φ y v w = 0) → v = 0

/-- The subset `L` is a compact exact Lagrangian submanifold of the submanifold `Y` with the form
`-ddᶜΦ` and its primitive `-dᶜΦ`: a compact submanifold inside `Y` of half the dimension, on which
the form vanishes and the primitive is the differential of a function.

See more: seidel-smith-link-invariant-symplectic p.31
Convention: the submanifolds have no boundary and need not be connected; the function is taken smooth on the whole space, as any smooth function on a compact submanifold extends. -/
structure IsCompactExactLagrangian (Φ : E → ℝ) (Y L : Set E) : Prop where
  isSymplecticSubmanifold : IsSymplecticSubmanifold Φ Y
  subset : L ⊆ Y
  isCompact : IsCompact L
  exists_isSubmanifold : ∃ d : ℕ, HigherBord.IsSubmanifold d L ∧
    ∀ y ∈ L, Module.finrank ℝ (tangent Y y) = 2 * d
  kahlerForm_eq_zero : ∀ y ∈ L, ∀ v ∈ tangent L y, ∀ w ∈ tangent L y, kahlerForm Φ y v w = 0
  exists_primitive : ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
    ∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ f y v = liouvilleForm Φ y v

/-- The family `Θ` is, for times in `[0, 1]`, the flow on the submanifold `Y` with the form `-ddᶜΦ`
of the smooth time dependent function `H`, whose support need not be compact. -/
structure IsExactHamiltonianIsotopy (Φ : E → ℝ) (Y : Set E) (H : ℝ → E → ℝ) (Θ : ℝ → E → E) :
    Prop where
  isSymplecticSubmanifold : IsSymplecticSubmanifold Φ Y
  contDiffOn : ContDiffOn ℝ ∞ (Function.uncurry H) (univ ×ˢ Y)
  map_zero : ∀ y ∈ Y, Θ 0 y = y
  bijOn : ∀ s ∈ Icc (0 : ℝ) 1, BijOn (Θ s) Y Y
  exists_velocity : ∀ y ∈ Y, ∀ s ∈ Icc (0 : ℝ) 1, ∃ V ∈ tangent Y (Θ s y),
    HasDerivWithinAt (fun r => Θ r y) V (Icc 0 1) s ∧
      ∀ w ∈ tangent Y (Θ s y), kahlerForm Φ (Θ s y) V w = fderivWithin ℝ (H s) Y (Θ s y) w

/-- The family `Θ` is a Hamiltonian isotopy of the submanifold `Y` with the form `-ddᶜΦ`: the flow
of the time dependent function `H`, which has compact support. -/
def IsHamiltonianFlow (Φ : E → ℝ) (Y : Set E) (H : ℝ → E → ℝ) (Θ : ℝ → E → E) : Prop :=
  IsExactHamiltonianIsotopy Φ Y H Θ ∧ HasCompactlySupportedPath Y H

/-- The subsets `L` and `L'` of the submanifold `Y` with the form `-ddᶜΦ` are Hamiltonian isotopic:
the time one map of the flow of a time dependent function of compact support carries `L` onto `L'`.

See more: seidel-smith-link-invariant-symplectic p.31 -/
def AreHamiltonianIsotopic (Φ : E → ℝ) (Y L L' : Set E) : Prop :=
  L ⊆ Y ∧ ∃ (H : ℝ → E → ℝ) (Θ : ℝ → E → E), IsHamiltonianFlow Φ Y H Θ ∧ Θ 1 '' L = L'

/-- The map `f` restricts to an exact symplectomorphism of the submanifold `Y` with the form
`-ddᶜΦ`: a diffeomorphism that preserves the form and changes its primitive `-dᶜΦ` by the
differential of a function.

See more: seidel-smith-link-invariant-symplectic p.31 -/
structure IsExactSymplectomorphism (Φ : E → ℝ) (Y : Set E) (f : E → E) : Prop where
  isSymplecticSubmanifold : IsSymplecticSubmanifold Φ Y
  contDiffOn : ContDiffOn ℝ ∞ f Y
  exists_inverse : ∃ g : E → E, InvOn g f Y Y ∧ ContDiffOn ℝ ∞ g Y
  kahlerForm_map : ∀ y ∈ Y, ∀ v ∈ tangent Y y, ∀ w ∈ tangent Y y,
    kahlerForm Φ (f y) (fderivWithin ℝ f Y y v) (fderivWithin ℝ f Y y w) = kahlerForm Φ y v w
  exists_primitive : ∃ k : E → ℝ, ContDiffOn ℝ ∞ k Y ∧ ∀ y ∈ Y, ∀ v ∈ tangent Y y,
    liouvilleForm Φ (f y) (fderivWithin ℝ f Y y v) - liouvilleForm Φ y v = fderivWithin ℝ k Y y v
  bijOn : BijOn f Y Y

/-- The exact symplectomorphisms `f` and `f'` of the submanifold `Y` with the form `-ddᶜΦ` are
Hamiltonian isotopic: on `Y` the map `f'` is `f` followed by the time one map of the flow of a time
dependent function with any support.

See more: seidel-smith-link-invariant-symplectic p.31 ; seidel-smith-link-invariant-symplectic p.22 -/
def AreHamiltonianIsotopicMaps (Φ : E → ℝ) (Y : Set E) (f f' : E → E) : Prop :=
  IsExactSymplectomorphism Φ Y f ∧ ∃ (H : ℝ → E → ℝ) (Θ : ℝ → E → E),
    IsExactHamiltonianIsotopy Φ Y H Θ ∧ ∀ y ∈ Y, Θ 1 (f y) = f' y

end KahlerPotential
