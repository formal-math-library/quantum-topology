import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.LensSpace.Orientation
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Skein.LoopClass

/-!
# Surgery cores

A three-manifold with positive solid tori, and as many in space, such that off finitely many
points the complement of the cores in space is positively diffeomorphic to that in the manifold,
the two circle factors of the punctured tori being exchanged.

## Main definitions

* `Canon.Skein.SurgeryCores o`
* `Canon.Skein.SurgeryCores.spaceExcluded`, `Canon.Skein.SurgeryCores.excluded`: what is removed
  on either side.
* `Canon.Skein.SurgeryCores.IsNoncentral`: a homomorphism to `ℂˣ` is `±1` on no core.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Solid tori `τ` in a three-manifold and `T` in space, and a map `e` of the complement of the
cores of `T` and of finitely many points `Q` onto that of the cores of `τ` and of finitely many
points `P`, a positive diffeomorphism exchanging the circle factors of the punctured tori. -/
structure SurgeryCores (o : ManifoldOrientation (𝓡 3) M) where
  /-- The number of the solid tori. -/
  n : ℕ
  /-- The points removed from the manifold. -/
  P : Finset M
  /-- The points removed from space. -/
  Q : Finset (EuclideanSpace ℝ (Fin 3))
  /-- The solid tori in the manifold. -/
  τ : Fin n → Circle × ℂ → M
  /-- The solid tori in space. -/
  T : Fin n → Circle × ℂ → EuclideanSpace ℝ (Fin 3)
  /-- The diffeomorphism between the complements. -/
  e : EuclideanSpace ℝ (Fin 3) → M
  isLocalDiffeomorph_τ : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (τ i)
  injective_τ : ∀ i, Injective (τ i)
  isOrientationPreserving_τ : ∀ i, IsOrientationPreserving SolidTorus.orientation o (τ i)
  disjoint_τ : Pairwise fun i j => Disjoint (range (τ i)) (range (τ j))
  notMem_P : ∀ i p, τ i p ∉ P
  isLocalDiffeomorph_T : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i)
  injective_T : ∀ i, Injective (T i)
  isOrientationPreserving_T : ∀ i,
    IsOrientationPreserving SolidTorus.orientation (standardOrientation 3) (T i)
  disjoint_T : Pairwise fun i j => Disjoint (range (T i)) (range (T j))
  notMem_Q : ∀ i p, T i p ∉ Q
  isLocalDiffeomorphAt_e : ∀ x ∈ ((⋃ i, range fun z : Circle => T i (z, 0)) ∪ Q)ᶜ,
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e x
  preservesOrientationAt_e : ∀ x ∈ ((⋃ i, range fun z : Circle => T i (z, 0)) ∪ Q)ᶜ,
    PreservesOrientationAt (standardOrientation 3) o e x
  injOn_e : InjOn e ((⋃ i, range fun z : Circle => T i (z, 0)) ∪ Q)ᶜ
  image_e : e '' ((⋃ i, range fun z : Circle => T i (z, 0)) ∪ Q)ᶜ =
    ((⋃ i, range fun z : Circle => τ i (z, 0)) ∪ P)ᶜ
  exchange : ∀ i (z w : Circle) (r : ℝ), 0 < r →
    e (T i (z, r * (w : ℂ))) = τ i (w, r * starRingEnd ℂ (z : ℂ))

namespace SurgeryCores

variable {o : ManifoldOrientation (𝓡 3) M} (S : SurgeryCores o)

/-- The cores in space and the finitely many excepted points. -/
def spaceExcluded : Set (EuclideanSpace ℝ (Fin 3)) :=
  (⋃ i, range fun z : Circle => S.T i (z, 0)) ∪ S.Q

/-- The cores in the manifold and the finitely many excepted points. -/
def excluded : Set M :=
  (⋃ i, range fun z : Circle => S.τ i (z, 0)) ∪ S.P

/-- The curves parallel to the cores in the manifold have values other than `±1` under `h`. -/
def IsNoncentral {x₀ : M} (h : FundamentalGroup M x₀ →* ℂˣ) : Prop :=
  ∀ i (z : ℂ) g, LoopRepresents (fun t => S.τ i (Circle.exp (2 * Real.pi * t), z)) g →
    ¬(h g = 1 ∨ h g = -1)

end SurgeryCores

end Canon.Skein
