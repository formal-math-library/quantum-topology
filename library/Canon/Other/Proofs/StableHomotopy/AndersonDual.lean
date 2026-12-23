import Canon.Other.Proofs.StableHomotopy.HomotopyFibre
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The Anderson dual of the sphere spectrum

The spectrum `IC^×` is characterised by the functorial bijection of `[B, IC^×]` with the
characters of `π₀ B`; the Anderson dual `IZ(1)` is the homotopy fibre of the exponential map to
it from the Eilenberg–MacLane spectrum of the complex numbers.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

namespace Spectrum

/-- The map induced on stable homotopy by a morphism of the stable homotopy category. -/
def stableHomotopyFunctor (k : ℤ) : stableEquivalences.Localization ⥤ Type :=
  Localization.Construction.lift
    { obj := fun E : Spectrum => E.StableHomotopyGroup k
      map := fun φ => ↾(stableHomotopyMap φ k)
      map_id := fun E => by ext c; simp [stableHomotopyMap_id]
      map_comp := fun φ ψ => by ext c; simp [stableHomotopyMap_comp] }
    fun _ _ φ h => (isIso_iff_bijective _).2 (h k)

/-- The map of `k`th stable homotopy induced by a homotopy class of maps. -/
def inducedMap {E F : Spectrum} (u : HomotopyClasses E F) (k : ℤ) :
    E.StableHomotopyGroup k → F.StableHomotopyGroup k :=
  fun c => ((stableHomotopyFunctor k).map u : _) c

/-- A function on stable homotopy in degree `k` is additive if it takes the concatenation of two
loops of one stage, in their first coordinate, to the sum of the values. Since any two classes
are represented at a common stage of positive dimension, these are the group homomorphisms. -/
def IsAdditive {A : Type} [Add A] (E : Spectrum) (k : ℤ)
    (χ : E.StableHomotopyGroup k → A) : Prop :=
  ∀ (n m : ℕ) (h : ((m + 1 : ℕ) : ℤ) = n + k)
    (f g : Ω^ (Fin (m + 1)) (E.space n) (E.base n)),
    χ (.mk ⟨n, m + 1, h, GenLoop.transAt 0 f g⟩) =
      χ (.mk ⟨n, m + 1, h, f⟩) + χ (.mk ⟨n, m + 1, h, g⟩)

end Spectrum

open Spectrum

/-- `H` is the Eilenberg–MacLane spectrum of the abelian group `A`, by the additive bijection
`ι` of its zeroth stable homotopy with `A`; its other stable homotopy groups are trivial. -/
def IsEilenbergMacLane (A : Type) [AddCommGroup A] (H : Spectrum)
    (ι : H.StableHomotopyGroup 0 → A) : Prop :=
  H.IsAdditive 0 ι ∧ Function.Bijective ι ∧
    ∀ k : ℤ, k ≠ 0 → Subsingleton (H.StableHomotopyGroup k)

/-- `K` is the spectrum `IC^×`, by the character `θ` of its zeroth stable homotopy: for every
spectrum `B`, sending a homotopy class `u` to the character `θ ∘ π₀ u` is a bijection of
`[B, K]` with the homomorphisms from `π₀ B` to the group `ℂ^×`.

-/
def IsCharacterDual (K : Spectrum) (θ : K.StableHomotopyGroup 0 → Additive ℂˣ) : Prop :=
  K.IsAdditive 0 θ ∧ ∀ B : Spectrum,
    Set.BijOn (fun u : HomotopyClasses B K => θ ∘ inducedMap u 0) Set.univ
      {χ | B.IsAdditive 0 χ}

/-- `J` is the Anderson dual `IZ(1)` of the sphere spectrum: it is isomorphic in the stable
homotopy category to the homotopy fibre of a map `exp : HC → IC^×` that is the exponential on
zeroth stable homotopy. The kernel of the exponential of `ℂ` is `Z(1) = 2πi ℤ`.

-/
def IsAndersonDual (J : Spectrum) : Prop :=
  ∃ (H K : Spectrum) (e : H ⟶ K) (ι : H.StableHomotopyGroup 0 → ℂ)
    (θ : K.StableHomotopyGroup 0 → Additive ℂˣ),
    IsEilenbergMacLane ℂ H ι ∧ IsCharacterDual K θ ∧
      (∀ c, ((θ (stableHomotopyMap e 0 c)).toMul : ℂ) = Complex.exp (ι c)) ∧
      Nonempty (stableEquivalences.Q.obj J ≅ stableEquivalences.Q.obj (homotopyFibre e))

end StableHomotopy

end Canon

end
