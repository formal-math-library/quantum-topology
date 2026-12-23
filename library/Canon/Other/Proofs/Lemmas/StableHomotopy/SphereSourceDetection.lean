import Canon.Other.Proofs.Lemmas.StableHomotopy.AndersonDualGroups
import Canon.Other.Proofs.Lemmas.StableHomotopy.FixedOrthogonality
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereSourceAction

/-!
# Detection of classes on the source of the family of spheres

A class from the source of the family of `n`-spheres to `Σ^(n+1) IZ(1)^γ` is trivial as soon as it
is trivial on a Borel spectrum with a fixed bottom group that maps onto the bottom group of the
source.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum
open StableSymmetryType.Splitting (trivialBorelMap)

namespace StableSymmetryType.Splitting

variable {P : StableSymmetryType} {n : ℕ} (hn : 0 < n)
  (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn)) {J : Spectrum} {X : BorelSpectrum TwoGroup}

/-- A class on the source of the family of spheres that dies on a spectrum mapping onto its
bottom group, with that group fixed, is trivial. -/
theorem eq_trivial_of_comp_borelSource (hJ : IsAndersonDual J)
    (κ : X ⟶ (P.sphereFibration n hn).borelSource (σ.sphereSymmetry hn))
    (u : BorelHomotopyClasses ((P.sphereFibration n hn).borelSource (σ.sphereSymmetry hn))
      (gammaTwist (trivialBorel TwoGroup (J.shift (n + 1)))))
    (hX : ∀ k < (n : ℤ), Subsingleton (X.V.StableHomotopyGroup k))
    (hκ : Function.Surjective (stableHomotopyMap κ.hom n))
    (hXfix : ∀ g c, stableHomotopyMap (show X.V ⟶ X.V from X.ρ g) n c = c)
    (h : (borelEquivalences TwoGroup).Q.map κ ≫ u =
      (borelEquivalences TwoGroup).Q.map (trivialBorelMap X _)) :
    u = (borelEquivalences TwoGroup).Q.map (trivialBorelMap _ _) := by
  refine eq_trivial_of_comp_eq_trivial κ u hX (fun k hk => ?_) hκ hXfix
    (fun g c => σ.stableHomotopyMap_borelSource_succ hn g rfl c)
    (fun k hk => hJ.subsingleton_gammaTwist hk)
    (fun c hc => hJ.eq_zero_of_invariant (g := Multiplicative.ofAdd 1) (by decide) c (hc _)) h
  refine (P.sphereFibration n hn).subsingleton_sphereSource ?_
  rw [Fintype.card_coe]
  simp [stageCoords]
  omega

end StableSymmetryType.Splitting

end StableHomotopy

end Canon

end
