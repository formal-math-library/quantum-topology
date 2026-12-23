import Canon.Other.Proofs.StableHomotopy.StableSpan
import Canon.Other.Proofs.Lemmas.StableHomotopy.BoundarySpan
import Canon.Other.Proofs.Lemmas.StableHomotopy.StableSplitting

/-!
# The restriction of a stable theory to a reflection positive one

The leg `boundary ⟶ MTH^β` of the stable span is an equivalence and the other leg ends in `γ MTH`,
so a stable theory is a reflection positive theory on the stable span. Restricted along the
stabilisation from dimension `n` it gives a reflection positive theory in dimension `n`.

## Main definitions

* `Canon.StableHomotopy.StableSymmetryType.Splitting.stableRestriction`: the map from stable
  theories to reflection positive ones, on components.
-/

noncomputable section

namespace Canon.StableHomotopy.StableSymmetryType.Splitting

open CategoryTheory

variable {P : StableSymmetryType} {n : ℕ} (hn : 0 < n)
  (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn))

instance : stableEquivalences.ContainsIdentities :=
  ⟨fun E k => Spectrum.stableHomotopyMap_id (E := E) k ▸ Function.bijective_id⟩

instance : (borelEquivalences TwoGroup).ContainsIdentities :=
  ⟨fun X => stableEquivalences.id_mem X.V⟩

/-- The map behind the isomorphism (8.22), `[MTH, Σ^(n+1) IZ(1)]` to the isomorphism classes of
reflection positive theories in dimension `n`, which (8.18) induces on `π₀`: the positive part of
the image of `u` is the composite of `Σⁿ⁻¹ MTHₙ₋₁ → MTH` with `u`, its part with reflection
structure that of the second map of the splitting with the `γ`-twist of `u`, and the homotopy
between the two on the boundary is the one that the commuting squares of the stabilisation give.


-/
def stableRestriction {J : Spectrum}
    (u : HomotopyClasses P.stableBordismSpectrum (J.shift (n + 1))) :
    ReflectionPositiveTheoryClasses (σ.theorySpan hn) J n :=
  HomotopyPullbackClasses.restrict (σ.stabilisation hn)
    (HomotopyPullbackClasses.ofPositive (fun _ _ _ hg => gammaTwistFunctor_map_mem hg)
      (σ.stableSpan_incl_mem_borelEquivalences hn) u)

end Canon.StableHomotopy.StableSymmetryType.Splitting

end
