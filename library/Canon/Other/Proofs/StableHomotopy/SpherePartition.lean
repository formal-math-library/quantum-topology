import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereTarget
import Canon.Other.Proofs.StableHomotopy.StableSpan

/-!
# The partition function of the sphere

The `n`-sphere with the `Hₙ`-structure of the boundary of the disc is a fixed class of the
involution `β`, through the reflection in a spacetime coordinate. An `n`-dimensional theory with
reflection structure gives on it a torsor with involution, of Type P when it is the trivial one.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory

namespace StableSymmetryType

variable {P : StableSymmetryType} {n : ℕ}

namespace Splitting

variable (hn : 0 < n) (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn))

/-- The map of Borel spectra that is the base point in every level. -/
def trivialBorelMap {G : Type} [Group G] [Finite G] (E F : BorelSpectrum G) : E ⟶ F where
  hom := Spectrum.trivialMap E.V F.V
  comm g := Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun _ => ((F.ρ g).map_base q).symm)

/-- The comparison with the model of the sphere, as an isomorphism in the homotopy category of
Borel spectra. -/
def sphereTargetIso :
    (borelEquivalences TwoGroup).Q.obj (σ.theorySpan hn).bulk ≅
      (borelEquivalences TwoGroup).Q.obj
        ((P.sphereFibration n hn).borelTarget (σ.sphereSymmetry hn)) :=
  Localization.Construction.wIso (σ.toSphereTarget hn) (σ.borelEquivalences_toSphereTarget hn)

/-- The value on the sphere of a theory with reflection structure has Type P: it is the trivial
torsor with involution. The value is the composite of the sphere's class, carried from its model
back to `Σⁿ MTHₙ^β` by the equivalence `toSphereTarget`, with the theory; the trivial torsor,
that of the fibre of `exp` over a positive number, is the class of the map to the base point.


-/
def IsTypeP {J : Spectrum}
    (F : ReflectionTheoryClasses (σ.theorySpan hn).bulk J n) : Prop :=
  (borelEquivalences TwoGroup).Q.map (σ.sphereClass hn) ≫ (σ.sphereTargetIso hn).inv ≫ F =
    (borelEquivalences TwoGroup).Q.map (trivialBorelMap _ _)

end Splitting

end StableSymmetryType

end StableHomotopy

end Canon

end
