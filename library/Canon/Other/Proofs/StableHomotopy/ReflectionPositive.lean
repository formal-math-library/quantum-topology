import Canon.Other.Proofs.StableHomotopy.AndersonDual
import Canon.Other.Proofs.StableHomotopy.BorelSpectrum
import Canon.Other.Proofs.StableHomotopy.HomotopyPullback

/-!
# Reflection positivity as a homotopy pullback

The bordism spectra of a symmetry type form a span `A ⟵ C' ⟶ γC`: `A` is the equivariant
`n`-dimensional one, `C` the `(n - 1)`-dimensional one, and `C'` an equivariant model of `γC`
which maps to both. A reflection positive theory is a class in the homotopy pullback of the
theories with reflection structure on `A` and the positive theories on `C` over the Hermitian
theories on `C'`. The positive theories `Map(C, Σ^(n+1) IZ(1))` map to the Hermitian ones
`Map(C', Σ^(n+1) IZ(1)^γ)` by applying `γ` and restricting along `C' ⟶ γC`, and the theories with
reflection structure by restricting along `C' ⟶ A`.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory

/-- Bordism data for reflection positivity: a span `A ⟵ C' ⟶ γC`. -/
abbrev RestrictionData := PositivitySpan gammaTwistFunctor

/-- The target `Σ^(n+1) IZ(1)` of invertible `n`-dimensional theories, for `J` in place of
`IZ(1)`. -/
abbrev theoryTarget (J : Spectrum) (n : ℕ) : Spectrum :=
  J.shift (n + 1)

/-- The target `Σ^(n+1) IZ(1)^γ` of theories with reflection structure, for `J` in place of
`IZ(1)`. -/
abbrev reflectionTarget (J : Spectrum) (n : ℕ) : BorelSpectrum TwoGroup :=
  gammaTwist (trivialBorel TwoGroup (theoryTarget J n))

/-- The isomorphism classes of continuous invertible `n`-dimensional theories with reflection
structure on the equivariant bordism spectrum `A`: equivariant homotopy classes of maps
`A → Σ^(n+1) IZ(1)^γ`, the components of the space of such maps.


-/
abbrev ReflectionTheoryClasses (A : BorelSpectrum TwoGroup) (J : Spectrum) (n : ℕ) :=
  BorelHomotopyClasses A (reflectionTarget J n)

/-- The isomorphism classes of continuous invertible reflection positive `n`-dimensional theories
on the bordism span `X`, that is, the components of the homotopy pullback of the theories with
reflection structure on `X.bulk` and the positive theories on `X.positive` over the Hermitian
theories on `X.boundary`: classes of a map `f : X.bulk → Σ^(n+1) IZ(1)^γ`, a map
`g : X.positive → Σ^(n+1) IZ(1)` and a homotopy from `X.incl ≫ f` to `X.proj ≫ γ g`, the latter
being the image of `g` under the map from positive to Hermitian theories.


-/
abbrev ReflectionPositiveTheoryClasses (X : RestrictionData) (J : Spectrum) (n : ℕ) :=
  HomotopyPullbackClasses (borelEquivalences TwoGroup) stableEquivalences X (theoryTarget J n)

/-- A class of maps into `Σ^(n+1) IZ(1)` is torsion: some positive multiple of it, formed by
concatenation in the loop coordinate of `Ω Σ` of the target, is trivial.

-/
def IsTorsionClass {B T : Spectrum} (u : HomotopyClasses B T) : Prop :=
  ∃ m : ℕ, 0 < m ∧
    ((Localization.Construction.lift
        (gammaTwistFunctor ⋙ Action.forget Spectrum TwoGroup ⋙ stableEquivalences.Q)
        (fun _ _ φ h => MorphismProperty.Q_inverts _ _ (gammaTwistFunctor_map_mem h))).map u) ≫
      stableEquivalences.Q.map ((T.shift 1).loopMultiple m) =
    stableEquivalences.Q.map (Spectrum.trivialMap (B.shift 1).loop (T.shift 1).loop)

end StableHomotopy

end Canon

end
