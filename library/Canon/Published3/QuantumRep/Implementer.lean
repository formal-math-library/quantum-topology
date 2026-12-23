/-
Automorphisms of the state space of a surface that implement a diffeomorphism.
-/
import Canon.WRT.BHMVSpace
import Canon.Surface.MappingClassGroup

/-!
# Implementers of diffeomorphisms

The theory of Blanchet, Habegger, Masbaum and Vogel attaches to a closed oriented surface `F` a
vector space, on which every framed link `L` of `F × ℝ` acts by an operator. The automorphism that
the theory attaches to the mapping cylinder of a diffeomorphism `f` of `F` conjugates the operator
of `L` to that of the image of `L` under `f × id`. This determines the automorphism up to a scalar
whenever the operators span all endomorphisms.

## Main definitions

* `Published3.QuantumRep.Implements s A f T`: the automorphism `T` has this property.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.QuantumRep

open Skein _root_.WRT

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The linear automorphism `T` of the space of the Heegaard splitting `s` *implements* the
orientation-preserving diffeomorphism `f` of `F`: for every framed link `L` of `F × ℝ`,
`T ∘ op(L) ∘ T⁻¹ = op(f(L))`, where `op` is the operator of a link and `f(L)` is the image of `L`
under `f × id`.

See more: freedman-walker-wang p.10
See more: standard textbooks
Convention: the space is the skein form `BHMVSpace` at the unit `A`, for any complex unit; a diffeomorphism is taken in place of its mapping class, on which the condition depends; every scalar multiple of `T` implements `f` as well. -/
def Implements (s : HeegaardSplitting oF g) (A : ℂˣ) (f : Surface.diffeoGroup oF (∅ : Set F))
    (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) : Prop :=
  ∀ L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
    (L' : Set (F × ℝ)) = Prod.map (f : F ≃ₜ F) id '' (L : Set (F × ℝ)) →
      T.conj (skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L)) =
        skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L')

end Published3.QuantumRep
