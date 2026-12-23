/-
Ambient isotopies that preserve a subset.
-/
import Canon.Published2.AmbientIsotopy.Supported

/-!
# Ambient isotopies that preserve a subset

An ambient isotopy of `M` preserves a subset `S` when all its stages are diffeomorphisms of the pair
`(M, S)`.  The points of `S` may move, but only inside `S`.

## Main definitions

All names are in the namespace `Published2.AmbientIsotopy`.

* `Preserves F S`: every stage of `F` maps the subset `S` onto itself.
* `IsIsotopicToIdPreserving I S Z g`: the map `g` is isotopic to the identity through
  diffeomorphisms that preserve `S` and fix all points of `Z`.
-/

open scoped Manifold

namespace Published2.AmbientIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An ambient isotopy `F` of `M` *preserves* the subset `S` if it is a family of diffeomorphisms of
the pair `(M, S)`: at every time `t` the diffeomorphism `F t` maps `S` onto `S`.

See more: hayden-sundberg-khovanov-homology-exotic p.15 -/
def Preserves (F : AmbientIsotopy I M) (S : Set M) : Prop :=
  ∀ t, F.stage t '' S = S

variable (I)

/-- The map `g : M → M` is *isotopic to the identity through diffeomorphisms of the pair* `(M, S)`
*relative to* `Z`: it is the stage at time `1` of a compactly supported ambient isotopy of `M` that
preserves `S` and never moves a point of `Z`.

See more: hayden-sundberg-khovanov-homology-exotic p.15
Convention: the source has no set `Z`, which is the case of the empty one; its manifold is compact, so every isotopy has compact support. -/
def IsIsotopicToIdPreserving (S Z : Set M) (g : M → M) : Prop :=
  ∃ F : AmbientIsotopy I M, F.IsCompactlySupportedIn Set.univ ∧ F.Preserves S ∧
    (∀ t, ∀ z ∈ Z, F.stage t z = z) ∧ F.stage 1 = g

end Published2.AmbientIsotopy
