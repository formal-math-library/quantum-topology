/-
The sutured Floer homology of a sutured manifold and its summands for the Spin^c structures.
-/
import Canon.Sutured.Floer

/-!
# Sutured Floer homology and its summands

The sutured Floer homology of `(M, γ)` is computed on an admissible balanced diagram with a coherent
system of orientations.  It consists of a group `SFH(M, γ)` and of a group `SFH(M, γ, s)` for every
relative `Spin^c` structure `s`, all of them known up to isomorphism.
`Sutured.SuturedManifold.IsSFH` leaves the diagram and the system open; here both are given, so that
the groups of two sutured manifolds can be compared for systems that belong together.

## Main definitions

* `StatementNotions.IsSuturedFloerHomology or A B`: the groups `A` and `B s` are `SFH(M, γ)` and
  `SFH(M, γ, s)`, computed with the system `or`.
-/

open scoped Manifold ContDiff
open Set Sutured

namespace StatementNotions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The group `A` and the groups `B s` are the *sutured Floer homology* of `(M, γ)` for the coherent
system `or` of orientations: `A` is `SFH(M, γ)`, and `B s` is `SFH(M, γ, s)` for the relative
`Spin^c` structure `s`.  They are computed on the admissible balanced diagram `D`, with data `T` for
nearly symmetric structures: for a generic path of structures `A` is isomorphic to the homology of
all generators and `B s`, for every `s`, to that of the generators with structure `s`.

See more: juhasz-holomorphic-discs-sutured p.18 ; juhasz-holomorphic-discs-sutured p.17
Convention: a relation up to isomorphism, relative to a diagram and a coherent system, which the source chooses and fixes: that all diagrams have the same groups is its invariance theorem, and over ℤ another system can give others; the empty manifold, whose diagrams take no data, is left out. -/
def IsSuturedFloerHomology {D : BalancedDiagram γ} [Nonempty D.Surface]
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (or : T.Orientations)
    (A : ModuleCat.{0} ℤ) (B : γ.Spinc → ModuleCat.{0} ℤ) : Prop :=
  D.IsAdmissible ∧ T.HoldsForGenericPath fun J =>
    Nonempty (T.homology J or univ ≃+ A) ∧ ∀ s, Nonempty (T.spincHomology J or s ≃+ B s)

end StatementNotions
