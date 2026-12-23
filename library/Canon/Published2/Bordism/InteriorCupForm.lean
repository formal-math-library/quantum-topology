/-
The cup product form of a surface with boundary.
-/
import Canon.Lemmas.Links2.Bordism.InteriorCupForm

/-!
# The cup product form of a surface with boundary

The cup product of two first cohomology classes of a compact oriented surface can be evaluated on
the surface if the classes vanish on the boundary. This gives a skew-symmetric nondegenerate form,
for which Lagrangian subspaces of the surface are taken.

## Main definition

* `Published2.Bordism.interiorCupForm S`: the form on the interior cohomology of the surface `S`.
-/

noncomputable section

namespace Published2.Bordism

open AlgebraicTopology BordismB Manifold
open scoped Manifold

/-- The **cup product form** `(a, b) ↦ ⟨a ∪ b, [S, ∂S]⟩` of the compact oriented surface `S`, on the
real cohomology classes of degree one that vanish on the boundary of `S`. If `φ` and `ψ` are
cocycles relative to the boundary, its value on their classes is the value of `φ ∪ ψ` on a
fundamental cycle of `S`. There is exactly one such form.

See more: cmr-classical-bv-theories p.39
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.85.
See more: Friedl, Algebraic topology I-VI, §100.2; Miller, Lectures on Algebraic Topology
Convention: the first source has the pairing of the Lefschetz duality on the image of the relative cohomology, for manifolds of any dimension; the second source has a closed manifold; on a surface with boundary the classes are those that vanish on the boundary, and coefficients are real; in `φ ∪ ψ` the cocycle `φ` is taken on the front face. -/
def interiorCupForm {M N : ClosedOrientedManifold 1} (S : BordismB M N) :
    LinearMap.BilinForm ℝ (interiorCohomology S 1) :=
  Exists.choose (ExistsUnique.exists (show ∃! ω : LinearMap.BilinForm ℝ (interiorCohomology S 1),
      ∀ z : singularChain S.carrier (1 + 1), IsFundamentalCycle S.orientation z →
        ∀ φ ψ : relativeCocycles ℝ S.carrier ℝ ((𝓡∂ 2).boundary S.carrier) 1,
          ω (interiorClass S 1 φ) (interiorClass S 1 ψ) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) z
    from existsUnique_cupForm S))

end Published2.Bordism
