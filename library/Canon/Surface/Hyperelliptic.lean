/-
The hyperelliptic involution of a closed oriented surface, as a mapping class.
-/
import Canon.Surface.ClosedOriented
import Canon.Surface.MappingClassGroup

/-!
# The hyperelliptic involution

Let `S` be a closed oriented surface of genus `g`.  An orientation-preserving diffeomorphism of
`S` is hyperelliptic when it has order two and exactly `2 g + 2` fixed points; in genus two these
are six points.  A mapping class of `S` is a hyperelliptic involution when it is the class of
such a diffeomorphism.

## Main definitions

* `Surface.IsHyperellipticDiffeo Sg τ`: the orientation-preserving diffeomorphism `τ` of the
  closed oriented surface `Sg` is an involution with exactly `2 g + 2` fixed points.
* `Surface.IsHyperellipticInvolution Sg c`: the mapping class `c` is the class of such a
  diffeomorphism.
-/

open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- An orientation-preserving diffeomorphism `τ` of a closed oriented surface of genus `g` is
*hyperelliptic* if `τ ∘ τ` is the identity and `τ` has exactly `2 g + 2` fixed points. -/
def IsHyperellipticDiffeo {g : ℕ} (Sg : ClosedOriented S g)
    (τ : diffeoGroup Sg.orientation (∅ : Set S)) : Prop :=
  (∀ x, (τ : S ≃ₜ S) ((τ : S ≃ₜ S) x) = x) ∧
    (Function.fixedPoints (τ : S ≃ₜ S)).ncard = 2 * g + 2

/-- A mapping class `c` of a closed oriented surface of genus `g` is a *hyperelliptic
involution* if it is the class of an orientation-preserving diffeomorphism `τ` such that
`τ ∘ τ` is the identity and `τ` has exactly `2 g + 2` fixed points.  In genus two these are six
fixed points.

See more: standard textbooks
See more: freedman-walker-wang p.2
Convention: stated in every genus `g`, with `2 g + 2` fixed points, the number that the Riemann–Hurwitz formula gives an involution whose orbit space is a sphere: six in genus two, the case of the source, and four for the elliptic involution in genus one; a predicate on mapping classes, so that no representative is chosen. -/
def IsHyperellipticInvolution {g : ℕ} (Sg : ClosedOriented S g)
    (c : Mod Sg.orientation (∅ : Set S)) : Prop :=
  ∃ τ : diffeoGroup Sg.orientation (∅ : Set S),
    IsHyperellipticDiffeo Sg τ ∧ (QuotientGroup.mk τ : Mod Sg.orientation (∅ : Set S)) = c

end Surface
