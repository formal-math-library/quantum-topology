import Mathlib.Topology.Homotopy.HomotopyGroup
import Canon.Topology.OrthonormalFrameBundle

/-!
# The classifying pair of a homomorphism to the orthogonal group

For a group `G` with a homomorphism `χ : G → O(n)`, the classifying space `BG = EG/G` carries
the vector bundle `ζ_χ = (ℝⁿ × EG)/G`. Instead of constructing `EG`, this file says when a
space `X` with a rank `n` bundle `E` with inner product is such a pair, by means of a weakly
contractible principal `G`-bundle over `X` mapping equivariantly to the orthonormal frames
of `E`.

## Main definitions

* `Bundle.IsClassifyingReduction χ pr φ`: `pr : P → X` is a principal `G`-bundle with weakly
  contractible total space and `φ` is a continuous map over `X` from `P` to the total space
  of `Bundle.orthonormalFrameBundle n E` with `φ (g • p) = χ g • φ p`.
-/

namespace Bundle

variable {G P X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace X] {n : ℕ} {E : X → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The data `pr : P → X` and `φ` from `P` to the frames of `E` exhibit the space `X` with
its vector bundle `E` of rank `n` with inner product as the classifying space `BG` with the
bundle `ζ_χ` determined by `χ : G → O(n)`, with `P` in the role of `EG`: `pr` is a principal
`G`-bundle, `P` is weakly contractible (non-empty, with all homotopy groups and the set of
path components trivial at every base point), and `φ` is a continuous map over `X` to the
bundle of orthonormal frames of `E` with `φ (g • p) = χ g • φ p`. The map
`(c, p) ↦ ∑ i, c i • (φ p).basis i` from `ℝⁿ × P` is then onto the total space of `E`, and two
pairs have the same image exactly when they lie in one orbit of the diagonal action of `G`.

See more: lurie-classification-tft-cobordism-hypothesis p.46
See more: calaque-scheimbauer-infinity-n-cobordisms p.69
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.102.
See more: Rognes, Spectral Sequences, Proposition 4.3.11; Cohen, Bundles, Homotopy, and Manifolds;
Sossinsky, Topology-2
Convention: G is any group with a topology, a topological group in the sources, and χ any homomorphism, continuous when G is a topological group; the total space P is only asked to be weakly contractible with a locally trivial free action, not to be a G-CW complex. -/
def IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (pr : P → X)
    (φ : P → (orthonormalFrameBundle n E).TotalSpace) : Prop :=
  IsPrincipalBundle G pr ∧
    (Nonempty P ∧ ∀ (k : ℕ) (p : P), Subsingleton (HomotopyGroup.Pi k P p)) ∧
    Continuous φ ∧ (∀ p, (orthonormalFrameBundle n E).proj (φ p) = pr p) ∧
    ∀ (g : G) (p : P), φ (g • p) = χ g • φ p

end Bundle
