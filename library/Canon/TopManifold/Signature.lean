/-
The signature of a closed oriented topological manifold of dimension divisible by four.
-/
import Canon.Bordism.IntersectionFormModTorsion
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# The signature of a closed topological manifold

Let `M` be a closed topological manifold of dimension `4k`, oriented by a fundamental cycle `z`.
The values `⟨φ ∪ φ, z⟩` on cocycles of degree `2k` are those of a quadratic form on `H^{2k}(M; ℝ)`.
The signature `sign M` is the largest dimension of a subspace on which this form is positive
definite minus the largest dimension of a subspace on which it is negative definite.  The form
is the extension of scalars of the intersection form on `H^{2k}(M; ℤ)` modulo torsion, and so has
the same signature.

## Main definitions

* `AlgebraicTopology.middleIntersectionBilin hz`: the form `(a, b) ↦ ⟨a ∪ b, [M]⟩`, the cup
  product of cocycles evaluated on the cycle and descended to classes.
* `AlgebraicTopology.middleIntersectionForm hz`: its quadratic form `a ↦ ⟨a ∪ a, [M]⟩`.
* `AlgebraicTopology.manifoldSignature hM z hz`: the signature of `M`.
-/

open TopManifold

noncomputable section

namespace AlgebraicTopology

variable {k : ℕ} {M : Type} [TopologicalSpace M] {z : singularChain M (2 * k + 2 * k)}

/-- The pairing `(φ, ψ) ↦ ⟨φ ∪ ψ, z⟩` of `2k`-cocycles of `M`: their cup product, evaluated on
the chain `z` by linearity over its simplices. -/
def middleCupPairing (z : singularChain M (2 * k + 2 * k)) :
    LinearMap.BilinForm ℝ (relativeCocycles ℝ M ℝ (∅ : Set M) (2 * k)) :=
  LinearMap.mk₂ ℝ
    (fun φ ψ =>
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 ψ.1) z)
    (fun φ φ' ψ => LinearMap.congr_fun
      (map_add (Manifold.IntersectionForm.cupPairing (∅ : Set M) z) φ φ') ψ)
    (fun c φ ψ => LinearMap.congr_fun
      (map_smul (Manifold.IntersectionForm.cupPairing (∅ : Set M) z) c φ) ψ)
    (fun φ ψ ψ' => map_add (Manifold.IntersectionForm.cupPairing (∅ : Set M) z φ) ψ ψ')
    (fun c φ ψ => map_smul (Manifold.IntersectionForm.cupPairing (∅ : Set M) z φ) c ψ)

/-- On a cycle the pairing vanishes when its first argument is a coboundary. -/
theorem coboundaries_le_ker_middleCupPairing (hz : TopManifold.IsFundamentalCycle z) :
    (relativeCoboundaries ℝ M ℝ (∅ : Set M) (2 * k)).submoduleOf
        (relativeCocycles ℝ M ℝ (∅ : Set M) (2 * k)) ≤
      LinearMap.ker (middleCupPairing z) := fun _ hφ =>
  LinearMap.mem_ker.2 (LinearMap.ext fun ψ =>
    Manifold.IntersectionForm.cupPairing_eq_zero_left (S := (∅ : Set M))
      (by rw [hz.1]; exact Submodule.zero_mem _) hφ ψ)

/-- On a cycle the pairing vanishes when its second argument is a coboundary. -/
theorem coboundaries_le_ker_middleCupPairing_flip (hz : TopManifold.IsFundamentalCycle z) :
    (relativeCoboundaries ℝ M ℝ (∅ : Set M) (2 * k)).submoduleOf
        (relativeCocycles ℝ M ℝ (∅ : Set M) (2 * k)) ≤
      LinearMap.ker (middleCupPairing z).flip := fun _ hφ =>
  LinearMap.mem_ker.2 (LinearMap.ext fun ψ =>
    Manifold.IntersectionForm.cupPairing_eq_zero_right (S := (∅ : Set M))
      (by rw [hz.1]; exact Submodule.zero_mem _) hφ ψ)

/-- The **intersection form** `(a, b) ↦ ⟨a ∪ b, [M]⟩` on `H^{2k}(M, ∅; ℝ)`, which is the
cohomology of `M`, for the fundamental class `[M]` of the fundamental cycle `z`: the pairing of
cocycles descended to their classes, on which it vanishes for coboundaries as `z` is a cycle. -/
def middleIntersectionBilin (hz : TopManifold.IsFundamentalCycle z) :
    LinearMap.BilinForm ℝ (relativeCohomology ℝ M ℝ (∅ : Set M) (2 * k)) :=
  (middleCupPairing z).liftQ₂ _ _ (coboundaries_le_ker_middleCupPairing hz)
    (coboundaries_le_ker_middleCupPairing_flip hz)

/-- The value of the intersection form on the classes of cocycles `φ`, `ψ` is `⟨φ ∪ ψ, z⟩`. -/
theorem middleIntersectionBilin_mk (hz : TopManifold.IsFundamentalCycle z)
    (φ ψ : relativeCocycles ℝ M ℝ (∅ : Set M) (2 * k)) :
    middleIntersectionBilin hz (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 ψ.1) z :=
  rfl

/-- The quadratic form `a ↦ ⟨a ∪ a, [M]⟩` of the intersection form. -/
def middleIntersectionForm (hz : TopManifold.IsFundamentalCycle z) :
    QuadraticForm ℝ (relativeCohomology ℝ M ℝ (∅ : Set M) (2 * k)) :=
  LinearMap.BilinMap.toQuadraticMap (middleIntersectionBilin hz)

/-- The value of the form on the class of a cocycle `φ` is `⟨φ ∪ φ, z⟩`. -/
theorem middleIntersectionForm_mk (hz : TopManifold.IsFundamentalCycle z)
    (φ : relativeCocycles ℝ M ℝ (∅ : Set M) (2 * k)) :
    middleIntersectionForm hz (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 φ.1) z :=
  rfl

/-- The **signature** `sign M` of a closed topological manifold `M` of dimension `4k`, oriented
by the fundamental cycle `z`: the signature of its intersection form `middleIntersectionBilin`
(the cup product evaluated on `z`) on the middle cohomology,
that is, the largest dimension of a subspace of `H^{2k}(M; ℝ)` on which `a ↦ ⟨a ∪ a, [M]⟩` is
positive definite minus the largest dimension of a subspace on which it is negative definite.

See more: Friedl, Algebraic Topology I–VI (lecture notes), §101.3, Definition before Lemma 101.11;
Cohen, Bundles, Manifolds, and Homotopy; Nicolaescu, Lectures on the Geometry of Manifolds
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.87.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §101.3, Definition before Lemma 101.11;
Cohen, Bundles, Manifolds, and Homotopy; Nicolaescu, Lectures on the Geometry of Manifolds
Convention: the orientation is given by a fundamental cycle representing `[M]`; real coefficients, which give the signature of the integral form on `H^{2k}(M; ℤ)` modulo torsion, the real form being its extension of scalars. -/
def manifoldSignature (_hM : IsClosedManifold (2 * k + 2 * k) M)
    (z : singularChain M (2 * k + 2 * k)) (hz : TopManifold.IsFundamentalCycle z) : ℤ :=
  (sigPos (middleIntersectionForm hz) : ℤ) - (sigNeg (middleIntersectionForm hz) : ℤ)

end AlgebraicTopology
