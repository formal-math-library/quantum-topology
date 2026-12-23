/-
The continuation map of a family of almost complex structures over the strip, with powers of
variables.
-/
import Canon.FloerAnalysis.Continuation
import Canon.Published2.WeightedCounts

/-!
# The continuation map with powers of variables

A family of almost complex structures over the strip that leads from one path of structures to
another gives a map between the complexes of a diagram for the two paths.  It counts the strips of
index zero that are holomorphic for the family.  For a diagram with basepoints `w_1, …, w_k` a strip
contributes with the monomial `U_1^{n_1} ⋯ U_k^{n_k}`, where `n_i` is its multiplicity at `w_i`.

## Main definition

* `Published2.WeightedCounts.continuationMap`: the continuation map.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis

noncomputable section

namespace Published2.WeightedCounts

/-- The *continuation map* of a family `K = K_{s,t}` of almost complex structures over the strip: it
sends a point `x` of `T_a ∩ T_b` to the sum, over the points `y` of `T_a ∩ T_b` and the classes `φ`
of Whitney disks from `x` to `y` of Maslov index zero, of `#M_K(φ) · U_1^{n_1} ⋯ U_k^{n_k} · y`, the
number modulo two of the strips in the class that are holomorphic for the family, times the weight
of the class.

When `K_{s,t}` is `J_s` near the end `t = -∞` of the strip and `J'_s` near the end `t = ∞`, this is
the map from the complex of the path `J` to that of the path `J'`.

See more: ozsvath-szabo-holomorphic-disks p.48 ; manolescu-ozsvath-sarkar-combinatorial p.7
Convention: for `k` basepoints and modulo two, where p.48 has one and integers; `U_i` any elements of a commutative algebra over F₂, on p.7 the variables of a polynomial ring; an infinite moduli space or sum counts as zero, which admissible diagrams and generic families exclude. -/
def continuationMap {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d k : ℕ} {R : Type*} [CommSemiring R] [Algebra (ZMod 2) R] (a b : Fin d → Set S)
    (w : Fin k → S) (U : Fin k → R)
    (K : ℝ → ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    (↥(torus a ∩ torus b) →₀ R) →ₗ[R] (↥(torus a ∩ torus b) →₀ R) :=
  Finsupp.linearCombination R fun x => ∑ᶠ y : ↥(torus a ∩ torus b), Finsupp.single y
    (∑ᶠ (φ : WhitneyClass (torus a) (torus b) x.1 y.1) (_ : ∀ μ, IsMaslovIndex a b φ μ ↔ μ = 0),
      ((continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b) x.1 y.1 φ).ncard : ZMod 2) •
        discWeight a b w U φ)

end Published2.WeightedCounts
