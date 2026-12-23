/-
The canonical vector bundle over the Grassmannian `Gr(n, n + k)`.
-/
import Canon.Topology.GrassmannianOfFrames
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Data.Bundle
import Mathlib.Topology.ContinuousMap.Basic

/-!
# The canonical vector bundle `γⁿ(ℝ^{n+k})`

Over the Grassmannian `Gr(n, n + k)` of the linear subspaces of dimension `n` of `ℝ^{n+k}` there
is a real vector bundle of rank `n` whose fibre over a subspace `X` is `X` itself: the
*canonical*, or *tautological*, bundle `γⁿ(ℝ^{n+k})`.  For `n = 1` it is the canonical line
bundle over the real projective space of dimension `k`.

## Main definitions

* `TopCat.canonicalBundle.Space n k`: the total space, the pairs `⟨X, x⟩` of a point `X` of
  `Gr(n, n + k)` and a vector `x` of `X`, with the topology of a subspace of
  `Gr(n, n + k) × ℝ^{n+k}`.
* `TopCat.canonicalBundle.mk X x`: the point `⟨X, x⟩`.
* `TopCat.canonicalBundle.vec p`: the vector `x` of a point `p = ⟨X, x⟩`.
* `TopCat.canonicalBundle.proj n k`: the projection `⟨X, x⟩ ↦ X`.
* `TopCat.canonicalBundle n k`: the bundle, given by its projection and by the structure of a
  real vector space on each fibre of the projection.
-/

namespace TopCat

/-- The vector space of the canonical bundle over a point `X` of the Grassmannian
`Gr(n, n + k)`: the linear subspace `X` of `ℝ^{n+k}` itself. -/
noncomputable def canonicalBundle.fibre {n k : ℕ} (X : grassmannian n k) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (n + k))) :=
  X.1

/-- The total space of the canonical bundle `γⁿ(ℝ^{n+k})`: the pairs `⟨X, x⟩` of a point `X` of
the Grassmannian `Gr(n, n + k)`, a linear subspace of dimension `n` of `ℝ^{n+k}`, and a vector
`x` of `X`. -/
def canonicalBundle.Space (n k : ℕ) : Type :=
  Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) fun X : grassmannian n k => canonicalBundle.fibre X

/-- The point `⟨X, x⟩` of the total space, for a vector `x` of the plane `X`. -/
def canonicalBundle.mk {n k : ℕ} (X : grassmannian n k) (x : canonicalBundle.fibre X) :
    canonicalBundle.Space n k :=
  Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) X x

/-- The vector `x` of a point `⟨X, x⟩` of the total space, as a vector of `ℝ^{n+k}`. -/
def canonicalBundle.vec {n k : ℕ} (p : canonicalBundle.Space n k) :
    EuclideanSpace ℝ (Fin (n + k)) :=
  (Bundle.TotalSpace.snd p : EuclideanSpace ℝ (Fin (n + k)))

/-- The inclusion `⟨X, x⟩ ↦ (X, x)` of the total space in the product
`Gr(n, n + k) × ℝ^{n+k}`. -/
def canonicalBundle.incl {n k : ℕ} (p : canonicalBundle.Space n k) :
    grassmannian n k × EuclideanSpace ℝ (Fin (n + k)) :=
  (Bundle.TotalSpace.proj p, canonicalBundle.vec p)

/-- The total space has the topology of a subspace of the product `Gr(n, n + k) × ℝ^{n+k}`. -/
noncomputable instance canonicalBundle.topologicalSpace (n k : ℕ) :
    TopologicalSpace (canonicalBundle.Space n k) :=
  TopologicalSpace.induced canonicalBundle.incl inferInstance

/-- The projection `π : E → Gr(n, n + k)` of the canonical bundle, `π ⟨X, x⟩ = X`. -/
noncomputable def canonicalBundle.proj (n k : ℕ) :
    C(canonicalBundle.Space n k, grassmannian n k) :=
  ⟨fun p => Bundle.TotalSpace.proj p,
    continuous_fst.comp (continuous_induced_dom (f := canonicalBundle.incl))⟩

/-- The bijection of the fibre of the projection over `X` with the vector space `X`: it sends
the point `⟨X, x⟩` to the vector `x`, and its inverse sends `x` to `⟨X, x⟩`. -/
def canonicalBundle.fibreEquiv {n k : ℕ} (X : grassmannian n k) :
    {p : canonicalBundle.Space n k // canonicalBundle.proj n k p = X} ≃
      canonicalBundle.fibre X where
  toFun p := p.2 ▸ Bundle.TotalSpace.snd p.1
  invFun x := ⟨canonicalBundle.mk X x, rfl⟩
  left_inv := by
    rintro ⟨⟨Y, y⟩, rfl⟩
    rfl
  right_inv _ := rfl

/-- The **canonical vector bundle** `γⁿ(ℝ^{n+k})` over the Grassmannian `Gr(n, n + k)`: the pair
of its projection `π : E → Gr(n, n + k)`, `π ⟨X, x⟩ = X`, and of the structure of a real vector
space on each fibre `π⁻¹(X)`.  The total space `E` consists of the pairs `⟨X, x⟩` of a point
`X` of `Gr(n, n + k)`, a linear subspace of dimension `n` of `ℝ^{n+k}`, and a vector `x` of `X`;
it has the topology of a subspace of the product `Gr(n, n + k) × ℝ^{n+k}`.  The fibre `π⁻¹(X)`
is made a real vector space by the bijection `⟨X, x⟩ ↦ x` with the vector space `X`, so that
`t₁ ⟨X, x₁⟩ + t₂ ⟨X, x₂⟩ = ⟨X, t₁ x₁ + t₂ x₂⟩`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.162.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Example 54.5; Cohen, Bundles, Manifolds,
and Homotopy; Sossinsky, Topology-2
Convention: the bundle is the pair of its continuous projection and of the vector space structures (an additive group and a real module) of the fibres of the projection; `n = 0` is allowed, and then the fibre over the one point of `Gr(0, k)` is zero. -/
noncomputable def canonicalBundle (n k : ℕ) :
    (π : C(canonicalBundle.Space n k, grassmannian n k)) ×'
      ∀ X : grassmannian n k, (_ : AddCommGroup {p // π p = X}) ×' Module ℝ {p // π p = X} :=
  ⟨canonicalBundle.proj n k, fun X =>
    ⟨(canonicalBundle.fibreEquiv X).addCommGroup, (canonicalBundle.fibreEquiv X).module ℝ⟩⟩

end TopCat
