/-
The augmented ordered chain complex of a simplicial complex.
-/
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Ordered chains of a simplicial complex

An ordered simplex of a simplicial complex `K` is a list `(v₀, …, v_p)` of vertices of one simplex
of `K`; a vertex may occur several times in it. The ordered simplices span the ordered chain
complex, whose homology is the simplicial homology of `K`, without a choice of orientations or of an
order of the vertices. The complex is augmented here: the empty list is an ordered simplex, with no
vertices and of dimension `-1`, and the homology is the reduced homology of `K`.

## Main definitions

* `Published3.OrderedChain.boundary V`: the boundary operator, on the integral combinations of
  lists.
* `Published3.OrderedChain.cone w`: the bracket operator, which puts the vertex `w` in front.
* `Published3.OrderedChain.map f`: the chain map of a map `f` of the vertices.
* `Published3.OrderedChain.chains K k`: the ordered chains of `K` on `k` vertices.
* `Published3.OrderedChain.IsAcyclic K n`: the reduced homology of `K` vanishes up to degree `n`.
-/

namespace Published3.OrderedChain

variable {V W : Type*}

/-- The **boundary operator** on ordered chains: the linear map that sends the ordered simplex
`(v₀, …, v_p)` to the sum over `i` of `(-1) ^ i` times the ordered simplex without its entry `v_i`.

See more: standard textbooks
Convention: chains have integer coefficients; the empty list, with boundary zero, is the ordered simplex of dimension `-1`, so that the boundary of a vertex is its augmentation. -/
noncomputable def boundary (V : Type*) : (List V →₀ ℤ) →ₗ[ℤ] List V →₀ ℤ :=
  Finsupp.linearCombination ℤ fun l =>
    ∑ i ∈ Finset.range l.length, (-1 : ℤ) ^ i • Finsupp.single (l.eraseIdx i) 1

/-- The **bracket operator** of a vertex `w` on ordered chains, also called the cone operator: the
linear map that sends `(v₀, …, v_p)` to `(w, v₀, …, v_p)`.

See more: standard textbooks -/
noncomputable def cone (w : V) : (List V →₀ ℤ) →ₗ[ℤ] List V →₀ ℤ :=
  Finsupp.lmapDomain ℤ ℤ (List.cons w)

/-- The **chain map** of a map `f` of vertices on ordered chains: the linear map that sends
`(v₀, …, v_p)` to `(f v₀, …, f v_p)`.

See more: standard textbooks
Convention: the map of vertices may be any map; it carries the ordered chains of one complex to those of another when it is simplicial. -/
noncomputable def map (f : V → W) : (List V →₀ ℤ) →ₗ[ℤ] List W →₀ ℤ :=
  Finsupp.lmapDomain ℤ ℤ (List.map f)

/-- The group of **ordered chains** of the simplicial complex `K` on `k` vertices, that is, of
dimension `k - 1`: the integral combinations of the lists of `k` vertices of one simplex of `K`. The
order in the list is part of the ordered simplex, and vertices may be repeated.

See more: standard textbooks
Convention: the complex is augmented: the chains on no vertices are the multiples of the empty list, for every `K`. -/
def chains (K : PreAbstractSimplicialComplex V) (k : ℕ) : Submodule ℤ (List V →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {l | l.length = k ∧ (l = [] ∨ ∃ s ∈ K, ∀ v ∈ l, v ∈ s)}

/-- The simplicial complex `K` is **acyclic up to degree `n`**: its reduced homology with integer
coefficients vanishes in the degrees `i ≤ n`.  Homology is computed with ordered chains, so every
ordered cycle of `K` of dimension at most `n` is the boundary of an ordered chain of `K`.

See more: standard textbooks
Convention: reduced homology starts in degree `-1`, where it vanishes exactly when `K` has a vertex; for `n < -1` nothing is asked. -/
def IsAcyclic (K : PreAbstractSimplicialComplex V) (n : ℤ) : Prop :=
  ∀ k : ℕ, (k : ℤ) - 1 ≤ n → ∀ z ∈ chains K k, boundary V z = 0 →
    ∃ c ∈ chains K (k + 1), boundary V c = z

end Published3.OrderedChain
