import Canon.RepresentationTheory.QuantumGroup.Forms.UqAt

noncomputable section

universe u v w

namespace QuantumGroup

namespace UqAt

variable {k : Type u} [CommRing k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) (q : kˣ)
  (M : Type w) [AddCommGroup M] [Module (UqAt A d q) M]

/-- The integral weight vectors of a `U_q(𝔤)`-module `M`: the vectors `v` for which there is an
integral weight `m : I → ℤ` with `K_i v = q_i^{m_i} v` for every `i`, where `q_i = q^{d_i}`. The
scalar `q_i^{m_i} ∈ k` acts through `k → U_q(𝔤)`. The zero vector is a weight vector of every
weight; a nonzero vector has at most one weight when `q` is not a root of unity and `d_i > 0`.
See more: library-support, UNSOURCED: standard notion.
Catalogue: qt-def-type-1-module-of-the-quantum-group. -/
def weightVectors : Set M :=
  {v | ∃ m : I → ℤ, ∀ i,
    UqAt.gen A d q (.K i) • v = algebraMap k (UqAt A d q) (((q ^ d i) ^ m i : kˣ) : k) • v}

/-- A `U_q(𝔤)`-module `M` with a compatible `k`-module structure is *of type 1* when it is the
`k`-linear span of its integral weight vectors: it is spanned by vectors `v` with
`K_i v = q_i^{m_i} v`, `m_i ∈ ℤ`, `q_i = q^{d_i}`. The `k`-module structure is the one `M`
carries; statements about type 1 modules ask for `[IsScalarTower k (UqAt A d q) M]`.
See more: library-support, UNSOURCED: standard notion.
Catalogue: qt-def-type-1-module-of-the-quantum-group. -/
def IsTypeOne [Module k M] : Prop :=
  Submodule.span k (weightVectors A d q M) = ⊤

end UqAt

end QuantumGroup
