import Canon.RingTheory.Frobenius.Nakayama
import Canon.CategoryTheory.Monoidal.Symmetric.Super

universe u v

namespace GradedAlgebra

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]

/-- A *symmetric Frobenius superalgebra* (Lazaroiu's *boundary algebra*) `(A, η)`: a
finite-dimensional `ZMod 2`-graded `k`-algebra `A = A₀ ⊕ A₁` (associative, unital, with even
product, not necessarily supercommutative) with a nondegenerate bilinear form `η` that is invariant,
`η(ab, c) = η(a, bc)`, and graded-symmetric, `η(a, b) = (-1)^{|a||b|} η(b, a)` for homogeneous
`a, b`.
See more: Lazaroiu, On the structure of open-closed topological field theory in two dimensions,
Definition 5.2.
Catalogue: qt-def-symmetric-frobenius-superalgebra-not-necessarily-graded-comm. -/
structure IsSymmetricFrobeniusSuperalgebra (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜]
    (η : LinearMap.BilinForm k A) : Prop where
  /-- `A` is finite-dimensional over `k`. -/
  finite : Module.Finite k A
  /-- `η` is nondegenerate (left and right separating). -/
  nondegenerate : η.Nondegenerate
  /-- Invariance: `η(ab, c) = η(a, bc)`. -/
  invariant (a b c : A) : η (a * b) c = η a (b * c)
  /-- Graded symmetry: `η(a, b) = (-1)^{|a||b|} η(b, a)` for `a ∈ A_i`, `b ∈ A_j`. -/
  gradedSymm (i j : ZMod 2) (a b : A) :
    a ∈ 𝒜 i → b ∈ 𝒜 j → η a b = (-1) ^ (i.val * j.val) * η b a

/-- A *Frobenius superalgebra* (Lazaroiu's *bulk algebra*) `(A, η)` with metric of degree
`n ∈ ZMod 2`: a symmetric Frobenius superalgebra whose product is supercommutative,
`ab = (-1)^{|a||b|} ba`, and whose metric has degree `n`: `η(a, b) = 0` for `a ∈ A_i`, `b ∈ A_j`
with `i + j ≠ n`.
See more: Lazaroiu, On the structure of open-closed topological field theory in two dimensions,
Definition 5.1.
Catalogue: qt-def-frobenius-superalgebra-z2-graded-frobenius-algebra. -/
structure IsFrobeniusSuperalgebra (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜] (n : ZMod 2)
    (η : LinearMap.BilinForm k A) : Prop extends IsSymmetricFrobeniusSuperalgebra 𝒜 η where
  /-- The product is supercommutative. -/
  supercomm : IsSupercommutative 𝒜
  /-- The metric has degree `n`: it pairs `A_i` only with `A_{n - i}`. -/
  degree (i j : ZMod 2) (a b : A) : a ∈ 𝒜 i → b ∈ 𝒜 j → i + j ≠ n → η a b = 0

end GradedAlgebra

/-- A *finite supergroup* `(G, ε)`: a finite group `G` with a central element `ε` with `ε² = 1`
(equivalently, an action of the 1-form group `BZ₂` on `BG`; `ε = 1` is the bosonic case).
See more: Johnson-Freyd, On the classification of topological orders, §V.D, unnumbered.
Catalogue: qt-def-finite-supergroup. -/
structure FiniteSupergroup : Type (u + 1) where
  /-- The underlying group `G`. -/
  carrier : Type u
  /-- The group structure of `G`. -/
  [group : Group carrier]
  /-- `G` is finite. -/
  [finite : Finite carrier]
  /-- The central element `ε` (the fermion parity). -/
  parity : carrier
  /-- `ε` is central. -/
  parity_mem_center : parity ∈ Subgroup.center carrier
  /-- `ε² = 1`. -/
  parity_sq : parity ^ 2 = 1

attribute [instance] FiniteSupergroup.group FiniteSupergroup.finite

namespace FiniteSupergroup

/-- The underlying type of a finite supergroup `(G, ε)`, namely `G`.
See more: Johnson-Freyd, On the classification of topological orders, §V.D, unnumbered.
Catalogue: qt-def-finite-supergroup. -/
instance : CoeSort FiniteSupergroup.{u} (Type u) := ⟨carrier⟩

end FiniteSupergroup
