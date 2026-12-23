/-
Bundles of graded algebras.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.VectorBundle.Constructions

/-!
# Bundles of `ℤ/2`-graded complex algebras

A bundle of `ℤ/2`-graded complex algebras over a space `M` is a complex vector bundle whose fibres
are algebras, with the product, the unit and the grading varying continuously with the point of
`M`, locally trivial as graded algebras.  The grading of each fibre is given by its grade
involution, the automorphism which is `1` on the even part and `-1` on the odd part.

## Main definitions

* `Bundle.GradedAlgebraBundle FA A`: the structures of bundle of graded algebras on the vector
  bundle `A` of algebras.
-/

namespace Bundle

/-- The structure of a **bundle of `ℤ/2`-graded complex algebras** on a complex vector bundle `A`
over a space `M` whose fibres are algebras: a grading of every fibre, given by its grade
involution, an automorphism of algebras of square the identity, such that the grade involution is
continuous on the total space, the product is continuous on the fibre product `A ×_M A`, the
unit is a continuous section, and every point `x₀` has an open neighbourhood `U` over which the
bundle is homeomorphic to `U × A x₀` by isomorphisms of graded algebras on the fibres.

In such a bundle the fibre `A x` is the direct sum of its even part, fixed by the grade
involution, and its odd part, sent by it to its negative; degrees add under the product because
the grade involution preserves products.  The bundle of the complex Clifford algebras of a real
vector bundle with inner product is the main example.

See more: standard textbooks
Convention: vector bundles with unital associative fibre algebras, continuous product and unit, locally trivial as graded algebras: a trivialisation is a homeomorphism with a product, a graded algebra isomorphism on each fibre; a grading is given by its grade involution, which is continuous. -/
structure GradedAlgebraBundle {M : Type*} [TopologicalSpace M]
    (FA : Type*) [NormedAddCommGroup FA] [NormedSpace ℂ FA]
    (A : M → Type*) [∀ x, Ring (A x)] [∀ x, Algebra ℂ (A x)]
    [TopologicalSpace (TotalSpace FA A)] [∀ x, TopologicalSpace (A x)] [FiberBundle FA A]
    [VectorBundle ℂ FA A] where
  /-- The grade involution of every fibre: `1` on the even part, `-1` on the odd part. -/
  gradeInvolution : ∀ x, A x ≃ₐ[ℂ] A x
  /-- The grade involution is an involution. -/
  gradeInvolution_gradeInvolution : ∀ x (a : A x), gradeInvolution x (gradeInvolution x a) = a
  /-- The grade involution is continuous on the total space. -/
  continuous_gradeInvolution :
    Continuous fun p : TotalSpace FA A => (⟨p.proj, gradeInvolution p.proj p.snd⟩ : TotalSpace FA A)
  /-- The product is continuous on the fibre product `A ×_M A`. -/
  continuous_mul : Continuous fun p : TotalSpace (FA × FA) (A ×ᵇ A) =>
    (⟨p.proj, p.snd.1 * p.snd.2⟩ : TotalSpace FA A)
  /-- The unit is a continuous section. -/
  continuous_one : Continuous fun x : M => (⟨x, 1⟩ : TotalSpace FA A)
  /-- Local triviality as graded algebras: over an open neighbourhood `U` of every point `x₀` the
  bundle is `U × A x₀`, by a homeomorphism which is over each point an isomorphism of algebras
  commuting with the grade involutions. -/
  exists_local_triv : ∀ x₀, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ φ : ∀ x : U, A x₀ ≃ₐ[ℂ] A x,
    (∀ (x : U) a, gradeInvolution x (φ x a) = φ x (gradeInvolution x₀ a)) ∧
      IsHomeomorph fun q : U × A x₀ =>
        (⟨⟨q.1, φ q.1 q.2⟩, q.1.2⟩ : ↥(TotalSpace.proj ⁻¹' U : Set (TotalSpace FA A)))

end Bundle
