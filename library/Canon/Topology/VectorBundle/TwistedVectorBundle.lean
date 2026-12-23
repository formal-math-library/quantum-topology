/-
Twisted vector bundles: bundles of graded modules over a bundle of graded algebras.
-/
import Canon.Topology.VectorBundle.GradedAlgebraBundle

/-!
# Twisted vector bundles

Let `A` be a bundle of `ℤ/2`-graded complex algebras over a space `M`
(`Bundle.GradedAlgebraBundle`).  A vector bundle `E` over `M`
twisted by `A` is a complex vector bundle with a structure of `A`-module: every fibre `E x` is a
graded module over the graded algebra `A x`, and the action `A ×_M E → E` is continuous.  For the
bundle of Clifford algebras of a real vector bundle these are the bundles of graded Clifford
modules, and for the trivial bundle of algebras `M × ℂ` the graded vector bundles.

## Main definitions

* `Bundle.TwistedVectorBundle FA A G FE E`: the structures of `A`-twisted vector bundle on the
  vector bundle `E`, for the structure `G` of bundle of graded algebras on `A`.

## Implementation notes

A `ℤ/2`-grading of a complex vector space is given by its grade involution, the linear involution
which is `1` on the even part and `-1` on the odd part; for an algebra it is an automorphism of
the algebra (as `CliffordAlgebra.involute` for a Clifford algebra).  A linear map `f` between
graded spaces with grade involutions `P` is even when `f ∘ P = P ∘ f` and odd when
`f ∘ P = -(P ∘ f)`, so that a module structure `ρ` is graded exactly when
`ρ (α a) = P ∘ ρ a ∘ P`, `α` the grade involution of the algebra.
-/

namespace Bundle

/-- A structure of **`A`-twisted vector bundle** on a complex vector bundle `E` over a space `M`,
for a bundle `A` of `ℤ/2`-graded complex algebras: a structure of `A`-module on `E`.

Here `G` is the structure of bundle of graded algebras on the complex vector bundle `A`; write
`α x` for the grade involution of `A x`.  The structure consists of
* a `ℤ/2`-grading of `E`, given by its grade involution `P`: a linear involution of every fibre
  `E x`, continuous on the total space of `E`;
* an action of `A x` on `E x` for every point `x`: a homomorphism of algebras from `A x` to the
  linear endomorphisms of `E x`, which makes `E x` a left module over `A x`;

such that the action is graded, `(α a) · (P e) = P (a · e)`, so that the even elements of `A x`
preserve the even and the odd part of `E x` and the odd ones exchange them, and is continuous
from the fibre product `A ×_M E`, with fibres `A x × E x`, to the total space of `E`.  For the
bundle of the complex Clifford algebras of a real vector bundle, `E` is then a bundle of graded
Clifford modules.

See more: fht-consistent-orientation-moduli p.9
See more: fht-consistent-orientation-moduli p.8
See more: fht-consistent-orientation-moduli p.9
Convention: `E` carries a grading and the action is graded, as for the graded Clifford modules of the page; gradings are given by grade involutions; `A` is any bundle of graded algebras, those of Donovan–Karoubi type among them. -/
structure TwistedVectorBundle {M : Type*} [TopologicalSpace M]
    (FA : Type*) [NormedAddCommGroup FA] [NormedSpace ℂ FA]
    (A : M → Type*) [∀ x, Ring (A x)] [∀ x, Algebra ℂ (A x)]
    [TopologicalSpace (TotalSpace FA A)] [∀ x, TopologicalSpace (A x)] [FiberBundle FA A]
    [VectorBundle ℂ FA A] (G : GradedAlgebraBundle FA A)
    (FE : Type*) [NormedAddCommGroup FE] [NormedSpace ℂ FE]
    (E : M → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace FE E)] [∀ x, TopologicalSpace (E x)] [FiberBundle FE E]
    [VectorBundle ℂ FE E] where
  /-- The grade involution of the fibres of `E`: `1` on the even part, `-1` on the odd part. -/
  gradeInvolution : ∀ x, E x →ₗ[ℂ] E x
  /-- The grade involution is an involution. -/
  gradeInvolution_gradeInvolution : ∀ x (e : E x), gradeInvolution x (gradeInvolution x e) = e
  /-- The grade involution is continuous on the total space. -/
  continuous_gradeInvolution :
    Continuous fun p : TotalSpace FE E => (⟨p.proj, gradeInvolution p.proj p.snd⟩ : TotalSpace FE E)
  /-- The action of the algebra `A x` on the fibre `E x`. -/
  act : ∀ x, A x →ₐ[ℂ] Module.End ℂ (E x)
  /-- The action is graded. -/
  act_gradeInvolution : ∀ x (a : A x) (e : E x),
    act x (G.gradeInvolution x a) (gradeInvolution x e) = gradeInvolution x (act x a e)
  /-- The action is continuous on the fibre product of the total spaces of `A` and `E`. -/
  continuous_act : Continuous fun p : TotalSpace (FA × FE) (A ×ᵇ E) =>
    (⟨p.proj, act p.proj p.snd.1 p.snd.2⟩ : TotalSpace FE E)

end Bundle
