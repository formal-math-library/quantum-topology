import Canon.Lemmas.AffineGroup.Cohomological.ModuleOperations

/-!
# Equivariant modules

Let an affine group scheme `G = Spec H` over a field act on an affine scheme `X = Spec A`. The
quasi-coherent sheaves on `X` with a compatible action of `G`, that is, the quasi-coherent sheaves
on the quotient stack `[X / G]`, are the modules over `A` with a compatible representation of `G`.

## Main definitions

* `Published3.EquivariantModule P`: the equivariant modules, and their category.
* `Published3.EquivariantModule.forget P`: the functor to the representations of `G`.
-/

noncomputable section

open CategoryTheory

universe u

namespace Published3

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]

/-- An **equivariant module** over an algebra `A` on which the affine group scheme `G = Spec H`
acts: an `A`-module `M` with a representation of `G` on the vector space `M` for which
`g (a m) = (g a) (g m)`. Representations are comodules: the action on `A` is the coaction
`P : A → A ⊗ H`, that on `M` is a coaction `M → M ⊗ H`, and the condition is that the coaction of
`a m` is the product of the coactions of `a` and `m`.

Original citation: Mumford, Fogarty, Kirwan, Geometric Invariant Theory.
See more: standard notion (Stacks Project, Tag 03LE, linearised sheaves; Isaev, Lectures on quantum groups and
Yang-Baxter equations, arXiv:2206.08902).
Convention: the coaction of `A` is any comodule structure; for an action of `G` on `Spec A` it is a map of algebras. -/
abbrev EquivariantModule (P : RightComodule k H A) : Type (u + 1) :=
  RightComodule.EquivariantModule P

namespace EquivariantModule

variable (P : RightComodule k H A)

/-- The category of equivariant modules: a morphism is a map of `A`-modules that commutes with the
coactions. -/
instance instCategory : Category (EquivariantModule P) where
  Hom := RightComodule.EquivariantModule.Hom
  id M := ⟨LinearMap.id, (Comod.id_mem M.comod : _)⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, Comod.comp_mem f.comm g.comm⟩

/-- The **forgetful functor** from the equivariant modules over `A` to the representations of the
affine group scheme `G = Spec H`: it forgets the action of `A` and keeps the vector space and the
coaction. On sheaves it is the direct image from the quotient stack `[Spec A / G]` to the
classifying stack of `G`.

Original citation: Mumford, Fogarty, Kirwan, Geometric Invariant Theory.
See more: standard notion (Stacks Project, chapter Groupoid Schemes, Definition 39.12.1; Nuss, Wambst,
Non-abelian Hopf cohomology, arXiv:math/0511712, Section 0, linearised sheaves). -/
def forget : EquivariantModule P ⥤ Comod.{u, u, u} k H where
  obj M := M.comod
  map f := RightComodule.EquivariantModule.Hom.toComod f

end EquivariantModule

end Published3
