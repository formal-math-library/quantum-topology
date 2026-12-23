/-
Sphericity of the pivotal cover of a fusion category.
-/
import Canon.TensorCat.GlobalDim
import Canon.TensorCat.PivotalCover

/-!
# Sphericity of the pivotal cover

The pivotal cover of a fusion category is a fusion category, twice as large, since a simple
object has exactly two lifts to it, and its canonical pivotal structure is spherical; in
particular every object of the cover has the same dimension as its dual.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **Sphericity of the pivotal cover** (Etingof, Nikshych, Ostrik, Proposition 5.14). Let `C`
be a fusion category over an algebraically closed field `k` of characteristic different from
`2`, with nonzero global dimension, and let `g` be its canonical isomorphism with the fourth
dual. The pivotal cover of `C` is a fusion category; a simple object `V` of `C` has exactly two
isomorphisms `ψ : V ≅ Vᘁᘁ` with `ψᘁᘁ ∘ ψ = g_V`, which differ by a sign; the global dimension
of the cover is twice the global dimension of `C`; and the canonical pivotal structure of the
cover, its last component, is spherical, and every object `X` of the cover has the same
dimension as its dual `Xᘁ` for that structure.

Catalogue: qt-prop-the-canonical-pivotal-structure-of-the-doubled-fusion-catego
First proved or stated (we believe): Etingof, Nikshych, Ostrik (2005), On fusion categories. -/
theorem PivotalCover.dim_dual (k : Type w) [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [IsFusion k C] (hC : globalDim k C ≠ 0) :
    letI : PivotalCategoryB (PivotalCover k C).1 := (PivotalCover k C).2.2.2.2.2.2
    IsFusion k (PivotalCover k C).1 ∧
      (∀ (V : C) [Simple V], ∃ ψ ψ' : V ≅ ((Vᘁ : C)ᘁ : C), ψ'.hom = -ψ.hom ∧ ψ ≠ ψ' ∧
        ∀ φ : V ≅ ((Vᘁ : C)ᘁ : C),
          φ.hom ≫ (φ.homᘁ)ᘁ = (canonicalFourthDual k C V).hom ↔ φ = ψ ∨ φ = ψ') ∧
      globalDim k (PivotalCover k C).1 = 2 * globalDim k C ∧
      IsSpherical (PivotalCover k C).1 ∧
      ∀ X : (PivotalCover k C).1, PivotalCategoryB.dim (Xᘁ) = PivotalCategoryB.dim X := sorry

end TensorCat
