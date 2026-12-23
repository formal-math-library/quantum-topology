/-
The equivariantization of a braided G-crossed fusion category.
-/
import Canon.TensorCat.Gauging.EquivariantBraiding
import Canon.TensorCat.Gauging.RepEmbedding
import Canon.TensorCat.Subcategory
import Canon.TensorCat.Functor
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The equivariantization of a braided G-crossed fusion category

Over an algebraically closed field of characteristic zero the equivariantization of a braided
`G`-crossed fusion category, `G` finite, is a braided fusion category, and the representations
of `G` sit in it as a Tannakian fusion subcategory.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- **Equivariantization of a braided G-crossed fusion category.** Let `k` be algebraically
closed of characteristic zero, `G` finite and `S` a braided `G`-crossed structure on a fusion
category `C` over `k`. Then `C^G` is a fusion category, it has a braiding `b` induced by `S`
(on a part `X_g` of degree `g` it is `c_{X_g,Y}` followed by `v_g ⊗ id`), and the functor
`V ↦ V ⊗ 𝟙` from the representations of `G` to `C^G` is a braided tensor functor, fully
faithful, whose image is a fusion subcategory braided equivalent to `Rep(G)`.

Catalogue: qt-thm-w-equivariantisation-of-a-braided-g-crossed-fusion
First proved or stated (we believe): Kirillov (2004), On G-equivariant modular categories (general case, with a balancing); Kirillov (2001), Modular categories and orbifold models II (special case); Müger (2004), Galois extensions of braided tensor categories and braided crossed G-categories (special case). -/
theorem equivariantization_isBraidedFusion_and_containsRep (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (G : Type w) [Group G] [Finite G] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsFusion k C] (S : BraidedGCrossed k G C) :
    ∃ (_ : IsFusion k (Equivariant S.action)) (b : BraidedCategory (Equivariant S.action)),
      S.IsEquivariantBraiding b ∧
        ∃ (F : Rep.FinDim k G ⥤ Equivariant S.action) (_ : F.Braided),
          Equivariant.IsRepEmbedding F ∧ IsTensorFunctor k F ∧ F.Full ∧ F.Faithful ∧
            ∃ _ : IsFusionSubcategory k F.essImage,
              IsBraidedEquivalent k (Rep.FinDim k G) F.essImage.FullSubcategory :=
  sorry

end TensorCat
