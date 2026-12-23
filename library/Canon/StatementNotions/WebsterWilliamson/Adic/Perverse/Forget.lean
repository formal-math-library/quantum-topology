import Canon.Lemmas.Supplements.WebsterWilliamson.FiniteAtlas
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Space
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Constructible

/-!
# The forgetful functor

A complex on the quotient of a variety by an affine algebraic group has an underlying complex on the
variety.

## Main definitions

* `WebsterWilliamson.Adic.forgetGroup S F E`: the forgetful functor from the equivariant derived
  category of a variety to its derived category.
-/

open AlgebraicGeometry CategoryTheory Opposite FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

namespace QuotientStack

variable {k : Type} [Field k] (S : QuotientStack k) [S.IsAlgebraic]

/-- The map from a variety to its quotient by an affine algebraic group is smooth. -/
theorem isSmooth_fromSpace : S.fromSpace.IsSmooth := by
  intro A _ _ x hx B _ _ I hI y f g h
  obtain ⟨g, rfl⟩ := Supplements.WebsterWilliamson.surjective_mapGroup (S := S) hI g
  have h₁ : mapPoint f (S.fromSpace.onPoints x) = mapPoint (Ideal.Quotient.mkₐ k I) (g⁻¹ • y) := by
    rw [mapPoint_smul, ← h, map_inv, inv_smul_smul]
  obtain ⟨f', _, hf', -, h₂⟩ := hx B I hI (g⁻¹ • y : S.Points B) f 1 h₁
  replace h₂ : mapPoint f' (S.fromSpace.onPoints x) = g⁻¹ • y := h₂
  exact ⟨f', g, hf', rfl, by rw [h₂, smul_inv_smul]⟩

instance : S.spaceStack.IsAlgebraic where
  exists_group :=
    have (A : CommAlgCat.{0} k) : Unique ((algSpec (.of k)).obj (op A) ⟶ Over.mk (𝟙 _)) :=
      ⟨⟨Over.mkIdTerminal.from _⟩, fun _ ↦ Over.mkIdTerminal.hom_ext _ _⟩
    ⟨.mk (𝟙 _), inferInstanceAs (IsAffine (Spec _)), inferInstanceAs (Smooth (𝟙 _)),
      ⟨NatIso.ofComponents (fun A ↦ (Equiv.ofUnique PUnit
        ((algSpec (.of k)).obj (op A) ⟶ Over.mk (𝟙 _))).toIso) fun {_ B} _ ↦ by
          ext
          exact ((this B).uniq _).trans ((this B).uniq _).symm⟩⟩
  exists_space := IsAlgebraic.exists_space (S := S)

end QuotientStack

namespace Adic

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E]

/-- The forgetful functor `For` from the equivariant derived category of a variety with an action of
an affine algebraic group to the derived category of the variety: the inverse image under the map
from the variety to its quotient.

See more: webster-williamson-geometric-construction-colored p.14
See more: webster-williamson-geometric-construction-colored p.15
Convention: the complexes are bounded and constructible. Their coefficients are the ring of integers of an extension of the `ℓ`-adic numbers; `RationalComplex` inverts `ℓ`. The variety is the quotient by the trivial group. -/
def forgetGroup : (constructibleComplex S F E).FullSubcategory ⥤
    (constructibleComplex S.spaceStack F E).FullSubcategory :=
  latticeInverseImage F S.isSmooth_fromSpace E

end Adic

end WebsterWilliamson
