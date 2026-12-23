import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.TensorCat.Modular
import Canon.TensorCat.Ribbon

/-!
# Special and symmetric Frobenius algebras in a ribbon category

In a braided category with right duals an automorphism `θ` of the identity functor, in use a
ribbon structure, makes the right dual `Aᘁ` of every object `A` also a left dual, with
coevaluation `(Aᘁ ◁ θ_A) ∘ c_{A,Aᘁ} ∘ coev_A`.  An algebra with a form `ε` is symmetric when the two maps `A ⟶ Aᘁ` given by the pairing `ε ∘ μ` through the two
coevaluations agree.

## Main definitions

* `TensorCat.IsSymmetricAlgebra θ A ε`: symmetry of the algebra `A` with the form `ε`.
* `TensorCat.IsSpecialSymmetricFrobenius k θ A`: a Frobenius object that is special and symmetric.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coevaluation `b̃_X : 𝟙 ⟶ Xᘁ ⊗ X` of the second duality that `θ` gives. -/
def coevaluationTwisted [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (X : C) : 𝟙_ C ⟶ (Xᘁ : C) ⊗ X :=
  η_ X (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ (Xᘁ : C) ◁ θ.hom.app X

variable (A : C) [MonObj A]

/-- The map `Φ₁ : A ⟶ Aᘁ` of a form `ε` through the coevaluation of the right dual. -/
def pairingMapRight (ε' : A ⟶ 𝟙_ C) : A ⟶ (Aᘁ : C) :=
  (ρ_ A).inv ≫ A ◁ η_ A (Aᘁ : C) ≫ (α_ A A (Aᘁ : C)).inv ≫ (μ[A] ≫ ε') ▷ (Aᘁ : C) ≫
    (λ_ (Aᘁ : C)).hom

/-- The map `Φ₂ : A ⟶ Aᘁ` of a form `ε` through the twisted coevaluation. -/
def pairingMapLeft [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (ε' : A ⟶ 𝟙_ C) : A ⟶ (Aᘁ : C) :=
  (λ_ A).inv ≫ coevaluationTwisted θ A ▷ A ≫ (α_ (Aᘁ : C) A A).hom ≫
    (Aᘁ : C) ◁ (μ[A] ≫ ε') ≫ (ρ_ (Aᘁ : C)).hom

/-- An algebra `A` with a morphism `ε : A ⟶ 𝟙` is symmetric when the two morphisms
`Φ₁ = ((ε ∘ μ) ⊗ id) ∘ (id ⊗ b_A)` and `Φ₂ = (id ⊗ (ε ∘ μ)) ∘ (b̃_A ⊗ id)` from `A` to its dual
are equal, `b̃_A = (id ⊗ θ_A) ∘ c ∘ b_A` being the coevaluation of the left duality that `θ` gives
on the same dual objects; this left duality agrees with the right one on morphisms.

See more: frs-tft-construction-rcft p.37 ; frs-tft-construction-rcft p.15
Convention: the sovereign structure is the one that a ribbon structure `θ` gives to a braided category with duals; outside that domain, for any automorphism `θ` of the identity functor, the same equation is taken, `b̃` being still a left coevaluation that agrees with the right duality on morphisms. -/
def IsSymmetricAlgebra [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (ε' : A ⟶ 𝟙_ C) : Prop :=
  pairingMapRight A ε' = pairingMapLeft A θ ε'

/-- A Frobenius object `A` of a linear braided category with ribbon structure `θ` is special
symmetric Frobenius when `η ≫ ε` and `Δ ≫ μ` are non-zero scalar multiples of the identities of
`𝟙` and of `A`, and `A` with its counit is symmetric for the sovereign structure of `θ`.

See more: frs-tft-construction-rcft p.37 ; frs-tft-construction-rcft p.36
Convention: the duality is sovereign through `θ`, which is required to be a ribbon structure (field `isRibbon`), so the notion fails for any other automorphism; the scalars are only required to be non-zero, as in the source's definition; the normalisation `Δ ≫ μ = 𝟙` is not part of it. -/
structure IsSpecialSymmetricFrobenius (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (A : C) [FrobeniusObj A] : Prop where
  /-- `ε ∘ η` is a non-zero scalar. -/
  one_counit : ∃ b : k, b ≠ 0 ∧ η[A] ≫ ε[A] = b • 𝟙 (𝟙_ C)
  /-- `μ ∘ Δ` is a non-zero scalar. -/
  comul_mul : ∃ b : k, b ≠ 0 ∧ Δ[A] ≫ μ[A] = b • 𝟙 A
  /-- The algebra is symmetric for the counit. -/
  symmetric : IsSymmetricAlgebra A θ ε[A]
  /-- `θ` is a ribbon structure, so that the left dual of `θ` makes the category sovereign. -/
  isRibbon : IsRibbon θ

end TensorCat
