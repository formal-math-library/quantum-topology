import Canon.Topology.ConfigurationSpace.Basic
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.Data.Sum.Order

namespace PushoutProductPowWidening

open CategoryTheory Limits MonoidalCategory

/-- The cartesian monoidal structure (`⊗ = min`, `𝟙 = ⊤`) on the bounded linear order
`ℕ ⊕ₗ ℕᵒᵈ`, from its finite products.
See more: Lurie, Higher Algebra, Notation 4.5.4.1, pdf p. 606.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
noncomputable local instance : CartesianMonoidalCategory (ℕ ⊕ₗ ℕᵒᵈ) :=
  .ofHasFiniteProducts

/-- The arrow `1 ⟶ 3` of the first copy of `ℕ` in `ℕ ⊕ₗ ℕᵒᵈ`.
See more: Lurie, Higher Algebra, Notation 4.5.4.1, pdf p. 606.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
def oneToThree : Arrow (ℕ ⊕ₗ ℕᵒᵈ) :=
  Arrow.mk (homOfLE (Sum.Lex.inl_le_inl_iff.2 (by decide : (1 : ℕ) ≤ 3)) :
    toLex (Sum.inl 1 : ℕ ⊕ ℕᵒᵈ) ⟶ toLex (Sum.inl 3))

/-- `∧¹(f)` at `f = oneToThree`: its source is `1` and its target is `3`, the ends of `f`.
See more: Lurie, Higher Algebra, Notation 4.5.4.1, pdf p. 606.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
theorem pushoutProductPow_one_oneToThree :
    (Arrow.pushoutProductPow oneToThree 1).left = toLex (Sum.inl 1) ∧
      (Arrow.pushoutProductPow oneToThree 1).right = toLex (Sum.inl 3) := by
  refine ⟨le_antisymm (leOfHom (pushout.desc
      (CartesianMonoidalCategory.snd _ _ ≫ initial.to _) (ρ_ _).hom (Subsingleton.elim _ _)))
    (leOfHom ((ρ_ _).inv ≫ pushout.inr _ _)), ?_⟩
  exact le_antisymm (leOfHom (ρ_ _).hom) (leOfHom (ρ_ _).inv)

/-- `ℕ ⊕ₗ ℕᵒᵈ` has no colimits of shape `Discrete ℕ`: the coproduct of the family `n ↦ n` of the
first copy
of `ℕ` does not exist.
See more: Lurie, Higher Algebra, Notation 4.5.4.1, pdf p. 606.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
theorem not_hasColimitsOfShape_discrete_nat :
    ¬ HasColimitsOfShape (Discrete ℕ) (ℕ ⊕ₗ ℕᵒᵈ) := fun _ ↦ by
  let F : Discrete ℕ ⥤ ℕ ⊕ₗ ℕᵒᵈ := Discrete.functor fun n ↦ toLex (Sum.inl n)
  have hι : ∀ n : ℕ, toLex (Sum.inl n : ℕ ⊕ ℕᵒᵈ) ≤ colimit F :=
    fun n ↦ leOfHom (colimit.ι F ⟨n⟩)
  have hd : ∀ y : ℕ ⊕ₗ ℕᵒᵈ, (∀ n : ℕ, toLex (Sum.inl n : ℕ ⊕ ℕᵒᵈ) ≤ y) → colimit F ≤ y :=
    fun y hy ↦ leOfHom (colimit.desc F ⟨y, Discrete.natTrans fun n ↦ homOfLE (hy n.as)⟩)
  have key : ∀ s : ℕ ⊕ ℕᵒᵈ, (∀ n : ℕ, toLex (Sum.inl n : ℕ ⊕ ℕᵒᵈ) ≤ toLex s) →
      (∀ y : ℕ ⊕ₗ ℕᵒᵈ, (∀ n : ℕ, toLex (Sum.inl n : ℕ ⊕ ℕᵒᵈ) ≤ y) → toLex s ≤ y) → False := by
    rintro (m | k) h1 h2
    · exact absurd (Sum.Lex.inl_le_inl_iff.1 (h1 (m + 1))) (by omega)
    · have h := Sum.Lex.inr_le_inr_iff.1
        (h2 (toLex (Sum.inr (OrderDual.toDual (OrderDual.ofDual k + 1))))
          fun n ↦ Sum.Lex.inl_le_inr _ _)
      exact absurd (OrderDual.le_toDual.1 h) (by omega)
  exact key (ofLex (colimit F)) hι hd

/-- The print's standing assumption fails of `ℕ ⊕ₗ ℕᵒᵈ`: it does not admit (small) colimits,
while `∧¹(oneToThree)` is defined and computed above.
See more: Lurie, Higher Algebra, Notation 4.5.4.1, pdf p. 606.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
theorem not_hasColimits_and_pushoutProductPow :
    ¬ HasColimits (ℕ ⊕ₗ ℕᵒᵈ) ∧
      (Arrow.pushoutProductPow oneToThree 1).left = toLex (Sum.inl 1) ∧
      (Arrow.pushoutProductPow oneToThree 1).right = toLex (Sum.inl 3) :=
  ⟨fun _ ↦ not_hasColimitsOfShape_discrete_nat inferInstance, pushoutProductPow_one_oneToThree⟩

end PushoutProductPowWidening
