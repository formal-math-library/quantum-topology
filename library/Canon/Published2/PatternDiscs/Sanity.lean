import Canon.Published2.PatternDiscs

/-!
# Tests for the functors of discs in the surface of a gluing pattern
-/

namespace Published2.PatternDiscs.Sanity

open CategoryTheory MonoidalCategory

variable {n : ℕ} {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  (P : Surface.GluingPattern n) (A : BraidedCategory.CoendAlgebra C)
  [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- Value: two discs with the labels `V` and `W` give the object `F_A^{⊗ n} ⊗ (V ⊗ W)`. -/
theorem functor_two_obj (V W : C) :
    ((functor P A 2).obj ![V, W]).X = GluingPattern.tensorPow A.X n ⊗ (V ⊗ W) :=
  rfl

/-- Value: one disc gives the functor of free modules. -/
theorem functor_one_obj (V : C) :
    (functor P A 1).obj ![V] = (Mod.free (GluingPattern.algebra P A).X).obj V :=
  rfl

/-- Value: without discs there is the algebra, as a module over itself. -/
theorem nonempty_iso_regular (V : Fin 0 → C) :
    Nonempty ((functor P A 0).obj V ≅ Mod.regular (GluingPattern.algebra P A).X) := by
  let a := (GluingPattern.algebra P A).X
  have h : ((α_ a a (𝟙_ C)).inv ≫ MonObj.mul ▷ 𝟙_ C) ≫ (ρ_ a).hom =
      a ◁ (ρ_ a).hom ≫ MonObj.mul := by
    simp
  refine ⟨Mod.Hom.mk' (ρ_ a).hom h, Mod.Hom.mk' (ρ_ a).inv ?_, ?_, ?_⟩
  · change MonObj.mul ≫ (ρ_ a).inv = a ◁ (ρ_ a).inv ≫ (α_ a a (𝟙_ C)).inv ≫ MonObj.mul ▷ 𝟙_ C
    rw [Iso.comp_inv_eq, Category.assoc, h]
    simp
  · exact Mod.hom_ext _ _ (ρ_ a).hom_inv_id
  · exact Mod.hom_ext _ _ (ρ_ a).inv_hom_id

/-- Property: the module is free on the product of the labels. A morphism from this product to a
module extends in exactly one way. -/
theorem existsUnique_hom {m : ℕ} (V : Fin m → C) (M : Mod C (GluingPattern.algebra P A).X)
    (f : (tensorTupleFunctor C m).obj V ⟶ M.X) :
    ∃! g : (functor P A m).obj V ⟶ M,
      ((λ_ _).inv ≫ MonObj.one ▷ _) ≫ g.hom = f := by
  have h := ((Mod.freeForgetAdj _).homEquiv _ M).bijective.existsUnique f
  simp only [Adjunction.homEquiv_unit] at h
  exact h

end Published2.PatternDiscs.Sanity
