import Canon.Published3.Category.RegularBraidedModule
import Canon.TensorCat.BraidedModule.Sanity

/-!
# A braided category as a braided module category over itself: tests

* Going around the unit object is the identity, and this determines the structure.
* Over a symmetric category all automorphisms are the identity.
* On the braided line, where a braiding of `m` and `x` is labelled by `m x`, the automorphism of
  `m ⊗ x` is labelled `-2 m x`; the same automorphisms with the other sign are not such a structure.
-/

namespace Published3.RegularBraidedModuleSanity

open CategoryTheory MonoidalCategory MonoidalRightAction TensorCat

universe v u

section General

variable (A : Type u) [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- Going around the unit object is the identity. -/
theorem aut_unit (x : A) : (regularBraidedModule A).aut (𝟙_ A) x = Iso.refl (𝟙_ A ⊗ x) := by
  ext
  simp [regularBraidedModule]

/-- The structure is determined by what happens around the unit object. -/
theorem eq_regularBraidedModule (B : BraidedModuleCategory A A)
    (hB : ∀ x : A, B.aut (𝟙_ A) x = Iso.refl (𝟙_ A ⊗ x)) : B = regularBraidedModule A := by
  have key : ∀ m x : A, B.aut m x = (regularBraidedModule A).aut m x := fun m x => by
    have h1 := B.aut_action (𝟙_ A) m x
    have h2 := (regularBraidedModule A).aut_action (𝟙_ A) m x
    rw [hB] at h1
    rw [aut_unit, ← h1] at h2
    have h3 := B.aut_naturality (λ_ m).hom (𝟙 x)
    have h4 := (regularBraidedModule A).aut_naturality (λ_ m).hom (𝟙 x)
    ext
    exact ((cancel_epi ((λ_ m).hom ⊗ₘ 𝟙 x)).1 (h4.trans
      ((congrArg (· ≫ ((λ_ m).hom ⊗ₘ 𝟙 x)) h2).trans h3.symm))).symm
  obtain ⟨aut, _, _, _⟩ := B
  obtain rfl : aut = (regularBraidedModule A).aut := funext fun m => funext (key m)
  rfl

end General

/-- Over a symmetric category all the automorphisms are the identity. -/
theorem aut_of_symmetric (A : Type u) [Category.{v} A] [MonoidalCategory A] [SymmetricCategory A]
    (m x : A) : (regularBraidedModule A).aut m x = Iso.refl (m ⊗ x) :=
  BraidedModuleSanity.regular_aut_of_symmetric A m x

open CategoryTheory.EnrichedSanity CategoryTheory.EnrichedSanity.BraidLine

/-- On the braided line the automorphism of `m ⊗ x` is labelled `-2 m x`. -/
theorem braidLine_lab_aut (m x : BraidLine) :
    lab ((regularBraidedModule BraidLine).aut m x).hom = -(2 * m.val * x.val) :=
  BraidedModuleSanity.braidLine_lab_regular m x

/-- On the braided line the inverse automorphisms are not a braided module structure. -/
theorem braidLine_not_exists_aut_symm : ¬ ∃ B : BraidedModuleCategory BraidLine BraidLine,
    ∀ m x : BraidLine, B.aut m x = ((regularBraidedModule BraidLine).aut m x).symm := by
  rintro ⟨B, hB⟩
  have key : ∀ m x : BraidLine, lab (B.aut m x).hom = m.val * x.val + x.val * m.val := fun m x => by
    rw [hB]
    exact lab_comp_of_eq (β_ m x).hom (β_ x m).hom rfl
  have h := BraidedModuleSanity.braidLine_lab_aut B ⟨1⟩ ⟨1⟩
  rw [key, key] at h
  exact absurd h (by decide)

end Published3.RegularBraidedModuleSanity
