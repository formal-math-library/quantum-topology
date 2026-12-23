import Canon.PrTensor.Presentation.Proofs.Model.TwoCoherence
import Canon.PrTensor.Presentation.Proofs.Model.UnitMorita

/-!
# A product of collages as a level diagram on two points

A product of collages defines a level diagram on two points with canonical units; it satisfies
the Morita condition when the three collages do and the product is a Deligne–Kelly product.

Original citation: Segal, Categories and cohomology theories.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Section 2.2; Mandell, An
inverse K-theory functor, arXiv:1002.3622, Construction 3.1 with Variant 3.4; Heunen, Vicary,
Categorical Quantum Mechanics: An Introduction, Lemma 8.47 (after Segal, 1974).
-/

noncomputable section

open CategoryTheory

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B C : Collage k P}

open UnitVect

namespace LevelData

/-- The level diagram on two points of a product of collages, with canonical unit data. -/
def ofProduct (Φ : CollageProduct A B C) : LevelData k 2 P where
  collage S := twoCollage A B C (twoColour S)
  prod s := twoProd Φ (.ofSum s)
  one hS := twoOne A B C (twoColour_eq_none hS)
  α h₁ h₂ h₃ h₄ _ _ h := twoα Φ (.ofSum h₁) (.ofSum h₂) (.ofSum h₃) (.ofSum h₄) h
  σ h₁ h₂ _ _ h := twoσ Φ (.ofSum h₁) (.ofSum h₂) h
  υ hE h₁ _ _ h := twoυ Φ (twoColour_eq_none hE) (.ofSum h₁) h
  α_naturality _ _ _ _ _ _ h _ _ f _ _ g _ _ e := twoα_naturality _ _ _ _ h f g e
  σ_naturality _ _ _ _ h _ _ f _ _ g := twoσ_naturality _ _ h f g
  υ_naturality _ _ _ _ h _ _ f := twoυ_naturality _ _ h f
  α_comp _ _ _ _ _ _ _ h h' := twoα_comp _ _ _ _ h h'
  α_unit _ _ _ _ i := twoα_unit _ _ _ _ i
  σ_comp _ _ _ _ _ h h' := twoσ_comp _ _ h h'
  σ_unit _ _ i := twoσ_unit _ _ i
  υ_comp _ _ _ _ _ h h' := twoυ_comp _ _ h h'
  υ_unit _ _ i := twoυ_unit _ _ i
  α_pentagon _ _ _ _ _ _ _ _ _ _ _ _ h := twoα_pentagon _ _ _ _ _ _ _ _ _ _ h
  σ_hexagon _ _ _ _ _ _ _ _ _ _ _ h := twoσ_hexagon _ _ _ _ _ _ _ _ _ h
  σ_σ _ _ _ _ h := twoσ_σ _ _ h
  α_υ _ _ _ _ _ _ h := twoα_υ _ _ _ _ h

/-- The diagram on two points of a Deligne–Kelly product of Morita diagrams is one of the Morita
3-category. -/
theorem isMoritaLevel_ofProduct {Φ : CollageProduct A B C} (hA : A.IsMoritaDiagram)
    (hB : B.IsMoritaDiagram) (hC : C.IsMoritaDiagram)
    (hΦ : ∀ i j h, IsDeligneKellyProduct k (Φ.functor i j h)) : (ofProduct Φ).IsMoritaLevel where
  isMoritaDiagram S := by
    have key : ∀ c, (twoCollage A B C c).IsMoritaDiagram := by
      rintro (_ | _ | _ | _)
      exacts [isMoritaDiagram_trivialCollage, hA, hB, hC]
    exact key _
  isDeligneProduct {T U W} s i j h := by
    have key : ∀ {t u w : Option TwoPart} (p : TwoSplit t u w),
        IsDeligneKellyProduct k ((twoProd Φ p).functor i j h) := by
      intro t u w p
      cases p with
      | left c => exact Copower.isDeligneKellyProduct _
      | right p =>
        exact isDeligneKellyProduct_iff.1
          (isDeligneKellyProduct_flip
            (isDeligneKellyProduct_iff.2 (Copower.isDeligneKellyProduct _)))
      | pair => exact hΦ i j h
      | swap =>
        exact isDeligneKellyProduct_iff.1
          (isDeligneKellyProduct_flip (isDeligneKellyProduct_iff.2 (hΦ i j h)))
    exact key _
  isUnitCollage {S} hS i j h := by
    have key : ∀ c (hc : c = none), IsFreeOn k ((twoOne A B C hc).cell i j h) := by
      rintro c rfl
      exact isFreeOn_unit
    exact key _ (twoColour_eq_none hS)

end LevelData

end BraidedDualizability.TensModel

end
