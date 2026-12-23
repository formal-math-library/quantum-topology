/-
Tests for `Canon.Published2.TwoGroupHom.GluedAssociator`.
-/
import Canon.Lemmas.Links2.TwoGroupHom.GroupAlgebra
import Canon.Published2.TwoGroupHom.GluedAssociator

/-!
# Tests for associativity in a glued category

A 3-cocycle `ω` on a finite group gives a homomorphism over vector spaces. In its glued category the
graded vector space with a line in every degree has a multiplication with coefficients `ψ`. It is
associative exactly when the coboundary of `ψ` is `ω`.
-/

noncomputable section

namespace Published2.GluedAssociatorSanity

open CategoryTheory MonoidalCategory TensorCat groupCohomology TwoGroupHom TwoGroupHom.Glued

open scoped CategoryTheory.Prod

/-- A multiplication with the coefficients `ψ` on the graded vector space with a line in every
degree is associative exactly when `ψ (g, h) ψ (g h, l) = ω (g, h, l) ψ (h, l) ψ (g, h l)`. -/
theorem linesMul_assoc_iff {G : Type} [Group G] [Finite G] (ω : G → G → G → ℚˣ)
    (hω : IsMulCocycle₃B ω) (ψ : G → G → ℚ) :
    (tensor (ofCocycle ω hω)).map (linesMul ψ ×ₘ 𝟙 (lines ω hω)) ≫ linesMul ψ =
        (associator (lines ω hω) (lines ω hω) (lines ω hω)).hom ≫
          (tensor (ofCocycle ω hω)).map (𝟙 (lines ω hω) ×ₘ linesMul ψ) ≫ linesMul ψ ↔
      ∀ g h l, ψ g h * ψ (g * h) l = ω g h l * (ψ h l * ψ g (h * l)) := by
  let A := lines ω hω
  let x := lineMul ℚ ▷ line ℚ ≫ lineMul ℚ
  have key {g h l a m : G} (p : g * h = a) (p' : a * l = m) :
      ιLeft A A A p p' ≫ ((associator A A A).hom ≫
        (tensor (ofCocycle ω hω)).map (𝟙 A ×ₘ linesMul ψ) ≫ linesMul ψ) m =
      (ω g h l * (ψ h l * ψ g (h * l))) • x := by
    have q' : g * (h * l) = m := by rw [← mul_assoc, p, p']
    refine (Category.assoc _ _ _).trans ((ι_associator_assoc A A A p rfl p' q' _).trans ?_)
    refine (congrArg _ ((Category.assoc _ _ _).symm.trans (ιRight_linesMul ψ rfl q'))).trans ?_
    change ((ω g h l : ℚ) • (α_ (line ℚ) (line ℚ) (line ℚ)).hom) ≫
      ((ψ h l * ψ g (h * l)) • (line ℚ ◁ lineMul ℚ ≫ lineMul ℚ)) = _
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, triangle_assoc, ← unitors_equal]
  constructor
  · intro e g h l
    have p : g * h = g * h := rfl
    have p' : g * h * l = g * h * l := rfl
    have e' := congrArg (fun f => ιLeft A A A p p' ≫ f (g * h * l)) e
    exact smul_left_injective ℚ lineMul_lineMul_ne_zero
      ((ιLeft_linesMul ψ p p').symm.trans (e'.trans (key p p')))
  · intro e
    funext m
    refine hom_ext_left fun {g h a l} p p' =>
      (ιLeft_linesMul ψ p p').trans ((key p p').trans ?_).symm
    rw [← e, p]

end Published2.GluedAssociatorSanity

end
