import Canon.Lemmas.TensorCat.GCrossed.TrivialComponent
import Canon.TensorCat.GCentre

/-!
# The canonical structure on the centre of a graded category

* `TensorCat.Grading.IsGCentreStructure`: a braided `G`-crossed structure on the `G`-centre has an
  enhanced braiding extending the half-braidings; `Canon.TensorCat.GCentre.Construction` has the
  constructed structure, which has one for a fusion category.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading

open CategoryTheory MonoidalCategory
open Functor.OplaxMonoidal

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- A braided `G`-crossed structure `S` on the `G`-centre is the canonical one when it grades a
half-braiding by its object and some natural isomorphisms `e : V ⊗ A ≅ T_g A ⊗ V`, for `V` of
degree `g` in the category and `A` in the centre, enhance its braiding: they extend the crossed
braiding, are the inverse half-braidings for `g = 1` and satisfy both hexagon identities. Read at
`φ_g A = T_{g⁻¹} A`, their inverses are the enhanced braiding `τ : A ⊗ V ≅ V ⊗ φ_g A` of the
source, with its two distributivity laws.

See more: turaev-virelizier-3-dimensional-homotopy p.9
See more: turaev-virelizier-3-dimensional-homotopy p.47
See more: turaev-virelizier-3-dimensional-homotopy p.49
Convention: the source's data in the form of `BraidedGCrossed`, whose braiding moves the first factor over: the crossing is `φ_g = T_{g⁻¹}`, the enhanced braiding is inverse to `e`. For a `G`-fusion category these properties fix it up to isomorphism, so no idempotent is split. -/
def IsGCentreStructure (γ : Grading G C) (S : BraidedGCrossed k G γ.GCentre) : Prop :=
  (∀ g (A : γ.GCentre), S.grading.component g A ↔ γ.component g A.1) ∧
  ∃ e : ∀ g (V : C), γ.component g V → ∀ A : γ.GCentre, V ⊗ A.1 ≅ ((S.action.F g).obj A).1 ⊗ V,
    (∀ g (V V' : C) (hV : γ.component g V) (hV' : γ.component g V') (f : V ⟶ V') (A : γ.GCentre),
      f ▷ A.1 ≫ (e g V' hV' A).hom = (e g V hV A).hom ≫ ((S.action.F g).obj A).1 ◁ f) ∧
    (∀ g (V : C) (hV : γ.component g V) (A B : γ.GCentre) (f : A ⟶ B),
      V ◁ f.f ≫ (e g V hV B).hom = (e g V hV A).hom ≫ ((S.action.F g).map f).f ▷ V) ∧
    (∀ g (B : γ.GCentre) (hB : S.grading.component g B) (hB' : γ.component g B.1) (A : γ.GCentre),
      (S.braiding g B hB A).hom.f = (e g B.1 hB' A).hom) ∧
    (∀ (V : C) (hV : γ.component 1 V) (A : γ.GCentre),
      (e 1 V hV A).hom ≫ (S.action.unitIso.hom.app A).f ▷ V = (A.2.β V hV).inv) ∧
    (∀ g (V : C) (hV : γ.component g V) (A B : γ.GCentre),
      (α_ V A.1 B.1).hom ≫ (e g V hV (A ⊗ B)).hom ≫ (δ (S.action.F g) A B).f ▷ V ≫
          (α_ ((S.action.F g).obj A).1 ((S.action.F g).obj B).1 V).hom =
        (e g V hV A).hom ▷ B.1 ≫ (α_ ((S.action.F g).obj A).1 V B.1).hom ≫
          ((S.action.F g).obj A).1 ◁ (e g V hV B).hom) ∧
    ∀ g h (V W : C) (hV : γ.component g V) (hW : γ.component h W) (A : γ.GCentre),
      (α_ V W A.1).inv ≫ (e (g * h) (V ⊗ W) (γ.tensor_mem hV hW) A).hom ≫
          ((S.action.γ g h).inv.app A).f ▷ (V ⊗ W) ≫
            (α_ ((S.action.F g).obj ((S.action.F h).obj A)).1 V W).inv =
        V ◁ (e h W hW A).hom ≫ (α_ V ((S.action.F h).obj A).1 W).inv ≫
          (e g V hV ((S.action.F h).obj A)).hom ▷ W

end TensorCat.Grading
