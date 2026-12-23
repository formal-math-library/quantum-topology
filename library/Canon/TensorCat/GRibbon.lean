import Canon.Lemmas.FurtherTheory.CrossedRibbon.Traces
import Canon.Lemmas.TensorCat.GCrossed.TrivialComponent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Canon.TensorCat.GFusion
import Canon.TensorCat.PivotalFunctor

/-!
# Ribbon and modular crossed categories

* `TensorCat.BraidedGCrossed.crossedTwist`: the twist of a braided `G`-crossed pivotal category.
* `TensorCat.BraidedGCrossed.IsGRibbon`: the twist is self-dual and the action is pivotal.
* `TensorCat.BraidedGCrossed.IsGModular`: a `G`-modular category.
-/

universe w w' v u

namespace TensorCat.BraidedGCrossed

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- The twist `θ_X : X ⟶ T_g X` of an object of degree `g`: the partial trace on the right of
the crossed braiding `c_{X,X}`.

See more: turaev-virelizier-3-dimensional-homotopy p.6
Convention: the braiding moves the first factor over, `c_{X,Y} : X ⊗ Y ⟶ T_g Y ⊗ X`, where the source has `τ_{X,Y} : X ⊗ Y ⟶ Y ⊗ φ_{|Y|} X`; its definition is mirrored accordingly, with `T_g = φ_{g⁻¹}`. -/
def crossedTwist (S : BraidedGCrossed k G C) (g : G) (X : C) (hX : S.grading.component g X) :
    X ⟶ (S.action.F g).obj X :=
  (ρ_ X).inv ≫ X ◁ η_ X (Xᘁ : C) ≫ (α_ X X (Xᘁ : C)).inv ≫
    (S.braiding g X hX X).hom ▷ (Xᘁ : C) ≫ (α_ ((S.action.F g).obj X) X (Xᘁ : C)).hom ≫
    (S.action.F g).obj X ◁ ((PivotalCategoryB.pivotalIso X).hom ▷ (Xᘁ : C) ≫
      ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ≫ (ρ_ ((S.action.F g).obj X)).hom

/-- A braided `G`-crossed pivotal category is `G`-ribbon when the dual of an object of degree
`g` has degree `g⁻¹`, the action is by pivotal functors and the twist is self-dual: for `X` of
degree `g` the twist of `T_g(Xᘁ)`, carried back to `Xᘁ`, is the dual morphism of `θ_X`, the
duals being compared by the evaluations.

See more: turaev-virelizier-3-dimensional-homotopy p.6
Convention: the condition on `θ` is the equality of the two morphisms `T_g(Xᘁ) ⊗ X ⟶ 𝟙` that the two sides give, so that no isomorphism `T_g(Xᘁ) ≅ (T_g X)ᘁ` has to be chosen; as in the source the twist is derived from the braiding, so only its self-duality is asked. -/
structure IsGRibbon (S : BraidedGCrossed k G C) : Prop where
  /-- The dual of an object of degree `g` has degree `g⁻¹`. -/
  dual_mem : ∀ g X, S.grading.component g X → S.grading.component g⁻¹ (Xᘁ : C)
  /-- The action is by pivotal functors. -/
  isPivotalFunctor : ∀ g, IsPivotalFunctor (S.action.F g)
  /-- The twist is self-dual. -/
  twist_dual : ∀ g X (hX : S.grading.component g X)
    (hY : S.grading.component g⁻¹ ((S.action.F g).obj (Xᘁ : C))),
    (S.crossedTwist g⁻¹ ((S.action.F g).obj (Xᘁ : C)) hY ≫
          (S.action.γ g⁻¹ g).hom.app (Xᘁ : C) ≫
            eqToHom (congrArg (fun m => (S.action.F m).obj (Xᘁ : C)) (inv_mul_cancel g)) ≫
              S.action.unitIso.hom.app (Xᘁ : C)) ▷ X ≫ ε_ X (Xᘁ : C) =
      (S.action.F g).obj (Xᘁ : C) ◁ S.crossedTwist g X hX ≫ μ (S.action.F g) (Xᘁ : C) X ≫
        (S.action.F g).map (ε_ X (Xᘁ : C)) ≫ Functor.OplaxMonoidal.η (S.action.F g)

/-- All `G`-ribbon categories are spherical. -/
theorem IsGRibbon.isSpherical {S : BraidedGCrossed k G C} (hS : S.IsGRibbon) : IsSpherical C :=
  FurtherTheory.CrossedRibbon.isSpherical_of_twist hS.dual_mem hS.isPivotalFunctor hS.twist_dual

/-- A braided `G`-crossed pivotal category over `k` is `G`-modular when it is an additive `G`-fusion
category, it is `G`-ribbon and the S-matrix of its neutral component, the traces of the double
braidings of representatives of the simple objects of degree `1`, is invertible.  Such a category is
spherical, which is written out with the proof that it adds nothing.

See more: turaev-virelizier-3-dimensional-homotopy p.7
Convention: sphericity, which the source derives from the ribbon condition, is derived here too; the S-matrix is asked to be invertible for every representative family, all of which give the same matrix up to renumbering. -/
def IsGModular (S : BraidedGCrossed k G C) : Prop :=
  let D : Prop := ∀ (n : ℕ) (I : Fin n → C) (h : S.grading.IsRepresentativeSimples k 1 I),
    IsUnit (Matrix.of fun i j => PivotalCategoryB.scalarTrace k
      ((S.trivialBraiding (I i) (h.mem i) (I j)).hom ≫
        (S.trivialBraiding (I j) (h.mem j) (I i)).hom)).det
  (⟨S.grading.IsGFusion k ∧ IsSpherical C ∧ S.IsGRibbon ∧ D,
    fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.2.1.isSpherical, h.2⟩⟩ :
    {P : Prop // P ↔ S.grading.IsGFusion k ∧ S.IsGRibbon ∧ D}).1

end TensorCat.BraidedGCrossed
