/-
The braiding of the canonical functor to the equivariantization of a de-equivariantization.
-/
import Canon.CategoryTheory.Monoidal.Functor.Strong
import Canon.Lemmas.Published5.FreeEquivariantMonoidal
import Canon.Lemmas.Published5.FreeModuleBraiding
import Canon.Lemmas.TensorCat.Gauging.DeEquivBridge
import Canon.Lemmas.TensorCat.Gauging.EquivariantBraiding
import Canon.Lemmas.TensorCat.Gauging.GradedExt
import Canon.Published5.FreeEquivariant

/-!
# The canonical functor to the equivariantization is braided

Let a braided functor map the representations of a finite group `G` to a braided category `D`. Then
the de-equivariantization `D_G` is a braided `G`-crossed category, and its equivariant objects form
a braided category. The canonical tensor functor from `D` to the equivariant objects, which sends
`X` to the free module `A ⊗ X` over the functions on `G`, is braided.

## Main definitions

* `Published5.deEquivCrossed`: the de-equivariantization as a braided `G`-crossed category.
* `Published5.freeEquivariantBraided`: the functor as a braided functor.
-/

noncomputable section

universe v₁ u₁ u

namespace Published5

open CategoryTheory MonoidalCategory TensorCat Limits
open TensorCat.Gauging (braidedViaCenter centralFunctorOfBraided)
open Functor.LaxMonoidal

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection
  braidedViaCenter

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [IsIdempotentComplete D]

variable [BraidedCategory D] [Preadditive D] [Linear k D] [MonoidalPreadditive D]
  [MonoidalLinear k D] {ι : Rep.FinDim k G ⥤ D} [ι.Braided]

/-- The braiding of `D` induces the structure of a braided `G`-crossed category on `D_G`. -/
theorem exists_isDeEquivariantization (hι : IsTensorFunctor k ι) :
    ∃ S : BraidedGCrossed k G (Mod D (centralFunctorOfBraided ι).regularAlgebra.X),
      IsDeEquivariantization ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D)
        (hι := hι) S :=
  (Gauging.exists_isModuleCrossed_ofBraided ι hι).imp fun _ hS => hS.isDeEquivariantization hι

/-- The de-equivariantization `D_G` as a braided `G`-crossed category. Its objects are the modules
over the algebra `A` of functions on `G`, and `G` acts by translating functions. A module has degree
`g` when its double braiding with `A` is the translation by `g`, and the crossed braiding is induced
by the braiding of `D`. There is one such structure. -/
def deEquivCrossed (hι : IsTensorFunctor k ι) :
    BraidedGCrossed k G (Mod D (centralFunctorOfBraided ι).regularAlgebra.X) :=
  (exists_isDeEquivariantization hι).choose

/-- The conditions that determine the structure of the de-equivariantization. -/
theorem isDeEquivariantization_deEquivCrossed (hι : IsTensorFunctor k ι) :
    IsDeEquivariantization ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D) (hι := hι)
      (deEquivCrossed hι) :=
  (exists_isDeEquivariantization hι).choose_spec

/-- The braiding of the equivariantization of `D_G` that the crossed braiding of `D_G` induces. For
equivariant objects `X`, with homogeneous parts `X_g`, and `Y`, with structure `v_g : g(Y) ≅ Y`, it
is the sum of the isomorphisms `X_g ⊗ Y ≅ g(Y) ⊗ X_g ≅ Y ⊗ X_g`. -/
@[instance_reducible]
def deEquivBraided (hι : IsTensorFunctor k ι) :
    BraidedCategory (Equivariant (centralFunctorOfBraided ι).deEquivAction) :=
  (show (deEquivCrossed hι).action = (centralFunctorOfBraided ι).deEquivAction from
    (isDeEquivariantization_deEquivCrossed hι).action_eq) ▸
      (deEquivCrossed hι).equivariantBraidedCategory

/-- The braiding of the equivariantization of `D_G` is induced by the crossed braiding. -/
theorem isEquivariantBraiding_deEquivBraided (hι : IsTensorFunctor k ι) :
    (deEquivCrossed hι).IsEquivariantBraiding
      ((isDeEquivariantization_deEquivCrossed hι).action_eq ▸ deEquivBraided hι) := by
  have h1 {T : GroupAction G (Mod D (centralFunctorOfBraided ι).regularAlgebra.X)}
      (hT : (deEquivCrossed hι).action = T) : (deEquivCrossed hι).IsEquivariantBraiding
        (hT ▸ (hT ▸ (deEquivCrossed hι).equivariantBraidedCategory :
          BraidedCategory (Equivariant T))) := by
    subst hT
    exact fun X Y _ _ hW j => (deEquivCrossed hι).whiskerRight_comp_equivariantBraiding X Y hW j
  exact h1 (isDeEquivariantization_deEquivCrossed hι).action_eq

/-- The braiding of `A ⊗ X` with `A ⊗ Y` becomes the braiding of `X` with `Y`. -/
theorem freeEquivariant_braiding {hι : IsTensorFunctor k ι}
    {S : BraidedGCrossed k G (Mod D (centralFunctorOfBraided ι).regularAlgebra.X)}
    (hS : IsDeEquivariantization ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D)
      (hι := hι) S)
    {b : BraidedCategory (Equivariant (centralFunctorOfBraided ι).deEquivAction)}
    (hb : S.IsEquivariantBraiding (hS.action_eq ▸ b)) (X Y : D) :
    μ (freeEquivariant (centralFunctorOfBraided ι)).toFunctor X Y ≫
        (freeEquivariantFunctor (centralFunctorOfBraided ι)).map (β_ X Y).hom =
      (b.braiding _ _).hom ≫ μ (freeEquivariant (centralFunctorOfBraided ι)).toFunctor Y X := by
  refine Equivariant.hom_ext (S.grading.whiskerRight_hom_ext fun g W hW j => ?_)
  obtain ⟨c, hc, hj⟩ := exists_isInducedBraiding hS hb hW
    (X := (freeEquivariantFunctor (centralFunctorOfBraided ι)).obj X) j
    ((freeEquivariantFunctor (centralFunctorOfBraided ι)).obj Y)
  refine Eq.trans ?_ ((congrArg
    (· ≫ (μ (freeEquivariant (centralFunctorOfBraided ι)).toFunctor Y X).1) hj).symm.trans
      (Category.assoc _ _ _))
  have hp : Epi (μ (Mod.forget (centralFunctorOfBraided ι).regularAlgebra.X) W
      ((freeOver (centralFunctorOfBraided ι)).obj Y)) := epi_of_isColimit_cofork
    ((centralFunctorOfBraided ι).tensorCategory_spec.1.2.2 _ _).choose_spec.some
  refine Mod.hom_ext _ _ (hp.left_cancellation _ _ ?_)
  have h1 := μ_natural_left (Mod.forget (centralFunctorOfBraided ι).regularAlgebra.X) j
    ((freeOver (centralFunctorOfBraided ι)).obj Y)
  have h2 := μ_natural_left (Mod.forget (centralFunctorOfBraided ι).regularAlgebra.X)
    (freeShift (centralFunctorOfBraided ι) Y g).hom W
  have h3 := μ_natural_right (Mod.forget (centralFunctorOfBraided ι).regularAlgebra.X)
    ((freeOver (centralFunctorOfBraided ι)).obj Y) j
  have h4 := μ_freeEquivariant (centralFunctorOfBraided ι) X Y
  have h5 := μ_freeEquivariant (centralFunctorOfBraided ι) Y X
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1.symm).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) h4))).trans ?_)
  exact (braiding_nuB (A := (centralFunctorOfBraided ι).regularAlgebra.X)
    (r := (regularTranslationAut (centralFunctorOfBraided ι) g).hom) j.isModHom.smul_hom
    (ra_eq_of_monodromy (CentralFunctor.𝔸 (centralFunctorOfBraided ι)).mul_comm j.isModHom.smul_hom
      ((hS.component_iff g W).1 hW)) Y).trans (comp_squares hc h2 h3 h5).symm

/-- The canonical functor from a braided category `D` to the equivariantization of its
de-equivariantization `D_G`, as a braided functor.

Here `ι` is a braided tensor functor from the representations of `G` to `D`, and `D_G` is the
category of modules over the algebra `A` of functions on `G`, with the structure of a braided
`G`-crossed category that the braiding of `D` induces (`deEquivCrossed`). The functor is
`freeEquivariant`: it sends `X` to the free module `A ⊗ X`. The braiding of the equivariantization
is the one that the crossed braiding of `D_G` induces (`deEquivBraided`).

See more: dgno-braided-fusion-i p.49
See more: dgno-braided-fusion-i p.53
See more: egno-tensor-categories p.272 -/
def freeEquivariantBraided (hι : IsTensorFunctor k ι) :
    letI := deEquivBraided hι
    BraidedFunctor D (Equivariant (centralFunctorOfBraided ι).deEquivAction) :=
  letI := deEquivBraided hι
  { toFunctor := (freeEquivariant (centralFunctorOfBraided ι)).toFunctor
    braided :=
      { (freeEquivariant (centralFunctorOfBraided ι)).monoidal with
        braided := freeEquivariant_braiding (isDeEquivariantization_deEquivCrossed hι)
          (isEquivariantBraiding_deEquivBraided hι) } }

end Published5

end
