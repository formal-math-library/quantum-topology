import Canon.Lemmas.Links2.DeEquivariantization.SumTranslation

/-!
# Induced modules and the action of the group

Let a finite group `G` act on a linear monoidal category `C`. An object `X` of `C` induces a module
over the algebra of functions on `G` in the equivariantization of `C`. The module induced from the
translate `T_g X` is the translate by `g` of the module induced from `X`.

## Main definitions

* `Published2.DeEquivariantization.inducedTranslation he g`: this isomorphism, natural in `X`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

noncomputable section

namespace Published2.DeEquivariantization

variable {k : Type w} [Field k] {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {a : GroupAction G C}
  {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V).obj)}
  (he : Equivariant.IsRepEmbeddingVia (T.toFunctor ⋙ Center.forget (Equivariant a)) e)

private theorem regularTranslation_value (g h : G) :
    (T.regularTranslation g⁻¹).hom.1 ≫ value he (h * g) = value he h := by
  refine (he.2.1 (Rep.FinDim.regularAlgebraMon k G).X _).1 (LinearMap.ext fun f => ?_)
  have h1 := congrArg (· ≫ value he (h * g))
    (he.1 _ _ (Rep.FinDim.regularAlgebraTranslation k G g⁻¹).hom f)
  refine (Category.assoc _ _ _).symm.trans (h1.symm.trans ((comp_value he _ _).trans
    (Eq.trans ?_ (comp_value he h f).symm)))
  exact congrArg (fun x => (f : G → k) x • 𝟙 (𝟙_ C)) (mul_inv_cancel_right h g)

variable [∀ g, (a.F g).Linear k] [HasFiniteBiproducts C]

/-- An isomorphism of modules from an isomorphism of the underlying objects. -/
private def modIso {D : Type*} [Category D] [MonoidalCategory D] {A : D} [MonObj A] {M N : Mod D A}
    (i : M.X ≅ N.X)
    (h : ModObj.smul (M := A) (X := M.X) ≫ i.hom = A ◁ i.hom ≫ ModObj.smul (M := A) (X := N.X)) :
    M ≅ N where
  hom := Mod.Hom.mk' i.hom h
  inv := Mod.Hom.mk' i.inv (show ModObj.smul (M := A) (X := N.X) ≫ i.inv =
      A ◁ i.inv ≫ ModObj.smul (M := A) (X := M.X) by
    rw [Iso.comp_inv_eq, Category.assoc, h, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
      whiskerLeft_id, Category.id_comp])
  hom_inv_id := Mod.hom_ext _ _ i.hom_inv_id
  inv_hom_id := Mod.hom_ext _ _ i.inv_hom_id

/-- The isomorphism, natural in `X`, from the module induced from `T_g X` to the translate by `g` of
the module induced from `X`. It sends the summand `T_h (T_g X)` to the summand `T_{hg} X` by the
composition isomorphism of the action of `G` on `C`.

See more: dgno-braided-fusion-i p.36
Convention: `g` acts on the modules through right translation of functions by `g⁻¹`. -/
def inducedTranslation (g : G) :
    a.F g ⋙ inducedFunctor he ≅ inducedFunctor he ⋙ T.translationFunctor g :=
  NatIso.ofComponents
    (fun X => modIso (A := T.regularAlgebra.X)
      ((EquivariantObject.equivalenceEquivariant a).inverse.mapIso
        (EquivariantObject.isoMk (sumTranslation a.toCategoryGroupAction g X)
          (structureIso_sumTranslation a.toCategoryGroupAction g · X)))
      (Equivariant.hom_ext (diagonalAction_comp (Equiv.mulRight g)
        (sumTranslation_π a.toCategoryGroupAction g · X) (regularTranslation_value he g))))
    fun f => Mod.hom_ext _ _ (Equivariant.hom_ext
      (sumTranslation_naturality a.toCategoryGroupAction g f))

end Published2.DeEquivariantization
