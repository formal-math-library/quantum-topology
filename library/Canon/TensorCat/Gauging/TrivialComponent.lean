/-
The braiding of the trivial component of a braided G-crossed category.
-/
import Canon.TensorCat.GCrossed
import Canon.Lemmas.TensorCat.GCrossed.TrivialComponent
import Canon.Lemmas.TensorCat.GCrossed.TrivialComponentTranslate

/-!
# The trivial component as a braided category

The component `C_1` of a braided `G`-crossed category is closed under tensor products, and the
crossed braiding restricts to a braiding of it once `T_1` is identified with the identity.

* `TensorCat.BraidedGCrossed.trivialComponentBraided S`: this braided category.
* `TensorCat.BraidedGCrossed.trivialComponentAction S`: the action of the group on it by braided
  autoequivalences.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w w' v u

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The braiding of the component of degree `1` of a braided `G`-crossed category: for `X` and
`Y` of degree `1` it is the crossed braiding `c_{X,Y} : X ⊗ Y ⟶ T_1(Y) ⊗ X` followed by the
identification `T_1(Y) ≅ Y` of the action, the isomorphism of monoidal functors whose image
under `T_1` is `γ_{1,1}`.

See more: egno-tensor-categories p.271
See more: dgno-braided-fusion-i p.96
Convention: `C` is any linear monoidal category with a braided `G`-crossed structure, fusion categories being the source's case; the action of `G` on this braided category by braided autoequivalences is `trivialComponentAction`. -/
@[implicit_reducible]
noncomputable def trivialComponentBraided (S : BraidedGCrossed k G C) :
    BraidedCategory (S.grading.component 1).FullSubcategory where
  braiding X Y := (S.grading.component 1).isoMk (S.trivialBraiding X.obj X.property Y.obj)
  braiding_naturality_right X {_ _} f :=
    ObjectProperty.hom_ext _ (S.trivialBraiding_naturality_right X.obj X.property f.hom)
  braiding_naturality_left {X Y} f Z :=
    ObjectProperty.hom_ext _
      (S.trivialBraiding_naturality_left X.property Y.property f.hom Z.obj)
  hexagon_forward X Y Z :=
    ObjectProperty.hom_ext _
      (S.trivialBraiding_hexagon_forward X.obj X.property Y.obj Z.obj)
  hexagon_reverse X Y Z :=
    ObjectProperty.hom_ext _
      (S.trivialBraiding_hexagon_reverse X.obj Y.obj X.property Y.property (X ⊗ Y).property
        Z.obj)

/-- The translation by `g` restricted to the component of degree `1`. -/
def translateComponent (S : BraidedGCrossed k G C) (g : G) :
    (S.grading.component 1).FullSubcategory ⥤ (S.grading.component 1).FullSubcategory :=
  (S.grading.component 1).lift ((S.grading.component 1).ι ⋙ S.action.F g) fun X =>
    S.component_one_translate g X.property

/-- The tensor maps of a translation restrict to the component of degree `1`. -/
instance translateComponentMonoidal (S : BraidedGCrossed k G C) (g : G) :
    (S.translateComponent g).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (S.grading.component 1).isoMk (Functor.Monoidal.εIso (S.action.F g))
      μIso := fun X Y =>
        (S.grading.component 1).isoMk (Functor.Monoidal.μIso (S.action.F g) X.obj Y.obj)
      μIso_hom_natural_left := fun f X' =>
        ObjectProperty.hom_ext _ (Functor.LaxMonoidal.μ_natural_left (S.action.F g) f.hom X'.obj)
      μIso_hom_natural_right := fun X' f =>
        ObjectProperty.hom_ext _ (Functor.LaxMonoidal.μ_natural_right (S.action.F g) X'.obj f.hom)
      associativity := fun X Y Z =>
        ObjectProperty.hom_ext _
          (Functor.LaxMonoidal.associativity (S.action.F g) X.obj Y.obj Z.obj)
      left_unitality := fun X =>
        ObjectProperty.hom_ext _ (Functor.LaxMonoidal.left_unitality (S.action.F g) X.obj)
      right_unitality := fun X =>
        ObjectProperty.hom_ext _ (Functor.LaxMonoidal.right_unitality (S.action.F g) X.obj) }

instance translateComponent_isEquivalence (S : BraidedGCrossed k G C) (g : G) :
    (S.translateComponent g).IsEquivalence where
  faithful := ⟨fun h => ObjectProperty.hom_ext _
    ((S.action.F g).map_injective (congrArg (fun f => f.hom) h))⟩
  full := ⟨fun f => ⟨ObjectProperty.homMk ((S.action.F g).preimage f.hom),
    ObjectProperty.hom_ext _ ((S.action.F g).map_preimage f.hom)⟩⟩
  essSurj := ⟨fun Y => ⟨⟨_, S.component_one_translate g⁻¹ Y.property⟩,
    ⟨(S.grading.component 1).isoMk ((S.action.invCompIso g).app Y.obj)⟩⟩⟩

/-- The action of `G` on the component of degree `1` of a braided `G`-crossed category by braided
autoequivalences: the translations and their composition isomorphisms restrict to it, and each
translation carries the braiding `trivialComponentBraided` to itself along its tensor maps.

See more: egno-tensor-categories p.271
Convention: `C` is any linear monoidal category with a braided `G`-crossed structure, fusion categories being the source's case; a monoidal functor is braided when its tensor maps intertwine the two braidings. -/
noncomputable def trivialComponentAction (S : BraidedGCrossed k G C) :
    { T : GroupAction G (S.grading.component 1).FullSubcategory //
      ∀ (g : G) (X Y : (S.grading.component 1).FullSubcategory),
        letI := S.trivialComponentBraided
        Functor.LaxMonoidal.μ (T.F g) X Y ≫ (T.F g).map (β_ X Y).hom =
          (β_ ((T.F g).obj X) ((T.F g).obj Y)).hom ≫ Functor.LaxMonoidal.μ (T.F g) Y X } :=
  ⟨{ F := S.translateComponent
     monoidal := fun g => inferInstance
     isEquivalence := fun g => inferInstance
     γ := fun g h => NatIso.ofComponents
       (fun X => (S.grading.component 1).isoMk ((S.action.γ g h).app X.obj))
       fun f => ObjectProperty.hom_ext _ ((S.action.γ g h).hom.naturality f.hom)
     γ_monoidal := fun g h =>
       { unit := ObjectProperty.hom_ext _ (NatTrans.IsMonoidal.unit (τ := (S.action.γ g h).hom))
         tensor := fun X Y => ObjectProperty.hom_ext _
           (NatTrans.IsMonoidal.tensor (τ := (S.action.γ g h).hom) X.obj Y.obj) }
     assoc := fun g h l X => ObjectProperty.hom_ext _ (by
       have key : ∀ {a b : (S.grading.component 1).FullSubcategory} (e : a = b),
           (eqToHom e).hom = eqToHom (congrArg (fun A => A.obj) e) := by
         rintro a b rfl
         rfl
       simp only [ObjectProperty.FullSubcategory.comp_hom, key]
       exact S.action.assoc g h l X.obj) },
   fun g X Y => ObjectProperty.hom_ext _ (S.map_trivialBraiding g X.obj X.property Y.obj)⟩

end BraidedGCrossed

end TensorCat
