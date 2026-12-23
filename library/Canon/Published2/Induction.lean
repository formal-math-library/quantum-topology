/-
The induction functor to the equivariant objects.
-/
import Canon.TensorCat.EquivariantObject
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Induction to the equivariantization

Let a finite group `G` act on an additive category `C`, by functors `T_g` with composition
isomorphisms `γ`. The induced object of an object `X` is the direct sum of the translates `T_g X`
over `G`, on which `G` acts by permuting the summands. Induction is a functor from `C` to the
equivariant objects, left and right adjoint to the forgetful functor.

## Main definitions

* `Published2.Induction.structureIso T X h`: the isomorphism from the translate by `h` of the sum
  of the translates of `X` to this sum.
* `Published2.Induction.obj T X`: the induced equivariant object.
* `Published2.Induction.functor T`: the induction functor.
-/

noncomputable section

namespace Published2.Induction

open CategoryTheory CategoryTheory.Limits TensorCat

universe w v u

section

variable {J : Type w} [Finite J] {C : Type u} [Category.{v} C] [Preadditive C] (F : C ⥤ C)
  [F.IsEquivalence]

private theorem preservesBiproduct (f : J → C) : PreservesBiproduct f F :=
  preservesBiproduct_of_preservesProduct F

variable {F} in
/-- Two morphisms from the image of a direct sum under an equivalence are equal if they agree on the
images of the summands. -/
theorem hom_ext_map {f : J → C} [HasBiproduct f] {Y : C} {a b : F.obj (⨁ f) ⟶ Y}
    (h : ∀ j, F.map (biproduct.ι f j) ≫ a = F.map (biproduct.ι f j) ≫ b) : a = b := by
  have := preservesBiproduct F f
  rw [← cancel_epi (F.mapBiproduct f).inv]
  refine biproduct.hom_ext' _ _ fun j => ?_
  rw [Functor.mapBiproduct_inv, biproduct.ι_desc_assoc, biproduct.ι_desc_assoc, h]

end

variable {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C] [Preadditive C]
  [HasFiniteBiproducts C] (T : CategoryGroupAction G C)

/-- The isomorphism from `T_h` applied to the direct sum of the translates `T_g X` of an object
`X` to this direct sum. It sends the summand `T_h (T_g X)` to the summand `T_{hg} X` by the
composition isomorphism of the action.

See more: dgno-braided-fusion-i p.35 -/
def structureIso (X : C) (h : G) :
    (T.F h).obj (⨁ fun g => (T.F g).obj X) ≅ ⨁ fun g => (T.F g).obj X :=
  haveI := preservesBiproduct (T.F h) fun g => (T.F g).obj X
  (T.F h).mapBiproduct (fun g => (T.F g).obj X) ≪≫
    biproduct.whiskerEquiv (Equiv.mulLeft h) fun g => ((T.γ h g).app X).symm

/-- The isomorphism of the induced object for `h`, on the summand of `g`. -/
theorem map_ι_structureIso (X : C) (h g : G) :
    (T.F h).map (biproduct.ι (fun g => (T.F g).obj X) g) ≫ (structureIso T X h).hom =
      (T.γ h g).hom.app X ≫ biproduct.ι (fun g => (T.F g).obj X) (h * g) := by
  have := preservesBiproduct (T.F h) fun g => (T.F g).obj X
  have h₁ : (T.F h).map (biproduct.ι (fun g => (T.F g).obj X) g) =
      biproduct.ι _ g ≫ ((T.F h).mapBiproduct fun g => (T.F g).obj X).inv := by
    rw [Functor.mapBiproduct_inv, biproduct.ι_desc]
  rw [h₁, structureIso, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact biproduct.ι_desc _ _

/-- The isomorphisms of the induced objects commute with the sums of the translates of a
morphism. -/
theorem structureIso_naturality {X Y : C} (f : X ⟶ Y) (h : G) :
    (structureIso T X h).hom ≫ biproduct.map (fun g => (T.F g).map f) =
      (T.F h).map (biproduct.map fun g => (T.F g).map f) ≫ (structureIso T Y h).hom := by
  refine hom_ext_map fun g => ?_
  have h₁ := (T.γ h g).hom.naturality f
  simp only [Functor.comp_map] at h₁
  rw [reassoc_of% map_ι_structureIso, biproduct.ι_map, ← Functor.map_comp_assoc,
    biproduct.ι_map, Functor.map_comp_assoc, map_ι_structureIso, reassoc_of% h₁]

/-- The isomorphism of the induced object for a product is composed of those for the factors. -/
theorem γ_structureIso_mul (X : C) (h k : G) :
    (T.γ h k).hom.app (⨁ fun g => (T.F g).obj X) ≫ (structureIso T X (h * k)).hom =
      (T.F h).map (structureIso T X k).hom ≫ (structureIso T X h).hom := by
  refine hom_ext_map (F := T.F k ⋙ T.F h) fun g => ?_
  have h₁ := (T.γ h k).hom.naturality (biproduct.ι (fun g => (T.F g).obj X) g)
  simp only [Functor.comp_map] at h₁ ⊢
  rw [reassoc_of% h₁, map_ι_structureIso, ← Functor.map_comp_assoc,
    map_ι_structureIso, Functor.map_comp_assoc, map_ι_structureIso, reassoc_of% T.assoc h k g X]
  congr 2
  exact biproduct.eqToHom_comp_ι (fun g => (T.F g).obj X) (mul_assoc h k g).symm

/-- The induced equivariant object of an object `X` of a category with an action of a finite group
`G`: the direct sum of the translates `T_g X` over `G`, with the isomorphisms that permute the
summands by left multiplication.

See more: dgno-braided-fusion-i p.35 -/
def obj (X : C) : EquivariantObject T where
  obj := ⨁ fun g => (T.F g).obj X
  u := structureIso T X
  comm := γ_structureIso_mul T X

/-- The induction functor of a category with an action of a finite group: it sends an object `X` to
the direct sum of its translates, and a morphism to the direct sum of its translates.

See more: dgno-braided-fusion-i p.35 -/
def functor : C ⥤ EquivariantObject T where
  obj := obj T
  map f := ⟨biproduct.map fun g => (T.F g).map f, structureIso_naturality T f⟩
  map_id X := EquivariantObject.hom_ext
    (show biproduct.map (fun g => (T.F g).map (𝟙 X)) = 𝟙 _ by
        ext
        simp)
  map_comp f f' := EquivariantObject.hom_ext
    (show biproduct.map (fun g => (T.F g).map (f ≫ f')) =
      biproduct.map (fun g => (T.F g).map f) ≫ biproduct.map fun g => (T.F g).map f' by
        ext
        simp)

end Published2.Induction
