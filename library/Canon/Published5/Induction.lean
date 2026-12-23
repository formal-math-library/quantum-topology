/-
The induction functor from a category with a group action to its equivariantization.
-/
import Canon.TensorCat.Equivariantization.Monoidal
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Induction to the equivariantization

Let a finite group `G` act on an additive monoidal category `C` by functors `T_g`. The direct sum
of all translates `T_g X` of an object `X` is an equivariant object, because `T_h` moves the
summand of `g` to the summand of `h * g`. This is the induction functor from `C` to the category
of equivariant objects.

## Main definitions

* `Published5.induction T`: the induction functor.
-/

noncomputable section

namespace Published5

open CategoryTheory Limits TensorCat

universe w v u

/-- Two morphisms out of the image of a finite direct sum under an additive functor are equal when
they agree on the images of the summands. -/
theorem map_biproduct_hom_ext {C D J : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [Finite J] (F : C ⥤ D) [F.Additive] {f : J → C} [HasBiproduct f] {Z : D}
    {a b : F.obj (⨁ f) ⟶ Z}
    (h : ∀ j, F.map (biproduct.ι f j) ≫ a = F.map (biproduct.ι f j) ≫ b) : a = b := by
  have := Fintype.ofFinite J
  have h1 (c : F.obj (⨁ f) ⟶ Z) :
      c = ∑ j, F.map (biproduct.π f j) ≫ F.map (biproduct.ι f j) ≫ c := by
    have := congrArg F.map (IsBilimit.total (biproduct.isBilimit f))
    simp only [F.map_sum, Functor.map_comp] at this
    simpa [Preadditive.sum_comp] using (congrArg (· ≫ c) this).symm
  rw [h1 a, h1 b]
  simp only [h]

variable {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [HasFiniteBiproducts C] (T : GroupAction G C) [∀ g, (T.F g).Additive]

/-- The isomorphism from the translate by `h` of the direct sum of all translates `T_g X` to this
direct sum: it takes the translate of the summand of `g` to the summand of `h * g` by the
isomorphism `γ_{h,g}` from `T_h T_g X` to `T_{hg} X`. -/
def inductionShift (X : C) (h : G) :
    (T.F h).obj (⨁ fun g => (T.F g).obj X) ≅ ⨁ fun g => (T.F g).obj X :=
  haveI : PreservesBiproductsOfShape G (T.F h) :=
    preservesBiproductsOfShape_of_preservesProductsOfShape _
  (T.F h).mapBiproduct (fun g => (T.F g).obj X) ≪≫
    biproduct.whiskerEquiv (Equiv.mulLeft h) fun g => ((T.γ h g).app X).symm

@[reassoc]
theorem map_ι_inductionShift (X : C) (h g : G) :
    (T.F h).map (biproduct.ι (fun g => (T.F g).obj X) g) ≫ (inductionShift T X h).hom =
      (T.γ h g).hom.app X ≫ biproduct.ι (fun g => (T.F g).obj X) (h * g) := by
  have : PreservesBiproductsOfShape G (T.F h) :=
    preservesBiproductsOfShape_of_preservesProductsOfShape _
  have h1 : biproduct.ι ((T.F h).obj ∘ fun g => (T.F g).obj X) g ≫
        ((T.F h).mapBiproduct fun g => (T.F g).obj X).inv =
      (T.F h).map (biproduct.ι (fun g => (T.F g).obj X) g) := biproduct.ι_desc _ _
  rw [← h1, inductionShift, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact biproduct.ι_desc _ _

@[reassoc]
theorem inductionShift_π (X : C) (h g : G) :
    (inductionShift T X h).hom ≫ biproduct.π (fun g => (T.F g).obj X) (h * g) =
      (T.F h).map (biproduct.π (fun g => (T.F g).obj X) g) ≫ (T.γ h g).hom.app X :=
  map_biproduct_hom_ext (T.F h) fun g' => by
    rw [map_ι_inductionShift_assoc, ← Functor.map_comp_assoc]
    by_cases hg : g' = g
    · subst hg
      simp
    · rw [biproduct.ι_π_ne _ hg, biproduct.ι_π_ne _ (by simpa using hg)]
      simp

/-- The equivariant object induced by `X`: the direct sum of all translates `T_g X`, with the
isomorphisms that permute the summands. -/
abbrev inductionObj (X : C) : Equivariant T where
  obj := ⨁ fun g => (T.F g).obj X
  u := inductionShift T X
  comm g h := map_biproduct_hom_ext (T.F h ⋙ T.F g) fun k => by
    rw [NatTrans.naturality_assoc, map_ι_inductionShift, reassoc_of% T.assoc g h k X,
      biproduct.eqToHom_comp_ι (fun g => (T.F g).obj X) (mul_assoc g h k).symm, Functor.comp_map,
      ← Functor.map_comp_assoc, map_ι_inductionShift, Functor.map_comp_assoc, map_ι_inductionShift]

variable {T} in
/-- A morphism `f` into the direct sum of the translates of `X` is a morphism of equivariant objects
when its component at `h * g` is determined by the translate by `h` of its component at `g`. -/
theorem isHom_inductionObj {Y : Equivariant T} {X : C} (f : Y.obj ⟶ ⨁ fun g => (T.F g).obj X)
    (hf : ∀ h g, (Y.u h).hom ≫ f ≫ biproduct.π (fun g => (T.F g).obj X) (h * g) =
      (T.F h).map (f ≫ biproduct.π (fun g => (T.F g).obj X) g) ≫ (T.γ h g).hom.app X) :
    Equivariant.IsHom Y (inductionObj T X) f := fun h => biproduct.hom_ext _ _ fun g => by
  obtain ⟨g, rfl⟩ : ∃ g', h * g' = g := ⟨h⁻¹ * g, mul_inv_cancel_left h g⟩
  rw [Category.assoc, Category.assoc, hf h g, Functor.map_comp_assoc]
  exact congrArg _ (inductionShift_π T X h g)

/-- The induction functor of the action `T` of a finite group `G` on `C`. It sends an object `X` to
the direct sum of the translates `T_g X` over all `g` in `G`, made an equivariant object by the
isomorphisms `T_h T_g X ≅ T_{hg} X` of the action, and a morphism `f` to the direct sum of the
morphisms `T_g f`.

Convention: `C` is a monoidal category on which `G` acts by monoidal functors, as in the source's part on tensor categories; it has additive structure and finite direct sums, and no field is needed.

See more: dgno-braided-fusion-i p.35 -/
def induction : C ⥤ Equivariant T where
  obj := inductionObj T
  map {X Y} f := ⟨biproduct.map fun g => (T.F g).map f, isHom_inductionObj _ fun h g => by
    rw [biproduct.map_π, biproduct.map_π, Functor.map_comp_assoc]
    exact (inductionShift_π_assoc T X h g _).trans (congrArg _ ((T.γ h g).hom.naturality f).symm)⟩
  map_id X := Equivariant.hom_ext (biproduct.hom_ext _ _ fun g => by simp)
  map_comp f g := Equivariant.hom_ext (biproduct.hom_ext _ _ fun g => by simp)

end Published5

end
