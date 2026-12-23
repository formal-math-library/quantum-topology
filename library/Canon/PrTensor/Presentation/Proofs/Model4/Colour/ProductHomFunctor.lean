import Canon.PrTensor.Presentation.Proofs.Model.LevelHomTransport
import Canon.PrTensor.Presentation.Proofs.Model.CollageProductHom

/-!
# Products of morphisms of collages with prescribed functors

The functors of a product of two morphisms along Deligne–Kelly products may be prescribed, with
their comparisons on pairs: there is a product with these functors and these comparisons. This is
how the row and the column of a product of morphisms of planes get the same functors.

## Main definitions

* `BraidedDualizability.BrTensModel.homWithApp`: the product morphism.
* `BraidedDualizability.BrTensModel.productHomWithApp`: it is a product, with the given
  comparisons.
-/

noncomputable section

open Canon CategoryTheory Limits
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B C A' B' C' : Collage k P}
  {Φ : CollageProduct A B C} {Φ' : CollageProduct A' B' C'}
  (hD : ∀ i j h, IsDeligneKellyProduct k (Φ.functor i j h))
  (hb : ∀ i j h, IsBase k (Φ.pairs i j h))
  (hD' : ∀ i j h, IsDeligneKellyProduct k (Φ'.functor i j h))
  (hb' : ∀ i j h, IsBase k (Φ'.pairs i j h))
  (F : CollageHom A A') (G : CollageHom B B')
  (T : ∀ i j h, C.Cell i j h ⥤ C'.Cell i j h)
  (hT : ∀ i j h, IsCocontinuousLinear k (T i j h))
  (c : ∀ {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h),
    Φ'.obj h ((F.app i j h).obj X) ((G.app i j h).obj Y) ≅ (T i j h).obj (Φ.obj h X Y))
  (hc : ∀ {i j : P} (h : i ≤ j) {X X' : A.Cell i j h} (f : X ⟶ X') {Y Y' : B.Cell i j h}
    (g : Y ⟶ Y'), Φ'.map h ((F.app i j h).map f) ((G.app i j h).map g) ≫ (c h X' Y').hom =
      (c h X Y).hom ≫ (T i j h).map (Φ.map h f g))

include hD hb hD' hb' hT hc in
/-- Some product of two morphisms has functors isomorphic to given ones, compatibly on pairs. -/
theorem exists_hom_iso :
    ∃ (H₀ : CollageHom C C') (p₀ : CollageProductHom Φ Φ' F G H₀)
      (φ : ∀ i j h, H₀.app i j h ≅ T i j h), ∀ (i j : P) (h : i ≤ j) (X : A.Cell i j h)
        (Y : B.Cell i j h),
        (c h X Y).hom = (p₀.iso h X Y).hom ≫ (φ i j h).hom.app (Φ.obj h X Y) := by
  obtain ⟨H₀, ⟨p₀⟩⟩ := CollageProductHom.exists_hom (Φ := Φ) (Φ' := Φ') hD hb hD' hb' F G
  choose φ hφ using fun i j h ↦ (hb i j h).exists_natIso (H₀.cocontinuous i j h) (hT i j h)
    (NatIso.ofComponents (fun x ↦ (p₀.iso h x.1 x.2).symm ≪≫ c h x.1 x.2) fun {x y} f ↦ by
      change (H₀.app i j h).map (Φ.map h f.1 f.2) ≫ (p₀.iso h y.1 y.2).inv ≫ (c h y.1 y.2).hom =
        ((p₀.iso h x.1 x.2).inv ≫ (c h x.1 x.2).hom) ≫ (T i j h).map (Φ.map h f.1 f.2)
      rw [Category.assoc, ← hc h f.1 f.2, ← Category.assoc, ← Category.assoc]
      congr 1
      rw [Iso.comp_inv_eq, Category.assoc, p₀.iso_naturality, Iso.inv_hom_id_assoc])
  refine ⟨H₀, p₀, φ, fun i j h X Y ↦ ?_⟩
  have e : (φ i j h).hom.app (Φ.obj h X Y) = (p₀.iso h X Y).inv ≫ (c h X Y).hom :=
    hφ i j h (X, Y)
  rw [e, Iso.hom_inv_id_assoc]

/-- The product of two morphisms with prescribed functors. -/
def homWithApp : CollageHom C C' :=
  (exists_hom_iso hD hb hD' hb' F G T hT c hc).choose.transport T
    (exists_hom_iso hD hb hD' hb' F G T hT c hc).choose_spec.choose_spec.choose

variable {T} in
include hc in
/-- A product, transported along isomorphisms of its functors, is a product with the transported
comparisons. -/
def transportProductHomTarget {H₀ : CollageHom C C'} (p₀ : CollageProductHom Φ Φ' F G H₀)
    (φ : ∀ i j h, H₀.app i j h ≅ T i j h)
    (hφ : ∀ (i j : P) (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h),
      (c h X Y).hom = (p₀.iso h X Y).hom ≫ (φ i j h).hom.app (Φ.obj h X Y)) :
    CollageProductHom Φ Φ' F G (H₀.transport T φ) where
  iso h X Y := c h X Y
  iso_naturality h _ _ f _ _ g := hc h f g
  iso_comp {i j l} h h' X Y X' Y' := by
    change _ = C'.mulHom h h' _ _ ≫ (C'.mulHom h h' ((φ i j h).inv.app _) ((φ j l h').inv.app _) ≫
      (H₀.μ h h' _ _).hom ≫ (φ i l (h.trans h')).hom.app _) ≫ (T i l (h.trans h')).map _
    simp only [hφ, Category.assoc]
    refine ((reassoc_of% (p₀.iso_comp h h' X Y X' Y')) _).trans ?_
    rw [C'.mulHom_comp_assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_app,
      Iso.hom_inv_id_app, Category.comp_id, Category.comp_id]
    exact congrArg (fun t ↦ _ ≫ _ ≫ t) ((φ i l (h.trans h')).hom.naturality _)
  iso_unit i := by
    change _ = ((H₀.ε i).hom ≫ (φ i i le_rfl).hom.app _) ≫ (T i i le_rfl).map _
    rw [hφ]
    refine ((reassoc_of% (p₀.iso_unit i)) _).trans ?_
    rw [Category.assoc]
    exact congrArg (_ ≫ ·) ((φ i i le_rfl).hom.naturality _)

/-- The product with prescribed functors is a product, with the prescribed comparisons. -/
def productHomWithApp :
    CollageProductHom Φ Φ' F G (homWithApp hD hb hD' hb' F G T hT c hc) :=
  transportProductHomTarget F G c hc (exists_hom_iso hD hb hD' hb' F G T hT c hc).choose_spec.choose
    (exists_hom_iso hD hb hD' hb' F G T hT c hc).choose_spec.choose_spec.choose
    (exists_hom_iso hD hb hD' hb' F G T hT c hc).choose_spec.choose_spec.choose_spec

end BraidedDualizability.BrTensModel

end
