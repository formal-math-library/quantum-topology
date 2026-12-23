import Canon.Lemmas.Links2.DayConvolution.Elements
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The structure isomorphisms of Day convolution

Let `C` be a linear monoidal category. The unitors and the associator of `C` induce unitors and an
associator for the Day convolution of linear presheaves on `C`, whose unit is the presheaf
represented by the unit of `C`, and a braiding of `C` induces a braiding. Each of them is given by its
values on the products `f ⊗ g` of elements `f` of `F(X)` and `g` of `G(Y)`, which lie in
`(F ⊗ G)(X ⊗ Y)`. The Day convolutions themselves may be chosen at will.

## Main definitions

* `Published2.DayConvolution.braiding`: the braiding `F ⊗ G ≅ G ⊗ F`.
* `Published2.DayConvolution.leftUnitor`: the left unitor `𝟙 ⊗ F ≅ F`.
* `Published2.DayConvolution.rightUnitor`: the right unitor `F ⊗ 𝟙 ≅ F`.
* `Published2.DayConvolution.associator`: the associator `(F ⊗ G) ⊗ H ≅ F ⊗ (G ⊗ H)`.
-/

universe v u

noncomputable section

namespace Published2.DayConvolution

open CategoryTheory MonoidalCategory Opposite
open CategoryTheory.Linear (LeftModule DayConvolution yonedaModule)

variable {k : Type v} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {F G H : LeftModule k C}

section Braiding

variable [BraidedCategory C]

/-- The **braiding** `F ⊗ G ≅ G ⊗ F` of the Day convolution of linear presheaves on a linear braided
monoidal category. It sends the product `f ⊗ g` of elements of `F(X)` and `G(Y)` to the restriction of
`g ⊗ f` along the braiding `X ⊗ Y ⟶ Y ⊗ X`.

See more: standard textbooks -/
def braiding (d : DayConvolution k F G) (d' : DayConvolution k G F) : d.obj ≅ d'.obj where
  hom := lift d (fun X Y f g => res d'.obj (β_ X Y).hom (tmul d' g f))
    (.of (fun _ _ _ => by rw [tmul_add, map_add]) (fun _ _ _ => by rw [tmul_smul, map_smul])
      (fun _ _ _ => by rw [add_tmul, map_add]) (fun _ _ _ => by rw [smul_tmul, map_smul])
      fun _ _ _ _ => by rw [← res_tmul, ← res_comp, ← res_comp]; simp)
  inv := lift d' (fun Y X g f => res d.obj (β_ X Y).inv (tmul d f g))
    (.of (fun _ _ _ => by rw [tmul_add, map_add]) (fun _ _ _ => by rw [tmul_smul, map_smul])
      (fun _ _ _ => by rw [add_tmul, map_add]) (fun _ _ _ => by rw [smul_tmul, map_smul])
      fun _ _ _ _ => by rw [← res_tmul, ← res_comp, ← res_comp]; simp)
  hom_inv_id := hom_ext d fun _ _ _ _ => by
    rw [ap_comp, lift_tmul, ap_res, lift_tmul, ← res_comp, Iso.hom_inv_id, res_id, ap_id]
  inv_hom_id := hom_ext d' fun _ _ _ _ => by
    rw [ap_comp, lift_tmul, ap_res, lift_tmul, ← res_comp, Iso.inv_hom_id, res_id, ap_id]

end Braiding

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The **left unitor** `𝟙 ⊗ F ≅ F` of the Day convolution of linear presheaves on a linear monoidal
category, where `𝟙` is the presheaf represented by the unit. It sends the product `u ⊗ f` of a morphism
`u : X ⟶ 𝟙_ C` and an element `f` of `F(Y)` to the restriction of `f` along the composite of
`u ⊗ Y : X ⊗ Y ⟶ 𝟙_ C ⊗ Y` with the left unitor of `Y`.

See more: standard textbooks -/
def leftUnitor (d : DayConvolution k ((yonedaModule k C).obj (𝟙_ C)) F) : d.obj ≅ F where
  hom := lift d (fun _ Y u f => res F (toHom u ▷ Y ≫ (λ_ Y).hom) f)
    (.of (fun u u' f => by
        rw [toHom_add, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, res_add])
      (fun r u f => by
        rw [toHom_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, res_smul])
      (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _)
      fun x y u f => by
        rw [toHom_res, ← res_comp, ← res_comp]
        congr 2
        simp [tensorHom_def, whisker_exchange_assoc])
  inv := homOf (fun Y f => res d.obj (λ_ Y).inv (tmul d (ofHom (𝟙 (𝟙_ C))) f))
    (fun _ _ => by rw [tmul_add, map_add]) (fun _ _ => by rw [tmul_smul, map_smul])
    fun _ _ => by rw [tmul_res_right, ← res_comp, ← res_comp, leftUnitor_inv_naturality]
  hom_inv_id := hom_ext d fun X Y u f => by
    conv_rhs => rw [ap_id, ← res_ofHom_id u, tmul_res_left]
    rw [ap_comp, lift_tmul, ap_homOf, tmul_res_right, ← res_comp]
    congr 2
    simp
  inv_hom_id := ap_ext fun Y f => by
    rw [ap_comp, ap_homOf, ap_res, lift_tmul, ← res_comp, toHom_ofHom, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id, res_id, ap_id]

/-- The **right unitor** `F ⊗ 𝟙 ≅ F` of the Day convolution of linear presheaves on a linear monoidal
category, where `𝟙` is the presheaf represented by the unit. It sends the product `f ⊗ u` of an element
`f` of `F(X)` and a morphism `u : Y ⟶ 𝟙_ C` to the restriction of `f` along the composite of
`X ⊗ u : X ⊗ Y ⟶ X ⊗ 𝟙_ C` with the right unitor of `X`.

See more: standard textbooks -/
def rightUnitor (d : DayConvolution k F ((yonedaModule k C).obj (𝟙_ C))) : d.obj ≅ F where
  hom := lift d (fun X _ f u => res F (X ◁ toHom u ≫ (ρ_ X).hom) f)
    (.of (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _)
      (fun f u u' => by
        rw [toHom_add, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, res_add])
      (fun r f u => by
        rw [toHom_smul, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, res_smul])
      fun x y f u => by
        rw [toHom_res, ← res_comp, ← res_comp]
        congr 2
        simp [tensorHom_def', ← whisker_exchange_assoc])
  inv := homOf (fun X f => res d.obj (ρ_ X).inv (tmul d f (ofHom (𝟙 (𝟙_ C)))))
    (fun _ _ => by rw [add_tmul, map_add]) (fun _ _ => by rw [smul_tmul, map_smul])
    fun _ _ => by rw [tmul_res_left, ← res_comp, ← res_comp, rightUnitor_inv_naturality]
  hom_inv_id := hom_ext d fun X Y f u => by
    conv_rhs => rw [ap_id, ← res_ofHom_id u, tmul_res_right]
    rw [ap_comp, lift_tmul, ap_homOf, tmul_res_left, ← res_comp]
    congr 2
    simp
  inv_hom_id := ap_ext fun X f => by
    rw [ap_comp, ap_homOf, ap_res, lift_tmul, ← res_comp, toHom_ofHom, whiskerLeft_id,
      Category.id_comp, Iso.inv_hom_id, res_id, ap_id]

/-- The **associator** `(F ⊗ G) ⊗ H ≅ F ⊗ (G ⊗ H)` of the Day convolution of linear presheaves on a
linear monoidal category. It sends the product `(f ⊗ g) ⊗ h` of elements of `F(X)`, `G(Y)` and `H(Z)`
to the restriction of `f ⊗ (g ⊗ h)` along the associator `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)`.

See more: standard textbooks -/
def associator (d : DayConvolution k F G) (e : DayConvolution k d.obj H)
    (d' : DayConvolution k G H) (e' : DayConvolution k F d'.obj) : e.obj ≅ e'.obj where
  hom := liftLeft d e (fun X Y Z f g h => res e'.obj (α_ X Y Z).hom (tmul e' f (tmul d' g h)))
    (.of (fun _ _ _ _ => by rw [add_tmul, map_add]) (fun _ _ _ _ => by rw [smul_tmul, map_smul])
      (fun _ _ _ _ => by rw [add_tmul, tmul_add, map_add])
      (fun _ _ _ _ => by rw [smul_tmul, tmul_smul, map_smul])
      (fun _ _ _ _ => by rw [tmul_add, tmul_add, map_add])
      (fun _ _ _ _ => by rw [tmul_smul, tmul_smul, map_smul])
      fun _ _ _ _ _ _ => by
        rw [← res_tmul, ← res_tmul, ← res_comp, ← res_comp, associator_naturality])
  inv := liftRight d' e' (fun X Y Z f g h => res e.obj (α_ X Y Z).inv (tmul e (tmul d f g) h))
    (.of (fun _ _ _ _ => by rw [add_tmul, add_tmul, map_add])
      (fun _ _ _ _ => by rw [smul_tmul, smul_tmul, map_smul])
      (fun _ _ _ _ => by rw [tmul_add, add_tmul, map_add])
      (fun _ _ _ _ => by rw [tmul_smul, smul_tmul, map_smul])
      (fun _ _ _ _ => by rw [tmul_add, map_add]) (fun _ _ _ _ => by rw [tmul_smul, map_smul])
      fun _ _ _ _ _ _ => by
        rw [← res_tmul, ← res_tmul, ← res_comp, ← res_comp, associator_inv_naturality])
  hom_inv_id := hom_ext_left d e fun _ _ _ _ _ _ => by
    rw [ap_comp, liftLeft_tmul, ap_res, liftRight_tmul, ← res_comp, Iso.hom_inv_id, res_id, ap_id]
  inv_hom_id := hom_ext_right d' e' fun _ _ _ _ _ _ => by
    rw [ap_comp, liftRight_tmul, ap_res, liftLeft_tmul, ← res_comp, Iso.inv_hom_id, res_id, ap_id]

end Published2.DayConvolution
