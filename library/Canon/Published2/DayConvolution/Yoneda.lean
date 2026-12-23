import Canon.Lemmas.Links2.DayConvolution.Elements

/-!
# The Day convolution of representable presheaves

On a linear monoidal category the linear presheaf represented by `A ⊗ B` is the Day convolution of
the presheaves represented by `A` and `B`, through the tensor product of morphisms. So the Yoneda
embedding takes tensor products to Day convolutions.

## Main definitions

* `Published2.DayConvolution.ofYoneda A B`: the presheaf represented by `A ⊗ B` as a Day convolution
  of those represented by `A` and `B`.
-/

universe v u

namespace Published2.DayConvolution

open CategoryTheory MonoidalCategory Opposite
open CategoryTheory.Linear (LeftModule DayConvolution yonedaModule)

variable {k : Type v} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The **Day convolution of two representable presheaves**: the linear presheaf represented by
`A ⊗ B` is a Day convolution of the presheaves represented by `A` and by `B`. Its universal map sends
a pair of morphisms `X ⟶ A` and `Y ⟶ B` to their tensor product `X ⊗ Y ⟶ A ⊗ B`.

See more: standard textbooks -/
def ofYoneda (A B : C) :
    DayConvolution k ((yonedaModule k C).obj A) ((yonedaModule k C).obj B) where
  obj := (yonedaModule k C).obj (A ⊗ B)
  unit := IsBilinear.natTrans (φ := fun _ _ a b => ofHom (toHom a ⊗ₘ toHom b))
    (isBilinear_tensorHom A B)
  existsUnique_desc := IsBilinear.existsUnique_desc _ fun Q ψ hψ => by
    refine ⟨homOf (fun X x => res Q (toHom x) (ψ (ofHom (𝟙 A)) (ofHom (𝟙 B))))
      (fun _ _ => by rw [toHom_add, res_add]) (fun _ _ => by rw [toHom_smul, res_smul])
      (fun _ _ => by rw [toHom_res, res_comp]), fun X Y a b => ?_, fun β hβ => ap_ext fun X x => ?_⟩
    · rw [ap_homOf, toHom_ofHom, ← hψ.2.2, res_ofHom_id, res_ofHom_id]
    · rw [ap_homOf, ← hβ, ← ap_res, toHom_ofHom, toHom_ofHom, id_tensorHom_id, res_ofHom_id]

end Published2.DayConvolution
