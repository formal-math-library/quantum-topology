import Canon.RepresentationTheory.Categorification.KLR.BoxProd.Additive
import Canon.Models.KlrOneVertexValues
import Canon.Models.KlrOneVertexPairProj

noncomputable section

namespace PreadditiveTests

open CategoryTheory TensorProduct QuiverHecke SimpleGraph SimpleGraph.GradedKlrModule
  KlrOneVertexZero KlrOneVertexValues

/-- `2 • id + 3 • id = 5 • id` on `E` (the sum is pointwise, not the composite `6 • id`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem scalarEnd_add : scalarEnd 2 + scalarEnd 3 = scalarEnd 5 := by
  refine GradedKlrModule.Hom.ext (LinearMap.ext fun x => ?_)
  rw [GradedKlrModule.add_hom, LinearMap.add_apply, scalarEnd_apply, scalarEnd_apply,
    scalarEnd_apply]
  change (2 : ℚ) * (show ℚ from x) + 3 * (show ℚ from x) = 5 * (show ℚ from x)
  ring

/-- The value of `2 • id + 3 • id` at `1` is `5`, and not `6`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem scalarEnd_add_value :
    (show ℚ from (scalarEnd 2 + scalarEnd 3).hom o) = 5 ∧
      (show ℚ from (scalarEnd 2 + scalarEnd 3).hom o) ≠ 6 := by
  rw [scalarEnd_add, scalarEnd_apply]
  change (5 : ℚ) * 1 = 5 ∧ (5 : ℚ) * 1 ≠ 6
  norm_num

/-- `id - id = 0`, `-(2 • id) = (-2) • id` and `3 • (2 • id) = 6 • id` (integer multiples).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem scalarEnd_sub_neg_zsmul :
    scalarEnd 1 - scalarEnd 1 = 0 ∧ -scalarEnd 2 = scalarEnd (-2) ∧
      (3 : ℤ) • scalarEnd 2 = scalarEnd 6 := by
  refine ⟨sub_self _, ?_, ?_⟩
  · refine GradedKlrModule.Hom.ext (LinearMap.ext fun x => ?_)
    rw [GradedKlrModule.neg_hom, LinearMap.neg_apply, scalarEnd_apply, scalarEnd_apply]
    change -((2 : ℚ) * (show ℚ from x)) = -2 * (show ℚ from x)
    ring
  · have h : (3 : ℤ) • scalarEnd 2 = scalarEnd 2 + scalarEnd 2 + scalarEnd 2 := by
      rw [show (3 : ℤ) = 1 + 1 + 1 from rfl, add_zsmul, add_zsmul, one_zsmul]
    rw [h]
    refine GradedKlrModule.Hom.ext (LinearMap.ext fun x => ?_)
    rw [GradedKlrModule.add_hom, GradedKlrModule.add_hom, LinearMap.add_apply,
      LinearMap.add_apply, scalarEnd_apply, scalarEnd_apply]
    change (2 : ℚ) * (show ℚ from x) + 2 * (show ℚ from x) + 2 * (show ℚ from x) =
      6 * (show ℚ from x)
    ring

/-- `id ≠ 0` on `E`: the group of maps is not the zero group.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem id_ne_zero : (𝟙 E : E ⟶ E) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : E ⟶ E => (show ℚ from f.hom o)) h
  change (1 : ℚ) = 0 at h1
  exact one_ne_zero h1

/-- `1 • id = id`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem scalarEnd_one : scalarEnd 1 = 𝟙 E :=
  GradedKlrModule.Hom.ext (LinearMap.ext fun x => one_mul (show ℚ from x))

/-- Composition is biadditive: `(2 • id + 3 • id) ≫ 7 • id = 35 • id`, through `add_comp`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem add_comp_value :
    (show ℚ from ((scalarEnd 2 + scalarEnd 3) ≫ scalarEnd 7).hom o) = 35 := by
  rw [Preadditive.add_comp, GradedKlrModule.add_hom, LinearMap.add_apply]
  change (7 : ℚ) * (2 * 1) + 7 * (3 * 1) = 35
  norm_num

/-- Composition is biadditive on the right: `2 • id ≫ (3 • id - 5 • id) = -4 • id`, through
`comp_sub`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem comp_sub_value :
    (show ℚ from (scalarEnd 2 ≫ (scalarEnd 3 - scalarEnd 5)).hom o) = -4 := by
  rw [Preadditive.comp_sub, GradedKlrModule.sub_hom, LinearMap.sub_apply]
  change (3 : ℚ) * (2 * 1) - 5 * (2 * 1) = -4
  norm_num

/-- `R(∅)-mod` and `R(∅)-pmod` (full subcategories) are preadditive.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, and §3.1, pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem klrMod_preadditive :
    Nonempty (Preadditive (G₁.KlrMod.{0} ℚ (0 : Fin 1 →₀ ℕ))) ∧
      Nonempty (Preadditive (G₁.KlrPMod.{0} ℚ (0 : Fin 1 →₀ ℕ))) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

/-- The value map on `E ⊠ E` carries a sum of maps to the sum of the values.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem valN_hom_add (F F' : N ⟶ N) :
    valN ((F + F').hom (show N.carrier from o ⊗ₜ[ℚ] o)) =
      valN (F.hom (show N.carrier from o ⊗ₜ[ℚ] o)) +
        valN (F'.hom (show N.carrier from o ⊗ₜ[ℚ] o)) :=
  map_add valN _ _

/-- The value map on `E ⊠ E` carries a difference of maps to the difference of the values.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem valN_hom_sub (F F' : N ⟶ N) :
    valN ((F - F').hom (show N.carrier from o ⊗ₜ[ℚ] o)) =
      valN (F.hom (show N.carrier from o ⊗ₜ[ℚ] o)) -
        valN (F'.hom (show N.carrier from o ⊗ₜ[ℚ] o)) :=
  map_sub valN _ _

/-- The value map on `E ⊠ E` carries `-F` to minus the value.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem valN_hom_neg (F : N ⟶ N) :
    valN ((-F).hom (show N.carrier from o ⊗ₜ[ℚ] o)) =
      -valN (F.hom (show N.carrier from o ⊗ₜ[ℚ] o)) :=
  map_neg valN _

/-- A sum of maps of pair modules, at a value: `(2 • id) ⊠ id + (3 • id) ⊠ id` sends `1 ⊗ 1`
to `5`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem pair_add_value :
    valN ((boxProdMap (scalarEnd 2) (scalarEnd 1) + boxProdMap (scalarEnd 3) (scalarEnd 1)).hom
      (show N.carrier from o ⊗ₜ[ℚ] o)) = 5 := by
  rw [valN_hom_add, valN_boxProdMap, valN_boxProdMap]
  norm_num

/-- Pair modules: composition is biadditive, `((2 • id) ⊠ id + (3 • id) ⊠ id) ≫ (7 • id) ⊠ id`
sends `1 ⊗ 1` to `35`, through `add_comp`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem pair_add_comp_value :
    valN (((boxProdMap (scalarEnd 2) (scalarEnd 1) + boxProdMap (scalarEnd 3) (scalarEnd 1)) ≫
      boxProdMap (scalarEnd 7) (scalarEnd 1)).hom (show N.carrier from o ⊗ₜ[ℚ] o)) = 35 := by
  have h : ∀ a b : ℚ, scalarEnd a ≫ scalarEnd b = scalarEnd (b * a) := fun a b =>
    GradedKlrModule.Hom.ext (LinearMap.ext fun x => by
      change b * (a * (show ℚ from x)) = b * a * (show ℚ from x)
      ring)
  rw [Preadditive.add_comp, valN_hom_add, ← boxProdMap_comp, ← boxProdMap_comp, h, h, h,
    valN_boxProdMap, valN_boxProdMap]
  norm_num

/-- **`(f₁ + f₂) ⊠ g = f₁ ⊠ g + f₂ ⊠ g`** at `f₁ = 2 • id`, `f₂ = 3 • id`, `g = 7 • id`: the
value on `1 ⊗ 1` is `35`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf pp. 35–36.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem add_boxProdMap_value :
    valN ((boxProdMap (scalarEnd 2 + scalarEnd 3) (scalarEnd 7)).hom
      (show N.carrier from o ⊗ₜ[ℚ] o)) = 35 := by
  rw [add_boxProdMap, valN_hom_add, valN_boxProdMap, valN_boxProdMap]
  norm_num

/-- **`f ⊠ (g₁ + g₂) = f ⊠ g₁ + f ⊠ g₂`** at `f = 7 • id`, `g₁ = 2 • id`, `g₂ = -3 • id`: the
value on `1 ⊗ 1` is `-7`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf pp. 35–36.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProdMap_add_value :
    valN ((boxProdMap (scalarEnd 7) (scalarEnd 2 + scalarEnd (-3))).hom
      (show N.carrier from o ⊗ₜ[ℚ] o)) = -7 := by
  rw [boxProdMap_add, valN_hom_add, valN_boxProdMap, valN_boxProdMap]
  norm_num

/-- A non-example: `⊠` is not additive on pairs. `(id + id) ⊠ (id + id) = 4 • (id ⊠ id)`, not
`id ⊠ id + id ⊠ id = 2 • (id ⊠ id)`: the values on `1 ⊗ 1` are `4` and `2`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf pp. 35–36.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProdMap_not_additive_on_pairs :
    boxProdMap (scalarEnd 1 + scalarEnd 1) (scalarEnd 1 + scalarEnd 1) ≠
      boxProdMap (scalarEnd 1) (scalarEnd 1) + boxProdMap (scalarEnd 1) (scalarEnd 1) := by
  intro h
  have h1 : valN ((boxProdMap (scalarEnd 1 + scalarEnd 1) (scalarEnd 1 + scalarEnd 1)).hom
      (show N.carrier from o ⊗ₜ[ℚ] o)) = valN ((boxProdMap (scalarEnd 1) (scalarEnd 1) +
        boxProdMap (scalarEnd 1) (scalarEnd 1)).hom (show N.carrier from o ⊗ₜ[ℚ] o)) := by
    rw [h]
  rw [add_boxProdMap, boxProdMap_add, valN_hom_add, valN_hom_add, valN_boxProdMap] at h1
  norm_num at h1

/-- The functor `M ↦ M ⊠ E` is additive: it sends `2 • id - 3 • id` to a map with value `-1` on
`1 ⊗ 1`, through `Functor.map_sub`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf pp. 35–36.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProdLeft_map_sub_value :
    valN (((Prod.sectL (G₁.GradedKlrModule.{0} ℚ 0) E ⋙ boxProdFunctor G₁ ℚ 0 0).map
      (scalarEnd 2 - scalarEnd 3)).hom (show N.carrier from o ⊗ₜ[ℚ] o)) = -1 := by
  rw [Functor.map_sub]
  refine (valN_hom_sub _ _).trans ?_
  change valN ((boxProdMap (scalarEnd 2) (𝟙 E)).hom (show N.carrier from o ⊗ₜ[ℚ] o)) -
    valN ((boxProdMap (scalarEnd 3) (𝟙 E)).hom (show N.carrier from o ⊗ₜ[ℚ] o)) = -1
  rw [← scalarEnd_one, valN_boxProdMap, valN_boxProdMap]
  norm_num

/-- The functor `N ↦ E ⊠ N` is additive: it sends `-(5 • id)` to a map with value `-5` on
`1 ⊗ 1`, through `Functor.map_neg`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf pp. 35–36.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProdRight_map_neg_value :
    valN (((Prod.sectR E (G₁.GradedKlrModule.{0} ℚ 0) ⋙ boxProdFunctor G₁ ℚ 0 0).map
      (-scalarEnd 5)).hom (show N.carrier from o ⊗ₜ[ℚ] o)) = -5 := by
  rw [Functor.map_neg]
  refine (valN_hom_neg _).trans ?_
  change -valN ((boxProdMap (𝟙 E) (scalarEnd 5)).hom (show N.carrier from o ⊗ₜ[ℚ] o)) = -5
  rw [← scalarEnd_one, valN_boxProdMap]
  norm_num

/-- Forgetting the grading of pair modules sends `(2 • id) ⊠ id + (3 • id) ⊠ id` to the sum of
the underlying maps: value `5` on `1 ⊗ 1`, through `Functor.map_add`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, and §3.1, pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem forgetPair_map_add_value :
    valN (((forgetPair G₁ ℚ 0 0).map (boxProdMap (scalarEnd 2) (scalarEnd 1)) +
      (forgetPair G₁ ℚ 0 0).map (boxProdMap (scalarEnd 3) (scalarEnd 1))).hom
        (show N.carrier from o ⊗ₜ[ℚ] o)) = 5 := by
  rw [← Functor.map_add]
  change valN ((boxProdMap (scalarEnd 2) (scalarEnd 1) +
    boxProdMap (scalarEnd 3) (scalarEnd 1)).hom (show N.carrier from o ⊗ₜ[ℚ] o)) = 5
  exact pair_add_value

end PreadditiveTests
