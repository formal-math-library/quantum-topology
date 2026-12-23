import Canon.RepresentationTheory.Categorification.KLR.BoxProd.Split
import Canon.Models.KlrOneVertexSum
import Canon.Models.KlrOneVertexPairProj

noncomputable section

namespace SplitExactTests

open CategoryTheory TensorProduct QuiverHecke SimpleGraph SimpleGraph.GradedKlrModule
  KlrOneVertexZero KlrOneVertexValues KlrOneVertexSum

/-- `inl ≫ pr2 = 0`, read off `range inl = ker pr2`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35 (Grothendieck groups; the relations are the library's `exactRelations`), and
§2.5 (`K₀`).
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem inl_comp_pr2 : inl ≫ pr2 = 0 :=
  comp_eq_zero_of_range_eq_ker inl pr2 range_inl_eq_ker_pr2

/-- The projection `pr2 : E ⊕ E → E`, onto, is an epimorphism of `R(∅)-mod`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem pr2_epi :
    Epi (ObjectProperty.homMk pr2 :
      (⟨EE, EE_finite⟩ : G₁.KlrMod.{0} ℚ 0) ⟶ G₁.klrEmptyMod ℚ) :=
  KlrMod.epi_of_surjective _ pr2_surjective

/-- An injective grading-preserving map reflects degrees, at a value: `inl 1` is not of degree `1`
in `E ⊕ E`, because `1` is not of degree `1` in `E` (`E` lies in degree `0`). (The zero map, not
injective, lands in every degree.)
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25 (graded modules).
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem inl_o_not_mem_grading_one : inl.hom o ∉ EE.grading 1 := fun h => by
  have h1 : o ∈ E.grading 1 := mem_grading_of_injective inl inl_injective h
  rw [E_grading, if_neg one_ne_zero] at h1
  have h2 : o = 0 := (Submodule.mem_bot ℚ).1 h1
  exact one_ne_zero (show (1 : ℚ) = 0 from h2)

/-- **The exact triple `E → E ⊕ E → E` of `R(∅)-pmod` splits** (its third term `P_∅` is
projective; none of its terms is zero).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem splitting_inl_pr2 : Nonempty (ShortComplex.mk inl pr2 inl_comp_pr2).Splitting :=
  nonempty_splitting EE_finite (G₁.klrEmptyPMod ℚ) inl pr2 inl_injective pr2_surjective
    range_inl_eq_ker_pr2

/-- The section of any splitting of `E → E ⊕ E → E` is not zero: `pr2 (s 1) = 1`, so `s 1 ≠ 0`
(the splitting is not the zero data that a zero third term would allow).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem splitting_s_ne_zero (σ : (ShortComplex.mk inl pr2 inl_comp_pr2).Splitting) :
    σ.s.hom o ≠ 0 := fun h => by
  have h1 : pr2.hom (σ.s.hom o) = o := congrArg (fun φ => φ.hom o) σ.s_g
  rw [h, map_zero] at h1
  exact zero_ne_one (show (0 : ℚ) = 1 from h1)

/-- **A split short complex is exact**, at the splitting of `E → E ⊕ E → E`: its first map is
injective, its second onto, and `range = ker`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem exact_of_splitting_inl_pr2 (σ : (ShortComplex.mk inl pr2 inl_comp_pr2).Splitting) :
    Function.Injective inl.hom ∧ Function.Surjective pr2.hom ∧
      LinearMap.range inl.hom = LinearMap.ker pr2.hom :=
  GradedKlrModule.exact_of_splitting σ

/-- **A split triple gives a relation**: in the quotient of the free abelian group on graded
`R(∅)`-modules by the exact-sequence relations, `[E ⊕ E] = 2 [E]` (a reading `[B] = [A] - [D]`
gives `0`, a reading that drops a term gives `[E]`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem class_EE_eq_two_smul :
    (QuotientAddGroup.mk (FreeAbelianGroup.of EE) :
      FreeAbelianGroup (G₁.GradedKlrModule.{0} ℚ 0) ⧸
        exactRelations (fun M : G₁.GradedKlrModule.{0} ℚ 0 => M)) =
    2 • (QuotientAddGroup.mk (FreeAbelianGroup.of E) :
      FreeAbelianGroup (G₁.GradedKlrModule.{0} ℚ 0) ⧸
        exactRelations (fun M : G₁.GradedKlrModule.{0} ℚ 0 => M)) := by
  obtain ⟨σ⟩ := splitting_inl_pr2
  have h := sub_mem_exactRelations_of_splitting (fun M : G₁.GradedKlrModule.{0} ℚ 0 => M) σ
  have h' := (QuotientAddGroup.eq_zero_iff _).2 h
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at h'
  rw [h', two_smul]

/-- The functor `M ↦ M ⊠ E`, additive.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf pp. 35–36.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
abbrev boxE : G₁.GradedKlrModule.{0} ℚ 0 ⥤ G₁.GradedKlrPairModule.{0} ℚ 0 0 :=
  Prod.sectL (G₁.GradedKlrModule.{0} ℚ 0) E ⋙ boxProdFunctor G₁ ℚ 0 0

/-- **A split short complex of pair modules is exact**, at the image of the splitting of
`E → E ⊕ E → E` under `M ↦ M ⊠ E`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf pp. 35–36.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem pair_exact_of_splitting_inl_pr2
    (σ : (ShortComplex.mk inl pr2 inl_comp_pr2).Splitting) :
    Function.Injective (boxE.map inl).hom ∧ Function.Surjective (boxE.map pr2).hom ∧
      LinearMap.range (boxE.map inl).hom = LinearMap.ker (boxE.map pr2).hom :=
  GradedKlrPairModule.exact_of_splitting (σ.map boxE)

/-- **`M ↦ M ⊠ E` keeps the triple exact**: `E ⊠ E → (E ⊕ E) ⊠ E → E ⊠ E` is exact.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf pp. 35–36.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxE_exact :
    Function.Injective (boxE.map inl).hom ∧ Function.Surjective (boxE.map pr2).hom ∧
      LinearMap.range (boxE.map inl).hom = LinearMap.ker (boxE.map pr2).hom :=
  map_exact_of_additive_pair boxE EE_finite (G₁.klrEmptyPMod ℚ) inl pr2 inl_injective
    pr2_surjective range_inl_eq_ker_pr2

/-- The image of `1 ⊗ 1` under `inl ⊠ id` is not zero (`1 ⊗ 1 ≠ 0`, of value `1`, and `inl ⊠ id`
is injective).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf pp. 35–36.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxE_inl_oo_ne_zero : (boxE.map inl).hom (show N.carrier from o ⊗ₜ[ℚ] o) ≠ 0 := by
  have hne : (show N.carrier from o ⊗ₜ[ℚ] o) ≠ 0 := fun h => by
    have h1 : valN (o ⊗ₜ[ℚ] o) = valN 0 := congrArg valN h
    rw [valN_tmul, map_zero] at h1
    exact one_ne_zero ((one_mul (1 : ℚ)).symm.trans h1)
  exact fun h => hne (boxE_exact.1 (h.trans (map_zero _).symm))

/-- `(E ⊕ E) ⊠ E` is finitely generated over `R(∅) ⊗ R(∅)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem EE_boxProd_E_finite : Module.Finite (G₁.KlrPairHull ℚ 0 0) (EE.boxProd E).carrier :=
  boxProd_finite EE_finite (G₁.klrEmptyMod ℚ).property

/-- `⊠` of the retracts `(2 • id, 2⁻¹ • id)` and `(3 • id, 3⁻¹ • id)` of `E`: its inclusion sends
`1 ⊗ 1` to a vector of value `6`, its retraction to one of value `1/6` (a reading that swaps
`i` and `r`, or adds the factors, gives another value).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProdRetract_values :
    valN ((boxProdRetract (scalarRetract (two_ne_zero : (2 : ℚ) ≠ 0))
      (scalarRetract (three_ne_zero : (3 : ℚ) ≠ 0))).i.hom.hom
        (show N.carrier from o ⊗ₜ[ℚ] o)) = 6 ∧
    valN ((boxProdRetract (scalarRetract (two_ne_zero : (2 : ℚ) ≠ 0))
      (scalarRetract (three_ne_zero : (3 : ℚ) ≠ 0))).r.hom.hom
        (show N.carrier from o ⊗ₜ[ℚ] o)) = 1 / 6 := by
  refine ⟨(valN_boxProdMap 2 3).trans (by norm_num), (valN_boxProdMap 2⁻¹ 3⁻¹).trans ?_⟩
  norm_num

/-- `P_∅` is a retract of `E ⊕ E`, through the onto map `pr2` (a cover that is not an
isomorphism).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem klrEmptyPMod_retract_EE :
    Nonempty (Retract (G₁.klrEmptyPMod ℚ).obj (⟨EE, EE_finite⟩ : G₁.KlrMod.{0} ℚ 0)) :=
  KlrPMod.nonempty_retract (G₁.klrEmptyPMod ℚ) (ObjectProperty.homMk pr2) pr2_surjective

/-- The object `E ⊠ E` of `R(∅) ⊗ R(∅)-mod`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
abbrev EboxE : G₁.KlrPairMod.{0} ℚ 0 0 := boxProdMod (G₁.klrEmptyMod ℚ) (G₁.klrEmptyMod ℚ)

/-- The map `(c • id) ⊠ id` of `E ⊠ E`, in `R(∅) ⊗ R(∅)-mod`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
abbrev scalarBox (c : ℚ) : EboxE ⟶ EboxE := ObjectProperty.homMk (boxProdMap (scalarEnd c) (𝟙 E))

/-- The map `(2 • id) ⊠ id` of `E ⊠ E`, in `R(∅) ⊗ R(∅)-mod`, is a split epimorphism (section
`(2⁻¹ • id) ⊠ id`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem scalarBox_two_epi : Epi (scalarBox 2) := by
  have hs : scalarBox 2⁻¹ ≫ scalarBox 2 = 𝟙 _ := by
    refine ObjectProperty.hom_ext _ ?_
    refine (boxProdMap_comp (scalarEnd 2⁻¹) (scalarEnd 2) (𝟙 E) (𝟙 E)).symm.trans ?_
    rw [scalarEnd_comp, mul_inv_cancel₀ (two_ne_zero : (2 : ℚ) ≠ 0), scalarEnd_one_eq_id,
      Category.comp_id, boxProdMap_id]
    rfl
  have : IsSplitEpi (scalarBox 2) := ⟨⟨⟨_, hs⟩⟩⟩
  infer_instance

/-- **An epimorphism of `R(∅) ⊗ R(∅)-mod` is onto**, at `(2 • id) ⊠ id` on `E ⊠ E` (an epimorphism
known from its section, not from onto-ness).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem scalarBox_two_surjective : Function.Surjective (scalarBox 2).hom.hom := by
  have := scalarBox_two_epi
  exact KlrPairMod.surjective_of_epi _

end SplitExactTests
