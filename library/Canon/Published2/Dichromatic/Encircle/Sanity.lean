/-
Tests for a strand encircled by the image of the Kirby colour.
-/
import Canon.Lemmas.BordismPresentation.ModularFunctor.KillingLoop
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.TrivialTwistPivotal
import Canon.Published2.Dichromatic.Encircle
import Canon.Published2.RibbonCategory.Encircle.Sanity
import Canon.Published3.TensorCat.KirbyLoop
import Canon.QuantumInvariant.Dichromatic

/-!
# Tests for a strand encircled by the image of the Kirby colour

* The loop slides along the strand, and around the unit object it is the evaluation of an unknot
  with the colour `FΩ_C`.
* For the identity functor of a ribbon category it is the Kirby loop, `Published3.kirbyLoop`.
* The killing property: for the identity functor of a modular category the loop is zero around
  every simple object but the unit, around which it is the dimension of the category. For the
  semion category this dimension is two.
-/

namespace Published2.DichromaticTests

universe w v v' u u'

open CategoryTheory MonoidalCategory TensorCat groupCohomology

section General

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]

/-- The loop slides along the strand. -/
theorem encircle_naturality [Finite (SimpleClass C)] (θ : 𝟭 D ≅ 𝟭 D) (F : C ⥤ D) {Y Z : D}
    (g : Y ⟶ Z) : g ≫ Dichromatic.encircle k θ F Z = Dichromatic.encircle k θ F Y ≫ g := by
  have := Fintype.ofFinite (SimpleClass C)
  simp only [Dichromatic.encircle, finsum_eq_sum_of_fintype, Preadditive.comp_sum,
    Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp,
    RibbonCategory.EncircleSanity.encircle_naturality]

/-- Around the unit object the loop is an unknot: the sum of `dim X` times the dimension of `FX`. -/
theorem encircle_tensorUnit (θ : 𝟭 D ≅ 𝟭 D) (F : C ⥤ D) :
    Dichromatic.encircle k θ F (𝟙_ D) =
      ∑ᶠ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out • ribbonDim θ (F.obj a.out) := by
  simp only [Dichromatic.encircle, RibbonCategory.EncircleSanity.encircle_tensorUnit, ribbonDim]

end General

section Modular

variable {k : Type w} [Field k] {D : Type u'} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D] {θ : 𝟭 D ≅ 𝟭 D}

/-- For the identity functor of a ribbon category it is the Kirby loop. -/
theorem encircle_id_eq_kirbyLoop (h : IsRibbon θ) (Y : D) :
    letI : PivotalCategoryB D := twistPivotal θ h.1
    Dichromatic.encircle k θ (𝟭 D) Y = Published3.kirbyLoop k θ Y := by
  let _ : PivotalCategoryB D := twistPivotal θ h.1
  refine finsum_congr fun a => ?_
  rw [IsRibbon.scalarDim_twistPivotal k h]
  exact congrArg _ (RibbonCategory.EncircleSanity.encircle_id ..)

/-- For the identity functor of a pre-modular category the loop around the unit object is the sum of
the squares of the dimensions of the simple objects. -/
theorem encircle_id_tensorUnit (h : IsPremodular k θ) :
    letI : PivotalCategoryB D := twistPivotal θ h.2.1
    Dichromatic.encircle k θ (𝟭 D) (𝟙_ D) = premodularDim k θ • 𝟙 (𝟙_ D) := by
  have := h.1
  let _ : PivotalCategoryB D := twistPivotal θ h.2.1
  have := SimpleClass.finite_of_isFiniteAbelian k D
  have := Fintype.ofFinite (SimpleClass D)
  rw [encircle_tensorUnit, h.premodularDim_eq, premodularDimAux, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [IsRibbon.scalarDim_twistPivotal k h.2, sq, ← smul_smul]
  exact congrArg _ (endScalar_smul_id_eq IsFusion.unit_end _).symm

open Classical in
/-- The killing property: in a modular category the Kirby colour around a simple object is zero,
unless this is the unit, when it is the dimension of the category. -/
theorem encircle_id_out [IsAlgClosed k] (h : IsModular k θ) (w : SimpleClass D) :
    letI := h.1.1
    letI : PivotalCategoryB D := twistPivotal θ h.1.2.1
    Dichromatic.encircle k θ (𝟭 D) w.out =
      (if w = SimpleClass.unit k D then premodularDim k θ else 0) • 𝟙 w.out := by
  have := h.1.1
  let _ : PivotalCategoryB D := twistPivotal θ h.1.2.1
  obtain ⟨hf, -⟩ := h.2
  have := Fintype.ofFinite (SimpleClass D)
  rw [← BordismPresentation.sum_dim_smul_loopAround_out k h w, Dichromatic.encircle,
    finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [IsRibbon.scalarDim_twistPivotal k h.1.2, RibbonCategory.EncircleSanity.encircle_id]
  rfl

end Modular

section Semion

open Classical in
/-- In the semion category, modular with two simple objects, the Kirby colour is `2` around the unit
and kills the other simple object. -/
theorem encircle_semion :
    letI : PivotalCategoryB (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) :=
      twistPivotal (VecG.twist VecG.semion) (VecG.isRibbon_twist VecG.semion).1
    Nat.card VecG.SemionClass = 2 ∧ ∀ w : VecG.SemionClass,
      Dichromatic.encircle ℂ (VecG.twist VecG.semion) (𝟭 _) w.out =
        (if w = SimpleClass.unit ℂ _ then (2 : ℂ) else 0) • 𝟙 w.out := by
  refine ⟨?_, fun w => ?_⟩
  · rw [← Nat.card_congr (VecG.simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle VecG.semion))]
    simp
  · have hN : premodularDim ℂ (VecG.twist VecG.semion) = 2 := by
      rw [VecG.premodularDim_twist, Nat.card_eq_fintype_card]
      simp
    exact hN ▸ encircle_id_out VecG.isModular_semion w

end Semion

end Published2.DichromaticTests
