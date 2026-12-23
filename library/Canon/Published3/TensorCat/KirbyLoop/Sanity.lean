/-
Tests for the circle in the Kirby colour.
-/
import Canon.Lemmas.BordismPresentation.ModularFunctor.KillingLoop
import Canon.Lemmas.LatticeConjectures.Skein.CenterAlgebra.KirbyRing
import Canon.Lemmas.Pivotal.LeftLoop
import Canon.Published3.TensorCat.KirbyLoop
import Canon.TensorCat.Modular.Sanity

/-!
# Tests for the Kirby loop

* It is natural in the strand and does not depend on the chosen simple objects.
* On an object that braids trivially with the simple objects it is the dimension of the category.
  This covers the unit object and all objects of a symmetric category.
* In a modular category it is `0` on the simple objects other than the unit, and around a simple
  object and its dual it cuts the two strands.
-/

namespace Published3.KirbyLoop.Sanity

open CategoryTheory MonoidalCategory TensorCat

universe w v u

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- With finitely many classes of simple objects the Kirby loop is a finite sum. -/
theorem kirbyLoop_eq_sum [Fintype (TensorCat.SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    kirbyLoop k θ X =
      ∑ a : TensorCat.SimpleClass C, ribbonScalarDim k θ a.out • openHopfLink θ a.out X :=
  finsum_eq_sum_of_fintype _

/-- The Kirby loop is natural in the strand. -/
theorem kirbyLoop_naturality [Finite (TensorCat.SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C) {X Y : C}
    (f : X ⟶ Y) :
    f ≫ kirbyLoop k θ Y = kirbyLoop k θ X ≫ f := by
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  rw [kirbyLoop_eq_sum, kirbyLoop_eq_sum]
  exact BordismPresentation.sum_smul_loopAround_naturality _ _ θ f

omit [Preadditive C] in
/-- A circle acts in the same way when its colour is replaced by an isomorphic object. -/
theorem openHopfLink_eq_of_iso (θ : 𝟭 C ≅ 𝟭 C) {Y Z : C} (e : Y ≅ Z) (X : C) :
    openHopfLink θ Y X = openHopfLink θ Z X := by
  let _ := twistedPairing θ Y
  let _ := twistedPairing θ Z
  have h : Pivotal.monodromy X Y = X ◁ e.hom ≫ Pivotal.monodromy X Z ≫ X ◁ e.inv := by
    rw [← Category.assoc, Pivotal.monodromy_naturality_right, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, e.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  change Pivotal.rightPartialTrace Y Yᘁ (Pivotal.monodromy X Y) =
    Pivotal.rightPartialTrace Z Zᘁ (Pivotal.monodromy X Z)
  rw [h, Pivotal.rightPartialTrace_cyclic Y Yᘁ Z Zᘁ e.hom (matesAgree_twistedPairing θ e.hom),
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp, e.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- The Kirby loop can be computed with any family of simple objects that has exactly one member
in each isomorphism class. -/
theorem kirbyLoop_eq_sum_of_bijective (θ : 𝟭 C ≅ 𝟭 C) {ι : Type*} [Fintype ι] (S : ι → C)
    [∀ i, Simple (S i)] (hS : Function.Bijective fun i => TensorCat.SimpleClass.mk (S i)) (X : C) :
    kirbyLoop k θ X = ∑ i, ribbonScalarDim k θ (S i) • openHopfLink θ (S i) X := by
  rw [kirbyLoop, ← finsum_eq_sum_of_fintype]
  refine (finsum_eq_of_bijective _ hS fun i => ?_).symm
  obtain ⟨e⟩ := TensorCat.SimpleClass.nonempty_out_mk_iso (S i)
  rw [openHopfLink_eq_of_iso θ e, ribbonScalarDim_eq_of_iso k θ e]

end General

/-! ### Pre-modular categories -/

section Premodular

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- On an object that braids trivially with all simple objects the Kirby loop is the dimension of
the category. -/
theorem kirbyLoop_of_monodromy_eq_id (h : IsPremodular k θ) {X : C}
    (hX : ∀ (S : C) [Simple S], (β_ X S).hom ≫ (β_ S X).hom = 𝟙 (X ⊗ S)) :
    kirbyLoop k θ X = premodularDim k θ • 𝟙 X := by
  have := h.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  have h1 (a : TensorCat.SimpleClass C) :
      openHopfLink θ a.out X = ribbonScalarDim k θ a.out • 𝟙 X := by
    let _ := twistedPairing θ a.out
    have h2 : openHopfLink θ a.out X = _ :=
      Pivotal.encircle_of_monodromy_eq_id a.out a.outᘁ (hX a.out)
    have h3 : Pivotal.rightTrace a.out a.outᘁ (𝟙 a.out) =
        ribbonScalarDim k θ a.out • 𝟙 (𝟙_ C) := by
      rw [ribbonScalarDim, endScalar_smul_id_eq hunit, ribbonDim, ribbonTrace_eq_rightTrace]
    rw [h2, h3]
    simp
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian k (C := C)
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  rw [kirbyLoop_eq_sum, premodularDim, if_pos h, premodularDimAux, finsum_eq_sum_of_fintype,
    Finset.sum_smul]
  exact Finset.sum_congr rfl fun a _ => by rw [h1, smul_smul, sq]

/-- On the unit object the Kirby loop is the dimension of the category. -/
theorem kirbyLoop_tensorUnit (h : IsPremodular k θ) :
    kirbyLoop k θ (𝟙_ C) = premodularDim k θ • 𝟙 (𝟙_ C) :=
  kirbyLoop_of_monodromy_eq_id h fun S _ => by simp

end Premodular

/-! ### Modular categories -/

section Modular

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- In a modular category the Kirby loop is `0` on every object to which the unit object has no
morphism but `0`, hence on every simple object other than the unit. -/
theorem kirbyLoop_eq_zero (h : IsModular k θ) {X : C} (hX : ∀ f : 𝟙_ C ⟶ X, f = 0) :
    kirbyLoop k θ X = 0 := by
  obtain ⟨_, -⟩ := h.2
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  rw [kirbyLoop_eq_sum]
  exact LatticeConjectures.Skein.sum_smul_encircle_eq_zero h hX

/-- In a modular category the Kirby loop around a simple object `Y` and its dual cuts the two
strands: it is `dim C / dim Y` times the evaluation followed by the coevaluation. -/
theorem kirbyLoop_tensor_rightDual (h : IsModular k θ) (Y : C) [Simple Y] :
    kirbyLoop k θ (Y ⊗ (Yᘁ : C)) = (premodularDim k θ / ribbonScalarDim k θ Y) •
      (ModifiedTrace.twistedEvaluation θ Y ≫ η_ Y (Yᘁ : C)) := by
  obtain ⟨_, -⟩ := h.2
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  rw [kirbyLoop_eq_sum]
  exact LatticeConjectures.Skein.sum_smul_encircle_tensor_rightDual h Y

end Modular

/-! ### Values -/

section Values

/-- In a symmetric pre-modular category with the trivial twist the Kirby loop is the dimension of
the category on every object. -/
theorem kirbyLoop_of_symmetric {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [SymmetricCategory C] [RightRigidCategory C]
    (h : IsPremodular k (Iso.refl (𝟭 C))) (X : C) :
    kirbyLoop k (Iso.refl (𝟭 C)) X = premodularDim k (Iso.refl (𝟭 C)) • 𝟙 X :=
  kirbyLoop_of_monodromy_eq_id h fun S _ => SymmetricCategory.symmetry X S

/-- In finite-dimensional vector spaces the Kirby loop is the identity. -/
theorem kirbyLoop_vect {K : Type u} [Field K] (X : FGModuleCat.{u} K) :
    kirbyLoop K (Iso.refl (𝟭 (FGModuleCat.{u} K))) X = 𝟙 X := by
  rw [kirbyLoop_of_symmetric (ModularSanity.isPremodular_vec K), ModularSanity.premodularDim_vec,
    one_smul]

/-- In the semion category, the graded vector spaces of the group with two elements with the
braiding `i`, the Kirby loop is `0` on the non-trivial simple object. -/
theorem kirbyLoop_semion_single (h : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1) :
    kirbyLoop ℂ (VecG.twist (groupCohomology.mulAbelianCocycles₃.cyclic _ h h))
      (VecG.single ℂ _ (Multiplicative.ofAdd (1 : ZMod 2))) = 0 :=
  kirbyLoop_eq_zero ModularSanity.isModular_semion (VecG.single_hom_eq_zero (g := 1) (by decide))

/-- Graded vector spaces of the group `{1, -1}` with the trivial braiding and the twist by the sign:
the simple objects have the dimensions `1` and `-1`, and the Kirby loop is `2`, the sum of their
squares, on the unit object. -/
theorem kirbyLoop_signTwist_tensorUnit :
    kirbyLoop ℚ (VecG.twist (1 : groupCohomology.mulAbelianCocycles₃ ℤˣ ℚˣ) ≪≫
      VecG.charAut _ (Units.map (Int.castRingHom ℚ).toMonoidHom)) (𝟙_ _) = (2 : ℚ) • 𝟙 _ := by
  have h (g : ℤˣ) : Units.map (Int.castRingHom ℚ).toMonoidHom g ^ 2 = 1 := by
    rw [← map_pow, Int.units_sq, map_one]
  rw [kirbyLoop_tensorUnit (ModularSanity.isPremodular_vecG_charAut _ _ h),
    ModularSanity.premodularDim_vecG_charAut _ _ h, Nat.card_eq_fintype_card]
  rfl

end Values

end Published3.KirbyLoop.Sanity
