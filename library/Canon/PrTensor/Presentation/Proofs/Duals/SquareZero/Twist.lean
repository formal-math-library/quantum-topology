import Canon.PrTensor.Presentation.Proofs.Duals.SquareZero.Cocontinuous
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Functors between square-zero extensions

A monoidal functor `F` and an object `s` give a functor `(a, m) ↦ (F a, F m ⊗ s)` of square-zero
extensions. It is monoidal for a braiding of the target, which moves `s` to the end, and braided
when `F` is and the double braiding of `s` with every value of `F` is trivial.

## Main definitions

* `SquareZero.twist`: the functor.
* `SquareZero.twistMonoidal`, `SquareZero.twistBraided`: its structure.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open ZeroObject

namespace BraidedDualizability.BrTensModel.Duals

universe v u u' w

variable {D : Type u'} [Category.{v} D] {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace SquareZero

/-- The functor applying `F` in both degrees and multiplying the degree one by `s`. -/
@[simps]
def twist (F : D ⥤ C) (s : C) : SquareZero D ⥤ SquareZero C where
  obj z := ⟨F.obj z.zero', F.obj z.one' ⊗ s⟩
  map f := ⟨F.map f.zero', F.map f.one' ▷ s⟩

variable [Preadditive C] [MonoidalPreadditive C] [Preadditive D]

/-- The twisted functor is additive. -/
instance twist_additive (F : D ⥤ C) [F.Additive] (s : C) : (twist F s).Additive where
  map_add {_ _ _ _} := hom_ext F.map_add
    ((congrArg (· ▷ s) F.map_add).trans (MonoidalPreadditive.add_whiskerRight _ _))

variable {R : Type w} [Semiring R] [Linear R C] [Linear R D] [MonoidalLinear R C] in
/-- The twisted functor is linear. -/
instance twist_linear (F : D ⥤ C) [F.Linear R] (s : C) : (twist F s).Linear R where
  map_smul f r := hom_ext (Functor.map_smul F r f.zero')
    ((congrArg (· ▷ s) (Functor.map_smul F r f.one')).trans
      (MonoidalLinear.smul_whiskerRight _ _ _))

omit [Preadditive C] [MonoidalPreadditive C] [Preadditive D] in
/-- The functor preserves the colimits that `F` and tensoring by `s` preserve. -/
theorem preservesColimits_twist (F : D ⥤ C) (s : C) [PreservesColimitsOfSize.{v, v} F]
    [PreservesColimitsOfSize.{v, v} (tensorRight s)]
    [PreservesColimitsOfSize.{v, v} (degZero D)] [PreservesColimitsOfSize.{v, v} (degOne D)] :
    PreservesColimitsOfSize.{v, v} (twist F s) := by
  have : PreservesColimitsOfSize.{v, v} (twist F s ⋙ degZero C) :=
    preservesColimits_of_natIso (NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm) :
      degZero D ⋙ F ≅ twist F s ⋙ degZero C)
  have : PreservesColimitsOfSize.{v, v} (twist F s ⋙ degOne C) :=
    preservesColimits_of_natIso (NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm) :
      degOne D ⋙ F ⋙ tensorRight s ≅ twist F s ⋙ degOne C)
  exact preservesColimits_of_degrees _

section Monoidal

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable [MonoidalCategory D] [MonoidalPreadditive D] [HasBinaryBiproducts D] [HasZeroObject D]
  [HasBinaryBiproducts C] [HasZeroObject C] [BraidedCategory C]
  (F : D ⥤ C) [F.Monoidal] [F.Additive] (s : C)

/-- The comparison of `F a ⊗ (F n ⊗ s)` with `F (a ⊗ n) ⊗ s`. -/
def leftSummandIso (a n : D) : F.obj a ⊗ (F.obj n ⊗ s) ≅ F.obj (a ⊗ n) ⊗ s :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (μIso F a n) s

/-- The comparison of `(F m ⊗ s) ⊗ F b` with `F (m ⊗ b) ⊗ s`, by the braiding. -/
def rightSummandIso (m b : D) : (F.obj m ⊗ s) ⊗ F.obj b ≅ F.obj (m ⊗ b) ⊗ s :=
  α_ _ _ _ ≪≫ whiskerLeftIso (F.obj m) (β_ s (F.obj b)) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (μIso F m b) s

variable (a m b n c p : D)

/-- The comparison of tensor products in degree one. -/
def twistOneIso :
    (F.obj a ⊗ (F.obj n ⊗ s)) ⊞ ((F.obj m ⊗ s) ⊗ F.obj b) ≅
      F.obj ((a ⊗ n) ⊞ (m ⊗ b)) ⊗ s where
  hom := biprod.desc ((leftSummandIso F s a n).hom ≫ F.map biprod.inl ▷ s)
    ((rightSummandIso F s m b).hom ≫ F.map biprod.inr ▷ s)
  inv := F.map biprod.fst ▷ s ≫ (leftSummandIso F s a n).inv ≫ biprod.inl +
    F.map biprod.snd ▷ s ≫ (rightSummandIso F s m b).inv ≫ biprod.inr
  hom_inv_id := by
    refine biprod.hom_ext' _ _ ?_ ?_ <;>
      simp [← comp_whiskerRight_assoc, ← Functor.map_comp]
  inv_hom_id := by
    simp [← comp_whiskerRight, ← Functor.map_comp, ← MonoidalPreadditive.add_whiskerRight,
      ← Functor.map_add]

omit [MonoidalPreadditive D] [HasZeroObject D] [HasZeroObject C] in
/-- On the first summand the comparison moves `s` by associativity. -/
@[reassoc (attr := simp)]
theorem inl_twistOneIso :
    biprod.inl ≫ (twistOneIso F s a m b n).hom =
      (leftSummandIso F s a n).hom ≫ F.map biprod.inl ▷ s := by
  simp [twistOneIso]

omit [MonoidalPreadditive D] [HasZeroObject D] [HasZeroObject C] in
/-- On the second summand the comparison moves `s` by the braiding. -/
@[reassoc (attr := simp)]
theorem inr_twistOneIso :
    biprod.inr ≫ (twistOneIso F s a m b n).hom =
      (rightSummandIso F s m b).hom ≫ F.map biprod.inr ▷ s := by
  simp [twistOneIso]

section Summands

omit [Preadditive C] [MonoidalPreadditive C] [HasBinaryBiproducts D] [HasZeroObject D]
  [HasBinaryBiproducts C] [HasZeroObject C] [F.Additive] [MonoidalPreadditive D] [Preadditive D]

omit [BraidedCategory C] in
/-- The first comparison is natural in the first variable. -/
@[reassoc]
theorem leftSummandIso_natural_left {a a' : D} (f : a ⟶ a') (n : D) :
    F.map f ▷ (F.obj n ⊗ s) ≫ (leftSummandIso F s a' n).hom =
      (leftSummandIso F s a n).hom ≫ F.map (f ▷ n) ▷ s := by
  simp [leftSummandIso, ← comp_whiskerRight]

omit [BraidedCategory C] in
/-- The first comparison is natural in the second variable. -/
@[reassoc]
theorem leftSummandIso_natural_right (a : D) {n n' : D} (g : n ⟶ n') :
    F.obj a ◁ (F.map g ▷ s) ≫ (leftSummandIso F s a n').hom =
      (leftSummandIso F s a n).hom ≫ F.map (a ◁ g) ▷ s := by
  simp only [leftSummandIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, μIso_hom,
    Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
    μ_natural_right]

/-- The second comparison is natural in the first variable. -/
@[reassoc]
theorem rightSummandIso_natural_left {m m' : D} (g : m ⟶ m') (b : D) :
    (F.map g ▷ s) ▷ F.obj b ≫ (rightSummandIso F s m' b).hom =
      (rightSummandIso F s m b).hom ≫ F.map (g ▷ b) ▷ s := by
  simp only [rightSummandIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, μIso_hom, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
    μ_natural_left]

/-- The second comparison is natural in the second variable. -/
@[reassoc]
theorem rightSummandIso_natural_right (m : D) {b b' : D} (f : b ⟶ b') :
    (F.obj m ⊗ s) ◁ F.map f ≫ (rightSummandIso F s m b').hom =
      (rightSummandIso F s m b).hom ≫ F.map (m ◁ f) ▷ s := by
  simp only [rightSummandIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, μIso_hom, Category.assoc]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    BraidedCategory.braiding_naturality_right, whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
    μ_natural_right]

omit [BraidedCategory C] in
/-- Associativity with `s` in the last factor. -/
@[reassoc]
theorem leftSummandIso_assoc :
    μ F a b ▷ (F.obj p ⊗ s) ≫ (leftSummandIso F s (a ⊗ b) p).hom ≫ F.map (α_ a b p).hom ▷ s =
      (α_ _ _ _).hom ≫ F.obj a ◁ (leftSummandIso F s b p).hom ≫
        (leftSummandIso F s a (b ⊗ p)).hom := by
  simp only [leftSummandIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, μIso_hom,
    Category.assoc, whiskerLeft_comp]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
    Functor.LaxMonoidal.associativity, comp_whiskerRight, comp_whiskerRight]
  monoidal

/-- Associativity with `s` in the middle factor, after the first. -/
@[reassoc]
theorem leftRightSummandIso_assoc :
    (leftSummandIso F s a n).hom ▷ F.obj c ≫ (rightSummandIso F s (a ⊗ n) c).hom ≫
        F.map (α_ a n c).hom ▷ s =
      (α_ _ _ _).hom ≫ F.obj a ◁ (rightSummandIso F s n c).hom ≫
        (leftSummandIso F s a (n ⊗ c)).hom := by
  simp only [leftSummandIso, rightSummandIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, μIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
    Functor.LaxMonoidal.associativity, comp_whiskerRight, comp_whiskerRight]
  monoidal

/-- Associativity with `s` in the first factor. -/
@[reassoc]
theorem rightSummandIso_assoc :
    (rightSummandIso F s m b).hom ▷ F.obj c ≫ (rightSummandIso F s (m ⊗ b) c).hom ≫
        F.map (α_ m b c).hom ▷ s =
      (α_ _ _ _).hom ≫ (F.obj m ⊗ s) ◁ μ F b c ≫ (rightSummandIso F s m (b ⊗ c)).hom := by
  simp only [rightSummandIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, μIso_hom, Category.assoc, comp_whiskerRight]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
    Functor.LaxMonoidal.associativity, comp_whiskerRight, comp_whiskerRight,
    associator_naturality_right_assoc (F.obj m) s, ← whiskerLeft_comp_assoc,
    BraidedCategory.braiding_naturality_right, whiskerLeft_comp_assoc,
    BraidedCategory.braiding_tensor_right_hom]
  simp only [whiskerLeft_comp, Category.assoc]
  monoidal

end Summands

section Sums

omit [MonoidalCategory D] [MonoidalPreadditive D] [F.Monoidal] [BraidedCategory C]
  [HasZeroObject D] [HasZeroObject C] [HasBinaryBiproducts C] [F.Additive] [Preadditive C]
  [MonoidalPreadditive C] [Preadditive D] [HasBinaryBiproducts D]

/-- Whiskered images compose. -/
@[reassoc]
theorem map_comp_whiskerRight {a b t : D} (f : a ⟶ b) (g : b ⟶ t) :
    F.map f ▷ s ≫ F.map g ▷ s = F.map (f ≫ g) ▷ s := by
  rw [← comp_whiskerRight, ← F.map_comp]

end Sums

omit [MonoidalPreadditive D] [HasZeroObject D] [HasZeroObject C] in
/-- The comparison is natural in the first variable. -/
theorem twistOneIso_natural_left {a a' m m' : D} (f : a ⟶ a') (g : m ⟶ m') (b n : D) :
    biprod.map (F.map f ▷ (F.obj n ⊗ s)) ((F.map g ▷ s) ▷ F.obj b) ≫
        (twistOneIso F s a' m' b n).hom =
      (twistOneIso F s a m b n).hom ≫ F.map (biprod.map (f ▷ n) (g ▷ b)) ▷ s := by
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [biprod.inl_map_assoc, inl_twistOneIso, inl_twistOneIso_assoc,
      leftSummandIso_natural_left_assoc, map_comp_whiskerRight, map_comp_whiskerRight,
      biprod.inl_map]
  · rw [biprod.inr_map_assoc, inr_twistOneIso, inr_twistOneIso_assoc,
      rightSummandIso_natural_left_assoc, map_comp_whiskerRight, map_comp_whiskerRight,
      biprod.inr_map]

omit [MonoidalPreadditive D] [HasZeroObject D] [HasZeroObject C] in
/-- The comparison is natural in the second variable. -/
theorem twistOneIso_natural_right (a m : D) {b b' n n' : D} (f : b ⟶ b') (g : n ⟶ n') :
    biprod.map (F.obj a ◁ (F.map g ▷ s)) ((F.obj m ⊗ s) ◁ F.map f) ≫
        (twistOneIso F s a m b' n').hom =
      (twistOneIso F s a m b n).hom ≫ F.map (biprod.map (a ◁ g) (m ◁ f)) ▷ s := by
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [biprod.inl_map_assoc, inl_twistOneIso, inl_twistOneIso_assoc,
      leftSummandIso_natural_right_assoc, map_comp_whiskerRight, map_comp_whiskerRight,
      biprod.inl_map]
  · rw [biprod.inr_map_assoc, inr_twistOneIso, inr_twistOneIso_assoc,
      rightSummandIso_natural_right_assoc, map_comp_whiskerRight, map_comp_whiskerRight,
      biprod.inr_map]

omit [MonoidalPreadditive D] [HasZeroObject D] [HasZeroObject C] in
/-- The first summand of the comparison, tensored on the left. -/
@[reassoc]
theorem whiskerLeft_inl_twistOneIso (Z : C) :
    Z ◁ biprod.inl ≫ Z ◁ (twistOneIso F s a m b n).hom =
      Z ◁ (leftSummandIso F s a n).hom ≫ Z ◁ (F.map biprod.inl ▷ s) := by
  rw [← whiskerLeft_comp, inl_twistOneIso, whiskerLeft_comp]

omit [MonoidalPreadditive D] [HasZeroObject D] [HasZeroObject C] in
/-- The second summand of the comparison, tensored on the left. -/
@[reassoc]
theorem whiskerLeft_inr_twistOneIso (Z : C) :
    Z ◁ biprod.inr ≫ Z ◁ (twistOneIso F s a m b n).hom =
      Z ◁ (rightSummandIso F s m b).hom ≫ Z ◁ (F.map biprod.inr ▷ s) := by
  rw [← whiskerLeft_comp, inr_twistOneIso, whiskerLeft_comp]

omit [HasZeroObject D] [HasZeroObject C] in
/-- The comparison is associative. -/
theorem twistOneIso_assoc :
    biprod.map (μ F a b ▷ (F.obj p ⊗ s)) ((twistOneIso F s a m b n).hom ▷ F.obj c) ≫
      (twistOneIso F s (a ⊗ b) ((a ⊗ n) ⊞ (m ⊗ b)) c p).hom ≫
        F.map (biprod.desc ((α_ a b p).hom ≫ a ◁ biprod.inl ≫ biprod.inl)
          (biprod.fst ▷ c ≫ (α_ a n c).hom ≫ a ◁ biprod.inr ≫ biprod.inl +
            biprod.snd ▷ c ≫ (α_ m b c).hom ≫ biprod.inr)) ▷ s =
    biprod.desc ((α_ _ _ _).hom ≫ F.obj a ◁ biprod.inl ≫ biprod.inl)
        (biprod.fst ▷ F.obj c ≫ (α_ _ _ _).hom ≫ F.obj a ◁ biprod.inr ≫ biprod.inl +
          biprod.snd ▷ F.obj c ≫ (α_ _ _ _).hom ≫ biprod.inr) ≫
      biprod.map (F.obj a ◁ (twistOneIso F s b n c p).hom) ((F.obj m ⊗ s) ◁ μ F b c) ≫
      (twistOneIso F s a m (b ⊗ c) ((b ⊗ p) ⊞ (n ⊗ c))).hom := by
  refine biprod.hom_ext' _ _ ?_ (whiskerRight_biprod_ext _ ?_ ?_)
  · simp only [biprod.inl_map_assoc, inl_twistOneIso_assoc, map_comp_whiskerRight,
      biprod.inl_desc, biprod.inl_desc_assoc, Category.assoc, inl_twistOneIso]
    rw [whiskerLeft_inl_twistOneIso_assoc, leftSummandIso_natural_right_assoc,
      ← leftSummandIso_assoc_assoc, map_comp_whiskerRight, map_comp_whiskerRight]
  · simp only [biprod.inr_map_assoc, inr_twistOneIso_assoc, map_comp_whiskerRight,
      biprod.inr_desc, biprod.inr_desc_assoc, ← comp_whiskerRight_assoc, inl_twistOneIso,
      comp_whiskerRight, Category.assoc, rightSummandIso_natural_left_assoc]
    simp
    rw [whiskerLeft_inr_twistOneIso_assoc, leftSummandIso_natural_right_assoc,
      ← leftRightSummandIso_assoc_assoc]
  · simp only [biprod.inr_map_assoc, inr_twistOneIso_assoc, map_comp_whiskerRight,
      biprod.inr_desc, biprod.inr_desc_assoc, ← comp_whiskerRight_assoc, inr_twistOneIso,
      comp_whiskerRight, Category.assoc, rightSummandIso_natural_left_assoc]
    simp
    rw [rightSummandIso_assoc_assoc]
    simp

/-- The comparison of units. -/
def twistεIso : 𝟙_ (SquareZero C) ≅ (twist F s).obj (𝟙_ (SquareZero D)) :=
  isoMk (Functor.Monoidal.εIso F) ((isZero_zero C).iso ((IsZero.iff_id_eq_zero _).2 (by
    change 𝟙 (F.obj (0 : D) ⊗ s) = 0
    rw [← id_whiskerRight, ← F.map_id, id_zero, F.map_zero,
      MonoidalPreadditive.zero_whiskerRight])))

/-- The comparison of tensor products. -/
def twistμIso (x y : SquareZero D) :
    (twist F s).obj x ⊗ (twist F s).obj y ≅ (twist F s).obj (x ⊗ y) :=
  isoMk (μIso F x.zero' y.zero') (twistOneIso F s x.zero' x.one' y.zero' y.one')

omit [MonoidalPreadditive D] in
/-- The comparison respects the left unit. -/
theorem twistOneIso_left_unit (e : (0 : C) ⟶ F.obj (0 : D) ⊗ s) :
    biprod.fst ≫ (λ_ (F.obj n ⊗ s)).hom =
      biprod.map (ε F ▷ (F.obj n ⊗ s)) (e ▷ F.obj b) ≫
        (twistOneIso F s (𝟙_ D) 0 b n).hom ≫ F.map (biprod.fst ≫ (λ_ n).hom) ▷ s := by
  refine biprod.hom_ext' _ _ ?_ ((zero_tensor_eq_zero _).trans (zero_tensor_eq_zero _).symm)
  simp only [biprod.inl_fst_assoc, biprod.inl_map_assoc, inl_twistOneIso_assoc,
    map_comp_whiskerRight, biprod.inl_fst_assoc, leftSummandIso, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, μIso_hom, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
    ← Functor.LaxMonoidal.left_unitality]
  monoidal

omit [MonoidalPreadditive D] in
/-- The comparison respects the right unit. -/
theorem twistOneIso_right_unit (e : (0 : C) ⟶ F.obj (0 : D) ⊗ s) :
    biprod.snd ≫ (ρ_ (F.obj m ⊗ s)).hom =
      biprod.map (F.obj a ◁ e) ((F.obj m ⊗ s) ◁ ε F) ≫
        (twistOneIso F s a m (𝟙_ D) 0).hom ≫ F.map (biprod.snd ≫ (ρ_ m).hom) ▷ s := by
  refine biprod.hom_ext' _ _ ((tensor_zero_eq_zero _).trans (tensor_zero_eq_zero _).symm) ?_
  simp only [biprod.inr_snd_assoc, biprod.inr_map_assoc, inr_twistOneIso_assoc,
    map_comp_whiskerRight, rightSummandIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, μIso_hom, Category.assoc]
  rw [associator_naturality_right_assoc (F.obj m) s, ← whiskerLeft_comp_assoc,
    BraidedCategory.braiding_naturality_right, whiskerLeft_comp_assoc, braiding_tensorUnit_right,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
    ← Functor.LaxMonoidal.right_unitality]
  monoidal

/-- The functor is monoidal. -/
instance twistMonoidal : (twist F s).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := twistεIso F s
      μIso := twistμIso F s
      μIso_hom_natural_left := fun f y ↦
        hom_ext (μ_natural_left F f.zero' y.zero')
          (twistOneIso_natural_left F s f.zero' f.one' y.zero' y.one')
      μIso_hom_natural_right := fun x f ↦
        hom_ext (μ_natural_right F x.zero' f.zero')
          (twistOneIso_natural_right F s x.zero' x.one' f.zero' f.one')
      associativity := fun x y z ↦
        hom_ext (Functor.LaxMonoidal.associativity F _ _ _)
          (twistOneIso_assoc F s x.zero' x.one' y.zero' y.one' z.zero' z.one')
      left_unitality := fun x ↦
        hom_ext (Functor.LaxMonoidal.left_unitality F _)
          (twistOneIso_left_unit F s x.zero' x.one' (twistεIso F s).hom.one')
      right_unitality := fun x ↦
        hom_ext (Functor.LaxMonoidal.right_unitality F _)
          (twistOneIso_right_unit F s x.zero' x.one' (twistεIso F s).hom.one') }

section Braided

variable [BraidedCategory D]

omit [MonoidalPreadditive D] [HasZeroObject D] [HasZeroObject C] in
/-- The comparisons agree with the braidings when the double braiding with `s` is trivial. -/
theorem twistOneIso_braiding
    (hF : ∀ x y, μ F x y ≫ F.map (β_ x y).hom = (β_ (F.obj x) (F.obj y)).hom ≫ μ F y x)
    (h : ∀ d, (β_ (F.obj d) s).hom ≫ (β_ s (F.obj d)).hom = 𝟙 _) :
    (twistOneIso F s a m b n).hom ≫
        F.map (biprod.desc ((β_ a n).hom ≫ biprod.inr) ((β_ m b).hom ≫ biprod.inl)) ▷ s =
      biprod.desc ((β_ (F.obj a) (F.obj n ⊗ s)).hom ≫ biprod.inr)
          ((β_ (F.obj m ⊗ s) (F.obj b)).hom ≫ biprod.inl) ≫
        (twistOneIso F s b n a m).hom := by
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [inl_twistOneIso_assoc, map_comp_whiskerRight, biprod.inl_desc, biprod.inl_desc_assoc,
      Category.assoc, inr_twistOneIso, ← map_comp_whiskerRight]
    simp only [leftSummandIso, rightSummandIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, μIso_hom, Category.assoc, BraidedCategory.braiding_tensor_right_hom,
      Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp_assoc (F.obj n), h a, whiskerLeft_id, Category.id_comp,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      hF]
  · rw [inr_twistOneIso_assoc, map_comp_whiskerRight, biprod.inr_desc, biprod.inr_desc_assoc,
      Category.assoc, inl_twistOneIso, ← map_comp_whiskerRight]
    simp only [leftSummandIso, rightSummandIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, μIso_hom, Category.assoc, BraidedCategory.braiding_tensor_left_hom,
      Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hF]

end Braided

end Monoidal

/-- The functor is braided when the double braiding with `s` is trivial. -/
@[instance_reducible]
def twistBraided [MonoidalCategory D] [MonoidalPreadditive D] [HasBinaryBiproducts D]
    [HasZeroObject D] [BraidedCategory D] [HasBinaryBiproducts C] [HasZeroObject C]
    [BraidedCategory C] (F : D ⥤ C) [F.Braided] [F.Additive] (s : C)
    (h : ∀ d, (β_ (F.obj d) s).hom ≫ (β_ s (F.obj d)).hom = 𝟙 _) :
    (twist F s).Braided where
  braided x y := hom_ext (Functor.LaxBraided.braided (F := F) x.zero' y.zero')
    (twistOneIso_braiding F s x.zero' x.one' y.zero' y.one'
      (fun a b ↦ Functor.LaxBraided.braided (F := F) a b) h)

end SquareZero

end BraidedDualizability.BrTensModel.Duals

end
