/-
Tests for the bicategory of braided G-crossed fusion categories.
-/
import Canon.TensorCat.Gauging.CrossedFunctor
import Canon.TensorCat.GCrossed.Sanity
import Canon.TensorCat.Gauging.ContainingRep.Sanity
import Canon.Lemmas.TensorCat.Gauging.LineAutomorphisms
import Canon.Lemmas.TensorCat.Gauging.CorrespondenceExamples
import Canon.Lemmas.TensorCat.Gauging.CrossedFunctorExamples
import Mathlib.Analysis.Complex.Basic
import Canon.Lemmas.TensorCat.PointedSkelGCrossed
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.Gauging.TrivialComponent
import Canon.TensorCat.Gauging.TrivialComponent.Sanity
import Canon.TensorCat.AbelianCocycleCategory.Sanity
import Canon.Lemmas.TensorCat.IsingExistence
import Canon.Lemmas.TensorCat.SubcategoryGrading
import Canon.Lemmas.TensorCat.FusionSubcategory
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Tests for functors of braided G-crossed categories and their bicategory

* Equivalence of braided `G`-crossed categories is a functor of them that is an equivalence.
* Composition, whiskering, associators and unitors are those of functors.
* Graded vector spaces with conjugation, and vector spaces, give objects of the bicategory.
* The identity of a pointed category is no functor between two different gradings.
* A monoidal automorphism of the identity functor that does not commute with the action is no
  transformation; one that does is.
* The identity functor of lines carries the braiding `(-1) ^ (a * b)` to the braiding `1` with
  doubled degrees, through isomorphisms `η` that are powers of a square root of `-1`; there is
  no such equivalence without a root, nor with all degrees equal to `1`.
* The isomorphisms `η` respect the unit and the functor is additive, which constants compatible
  with composition and braiding, or cubing of scalars, need not be. It is linear, which conjugation
  of scalars is not.
* The functor is faithful, so that only a zero category has one to the zero category.
* The endomorphisms of the unit object are the scalars, and an object may have two different
  transformations of its identity.
* Over an algebraically closed field the component of degree `1` is a braided fusion category
  on which the group acts by braided autoequivalences; the semion and an Ising category give
  objects, the first with a braiding that is not symmetric, the second not pointed.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory
open Gauging (autLines doubledLines twoPow twoPow_isMonoidal twoConst)
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v v' u u'

namespace BraidedGCrossed

section Link

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- An equivalence of braided `G`-crossed categories is a functor of them whose underlying
functor is an equivalence. -/
theorem isEquivalent_iff_exists_hom (S : BraidedGCrossed k G C) (S' : BraidedGCrossed k G D) :
    S.IsEquivalent S' ↔ ∃ F : Hom S S', F.functor.IsEquivalence := by
  constructor
  · rintro ⟨F, hm, hF, η, hT, hE, hη, hγ, hc⟩
    exact ⟨⟨F, hT, hF, η, hη, hγ, hc⟩, hE⟩
  · rintro ⟨F, hE⟩
    exact ⟨F.functor, inferInstance, F.map_component, F.η, F.isTensorFunctor, hE,
      F.η_monoidal, F.η_γ, F.map_braiding⟩

/-- The identity functor is a functor of braided `G`-crossed categories only from a structure to
one in which each object keeps its degree. -/
theorem component_le_of_hom_id {S S' : BraidedGCrossed k G C} (F : Hom S S')
    (hF : F.functor = 𝟭 C) (g : G) (X : C) (hX : S.grading.component g X) :
    S'.grading.component g X := by
  have h := F.map_component g X hX
  rw [hF] at h
  exact h

end Link

section NonExamples

/-- The lines labelled by `ℚˣ`, each in the degree of its label, do not map by the identity
functor to the same lines all in degree `1`. -/
theorem not_exists_hom_id_selfGraded :
    ¬ ∃ F : Hom
        (PointedSkel.crossed (k := ℚ) (MonoidHom.id ℚˣ) 1 (fun _ _ => 1)
          (fun g a => by simp [mul_comm g a]) (fun a b => by simp [mul_comm a b])
          (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => rfl))
        (PointedSkel.crossed (k := ℚ) (1 : ℚˣ →* ℚˣ) 1 (fun _ _ => 1)
          (fun g a => by simp) (fun a b => by simp [mul_comm a b])
          (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => rfl)),
      F.functor = 𝟭 _ := by
  rintro ⟨F, hF⟩
  have h : (1 : ℚˣ →* ℚˣ) (-1) = -1 := component_le_of_hom_id F hF (-1) ⟨-1⟩ rfl
  have := congrArg Units.val h
  norm_num at this

/-- Although monoidal, it is no transformation of the identity functor: it does not commute with
the automorphism that inverts labels. -/
theorem not_exists_hom₂_twoPow :
    ¬ ∃ σ : Hom₂ (Hom.id autLines) (Hom.id autLines), σ.app = twoPow.hom := by
  rintro ⟨σ, hσ⟩
  have h := congrArg Subtype.val (σ.comm (MulEquiv.inv (Multiplicative ℤ))
    ⟨Multiplicative.ofAdd 1⟩)
  rw [hσ] at h
  change (1 : ℚ) * 1 * ((Units.mk0 (2 : ℚ) two_ne_zero ^ (1 : ℤ) : ℚˣ) : ℚ) =
    ((Units.mk0 (2 : ℚ) two_ne_zero ^ (-1 : ℤ) : ℚˣ) : ℚ) * (1 * 1) at h
  norm_num at h

/-- On lines with doubled degrees a square root of `-1` gives a functor, an equivalence, from
the braiding `(-1) ^ (a * b)` to the braiding `1`. -/
theorem exists_hom_doubled {k : Type w} [Field k] (x : k) (hx : x * x = -1) :
    ∃ F : Hom (doubledLines k (-1)) (doubledLines k 1), F.functor.IsEquivalence :=
  (isEquivalent_iff_exists_hom _ _).1 (isEquivalent_doubled_of_mul_self_eq_neg_one k x hx)

/-- Over the complex numbers such a functor exists. -/
theorem exists_hom_doubled_complex :
    ∃ F : Hom (doubledLines ℂ (-1)) (doubledLines ℂ 1), F.functor.IsEquivalence :=
  exists_hom_doubled Complex.I Complex.I_mul_I

/-- Over the rational numbers no such functor is an equivalence: its isomorphisms `η` would
have to be compatible with composition. -/
theorem not_exists_hom_doubled_rat :
    ¬ ∃ F : Hom (doubledLines ℚ (-1)) (doubledLines ℚ 1), F.functor.IsEquivalence := fun h => by
  obtain ⟨x, hx⟩ := exists_mul_self_eq_neg_one_of_isEquivalent_doubled ℚ
    ((isEquivalent_iff_exists_hom _ _).2 h)
  nlinarith [mul_self_nonneg x]

/-- With all degrees `1` no functor from the braiding `(-1) ^ (a * b)` to the braiding `1` is an
equivalence: it would have to carry the braiding to the braiding. -/
theorem not_exists_hom_bichar :
    ¬ ∃ F : Hom (PointedSkel.crossedBichar ℚ PUnit.{1} (-1)) (PointedSkel.crossedBichar ℚ PUnit.{1} 1), F.functor.IsEquivalence :=
  fun h => not_isEquivalent_bichar_neg_one ℚ PUnit.{1} two_ne_zero
    ((isEquivalent_iff_exists_hom _ _).2 h)

/-- With trivial action the automorphism `2 ^ a` is a transformation of the identity functor. -/
theorem exists_hom₂_twoPow :
    ∃ σ : Hom₂ (Hom.id (PointedSkel.crossedBichar ℚ PUnit.{1} 1)) (Hom.id (PointedSkel.crossedBichar ℚ PUnit.{1} 1)),
      σ.app = twoPow.hom :=
  ⟨⟨twoPow.hom, twoPow_isMonoidal, fun g X => PointedSkel.hom_ext (by
    change (1 : ℚ) * 1 * _ = _ * (1 * 1)
    simp only [mul_one, one_mul]
    rfl)⟩, rfl⟩

/-- A transformation is the identity at the unit object, up to the unit isomorphisms. -/
theorem hom₂_app_unit {k : Type} [Field k] {G : Type} [Group G]
    {C : Type} [Category.{0} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {S : BraidedGCrossed k G C} {F F' : Hom S S} (τ : Hom₂ F F') :
    ε F.functor ≫ τ.app.app (𝟙_ C) = ε F'.functor :=
  have := τ.isMonoidal
  NatTrans.IsMonoidal.unit

/-- The automorphism `2` of every line, which commutes with the trivial action, is no
transformation. -/
theorem not_exists_hom₂_twoConst :
    ¬ ∃ σ : Hom₂ (Hom.id (PointedSkel.crossedBichar ℚ PUnit.{1} 1)) (Hom.id (PointedSkel.crossedBichar ℚ PUnit.{1} 1)),
      σ.app = twoConst.hom := by
  rintro ⟨σ, hσ⟩
  have h := congrArg Subtype.val (hom₂_app_unit σ)
  rw [hσ] at h
  change (1 : ℚ) * 2 = 1 at h
  norm_num at h

end NonExamples

section MonoidalAdditive

/-- The isomorphisms `η` respect the unit object. -/
theorem hom_η_app_unit {k : Type w} [Field k] {G : Type w'} [Group G]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D} (F : Hom S S') (g : G) :
    ε F.functor ≫ F.functor.map (ε (S.action.F g)) ≫ (F.η g).hom.app (𝟙_ C) =
      ε (S'.action.F g) ≫ (S'.action.F g).map (ε F.functor) := by
  simpa using NatTrans.IsMonoidal.unit (τ := (F.η g).hom)

/-- A functor of braided crossed categories is additive. -/
theorem hom_map_add {k : Type w} [Field k] {G : Type w'} [Group G]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D} (F : Hom S S') {X Y : C}
    (f f' : X ⟶ Y) : F.functor.map (f + f') = F.functor.map f + F.functor.map f' :=
  have := F.isTensorFunctor.1
  Functor.map_add _

/-- A functor of braided crossed categories is faithful: one to the zero category, with one object
and one morphism, has a zero category as its source. -/
theorem isZero_unit_of_hom {k : Type} [Field k] {G : Type} [Group G]
    {C : Type} [Category.{0} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type} [Category.{0} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D} (F : Hom S S')
    (h : Limits.IsZero (𝟙_ D)) : Limits.IsZero (𝟙_ C) := by
  have := F.isTensorFunctor.1
  have := F.isTensorFunctor.2.2.1
  exact (Limits.IsZero.iff_id_eq_zero _).2 (F.functor.map_injective
    ((h.of_iso (Functor.Monoidal.εIso F.functor).symm).eq_of_src _ _))

/-- No functor of braided crossed categories has the constants `signConst` as its isomorphisms
`η`, though they are compatible with composition and with the braiding. -/
theorem not_exists_hom_signConst :
    ¬ ∃ F : Hom signLines signLines,
      ∃ _ : F.functor = 𝟭 _, ∀ g, HEq (F.η g) (signConst g) := by
  rintro ⟨⟨F, hT, hc, η, hm, hγ, hb⟩, hF, hη⟩
  dsimp only at hF hη
  subst hF
  obtain rfl : η = signConst := funext fun g => eq_of_heq (hη g)
  have h := congrArg Subtype.val
    (hom_η_app_unit (⟨𝟭 _, hT, hc, signConst, hm, hγ, hb⟩ : Hom signLines signLines) (-1))
  have h₁ := congrArg Subtype.val
    (Functor.Monoidal.ε_η (𝟭 (PointedSkel ℚ (Multiplicative ℤ))))
  change _ * (1 * ((Units.map (Int.castRingHom ℚ).toMonoidHom (-1) : ℚˣ) : ℚ)) = 1 * _ at h
  change _ * _ = (1 : ℚ) at h₁
  rw [show ∀ {X Y : PointedSkel ℚ (Multiplicative ℤ)} (f : X ⟶ Y),
      ((signLines.action.F (-1)).map f).1 = f.1 from fun _ => rfl] at h
  norm_num at h
  rw [neg_eq_iff_add_eq_zero, add_self_eq_zero] at h
  rw [h, zero_mul] at h₁
  exact zero_ne_one h₁

/-- Conjugation of scalars, a monoidal equivalence of complex lines that keeps the braiding, is no
functor of braided crossed categories: it is not linear. -/
theorem not_exists_hom_conj :
    ¬ ∃ F : Hom (PointedSkel.crossedBichar ℂ PUnit.{1} (1 : ℂˣ))
        (PointedSkel.crossedBichar ℂ PUnit.{1} (1 : ℂˣ)), F.functor = conjScalars := by
  rintro ⟨F, hF⟩
  have := F.isTensorFunctor.2.1
  refine conjScalars_map_smul_ne ?_
  rw [← hF]
  exact Functor.map_smul _ _ _

/-- No functor of braided crossed categories is the cubing functor. -/
theorem not_exists_hom_cube :
    ¬ ∃ F : Hom (PointedSkel.crossedBichar ℚ PUnit.{1} (1 : ℚˣ))
        (PointedSkel.crossedBichar ℚ PUnit.{1} (1 : ℚˣ)), F.functor = cube := by
  rintro ⟨F, hF⟩
  refine cube_not_additive fun f f' => ?_
  have h := fun a b => @hom_map_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F ⟨1⟩ ⟨1⟩ a b
  rw [hF] at h
  exact h f f'

end MonoidalAdditive

end BraidedGCrossed

namespace BraidedGCrossedFusion

open groupCohomology VecG

variable {k : Type u} [Field k] {G : Type u} [Group G]

/-- The crossed structure of graded vector spaces with conjugation is the standard one, and the
category is fusion. -/
theorem vecGObj_crossed [Finite G] : (vecGObj k G).crossed = BraidedGCrossed.vecG k G :=
  rfl

variable (k G) in
/-- Vector spaces, all in degree `1`, with trivial action. -/
noncomputable def vectObj : BraidedGCrossedFusion.{u, u, u, u + 1} k G where
  carrier := FGModuleCat.{u} k
  isFusion := fgModuleCat_isFusion
  crossed := BraidedGCrossed.concentrated k G (FGModuleCat.{u} k)

/-- In the setting of the source, a finite group over an algebraically closed field of
characteristic zero, there is an object whose grading is faithful and whose action is not
trivial: graded vector spaces of the permutations of three letters over the complex numbers. -/
theorem exists_obj_complex_symmetricGroup :
    ∃ X : BraidedGCrossedFusion.{0, 0, 0, 1} ℂ (Equiv.Perm (Fin 3)),
      X.crossed.grading.IsFaithful ∧
        ∃ (g : Equiv.Perm (Fin 3)) (A : X.carrier),
          IsEmpty ((X.crossed.action.F g).obj A ≅ A) := by
  refine ⟨vecGObj ℂ (Equiv.Perm (Fin 3)), (BraidedGCrossed.vecG_isFusion_isFaithful _ _).2,
    Equiv.swap 0 1, single ℂ (1 : mulCocycles₃ _ ℂˣ) (Equiv.swap 1 2), ⟨fun e => ?_⟩⟩
  obtain ⟨i, hi⟩ := exists_deg_eq_of_iso e PUnit.unit
  change Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ =
    Equiv.swap 1 2 at hi
  revert hi
  decide

/-- Every braided fusion category is an object, all in degree `1` and with the trivial action. -/
theorem exists_obj_of_braided {C : Type w} [Category.{u} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [IsFusion k C] :
    ∃ X : BraidedGCrossedFusion.{u, u, u, w} k G, X.carrier = C ∧
      ∀ A : X.carrier, X.crossed.grading.component 1 A :=
  ⟨{ carrier := C, crossed := BraidedGCrossed.concentrated k G C }, rfl, fun _ => Or.inl rfl⟩

/-- The endomorphisms of the unit object are the scalars. -/
theorem unit_end_bijective {k : Type w} [Field k] {G : Type w'} [Group G]
    (X : BraidedGCrossedFusion.{w, w', v, u} k G) :
    Function.Bijective (algebraMap k (End (𝟙_ X.carrier))) :=
  IsFusion.unit_end

/-- Over the real numbers no endomorphism of the unit object has square `-1`: complex vector
spaces over the real numbers are no object. -/
theorem not_exists_end_unit_sq_neg (X : BraidedGCrossedFusion.{0, 0, 0, 1} ℝ PUnit.{1}) :
    ¬ ∃ f : End (𝟙_ X.carrier), f * f = -1 := by
  rintro ⟨f, hf⟩
  obtain ⟨r, rfl⟩ := (unit_end_bijective X).2 f
  rw [← map_mul, ← map_one (algebraMap ℝ (End (𝟙_ X.carrier))), ← map_neg] at hf
  have := (unit_end_bijective X).1 hf
  nlinarith [mul_self_nonneg r]

section TrivialComponent

open BraidedGCrossed (trivialComponentBraided_ofBraided)

/-- The component of degree `1` of an object over an algebraically closed field is a fusion
category, braided, and the group acts on it by braided autoequivalences. -/
theorem component_one_isFusion_braided_action {k : Type w} [Field k] [IsAlgClosed k]
    {G : Type w'} [Group G] (X : BraidedGCrossedFusion.{w, w', v, u} k G) :
    IsFusion k (X.crossed.grading.component 1).FullSubcategory ∧
      ∀ g : G, (X.crossed.trivialComponentAction.1.F g).IsEquivalence ∧
        ∀ A B : (X.crossed.grading.component 1).FullSubcategory,
          μ (X.crossed.trivialComponentAction.1.F g) A B ≫
              (X.crossed.trivialComponentAction.1.F g).map
                (X.crossed.trivialComponentBraided.braiding A B).hom =
            (X.crossed.trivialComponentBraided.braiding _ _).hom ≫
              μ (X.crossed.trivialComponentAction.1.F g) B A :=
  ⟨IsThickMonoidal.isFusion_fullSubcategory k (X.crossed.grading.component 1), fun g =>
    ⟨X.crossed.trivialComponentAction.1.isEquivalence g, X.crossed.trivialComponentAction.2 g⟩⟩

/-- In a category concentrated in degree `1` that component has the braiding of the category. -/
theorem concentrated_braiding {k : Type w} [Field k] {G : Type w'} [Group G] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [BraidedCategory C] (A : C) :
    ((BraidedGCrossed.concentrated k G C).trivialComponentBraided.braiding
      ⟨A, Or.inl rfl⟩ ⟨A, Or.inl rfl⟩).hom.hom = (β_ A A).hom :=
  trivialComponentBraided_ofBraided _ _ _ _

/-- The semion category, all in degree `1`, with trivial action. -/
noncomputable def semionObj (G : Type w') [Group G] : BraidedGCrossedFusion.{0, w', 0, 1} ℂ G where
  carrier := AbelianCocycleCategory ℂ VecG.semion
  isFusion := AbelianCocycleCategorySanity.isFusion VecG.semion
  crossed := BraidedGCrossed.concentrated ℂ G (AbelianCocycleCategory ℂ VecG.semion)

/-- The semion is an object for every group: its generator, of degree `1`, braids with itself by
`i` in the component of degree `1`, whose braiding is thus not symmetric. -/
theorem semionObj_braiding (G : Type w') [Group G] :
    ∃ A : ((semionObj G).crossed.grading.component 1).FullSubcategory,
      ((semionObj G).crossed.trivialComponentBraided.braiding A A).hom.hom =
          Complex.I • 𝟙 (A.obj ⊗ A.obj) ∧
        ((semionObj G).crossed.trivialComponentBraided.braiding A A).hom ≫
          ((semionObj G).crossed.trivialComponentBraided.braiding A A).hom ≠ 𝟙 _ := by
  obtain ⟨h₁, h₂⟩ := AbelianCocycleCategorySanity.semion
  let A : ((semionObj G).crossed.grading.component 1).FullSubcategory :=
    ⟨AbelianCocycleCategory.delta VecG.semion VecG.genTwo, Or.inl rfl⟩
  have hA := concentrated_braiding (k := ℂ) (G := G)
    (AbelianCocycleCategory ℂ VecG.semion) A.obj
  refine ⟨A, hA.trans h₁, fun h => h₂ ?_⟩
  have h' := congrArg (fun f => f.hom) h
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom]
    at h'
  exact (congrArg₂ (· ≫ ·) hA.symm hA.symm).trans h'

/-- An Ising category, all in degree `1`, is an object that is not pointed. -/
theorem exists_obj_ising (G : Type w') [Group G] :
    ∃ X : BraidedGCrossedFusion.{0, w', 0, 1} ℂ G,
      (∀ A : X.carrier, X.crossed.grading.component 1 A) ∧
        FPdimCat ℂ X.carrier = 4 ∧ ¬ IsPointed X.carrier := by
  obtain ⟨I, _, _, _, _, _, _, h₁, h₂⟩ := exists_isIsingBraided ℂ
  have : MonoidalPreadditive I := IsMultitensor.monoidalPreadditiveB (k := ℂ)
  exact ⟨{ carrier := I, crossed := BraidedGCrossed.concentrated ℂ G I }, fun _ => Or.inl rfl,
    h₁, h₂⟩

end TrivialComponent

section TwoCells

open BraidedFusionContainingRep (centralIso centralIso_isMonoidal)

/-- The representations of the group with two elements, all in degree `1`, with trivial action
of the trivial group. -/
noncomputable def signObj : BraidedGCrossedFusion.{0, 0, 0, 1} ℚ PUnit.{1} :=
  have : IsFusion ℚ (Rep.FinDim ℚ ℤˣ) := Equivariant.isFusion_repFinDim ℚ ℤˣ
  have : MonoidalPreadditive (Rep.FinDim ℚ ℤˣ) := IsMultitensor.monoidalPreadditiveB (k := ℚ)
  { carrier := Rep.FinDim ℚ ℤˣ
    crossed := BraidedGCrossed.concentrated ℚ PUnit.{1} (Rep.FinDim ℚ ℤˣ) }

/-- There are two different transformations of the identity of `signObj`. -/
theorem exists_two_hom₂ :
    ∃ (X : BraidedGCrossedFusion.{0, 0, 0, 1} ℚ PUnit.{1}) (σ σ' : 𝟙 X ⟶ 𝟙 X), σ ≠ σ' := by
  refine ⟨signObj, ⟨(centralIso (k := ℚ) (-1 : ℤˣ) fun g => mul_comm g _).hom,
    centralIso_isMonoidal _ _, fun g A => ?_⟩, 𝟙 _, fun h => ?_⟩
  · rw [id_η_app]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · have h' := congrArg (fun t : 𝟙 signObj ⟶ 𝟙 signObj =>
      (t.app.app Gauging.signRep).hom.hom (1 : ℚ)) h
    change (((-1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ) = 1 at h'
    norm_num at h'

/-- When morphisms are told apart by the morphisms from the unit object, the identity 1-cell has
no 2-cell but the identity: a 2-cell is monoidal, so the identity at the unit object. -/
theorem subsingleton_hom₂_id (X : BraidedGCrossedFusion.{0, 0, 0, 1} ℚ PUnit.{1})
    (h : ∀ (A B : X.carrier) (f f' : A ⟶ B),
      (∀ x : 𝟙_ X.carrier ⟶ A, x ≫ f = x ≫ f') → f = f') : Subsingleton (𝟙 X ⟶ 𝟙 X) := by
  refine ⟨fun τ τ' => hom₂_ext (NatTrans.ext (funext fun A => h _ _ _ _ fun x => ?_))⟩
  have hu : ∀ σ : 𝟙 X ⟶ 𝟙 X, σ.app.app (𝟙_ X.carrier) = 𝟙 (𝟙_ X.carrier) := fun σ =>
    (Category.id_comp _).symm.trans σ.isMonoidal.unit
  have hx : ∀ σ : 𝟙 X ⟶ 𝟙 X, x ≫ σ.app.app A = x := fun σ =>
    (σ.app.naturality x).trans ((congrArg (· ≫ x) (hu σ)).trans (Category.id_comp x))
  exact (hx τ).trans (hx τ').symm

end TwoCells

section Values

variable {W X Y Z : BraidedGCrossedFusion.{u, u, v, u'} k G}

/-- A composite 1-cell has the composite functor and the composite of the isomorphisms `η`. -/
theorem comp_values (F : X ⟶ Y) (F' : Y ⟶ Z) :
    (F ≫ F').functor = F.functor ⋙ F'.functor ∧
      ∀ (g : G) (A : X.carrier), ((F ≫ F').η g).hom.app A =
        F'.functor.map ((F.η g).hom.app A) ≫ (F'.η g).hom.app (F.functor.obj A) :=
  ⟨rfl, fun _ _ => rfl⟩

/-- The identity 1-cell is the identity functor with identity isomorphisms `η`. -/
theorem id_values : (𝟙 X : X ⟶ X).functor = 𝟭 _ ∧
    ∀ (g : G) (A : X.carrier),
      ((𝟙 X : X ⟶ X).η g).hom.app A = 𝟙 ((X.crossed.action.F g).obj A) :=
  ⟨rfl, fun g A => id_η_app X g A⟩

/-- Whiskering is whiskering of natural transformations. -/
theorem whisker_values {F₁ F₂ : X ⟶ Y} (τ : F₁ ⟶ F₂) {F₁' F₂' : Y ⟶ Z} (τ' : F₁' ⟶ F₂')
    (A : X.carrier) :
    (Bicategory.whiskerRight τ F₁').app.app A = F₁'.functor.map (τ.app.app A) ∧
      (Bicategory.whiskerLeft F₁ τ').app.app A = τ'.app.app (F₁.functor.obj A) :=
  ⟨rfl, rfl⟩

/-- The associator and the unitors have identity components. -/
theorem coherence_values (F : W ⟶ X) (F' : X ⟶ Y) (F'' : Y ⟶ Z) (A : W.carrier) :
    (Bicategory.associator F F' F'').hom.app.app A = 𝟙 _ ∧
      (Bicategory.leftUnitor F).hom.app.app A = 𝟙 _ ∧
        (Bicategory.rightUnitor F).hom.app.app A = 𝟙 _ :=
  ⟨rfl, rfl, rfl⟩

/-- Vertical composition is composition of natural transformations. -/
theorem comp₂_values {F F' F'' : X ⟶ Y} (τ : F ⟶ F') (τ' : F' ⟶ F'') :
    (τ ≫ τ').app = τ.app ≫ τ'.app ∧ (𝟙 F : F ⟶ F).app = 𝟙 F.functor :=
  ⟨rfl, rfl⟩

end Values

end BraidedGCrossedFusion

end TensorCat
