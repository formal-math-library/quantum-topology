/-
Tests for indecomposable multifusion categories.
-/
import Canon.TensorCat.IndecomposableMultifusion
import Canon.TensorCat.Witnesses.PairCategory
import Canon.Lemmas.Checks.FusionCategory.IndecomposableMultifusion
import Canon.Lemmas.TensorCat.CyclicTwoRep
import Canon.Lemmas.TensorCat.EndPairVec
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.ZeroMonoidal
import Canon.Lemmas.CategoryTheory.Monoidal.TransitiveIndecomposable
import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Tests for indecomposable multifusion categories

* Properties: the zero category is not indecomposable and neither is a category monoidally
  equivalent to a product of two categories with nonzero objects.
* Examples: every fusion category is indecomposable, in particular the finite-dimensional vector
  spaces; the direct sum of two copies of that category is a multifusion category that is not
  indecomposable; the endofunctors of pairs of vector spaces, a category whose unit object is not
  simple, are indecomposable; the representations of the group of order two in characteristic two
  are no example, as they are not semisimple.
* The source's form, where the summands are multitensor categories and the equivalence is linear.
* Link with `CategoryTheory.MonoidalCategory.IsIndecomposable`.
-/

namespace TensorCat

namespace IndecomposableMultifusionSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal

universe w v u

section

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The zero category is not indecomposable. -/
theorem not_of_forall_isZero (h : ∀ X : C, IsZero X) : ¬ IsIndecomposableMultifusion k C :=
  fun hC => hC.2.1.elim fun X hX => hX (h X)

/-- The zero category is multifusion and it is not indecomposable. -/
theorem zeroCat_not :
    IsMultifusion k ZeroCat.{v, u} ∧ ¬ IsIndecomposableMultifusion k ZeroCat.{v, u} :=
  ⟨ZeroCat.isMultifusion k, not_of_forall_isZero k ZeroCat.isZero⟩

/-- An indecomposable multifusion category is multifusion. -/
theorem isMultifusion (h : IsIndecomposableMultifusion k C) : IsMultifusion k C :=
  h.1

/-- A category monoidally equivalent to a product of two categories with nonzero objects is not
indecomposable. -/
theorem not_of_equiv_prod {C₁ C₂ : Type u} [Category.{v} C₁] [Category.{v} C₂]
    [MonoidalCategory C₁] [MonoidalCategory C₂] (F : C ⥤ C₁ × C₂) [F.Monoidal]
    [F.IsEquivalence] (X₁ : C₁) (X₂ : C₂) (h₁ : ¬ IsZero X₁) (h₂ : ¬ IsZero X₂) :
    ¬ IsIndecomposableMultifusion k C := fun h =>
  (h.2.2 C₁ C₂ F inferInstance).elim (fun h' => h₁ (h' X₁)) (fun h' => h₂ (h' X₂))

/-- The source splits into multitensor categories over `k`, not into any monoidal categories: a
multifusion category is indecomposable exactly if it is neither zero nor the direct sum, by a linear
monoidal equivalence, of two finite multitensor categories that are both not zero. -/
theorem iff_multitensor_summands :
    IsIndecomposableMultifusion k C ↔ IsMultifusion k C ∧ (∃ X : C, ¬ IsZero X) ∧
      ∀ (C₁ C₂ : Type u) [Category.{v} C₁] [Category.{v} C₂] [Preadditive C₁] [Preadditive C₂]
        [Linear k C₁] [Linear k C₂] [MonoidalCategory C₁] [MonoidalCategory C₂]
        [IsMultitensor k C₁] [IsFiniteAbelian k C₁] [IsMultitensor k C₂] [IsFiniteAbelian k C₂]
        (F : C ⥤ C₁ × C₂) [F.Monoidal] [(F ⋙ CategoryTheory.Prod.fst C₁ C₂).Linear k]
        [(F ⋙ CategoryTheory.Prod.snd C₁ C₂).Linear k], F.IsEquivalence →
          (∀ X : C₁, IsZero X) ∨ ∀ X : C₂, IsZero X :=
  Checks.IndecomposableMultifusion.isIndecomposableMultifusion_iff k

set_option backward.isDefEq.respectTransparency false in
/-- For a multifusion category the notion is `CategoryTheory.MonoidalCategory.IsIndecomposable`. -/
theorem iff_isIndecomposable [IsMultifusion k C] :
    IsIndecomposableMultifusion k C ↔ CategoryTheory.MonoidalCategory.IsIndecomposable C := by
  constructor
  · exact fun h => ⟨h.2.1, fun C₁ C₂ _ _ _ _ ⟨e⟩ =>
      h.2.2 C₁ C₂ e.toEquivalence.functor inferInstance⟩
  · intro h
    refine ⟨inferInstance, h.1, fun C₁ C₂ _ _ _ _ F _ _ => h.2 C₁ C₂ ?_⟩
    let : F.asEquivalence.functor.Monoidal := inferInstanceAs F.Monoidal
    letI := F.asEquivalence.inverseMonoidal
    exact ⟨{ toEquivalence := F.asEquivalence, isMonoidal := inferInstance }⟩

/-- Every fusion category is indecomposable: its unit object has no idempotents but `0` and
`1`. -/
theorem of_isFusion [IsFusion k C] : IsIndecomposableMultifusion k C := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  have hne : 𝟙 (𝟙_ C) ≠ 0 := IsTensor.id_unit_ne_zero k C
  refine ⟨inferInstance, ⟨𝟙_ C, fun h => hne (h.eq_of_src _ _)⟩, ?_⟩
  intro C₁ C₂ _ _ _ _ F _ _
  have : HasZeroObject C := Abelian.hasZeroObject
  obtain ⟨z, hz⟩ : ∃ z : C, IsZero z := HasZeroObject.zero
  have hFz : IsZero (F.obj z) := isZero_map_of_isEquivalence F hz
  have hz₁ := isZero_fst hFz
  have hz₂ := isZero_snd hFz
  have hprod : ∀ p : C₁ × C₂, ∃ Y : C, Nonempty (F.obj Y ≅ p) := fun p =>
    ⟨F.objPreimage p, ⟨F.objObjPreimageIso p⟩⟩
  have key₁ : IsZero (𝟙_ C₁) → ∀ X : C₁, IsZero X := by
    intro h1 X
    obtain ⟨Y, ⟨i⟩⟩ := hprod (X, 𝟙_ C₂)
    have ht : IsZero ((F.obj z ⊗ F.obj Y).1) := isZero_fst
      (IsZero.of_iso (isZero_map_of_isEquivalence F
        ((tensorRight Y).map_isZero hz)) (Functor.Monoidal.μIso F z Y))
    refine IsZero.of_iso ht ?_
    exact (λ_ X).symm ≪≫ (h1.iso hz₁ ⊗ᵢ ((CategoryTheory.Prod.fst C₁ C₂).mapIso i).symm)
  have key₂ : IsZero (𝟙_ C₂) → ∀ X : C₂, IsZero X := by
    intro h1 X
    obtain ⟨Y, ⟨i⟩⟩ := hprod (𝟙_ C₁, X)
    have ht : IsZero ((F.obj z ⊗ F.obj Y).2) := isZero_snd
      (IsZero.of_iso (isZero_map_of_isEquivalence F
        ((tensorRight Y).map_isZero hz)) (Functor.Monoidal.μIso F z Y))
    refine IsZero.of_iso ht ?_
    exact (λ_ X).symm ≪≫ (h1.iso hz₂ ⊗ᵢ ((CategoryTheory.Prod.snd C₁ C₂).mapIso i).symm)
  let p : 𝟙_ (C₁ × C₂) ⟶ 𝟙_ (C₁ × C₂) := Prod.mkHom (𝟙 _) (hz₂.from_ _ ≫ hz₂.to_ _)
  let e : F.obj (𝟙_ C) ≅ 𝟙_ (C₁ × C₂) := (Functor.Monoidal.εIso F).symm
  obtain ⟨t, ht⟩ := F.map_surjective (e.hom ≫ p ≫ e.inv)
  have hpp : p ≫ p = p := by
    apply Prod.ext
    · exact Category.id_comp _
    · change (hz₂.from_ _ ≫ hz₂.to_ _) ≫ hz₂.from_ _ ≫ hz₂.to_ _ = hz₂.from_ _ ≫ hz₂.to_ _
      rw [Category.assoc]
      congr 1
      exact hz₂.eq_of_src _ _
  have htt : t ≫ t = t := by
    apply F.map_injective
    rw [F.map_comp, ht]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hpp]
  obtain ⟨c, hc⟩ := (IsFusion.unit_end (k := k) (C := C)).2 t
  have hcc : c * c = c := (IsFusion.unit_end (k := k) (C := C)).1 (by
    rw [map_mul, hc]
    exact htt)
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hcc with rfl | rfl
  · have ht0 : t = 0 := by rw [← hc, map_zero]
    have hfac : t = hz.from_ _ ≫ hz.to_ _ := by
      rw [ht0]
      simp [hz.eq_of_src (hz.to_ (𝟙_ C)) 0]
    left
    refine key₁ (isZero_of_comp_eq_id hz₁ (e.inv.1 ≫ (F.map (hz.from_ _)).1)
      ((F.map (hz.to_ _)).1 ≫ e.hom.1) ?_)
    have h := congrArg (fun f => (e.inv ≫ f ≫ e.hom).1)
      ((congrArg F.map hfac).symm.trans ht)
    rw [F.map_comp] at h
    simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id] at h
    simpa [p] using h
  · have ht1 : t = 𝟙 _ := by rw [← hc, map_one]; rfl
    right
    refine key₂ (isZero_of_comp_eq_id hz₂ (hz₂.from_ _) (hz₂.to_ _) ?_)
    have h := congrArg (fun f => (e.inv ≫ f ≫ e.hom).2) ((congrArg F.map ht1).symm.trans ht)
    simp only [F.map_id, Category.id_comp, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
      Category.comp_id] at h
    simpa [p] using h.symm

end

section Vec

variable (k : Type u) [Field k]

/-- Evaluation at a point is monoidal for the pointwise tensor product. -/
@[implicit_reducible]
def evaluationMonoidal (j : Discrete WalkingPair) :
    ((evaluation (Discrete WalkingPair) (FGModuleCat.{u} k)).obj j).Monoidal :=
  Functor.CoreMonoidal.toMonoidal { εIso := Iso.refl _, μIso := fun _ _ => Iso.refl _ }

/-- The finite-dimensional vector spaces form an indecomposable multifusion category. -/
theorem fgModuleCat : IsIndecomposableMultifusion k (FGModuleCat.{u} k) :=
  have : IsFusion k (FGModuleCat.{u} k) := fgModuleCat_isFusion
  of_isFusion k

/-- Pairs of finite-dimensional vector spaces form a multifusion category that is not
indecomposable. -/
theorem pair_not :
    IsMultifusion k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) ∧
      ¬ IsIndecomposableMultifusion k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) := by
  refine ⟨pairFGModuleCat_isMultifusion k, fun h => ?_⟩
  letI := evaluationMonoidal k ⟨.left⟩
  letI := evaluationMonoidal k ⟨.right⟩
  let F : (Discrete WalkingPair ⥤ FGModuleCat.{u} k) ⥤ FGModuleCat.{u} k × FGModuleCat.{u} k :=
    Functor.prod' ((evaluation _ _).obj ⟨.left⟩) ((evaluation _ _).obj ⟨.right⟩)
  have : F.Faithful := ⟨fun {X Y f g} hfg => by
    ext j : 2
    obtain ⟨_ | _⟩ := j
    · exact congrArg _root_.Prod.fst hfg
    · exact congrArg _root_.Prod.snd hfg⟩
  have : F.Full := ⟨fun {X Y} f => ⟨Discrete.natTrans fun
    | ⟨.left⟩ => f.1
    | ⟨.right⟩ => f.2, rfl⟩⟩
  have : F.EssSurj := ⟨fun p => ⟨Discrete.functor fun
    | .left => p.1
    | .right => p.2, ⟨Iso.refl _⟩⟩⟩
  have : F.IsEquivalence := { }
  have : IsFusion k (FGModuleCat.{u} k) := fgModuleCat_isFusion
  have hne : ¬ IsZero (𝟙_ (FGModuleCat.{u} k)) := fun hz =>
    IsTensor.id_unit_ne_zero k (FGModuleCat.{u} k) (hz.eq_of_src _ _)
  exact not_of_equiv_prod k F (𝟙_ _) (𝟙_ _) hne hne h

/-- The representations of the group of order two in characteristic two are not semisimple, so they
are not multifusion. -/
theorem repCyclicTwo_not [CharP k 2] :
    ¬ IsIndecomposableMultifusion k (FDRep k (Multiplicative (ZMod 2))) := fun h =>
  have := h.1
  swapPlane_not_exists_bicone_simple k (IsSemisimpleObject.exists_bicone
    (IsSemisimple.isSemisimpleObject (swapPlane k)))

end Vec

/-- The module endofunctors of pairs of complex vector spaces, the category of 2 × 2 matrices of
vector spaces, form an indecomposable multifusion category, although it is no fusion category:
its unit object is the sum of two objects, which the exchange of the two entries connects. -/
theorem endPair :
    IsIndecomposableMultifusion ℂ EndPair.Cat ∧ ¬ IsFusion ℂ EndPair.Cat :=
  ⟨⟨EndPair.isMultifusion, EndPair.exists_not_isZero,
    fun _ _ _ _ _ _ F _ hF => EndPair.forall_isZero_or F hF⟩, EndPair.not_isFusion⟩

end IndecomposableMultifusionSanity

end TensorCat
