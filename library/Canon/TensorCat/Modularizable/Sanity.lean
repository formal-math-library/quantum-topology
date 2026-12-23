/-
Tests for modularizable categories.
-/
import Canon.TensorCat.Modularizable
import Canon.TensorCat.Modular.Sanity
import Canon.Lemmas.TensorCat.Modularization
import Canon.Lemmas.TensorCat.VecG.Modularization
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.Lemmas.TensorCat.Vec

/-!
# Tests for modularizable categories

* A modularizable category is pre-modular with split simple objects, and a modularization is
  what the definition lists.
* A modular category with split simple objects is modularizable, by its identity functor:
  finite-dimensional vector spaces, graded vector spaces of a trivial group, the toric code.
* Graded vector spaces of a finite abelian group `G` with the trivial associator, braiding and
  twist, the representations of the dual group, are modularizable: forgetting the degrees is a
  modularization, with values in the graded vector spaces of a trivial group.  They are not
  modular when `G` has more than one element.
* A modularization sends every transparent object to a direct sum of copies of the unit
  object.  So a category with a transparent object `X` on which the twist is a scalar other
  than `1`, and which has an object `Y` with the unit object a retract of `X ⊗ Y`, is not
  modularizable.
* Super vector spaces, with the twist `-1` on the odd line, are not modularizable when
  `2 ≠ 0`, although they are pre-modular with split simple objects and have a linear ribbon
  functor, full and faithful but not dominant, to the toric code, which is modular.
* The representations of the group with two elements with the twist `-1` on the sign
  representation are pre-modular and not modularizable when `2 ≠ 0`, although forgetting the
  degrees is a modularization of the same braided category with the trivial twist: it does
  not carry this twist to the twist.
* Vector spaces with the automorphism `2` are not modularizable: they are not pre-modular.
-/

namespace TensorCat

namespace ModularizableSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology

universe w v' v u' u

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]

/-- A modularizable category is pre-modular. -/
theorem isPremodular_of_isModularizable {θ : 𝟭 C ≅ 𝟭 C} (h : IsModularizable k θ) :
    IsPremodular k θ := by
  obtain ⟨D, _, _, _, _, _, _, θ', F, _, hF⟩ := h
  exact hF.1.1

/-- The endomorphisms of a simple object of a modularizable category are the scalars. -/
theorem bijective_algebraMap_end_of_isModularizable {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModularizable k θ) (X : C) [Simple X] :
    Function.Bijective (algebraMap k (End X)) := by
  obtain ⟨D, _, _, _, _, _, _, θ', F, _, hF⟩ := h
  exact hF.1.2 X inferInstance

/-- The target of a modularization is a modular category, and the functor is linear, carries
the twist to the twist, and reaches every object up to retracts. -/
theorem isModular_of_isModularization {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {F : C ⥤ D}
    [F.Braided] (h : IsModularization k θ θ' F) :
    IsModular k θ' ∧ (∃ _ : F.Additive, F.Linear k) ∧
      (∀ X : C, F.map (θ.hom.app X) = θ'.hom.app (F.obj X)) ∧
      ∀ Y : D, ∃ (X : C) (i : Y ⟶ F.obj X) (p : F.obj X ⟶ Y), i ≫ p = 𝟙 Y :=
  ⟨h.2.1.1, h.2.2.1, h.2.2.2.1.2.2, fun Y => by
    obtain ⟨X, ⟨r⟩⟩ := h.2.2.2.2 Y
    exact ⟨X, r.i, r.r, r.retract⟩⟩

/-- The identity functor of a modular category with split simple objects is a
modularization. -/
theorem isModularization_id {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    IsModularization k θ θ (𝟭 C) :=
  ⟨⟨h.1, hsplit⟩, ⟨h, hsplit⟩, ⟨inferInstance, inferInstance⟩,
    ⟨h.1.2, h.1.2, fun _ => rfl⟩, fun Y => ⟨Y, ⟨Retract.refl Y⟩⟩⟩

/-- A modular category with split simple objects is modularizable. -/
theorem isModularizable_of_isModular {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    IsModularizable k θ :=
  ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    θ, 𝟭 C, inferInstance, isModularization_id k h hsplit⟩

/-- A modularization sends a transparent object to a direct sum of finitely many copies of
the unit object. -/
theorem exists_bicone_unit_of_isModularization {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {F : C ⥤ D}
    [F.Braided] (h : IsModularization k θ θ' F) {X : C} (hX : mugerCenter C X) :
    ∃ (n : ℕ) (b : Bicone (fun _ : Fin n => 𝟙_ D)),
      Nonempty b.IsBilimit ∧ Nonempty (F.obj X ≅ b.pt) :=
  ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ' h.2.1.1.1 h.2.1.2).1
    h.2.1.1).2 _ (mugerCenter_map_of_dominant F h.2.2.2.2 hX)

/-- No functor is a modularization of a category with a transparent object `X` on which the
twist is a scalar other than `1`, if the unit object is a retract of `X ⊗ Y` for some `Y`. -/
theorem not_isModularization_of_mugerCenter {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} (F : C ⥤ D)
    [F.Braided] {X Y : C} (hX : mugerCenter C X) (r : Retract (𝟙_ C) (X ⊗ Y)) {a : k}
    (ha : a ≠ 1) (hθ : θ.hom.app X = a • 𝟙 X) : ¬ IsModularization k θ θ' F := by
  rintro ⟨-, ⟨hD, hsplit⟩, ⟨_, _⟩, ⟨-, -, hF⟩, hdom⟩
  exact false_of_dominant_of_mugerCenter_of_twist k F hD hsplit hF hdom hX r ha hθ

/-- A category with a transparent object `X` on which the twist is a scalar other than `1` is
not modularizable, if the unit object is a retract of `X ⊗ Y` for some `Y`. -/
theorem not_isModularizable_of_mugerCenter {θ : 𝟭 C ≅ 𝟭 C} {X Y : C} (hX : mugerCenter C X)
    (r : Retract (𝟙_ C) (X ⊗ Y)) {a : k} (ha : a ≠ 1) (hθ : θ.hom.app X = a • 𝟙 X) :
    ¬ IsModularizable k θ := by
  rintro ⟨D, _, _, _, _, _, _, θ', F, _, hF⟩
  exact not_isModularization_of_mugerCenter k F hX r ha hθ hF

end General

section Vec

variable (k : Type u) [Field k]

/-- Finite-dimensional vector spaces with the trivial twist are modularizable. -/
theorem isModularizable_vec : IsModularizable k (Iso.refl (𝟭 (FGModuleCat.{u} k))) :=
  isModularizable_of_isModular k (ModularSanity.isModular_vec k) fun X _ =>
    (fgModuleCat_bijective_algebraMap_end_iff X).2 (fgModuleCat_finrank_eq_one_of_simple X)

/-- Rational vector spaces with the automorphism `2` are not modularizable. -/
theorem not_isModularizable_vec_smulAut :
    ¬ IsModularizable ℚ (smulAut ℚ (FGModuleCat.{0} ℚ) (Units.mk0 2 two_ne_zero)) :=
  fun h => ModularSanity.not_isPremodular_vec_smulAut (isPremodular_of_isModularizable ℚ h)

end Vec

section VecG

open VecG

variable {k : Type u} [Field k] {G : Type v} [CommGroup G]

/-- Forgetting the degrees, the change of group functor to the graded vector spaces of the
trivial group, is a modularization of the graded vector spaces of a finite abelian group with
the trivial associator, braiding and twist. -/
theorem isModularization_pushforward_one [Finite G] :
    IsModularization k (twist (1 : mulAbelianCocycles₃ G kˣ))
      (twist (1 : mulAbelianCocycles₃ PUnit.{v + 1} kˣ))
      (pushforward (AbelianCocycleHom.one k (1 : G →* PUnit.{v + 1})).toCocycleHom) :=
  ⟨⟨isPremodular_twist _, fun X _ => VecG.bijective_algebraMap_end_of_simple X⟩,
    ⟨isModular_twist_of_subsingleton _, fun X _ => VecG.bijective_algebraMap_end_of_simple X⟩,
    ⟨inferInstance, inferInstance⟩,
    ⟨isRibbon_twist _, isRibbon_twist _, preservesTwist_pushforward _⟩,
    exists_retract_pushforward _ fun _ => ⟨1, Subsingleton.elim _ _⟩⟩

/-- Graded vector spaces of a finite abelian group with the trivial associator, braiding and
twist are modularizable. -/
theorem isModularizable_vecG_one [Finite G] :
    IsModularizable k (twist (1 : mulAbelianCocycles₃ G kˣ)) :=
  ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, _, inferInstance, isModularization_pushforward_one⟩

/-- When the group has more than one element they are modularizable and not modular. -/
theorem isModularizable_and_not_isModular_vecG_one [Finite G] [Nontrivial G] :
    IsModularizable k (twist (1 : mulAbelianCocycles₃ G kˣ)) ∧
      ¬ IsModular k (twist (1 : mulAbelianCocycles₃ G kˣ)) :=
  ⟨isModularizable_vecG_one, ModularSanity.not_isModular_vecG_one⟩

/-- The toric code is modularizable when `2 ≠ 0`. -/
theorem isModularizable_toric (h2 : (2 : k) ≠ 0) : IsModularizable k (twist (toricCocycle k)) :=
  isModularizable_of_isModular k (isModular_twist_toric h2) fun X _ =>
    VecG.bijective_algebraMap_end_of_simple X

/-- Super vector spaces, with the twist `-1` on the odd line, are not modularizable when
`2 ≠ 0`: the odd line is transparent and its twist is not `1`. -/
theorem not_isModularizable_sVec (h2 : (2 : k) ≠ 0) :
    ¬ IsModularizable k (twist (sVecCocycle k)) := by
  obtain ⟨r⟩ := nonempty_retract_unit_single_tensor_single (k := k)
    (ω := mulAbelianCocycles₃.toCocycle (sVecCocycle k)) (g := Multiplicative.ofAdd (1 : ZMod 2))
    (h := Multiplicative.ofAdd (1 : ZMod 2)) (by decide)
  refine not_isModularizable_of_mugerCenter k ?_ r (a := -1) ?_ ?_
  · rw [VecG.mugerCenter_iff]
    exact fun _ g => sVecCocycle_pairing _ g
  · intro h
    apply h2
    linear_combination (-1 : k) * h
  · rw [twist_hom_app_single, sVecCocycle_braid, toAdd_ofAdd, mul_one, zsign_one]
    simp

/-- Super vector spaces are pre-modular with split simple objects, and their embedding into the
toric code is a linear ribbon functor to a modular category, full and faithful; it is not
dominant: the line of degree `(1, 0)` is not a retract of a value. -/
theorem isRibbonFunctor_sVecToToric (h2 : (2 : k) ≠ 0) :
    IsPremodular k (twist (sVecCocycle k)) ∧ IsModular k (twist (toricCocycle k)) ∧
      IsRibbonFunctor (pushforward (sVecToToric k).toCocycleHom) (twist (sVecCocycle k))
        (twist (toricCocycle k)) ∧
      (pushforward (sVecToToric k).toCocycleHom).Full ∧
      (pushforward (sVecToToric k).toCocycleHom).Faithful ∧
      ¬ ∃ X, Nonempty (Retract
        (single k (mulAbelianCocycles₃.toCocycle (toricCocycle k)) (Multiplicative.ofAdd (1, 0)))
        ((pushforward (sVecToToric k).toCocycleHom).obj X)) := by
  refine ⟨isPremodular_twist _, isModular_twist_toric h2,
    ⟨isRibbon_twist _, isRibbon_twist _, preservesTwist_pushforward _⟩,
    pushforward_full _ fun a b hab => ?_, inferInstance, ?_⟩
  · exact Multiplicative.toAdd.injective (congrArg (fun p => p.toAdd.1) hab)
  · rintro ⟨X, ⟨r⟩⟩
    have hi : r.i = 0 := by
      apply hom_ext
      intro i j
      refine mat_eq_zero r.i fun h => ?_
      have h1 : (1 : ZMod 2) = (X.deg j).toAdd := congrArg (fun p => p.toAdd.1) h
      have h0 : (0 : ZMod 2) = (X.deg j).toAdd := congrArg (fun p => p.toAdd.2) h
      exact one_ne_zero (h1.trans h0.symm)
    have h := r.retract
    rw [hi, zero_comp] at h
    exact id_single_ne_zero _ h.symm

/-- Graded vector spaces of the group with two elements with the trivial associator and
braiding and the twist `-1` on the line of degree `1`, the representations of the group with
two elements with the twist `-1` on the sign representation, are pre-modular. -/
theorem isPremodular_vecG_signChar :
    IsPremodular k (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ) ≪≫
      charAut _ (signChar k)) :=
  ModularSanity.isPremodular_vecG_charAut _ _ (signChar_sq k)

/-- They are not modularizable when `2 ≠ 0`, although forgetting the degrees is a
modularization of the same braided category with the trivial twist
(`isModularization_pushforward_one`): every object is transparent, and the twist of the line
of degree `1` is not `1`. -/
theorem not_isModularizable_vecG_signChar (h2 : (2 : k) ≠ 0) :
    ¬ IsModularizable k (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ) ≪≫
      charAut _ (signChar k)) := by
  obtain ⟨r⟩ := nonempty_retract_unit_single_tensor_single (k := k)
    (ω := mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ))
    (g := Multiplicative.ofAdd (1 : ZMod 2)) (h := Multiplicative.ofAdd (1 : ZMod 2)) (by decide)
  refine not_isModularizable_of_mugerCenter k ?_ r (a := -1) ?_ ?_
  · rw [VecG.mugerCenter_iff]
    exact fun _ _ => one_mul 1
  · intro h
    apply h2
    linear_combination (-1 : k) * h
  · rw [twist_trans_charAut_hom_app_single, signChar_ofAdd_one]
    simp

/-- Rational super vector spaces are not modularizable. -/
theorem not_isModularizable_sVec_rat : ¬ IsModularizable ℚ (twist (sVecCocycle ℚ)) :=
  not_isModularizable_sVec (by norm_num)

/-- The rational representations of the group with two elements with the twist `-1` on the
sign representation are not modularizable. -/
theorem not_isModularizable_vecG_signChar_rat :
    ¬ IsModularizable ℚ (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℚˣ) ≪≫
      charAut _ (signChar ℚ)) :=
  not_isModularizable_vecG_signChar (by norm_num)

end VecG

end ModularizableSanity

end TensorCat
