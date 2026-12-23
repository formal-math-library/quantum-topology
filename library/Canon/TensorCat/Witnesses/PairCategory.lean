/-
The direct sum of a multifusion category with itself: multifusion, never a tensor category.
-/
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.TensorCat.Basic
import Canon.Lemmas.TensorCat.PairVec

/-!
# The direct sum of a tensor category with itself

For a `k`-linear monoidal category `C`, the category `Discrete WalkingPair ⥤ C` of pairs of
objects of `C`, with Mathlib's componentwise structures, is the direct sum `C ⊕ C`.

* Each class of `Canon.TensorCat.Basic` that does not constrain the unit object passes from
  `C` to `C ⊕ C`: `TensorCat.isLocallyFinite_pair`, `TensorCat.isFiniteAbelian_pair`,
  `TensorCat.isSemisimple_pair`, `TensorCat.isMultitensor_pair`,
  `TensorCat.isMultifusion_pair`.
* `C ⊕ C` is not a tensor category, hence not a fusion category, as soon as the unit object
  of `C` is not zero: `TensorCat.not_isTensor_pair`, `TensorCat.not_isFusion_pair`. So the
  direct sum of a fusion category with itself is a multifusion category that is not a
  fusion category (`TensorCat.not_isFusion_pair_of_isFusion`).
* For `C` the category of finite-dimensional vector spaces over a field this is the
  standard multifusion category that is not a fusion category:
  `TensorCat.pairFGModuleCat_isMultifusion`, `TensorCat.pairFGModuleCat_not_isTensor`,
  `TensorCat.pairFGModuleCat_not_isFusion`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Semisimple

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The direct sum of a semisimple locally finite abelian category with itself is
semisimple. -/
theorem isSemisimple_pair (k : Type w) [Field k] [Linear k C] [IsLocallyFinite k C]
    [IsSemisimple C] : IsSemisimple (Discrete WalkingPair ⥤ C) :=
  ⟨fun F => .of_bicone (pair_exists_bicone_simple F (exists_bicone_simple k _)
    (exists_bicone_simple k _))⟩

end Semisimple

section Linear

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

/-- The direct sum of a locally finite category with itself is locally finite. -/
theorem isLocallyFinite_pair [IsLocallyFinite k C] :
    IsLocallyFinite k (Discrete WalkingPair ⥤ C) := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have hC : ∀ P : C → Prop, (∀ X : C, IsZero X → P X) →
      (∀ {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0), Mono i →
        Nonempty (IsColimit (CokernelCofork.ofπ p w)) → P X → Simple Z → P Y) →
      ∀ X : C, P X := by
    intro P zero step X
    induction IsLocallyFinite.hasFiniteLength (k := k) X with
    | zero X h => exact zero X h
    | step i p w hi hp _ hZ ih => exact step i p w hi hp ih hZ
  exact
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := pair_finite_hom k (IsLocallyFinite.finite_hom (k := k))
      hasFiniteLength := fun F =>
        pair_induction_simple_extension hC HasFiniteLength.zero HasFiniteLength.step F }

/-- The direct sum of a finite abelian category with itself is finite abelian. -/
theorem isFiniteAbelian_pair [IsFiniteAbelian k C] :
    IsFiniteAbelian k (Discrete WalkingPair ⥤ C) := by
  have hlf := isLocallyFinite_pair k C
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have hproj : EnoughProjectives C := IsFiniteAbelian.enoughProjectives (k := k)
  exact
    { hlf with
      enoughProjectives := pair_enoughProjectives
      finite_simples := pair_finite_simples (IsFiniteAbelian.finite_simples (k := k)) }

end Linear

section Tensor

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The direct sum of a multitensor category with itself is a multitensor category, with
the componentwise tensor product. -/
theorem isMultitensor_pair [IsMultitensor k C] :
    IsMultitensor k (Discrete WalkingPair ⥤ C) := by
  have hlf := isLocallyFinite_pair k C
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  have hml : MonoidalLinear k C := IsMultitensor.monoidalLinear
  exact
    { hlf with
      rigid := pair_nonempty_rigidCategory (IsMultitensor.rigid (k := k))
      monoidalPreadditiveB := functorCategory_monoidalPreadditive _
      monoidalLinear := functorCategory_monoidalLinear k _ }

/-- The direct sum of a multifusion category with itself is a multifusion category. -/
theorem isMultifusion_pair [IsMultifusion k C] :
    IsMultifusion k (Discrete WalkingPair ⥤ C) := by
  have hmt := isMultitensor_pair k C
  have hfa := isFiniteAbelian_pair k C
  have hss : IsSemisimple (Discrete WalkingPair ⥤ C) := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    subst ha
    exact isSemisimple_pair C k
  exact { hmt, hfa, hss with }

/-- The direct sum of a linear monoidal category with itself is not a tensor category when
the unit object of the category is not zero: the projection to the first summand is an
endomorphism of the unit object that is not a scalar. -/
theorem not_isTensor_pair (h : 𝟙 (𝟙_ C) ≠ 0) : ¬ IsTensor k (Discrete WalkingPair ⥤ C) :=
  fun hT => pair_unit_end_not_surjective k h hT.unit_end.2

/-- The direct sum of a linear monoidal category with itself is not a fusion category when
the unit object of the category is not zero. -/
theorem not_isFusion_pair (h : 𝟙 (𝟙_ C) ≠ 0) : ¬ IsFusion k (Discrete WalkingPair ⥤ C) :=
  fun hF => not_isTensor_pair k C h hF.toIsTensor

/-- In a tensor category the identity of the unit object is not zero, the scalars acting
faithfully on the unit object. -/
theorem IsTensor.id_unit_ne_zero [IsTensor k C] : 𝟙 (𝟙_ C) ≠ 0 := by
  intro h
  have h1 : algebraMap k (End (𝟙_ C)) 1 = algebraMap k (End (𝟙_ C)) 0 := by
    rw [map_one, map_zero]
    exact h
  exact one_ne_zero ((IsTensor.unit_end (k := k) (C := C)).1 h1)

/-- The direct sum of a tensor category with itself is a multitensor category that is not a
tensor category. -/
theorem not_isTensor_pair_of_isTensor [IsTensor k C] :
    ¬ IsTensor k (Discrete WalkingPair ⥤ C) :=
  not_isTensor_pair k C (IsTensor.id_unit_ne_zero k C)

/-- The direct sum of a fusion category with itself is a multifusion category that is not a
fusion category. -/
theorem not_isFusion_pair_of_isFusion [IsFusion k C] :
    ¬ IsFusion k (Discrete WalkingPair ⥤ C) :=
  not_isFusion_pair k C (IsTensor.id_unit_ne_zero k C)

end Tensor

section Vec

variable (k : Type u) [Field k]

/-- The category of pairs of finite-dimensional vector spaces is locally finite. -/
theorem pairFGModuleCat_isLocallyFinite :
    IsLocallyFinite k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) where
  abelian := ⟨inferInstance, rfl⟩
  finite_hom := pairFGModuleCat_finite_hom
  hasFiniteLength :=
    pairFGModuleCat_induction_simple_extension HasFiniteLength.zero HasFiniteLength.step

/-- The category of pairs of finite-dimensional vector spaces is a multitensor category. -/
theorem pairFGModuleCat_isMultitensor :
    IsMultitensor k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) where
  toIsLocallyFinite := pairFGModuleCat_isLocallyFinite k
  rigid := pairFGModuleCat_nonempty_rigidCategory
  monoidalPreadditiveB := functorCategory_monoidalPreadditive _
  monoidalLinear := functorCategory_monoidalLinear k _

/-- The category of pairs of finite-dimensional vector spaces is a multifusion category:
finite, with the two simple objects `(k, 0)` and `(0, k)`, and semisimple. -/
theorem pairFGModuleCat_isMultifusion :
    IsMultifusion k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) where
  toIsMultitensor := pairFGModuleCat_isMultitensor k
  enoughProjectives := pairFGModuleCat_enoughProjectives
  finite_simples := pairFGModuleCat_finite_simples
  isSemisimpleObject := fun F => .of_bicone (pairFGModuleCat_exists_bicone_simple F)

/-- The category of pairs of finite-dimensional vector spaces is not a tensor category: its
unit object `(k, k)` has the endomorphism `(1, 0)`, which is not a scalar. -/
theorem pairFGModuleCat_not_isTensor :
    ¬ IsTensor k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) :=
  fun h => pairFGModuleCat_unit_end_not_surjective h.unit_end.2

/-- The category of pairs of finite-dimensional vector spaces is a multifusion category
that is not a fusion category. -/
theorem pairFGModuleCat_not_isFusion :
    ¬ IsFusion k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) :=
  fun h => pairFGModuleCat_not_isTensor k h.toIsTensor

end Vec

end TensorCat
