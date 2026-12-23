/-
Tests for Lagrangian subcategories.
-/
import Canon.CategoryTheory.Monoidal.Fusion.BraidedAutoequivalence
import Canon.Lemmas.TensorCat.GroupTheoretical.SuperTannakian
import Canon.Lemmas.TensorCat.GroupTheoretical.TrivialSubcategory
import Canon.Lemmas.TensorCat.VecG.SuperLine
import Canon.TensorCat.Lagrangian
import Canon.TensorCat.SuperVec
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Tests for Lagrangian subcategories

* Example: in the centre of `Vec_G^ω` the central objects of degree `1`, the copy of `Rep(G)`.
* Non-examples: the multiples of the unit object in that centre, Tannakian and centralized by
  everything, for a non-trivial group; all vector spaces and, outside characteristic two, all
  super vector spaces, which are their own centralizer but are not Tannakian.
* Properties: the objects centralize one another, the transparent objects belong to it, in a
  symmetric category it is everything, and being Tannakian and equal to the centralizer gives
  back the closure conditions.
* A Lagrangian subcategory is equal to its `ObjectProperty.mugerCentralizer`.
-/

namespace TensorCat

namespace LagrangianSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u w v

section Centre

open groupCohomology VecG

variable {k : Type u} [Field k] {G : Type} [Group G] [Finite G] (ω : mulCocycles₃ G kˣ)

/-- Example. The central objects of degree `1` of `Vec_G^ω` form a Lagrangian subcategory. -/
theorem isLagrangian_degreeOne : IsLagrangianSubcategory k (centerDegreeOne k ω) :=
  isLagrangianSubcategory_centerDegreeOne

/-- The multiples of the unit object in the centre are Tannakian, closed under retracts, and
centralized by every object. -/
theorem centerTrivial_tannakian :
    IsTannakian k (centerTrivial k ω).FullSubcategory ∧
      (centerTrivial k ω).IsStableUnderRetracts ∧ centralizer (centerTrivial k ω) = ⊤ :=
  ⟨isTannakian_centerTrivial, ⟨fun r h => centerTrivial_retract r h⟩,
    centralizer_centerTrivial⟩

/-- Non-example. For a non-trivial group they are not Lagrangian. -/
theorem not_isLagrangian_centerTrivial [Nontrivial G] :
    ¬ IsLagrangianSubcategory k (centerTrivial k ω) :=
  not_isLagrangianSubcategory_centerTrivial

/-- Non-example, for the group with two elements over the rationals. -/
theorem not_isLagrangian_centerTrivial_two :
    ¬ IsLagrangianSubcategory ℚ
      (centerTrivial ℚ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ)) :=
  not_isLagrangianSubcategory_centerTrivial

end Centre

section VectorSpaces

/-- All vector spaces are their own centralizer. -/
theorem centralizer_top_moduleCat :
    centralizer (⊤ : ObjectProperty (ModuleCat.{0} ℚ)) = ⊤ := by
  funext X
  exact propext ⟨fun _ => trivial, fun _ Y _ => SymmetricCategory.symmetry X Y⟩

/-- Non-example. The category of all vector spaces is not Tannakian, so not Lagrangian in
itself: a space with a countable basis has endomorphisms of infinite dimension. -/
theorem not_isLagrangian_moduleCat :
    ¬ IsLagrangianSubcategory ℚ (⊤ : ObjectProperty (ModuleCat.{0} ℚ)) := fun h => by
  have := h.isMonoidal
  obtain ⟨G, _, _, e, _, _⟩ := h.isTannakian
  let X : (⊤ : ObjectProperty (ModuleCat.{0} ℚ)).FullSubcategory :=
    ⟨ModuleCat.of ℚ (ℕ →₀ ℚ), trivial⟩
  have : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  have : e.symm.functor.Additive := (inferInstance : e.inverse.Additive)
  have : e.functor.Additive := (inferInstance : e.symm.inverse.Additive)
  have hfin : Module.Finite ℚ (X ⟶ X) :=
    Module.Finite.of_injective (e.functor.mapLinearMap ℚ (X := X) (Y := X))
      e.functor.map_injective
  let ev : (X ⟶ X) →ₗ[ℚ] (ℕ →₀ ℚ) :=
    { toFun := fun f => f.hom.hom (Finsupp.single 0 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective ev := fun v =>
    ⟨ObjectProperty.homMk (ModuleCat.ofHom (Finsupp.linearCombination ℚ fun _ : ℕ => v)), by
      change Finsupp.linearCombination ℚ (fun _ : ℕ => v) (Finsupp.single 0 1) = v
      simp⟩
  have : Module.Finite ℚ (ℕ →₀ ℚ) := Module.Finite.of_surjective ev hsurj
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
  exact not_finite ℕ

end VectorSpaces

section SuperVectorSpaces

variable (k : Type u) [Field k]

/-- All super vector spaces are their own centralizer: a finite symmetric subcategory equal to
its centralizer. -/
theorem centralizer_top_superVec :
    centralizer (⊤ : ObjectProperty (SuperVec k).1) = ⊤ :=
  funext fun X => propext ⟨fun _ => trivial, fun _ Y _ => SymmetricCategory.symmetry X Y⟩

/-- Non-example. The super vector spaces are their own centralizer in themselves but not
Lagrangian: the odd line anticommutes with itself, so they are not Tannakian. -/
theorem not_isLagrangian_superVec (h2 : (2 : k) ≠ 0) :
    ¬ IsLagrangianSubcategory k (⊤ : ObjectProperty (SuperVec k).1) := fun h => by
  have := h.isMonoidal
  let X : (⊤ : ObjectProperty (SuperVec k).1).FullSubcategory :=
    ⟨VecG.single k (groupCohomology.mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))
      (Multiplicative.ofAdd 1), trivial⟩
  refine not_isTannakian_of_braiding_eq_neg h2 X ?_ ?_ h.isTannakian
  · intro h0
    exact one_ne_zero ((VecG.mat_id_apply_self (k := k)
      (ω := groupCohomology.mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))
      X.obj PUnit.unit).symm.trans
        (congrArg (fun f => VecG.mat f.hom PUnit.unit PUnit.unit) h0))
  · exact ObjectProperty.hom_ext _ (VecG.braiding_single_sVec k)

/-- Non-example, over the rationals. -/
theorem not_isLagrangian_superVec_rat :
    ¬ IsLagrangianSubcategory ℚ (⊤ : ObjectProperty (SuperVec ℚ).1) :=
  not_isLagrangian_superVec ℚ two_ne_zero

end SuperVectorSpaces

section Properties

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {E : ObjectProperty C}

/-- Any two objects of a Lagrangian subcategory centralize each other. -/
theorem centralize_of_isLagrangian (h : IsLagrangianSubcategory k E) {X Y : C} (hX : E X)
    (hY : E Y) : Centralize X Y := by
  rw [← h.centralizer_eq] at hX
  exact hX Y hY

/-- The transparent objects belong to every Lagrangian subcategory. -/
theorem mugerCenter_le (h : IsLagrangianSubcategory k E) : mugerCenter C ≤ E := fun X hX => by
  rw [← h.centralizer_eq]
  exact fun Y _ => hX Y trivial

/-- In a symmetric category a Lagrangian subcategory is everything. -/
theorem eq_top_of_symmetric {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [SymmetricCategory D] {P : ObjectProperty D}
    (h : IsLagrangianSubcategory k P) : P = ⊤ :=
  h.centralizer_eq.symm.trans
    (funext fun X => propext ⟨fun _ => trivial, fun _ Y _ => SymmetricCategory.symmetry X Y⟩)

/-- A subcategory is Lagrangian exactly when it is Tannakian and its own centralizer: a
centralizer is closed under direct sums and retracts by itself. -/
theorem iff_isTannakian_centralizer [MonoidalPreadditive C] [E.IsMonoidal] :
    IsLagrangianSubcategory k E ↔ IsTannakian k E.FullSubcategory ∧ centralizer E = E := by
  refine ⟨fun h => ⟨h.isTannakian, h.centralizer_eq⟩, fun h => ⟨inferInstance, ?_, ?_, h.1, h.2⟩⟩
  · exact ⟨fun r hX => by
      rw [← h.2] at hX ⊢
      exact centralizer_of_retract r hX⟩
  · intro X Y b hb hX hY
    rw [← h.2] at hX hY ⊢
    exact centralizer_of_isBilimit (b := b.toBicone) (b.toBiconeIsBilimit.symm hb) fun j => by
      cases j
      · exact hX
      · exact hY

end Properties

section Link

open CategoryTheory.MonoidalCategory

/-- A Lagrangian subcategory is its own centralizer in the sense of
`ObjectProperty.mugerCentralizer`. -/
theorem isLagrangianSubcategory_objectProperty {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] {E : ObjectProperty C}
    (h : IsLagrangianSubcategory k E) : E.mugerCentralizer = E := by
  have key : E.mugerCentralizer = centralizer E := by
    funext Y
    refine propext (forall_congr' fun X => imp_congr_right fun _ => ?_)
    refine ⟨fun e => ?_, fun e => ?_⟩ <;>
    · change _ = _
      rw [← cancel_epi (β_ _ _).hom, reassoc_of% e, Category.comp_id]
  exact key.trans h.centralizer_eq

end Link

end LagrangianSanity

end TensorCat
