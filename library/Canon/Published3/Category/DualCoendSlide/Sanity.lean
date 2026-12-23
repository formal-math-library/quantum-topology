/-
Tests for the morphism that moves an object past the coend of `b ⊗ b*`.
-/
import Canon.Published3.Category.DualCoendSlide
import Canon.Lemmas.Links3.Category.VecGCentralCoend

/-!
# Moving an object past the coend of `b ⊗ b*`, tested

* For a dinatural family `i` the morphisms are dinatural in `b` and natural in `x`, and the unit
  object passes by the unit isomorphisms.
* For the evaluations `b ⊗ b* ⟶ 𝟙` the object `x` passes the unit object.
* Example: in the vector spaces graded by a finite group the coend has a basis vector for every
  element of the group, and the one-dimensional object of degree `x` carries the basis vector of `b`
  to a multiple of that of `x b`, which is not zero.
-/

noncomputable section

namespace Published3.DualCoendSlideSanity

open CategoryTheory MonoidalCategory
open TensorCat

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C] {L : C}
  {i : ∀ b : C, b ⊗ (ᘁb : C) ⟶ L}

/-- The morphisms are dinatural in `b`, so that they define a morphism on `x ⊗ L` for the coend `L`.
-/
theorem whiskerLeft_comp_dualCoendSlide (hi : IsDinaturalDual (𝟭 C) i) (x : C) {a b : C} (f : a ⟶ b) :
    x ◁ (f ▷ (ᘁb : C)) ≫ dualCoendSlide i x b = x ◁ (a ◁ (ᘁf)) ≫ dualCoendSlide i x a :=
  DualCoend.slide_dinatural hi x f

/-- The morphisms are natural in `x`. -/
theorem whiskerRight_comp_dualCoendSlide (hi : IsDinaturalDual (𝟭 C) i) {x y : C} (f : x ⟶ y) (b : C) :
    f ▷ (b ⊗ (ᘁb : C)) ≫ dualCoendSlide i y b = dualCoendSlide i x b ≫ L ◁ f :=
  DualCoend.slide_naturality hi f b

/-- The unit object passes by the unit isomorphisms. -/
theorem dualCoendSlide_unit (hi : IsDinaturalDual (𝟭 C) i) (b : C) :
    dualCoendSlide i (𝟙_ C) b = (λ_ _).hom ≫ i b ≫ (ρ_ L).inv :=
  DualCoend.slide_unit hi b

/-- For the evaluations `b ⊗ b* ⟶ 𝟙` the object `x` passes the unit object, after the evaluation. -/
theorem dualCoendSlide_evaluation (x b : C) :
    dualCoendSlide (fun b : C => ε_ (ᘁb : C) b) x b =
      x ◁ ε_ (ᘁb : C) b ≫ (ρ_ x).hom ≫ (λ_ x).inv :=
  DualCoend.slide_evaluation x b

end General

section Example

variable {k : Type u} [Field k] {G : Type} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  [Fintype G] [DecidableEq G]

/-- In the graded vector spaces of a finite group, the object of degree `x` carries the basis vector
of the coend that belongs to `b` to a non-zero multiple of the one that belongs to `x b`. -/
theorem dualCoendSlide_comp_coendCoord_eq_zero_iff (x b g : G) :
    dualCoendSlide VecG.coendι (VecG.single k ω x) (VecG.single k ω b) ≫ coendCoord g ▷ _ = 0 ↔
      x * b ≠ g := by
  refine ⟨?_, slide_comp_coendCoord_eq_zero⟩
  rintro h rfl
  have hs : dualCoendSlide VecG.coendι (VecG.single k ω x) (VecG.single k ω b) = 0 :=
    eq_zero_of_comp_coendCoord_whiskerRight _ fun g => by
      by_cases hg : x * b = g
      · rw [← hg, h]
      · exact slide_comp_coendCoord_eq_zero hg
  have h1 : VecG.single k ω x ◁ VecG.coendι (VecG.single k ω b) = 0 := by
    rw [← DualCoend.slide_comp_β VecG.isDualCoend_coendObj, hs]
    exact Limits.zero_comp
  have h2 : VecG.single k ω x ◁ (VecG.coendι (VecG.single k ω b) ≫ coendCoord b) = 0 := by
    rw [MonoidalCategory.whiskerLeft_comp, h1, Limits.zero_comp]
  refine coendι_single_comp_coendCoord_ne_zero (k := k) (ω := ω) b (VecG.hom_ext fun p u => ?_)
  have h3 := VecG.mat_whiskerLeft_apply (VecG.single k ω x)
    (VecG.coendι (VecG.single k ω b) ≫ coendCoord b) PUnit.unit PUnit.unit p u
  rw [h2, if_pos rfl, one_mul] at h3
  exact h3.symm

end Example

end Published3.DualCoendSlideSanity

end
