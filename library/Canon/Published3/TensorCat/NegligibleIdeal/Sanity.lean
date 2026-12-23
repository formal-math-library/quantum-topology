import Canon.Published3.TensorCat.NegligibleIdeal
import Canon.TensorCat.NegligibleIdeal.Sanity
import Canon.Lemmas.TemperleyLieb.MinimalIdeal
import Canon.Lemmas.TemperleyLieb.Monoidal
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Tests for the negligible morphisms of a trace

The members of the ideal have trace zero with every morphism in the opposite direction; the ideal is
the largest one with this property, and it holds all such morphisms if they can be tensored with
objects. For the Markov trace of the Temperley–Lieb category the members are the negligible
morphisms of that category, and the strand is a member exactly when a loop has the value zero. In a
spherical category the trace of the category gives the negligible ideal of the category. For the
polynomials as the endomorphisms of one object, with the value at a point as trace, the members are
the polynomials that vanish there. A cyclic trace on two objects shows that negligible morphisms
need not be members.
-/

namespace Published3.NegligibleIdealSanity

open CategoryTheory MonoidalCategory TensorCat

section General

universe w' w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {M : Type w'} [AddCommGroup M]
  [Module k M] (tr : ∀ X : C, (X ⟶ X) →ₗ[k] M)
  (h : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))

/-- Property. A member has trace zero with every morphism in the opposite direction. -/
theorem trace_comp_eq_zero {X Y : C} {f : X ⟶ Y} (hf : f ∈ (negligibleIdeal tr h).hom X Y)
    (g : Y ⟶ X) : tr X (f ≫ g) = 0 :=
  TensorIdeal.trace_comp_eq_zero_of_mem_ofTrace tr h hf g

/-- Property. Every tensor ideal of negligible morphisms lies in the ideal. -/
theorem le_negligibleIdeal (J : TensorIdeal k C)
    (hJ : ∀ (X Y : C) (f : X ⟶ Y), f ∈ J.hom X Y → ∀ g : Y ⟶ X, tr X (f ≫ g) = 0) (X Y : C) :
    J.hom X Y ≤ (negligibleIdeal tr h).hom X Y :=
  TensorIdeal.le_ofTrace tr h J hJ X Y

/-- Property. Suppose that strands can be closed: for every `g : Y ⊗ Z ⟶ X ⊗ Z` some `g' : Y ⟶ X`
has `tr (f ▷ Z ≫ g) = tr (f ≫ g')` for all `f : X ⟶ Y`, and likewise on the left. Then the members
are the negligible morphisms. -/
theorem mem_iff_of_close
    (hr : ∀ (X Y Z : C) (g : Y ⊗ Z ⟶ X ⊗ Z), ∃ g' : Y ⟶ X, ∀ f : X ⟶ Y,
      tr (X ⊗ Z) (f ▷ Z ≫ g) = tr X (f ≫ g'))
    (hl : ∀ (X Y Z : C) (g : Z ⊗ Y ⟶ Z ⊗ X), ∃ g' : Y ⟶ X, ∀ f : X ⟶ Y,
      tr (Z ⊗ X) (Z ◁ f ≫ g) = tr X (f ≫ g'))
    {X Y : C} (f : X ⟶ Y) :
    f ∈ (negligibleIdeal tr h).hom X Y ↔ ∀ g : Y ⟶ X, tr X (f ≫ g) = 0 := by
  refine TensorIdeal.mem_ofTrace_iff_of_whisker_closed tr h (fun W X Y f hf g => ?_)
    (fun Z X Y f hf g => ?_) f
  · obtain ⟨g', hg⟩ := hl X Y W g
    rw [hg, hf]
  · obtain ⟨g', hg⟩ := hr X Y Z g
    rw [hg, hf]

/-- Property. In a spherical category the ideal of the trace of the category is the ideal of its
negligible morphisms. -/
theorem eq_negligible [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C] :
    negligibleIdeal (k := k) (M := 𝟙_ C ⟶ 𝟙_ C)
      (fun X : C =>
        { toFun := fun f : X ⟶ X => PivotalCategoryB.leftTrace f
          map_add' := fun f g => PivotalCategoryB.leftTrace_add f g
          map_smul' := fun a f => PivotalCategoryB.leftTrace_smul a f })
      (fun f g => PivotalCategoryB.leftTrace_comp_comm f g) = TensorIdeal.negligible k C :=
  (TensorIdeal.negligible_eq_ofTrace_of_exists k C ⟨_, fun _ _ f =>
    TensorIdeal.mem_negligible_iff_of_isSpherical k C f⟩).symm

end General

section TemperleyLieb

open TemperleyLiebB

variable {k : Type*} [Field k] (δ : k)

/-- Example. For the Markov trace of the Temperley–Lieb category with loop value `δ` the members are
the negligible morphisms of that category. -/
theorem mem_iff_temperleyLieb {a b : TLCat k δ} (x : a ⟶ b) :
    x ∈ (negligibleIdeal (k := k) (C := TLCat k δ) (M := k) (fun n => markovTrace k δ n)
      (fun f g => markovTrace_comp_comm f g)).hom a b ↔ IsNegligible k δ x := by
  refine Iff.trans ?_ (isNegligible_iff_comp x).symm
  refine TensorIdeal.mem_ofTrace_iff_of_whisker_closed (k := k) (C := TLCat k δ) (M := k) _ _
    (fun W X Y f hf => ?_) (fun Z X Y f hf => ?_) x
  · exact (isNegligible_iff_comp _).1
      (IsNegligible.tensorHom_id_left ((isNegligible_iff_comp f).2 hf) W)
  · exact (isNegligible_iff_comp _).1
      (IsNegligible.tensorHom_id_right ((isNegligible_iff_comp f).2 hf) Z)

end TemperleyLieb

section Polynomials

open Polynomial

variable (k : Type*) [Field k]

/-- The value of a polynomial at `c` is a cyclic trace on the category with one object whose
endomorphisms are the polynomials. -/
private noncomputable def valueAt (c : k) (X : (HomSystem.discrete k k[X] PUnit).Cat) :
    (X ⟶ X) →ₗ[k] k :=
  (leval c).comp (HomSystem.valHom X X)

/-- Example. Let the polynomials be the endomorphisms of one object, with the value at `c` as trace.
A polynomial is a member exactly when it vanishes at `c`. -/
theorem mem_iff_eval_eq_zero (c : k) {X Y : (HomSystem.discrete k k[X] PUnit).Cat} (f : X ⟶ Y) :
    f ∈ (negligibleIdeal (valueAt k c) (fun f g => by simp [valueAt, mul_comm])).hom X Y ↔
      f.1.eval c = 0 := by
  constructor
  · intro hf
    have := trace_comp_eq_zero _ _ hf (𝟙 X : X ⟶ X)
    simpa [valueAt] using this
  · intro hf W Z g
    simp [valueAt, hf]

end Polynomials

section TwoObjects

variable (k : Type*) [Field k]

/-- On the category of graded lines for the group of order two, the trace that counts the objects of
degree zero only. -/
private noncomputable def evenTrace (X : (HomSystem.discrete k k (ZMod 2)).Cat) : (X ⟶ X) →ₗ[k] k :=
  if X.as = 0 then HomSystem.valHom X X else 0

private theorem evenTrace_comp_comm {X Y : (HomSystem.discrete k k (ZMod 2)).Cat} (f : X ⟶ Y)
    (g : Y ⟶ X) : evenTrace k X (f ≫ g) = evenTrace k Y (g ≫ f) := by
  by_cases h : X.as = Y.as
  · rw [evenTrace, evenTrace, h]
    split_ifs
    · simp [mul_comm]
    · rfl
  · rw [HomSystem.eq_zero_of_ne f h, Limits.zero_comp, Limits.comp_zero, map_zero, map_zero]

/-- Non-example. On graded lines let the trace count the lines of degree zero only. The identity of
the line of degree one has trace zero with all its endomorphisms, but it is no member, since its
tensor square is the identity of a line of degree zero. -/
theorem id_notMem_evenTrace :
    (∀ g : (⟨1⟩ : (HomSystem.discrete k k (ZMod 2)).Cat) ⟶ ⟨1⟩, evenTrace k _ (𝟙 _ ≫ g) = 0) ∧
      𝟙 (⟨1⟩ : (HomSystem.discrete k k (ZMod 2)).Cat) ∉
        (negligibleIdeal (evenTrace k) (evenTrace_comp_comm k)).hom _ _ := by
  constructor
  · intro g
    rw [evenTrace, if_neg (show (1 : ZMod 2) ≠ 0 by decide), LinearMap.zero_apply]
  · intro h
    have h1 := trace_comp_eq_zero _ _
      ((negligibleIdeal (evenTrace k) (evenTrace_comp_comm k)).tensor_mem h
        (𝟙 (⟨1⟩ : (HomSystem.discrete k k (ZMod 2)).Cat))).1 (𝟙 _)
    rw [evenTrace, if_pos (show (⟨1⟩ ⊗ ⟨1⟩ : (HomSystem.discrete k k (ZMod 2)).Cat).as = 0 from
      (by decide : (1 : ZMod 2) + 1 = 0))] at h1
    simp at h1

end TwoObjects

end Published3.NegligibleIdealSanity
