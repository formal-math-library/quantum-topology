import Canon.Published.TensorCat.OrbitCategory.Sanity
import Canon.Published.TensorCat.OrbitParity

/-!
# Tests of the odd morphisms of an orbit category

* A morphism is odd exactly when it is given by a morphism `X ⟶ Y⟦1⟧` of `C`; the isomorphism from
  `X⟦1⟧` to `X` is odd.
* Every morphism is in exactly one way the sum of a morphism of `C` and an odd morphism.
* The composite of two odd morphisms is a morphism of `C`, and the composite of an odd morphism and
  a morphism of `C` is odd. An identity is odd only for a zero object.
* For the field `ℂ` with complex conjugation, the conjugation `σ` is odd, and the numbers `i` and
  `i + σ` are not.
-/

noncomputable section

namespace Published.TensorCat.OrbitHom.ParitySanity

open CategoryTheory DirectSum OrbitCategory OrbitCategory.Sanity

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C (ZMod 2)]

/-- The odd morphisms are those given by a morphism `X ⟶ Y⟦1⟧` of `C`. -/
theorem isOdd_iff_exists {X Y : C} (f : OrbitHom (ZMod 2) X Y) :
    IsOdd f ↔ ∃ g : X ⟶ Y⟦(1 : ZMod 2)⟧, f = of 1 g := by
  refine ⟨fun h => ⟨f 1, DFinsupp.ext fun a => ?_⟩, ?_⟩
  · rcases (by decide +revert : a = 0 ∨ a = 1) with rfl | rfl
    · exact h.trans (of_apply_of_ne (f 1) (by decide)).symm
    · exact (of_apply_same 1 (f 1)).symm
  · rintro ⟨g, rfl⟩
    exact of_apply_of_ne g (by decide)

/-- A morphism of `C` as a morphism of the orbit category: the value of the canonical functor. -/
abbrev inc {X Y : C} (f : X ⟶ Y) : OrbitHom (ZMod 2) X Y :=
  of 0 (ShiftedHom.mk₀ 0 rfl f)

/-- A morphism of `C` is odd in the orbit category only when it is zero. -/
theorem isOdd_inc_iff {X Y : C} (f : X ⟶ Y) : IsOdd (inc f) ↔ f = 0 := by
  rw [IsOdd, of_apply_same]
  refine ⟨fun h => (ShiftedHom.homEquiv (0 : ZMod 2) rfl).injective (h.trans ?_), ?_⟩
  · exact (ShiftedHom.mk₀_zero _ _ (0 : ZMod 2) rfl).symm
  · rintro rfl
    exact ShiftedHom.mk₀_zero _ _ (0 : ZMod 2) rfl

/-- Every morphism of the orbit category is in exactly one way the sum of a morphism of `C` and an
odd morphism. -/
theorem existsUnique_add {X Y : C} (F : OrbitHom (ZMod 2) X Y) :
    ∃! p : (X ⟶ Y) × OrbitHom (ZMod 2) X Y, IsOdd p.2 ∧ F = inc p.1 + p.2 := by
  obtain ⟨q, hq, hu⟩ := existsUnique_pair F
  refine ⟨(q.1, of 1 q.2), ⟨(isOdd_iff_exists _).2 ⟨q.2, rfl⟩, hq⟩, ?_⟩
  rintro ⟨f, G⟩ ⟨hG, hF⟩
  obtain ⟨g, rfl⟩ := (isOdd_iff_exists G).1 hG
  rw [← hu (f, g) hF]

variable [∀ a : ZMod 2, (shiftFunctor C a).Additive]

/-- An identity is odd only for a zero object. -/
theorem isOdd_id_iff (X : C) :
    IsOdd (X := X) (Y := X) (𝟙 ((functor C (ZMod 2)).obj X)) ↔ 𝟙 X = 0 :=
  isOdd_inc_iff (𝟙 X)

/-- The composite of two odd morphisms is a morphism of `C`. -/
theorem exists_comp_eq_inc {X Y Z : C} {f : OrbitHom (ZMod 2) X Y} {g : OrbitHom (ZMod 2) Y Z}
    (hf : IsOdd f) (hg : IsOdd g) : ∃ h : X ⟶ Z, comp f g = inc h := by
  obtain ⟨f, rfl⟩ := (isOdd_iff_exists f).1 hf
  obtain ⟨g, rfl⟩ := (isOdd_iff_exists g).1 hg
  let e := ShiftedHom.homEquiv (X := X) (Y := Z) (0 : ZMod 2) rfl
  refine ⟨e.symm (ShiftedHom.comp f g (by decide)), ?_⟩
  rw [comp_of_of f g (c := 0) (by decide)]
  exact congrArg (of 0) (e.apply_symm_apply _).symm

/-- The composite of an odd morphism and a morphism of `C` is odd. -/
theorem isOdd_comp_inc {X Y Z : C} {f : OrbitHom (ZMod 2) X Y} (hf : IsOdd f) (g : Y ⟶ Z) :
    IsOdd (comp f (inc g)) := by
  obtain ⟨f, rfl⟩ := (isOdd_iff_exists f).1 hf
  exact (isOdd_iff_exists _).2 ⟨_, comp_of_of f _ (zero_add 1)⟩

/-- The object `X⟦1⟧` is isomorphic to `X` by an odd isomorphism. -/
theorem exists_isOdd_iso (X : C) :
    ∃ e : (functor C (ZMod 2)).obj (X⟦(1 : ZMod 2)⟧) ≅ (functor C (ZMod 2)).obj X,
      IsOdd (X := X⟦(1 : ZMod 2)⟧) (Y := X) e.hom :=
  ⟨shiftIso X 1, (isOdd_iff_exists _).2 ⟨_, rfl⟩⟩

section Complex

/-- The action of the group with two elements on the field `ℂ` by complex conjugation. -/
local instance : HasShift (SingleObj ℂ) (ZMod 2) := hasShiftMk _ _ conjShift

/-- In the orbit category of the field `ℂ` with complex conjugation, the conjugation `σ` is odd. -/
theorem isOdd_conj : IsOdd (X := SingleObj.star ℂ) (Y := SingleObj.star ℂ) (num 1 1) :=
  (isOdd_iff_exists _).2 ⟨_, rfl⟩

/-- In the orbit category of the field `ℂ` with complex conjugation, neither `i` nor `i + σ` is
odd. -/
theorem not_isOdd_I :
    ¬ IsOdd (X := SingleObj.star ℂ) (Y := SingleObj.star ℂ) (num 0 Complex.I) ∧
      ¬ IsOdd (X := SingleObj.star ℂ) (Y := SingleObj.star ℂ) (num 0 Complex.I + num 1 1) := by
  have h0 : of (X := SingleObj.star ℂ) (Y := SingleObj.star ℂ) (0 : ZMod 2) Complex.I 0 =
    Complex.I := of_apply_same 0 _
  have h1 : of (X := SingleObj.star ℂ) (Y := SingleObj.star ℂ) (1 : ZMod 2) (1 : ℂ) 0 = 0 :=
    of_apply_of_ne _ (by decide)
  refine ⟨fun h => Complex.I_ne_zero (h0.symm.trans h), fun h => Complex.I_ne_zero ?_⟩
  have h2 := (DirectSum.add_apply (of (X := SingleObj.star ℂ) (Y := SingleObj.star ℂ) 0 Complex.I)
    (of (X := SingleObj.star ℂ) (Y := SingleObj.star ℂ) 1 (1 : ℂ)) (0 : ZMod 2)).symm.trans h
  exact (add_zero _).symm.trans ((congrArg₂ (fun a b : ℂ => a + b) h0 h1).symm.trans h2)

end Complex

end Published.TensorCat.OrbitHom.ParitySanity

end
