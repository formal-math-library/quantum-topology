import Canon.Published.TensorCat.OrbitCategory.Sanity
import Canon.Published.TensorCat.OrbitCompletion

/-!
# Tests of the functor to the completed orbit category

* The morphisms between the images of two objects are their morphisms in the orbit category, and
  the functor is faithful.
* The images of `X⟦a⟧` and `X` are isomorphic.
* Galois descent: for the one-object category of the field `ℂ` with complex conjugation, the image of
  the object splits, although its endomorphism ring in the category is a field.
-/

noncomputable section

namespace Published.TensorCat.OrbitCategory.Sanity

open CategoryTheory

universe w v u

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] {A : Type w} [AddGroup A] [HasShift C A]
  [∀ a : A, (shiftFunctor C a).Additive]

/-- The morphisms between the images of two objects are their morphisms in the orbit category. -/
theorem bijective_completedFunctor_hom (X Y : C) :
    Function.Bijective
      fun f : (completedFunctor C A).obj X ⟶ (completedFunctor C A).obj Y =>
        (f.f : (functor C A).obj X ⟶ (functor C A).obj Y) := by
  refine ⟨fun f g h => Idempotents.Karoubi.hom_ext _ _ h, fun f => ⟨⟨f, ?_⟩, rfl⟩⟩
  exact (Category.id_comp _).trans (Category.comp_id f)

/-- The functor to the completed orbit category is faithful. -/
theorem faithful_completedFunctor : (completedFunctor C A).Faithful :=
  have := faithful_functor (C := C) (A := A)
  inferInstanceAs (functor C A ⋙ Idempotents.toKaroubi _).Faithful

/-- The images of `X⟦a⟧` and `X` are isomorphic. -/
theorem nonempty_completedFunctor_shift_iso (a : A) (X : C) :
    Nonempty ((completedFunctor C A).obj (X⟦a⟧) ≅ (completedFunctor C A).obj X) :=
  ⟨(Idempotents.toKaroubi _).mapIso (shiftIso X a)⟩

end General

section Complex

local instance : HasShift (SingleObj ℂ) (ZMod 2) := hasShiftMk _ _ conjShift

local instance (a : ZMod 2) : (shiftFunctor (SingleObj ℂ) a).Additive where
  map_add {_ _ f g} := map_add (conjHom a) f g

/-- The projection `(1 + σ) / 2` of the endomorphism ring in the orbit category. -/
def halfSum : pt ⟶ pt := num 0 2⁻¹ + num 1 2⁻¹

theorem halfSum_comp_halfSum : halfSum ≫ halfSum = halfSum := by
  have h (a b : ZMod 2) : num a 2⁻¹ ≫ num b 2⁻¹ = num (b + a) 4⁻¹ := by
    rw [num_comp_num, map_inv₀, map_ofNat]
    norm_num
  have h' (a : ZMod 2) : num a 4⁻¹ + num a 4⁻¹ = num a 2⁻¹ :=
    (map_add (OrbitHom.of (X := SingleObj.star ℂ) (Y := SingleObj.star ℂ) a) _ _).symm.trans
      (congrArg (num a) (show (4⁻¹ : ℂ) + 4⁻¹ = 2⁻¹ by norm_num))
  rw [halfSum, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add, h, h, h, h,
    add_zero, add_zero, zero_add, show (1 : ZMod 2) + 1 = 0 from rfl, ← h' 0, ← h' 1,
    add_comm (num 1 4⁻¹) (num 0 4⁻¹), add_add_add_comm]

/-- The component at the conjugation of an endomorphism in the orbit category. -/
def conjPart (f : pt ⟶ pt) : ℂ :=
  DFunLike.coe (F := OrbitHom (ZMod 2) (SingleObj.star ℂ) (SingleObj.star ℂ)) f 1

theorem conjPart_halfSum : conjPart halfSum = 2⁻¹ :=
  (DirectSum.add_apply (OrbitHom.of (X := SingleObj.star ℂ) (Y := SingleObj.star ℂ) (0 : ZMod 2) _)
    (OrbitHom.of (X := SingleObj.star ℂ) (Y := SingleObj.star ℂ) 1 _) 1).trans
    ((congrArg₂ (fun z w : ℂ => z + w) (of_apply_of_ne _ (by decide)) (of_apply_same 1 _)).trans
      (zero_add _))

theorem conjPart_id : conjPart (𝟙 pt) = 0 :=
  of_apply_of_ne (X := SingleObj.star ℂ) (Y := SingleObj.star ℂ) (a := (0 : ZMod 2)) _ (by decide)

/-- Galois descent: the object of the category of the field `ℂ` with complex conjugation has in the
completed orbit category a direct summand that is neither zero nor the whole object. -/
theorem exists_retract_conj :
    ∃ (Y : Idempotents.Karoubi (OrbitCategory (SingleObj ℂ) (ZMod 2)))
      (i : Y ⟶ (completedFunctor _ _).obj (SingleObj.star ℂ))
      (r : (completedFunctor _ _).obj (SingleObj.star ℂ) ⟶ Y),
      i ≫ r = 𝟙 Y ∧ r ≫ i ≠ 𝟙 _ ∧ r ≫ i ≠ 0 := by
  refine ⟨⟨pt, halfSum, halfSum_comp_halfSum⟩, ⟨halfSum, ?_⟩, ⟨halfSum, ?_⟩, ?_, fun h => ?_,
    fun h => ?_⟩
  · exact (congrArg (halfSum ≫ ·) (Category.comp_id halfSum)).trans halfSum_comp_halfSum
  · exact (Category.id_comp _).trans halfSum_comp_halfSum
  · exact Idempotents.Karoubi.hom_ext _ _ halfSum_comp_halfSum
  · have h' : halfSum ≫ halfSum = 𝟙 pt := congrArg Idempotents.Karoubi.Hom.f h
    rw [halfSum_comp_halfSum] at h'
    exact inv_ne_zero two_ne_zero (conjPart_halfSum.symm.trans ((congrArg conjPart h').trans
      conjPart_id))
  · have h' : halfSum ≫ halfSum = 0 := congrArg Idempotents.Karoubi.Hom.f h
    rw [halfSum_comp_halfSum] at h'
    exact inv_ne_zero two_ne_zero (conjPart_halfSum.symm.trans (congrArg conjPart h'))

end Complex

end Published.TensorCat.OrbitCategory.Sanity

end
