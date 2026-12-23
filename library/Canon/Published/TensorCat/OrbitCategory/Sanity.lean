import Canon.Published.TensorCat.OrbitCategory
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.Single
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# Tests of the orbit category

* The canonical functor is faithful.  The isomorphisms of `X⟦a⟧` and `X` are natural, and together
  with the functor they give all morphisms.  Functors that do not change under the shifts factor
  through the orbit category.
* The complex with the rational numbers in degree `0` is isomorphic to its shift in the orbit
  category, but not before.
* For the group with two elements, a morphism is a pair of morphisms `X ⟶ Y` and `X ⟶ Y⟦1⟧`.
* For the one-object category of the field `ℂ` with complex conjugation, the endomorphisms are the
  twisted group ring: conjugation becomes an endomorphism `σ` with `σ² = 1` that anticommutes with
  `i`.
-/

noncomputable section

namespace Published.TensorCat.OrbitCategory.Sanity

open CategoryTheory DirectSum

universe w v u

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] {A : Type w} [AddGroup A] [HasShift C A]

theorem of_apply_same {X Y : C} (a : A) (f : ShiftedHom X Y a) : OrbitHom.of a f a = f := by
  classical
  exact DirectSum.of_eq_same a f

theorem of_apply_of_ne {X Y : C} {a b : A} (f : ShiftedHom X Y a) (h : b ≠ a) :
    OrbitHom.of a f b = 0 := by
  classical
  exact DirectSum.of_eq_of_ne a b f h

variable [∀ a : A, (shiftFunctor C a).Additive]

/-- The canonical functor is faithful. -/
theorem faithful_functor : (functor C A).Faithful where
  map_injective {X Y} f g h := by
    have h' := congrArg (fun F : OrbitHom A X Y => F 0) h
    exact (ShiftedHom.homEquiv 0 rfl).injective
      ((of_apply_same 0 _).symm.trans (h'.trans (of_apply_same 0 _)))

/-- The canonical functor is additive. -/
theorem additive_functor : (functor C A).Additive where
  map_add {_ _ f g} :=
    (congrArg (OrbitHom.of 0) (ShiftedHom.mk₀_add (0 : A) rfl f g)).trans
      (map_add (OrbitHom.of (0 : A)) _ _)

/-- The isomorphism of an object with its shift is natural. -/
theorem shiftIso_naturality {X Y : C} (f : X ⟶ Y) (a : A) :
    (functor C A).map ((shiftFunctor C a).map f) ≫ (shiftIso Y a).hom =
      (shiftIso X a).hom ≫ (functor C A).map f := by
  refine (OrbitHom.comp_of_of (Z := Y) _ _ (add_zero a)).trans
    ((OrbitHom.comp_of_of (Z := Y) _ _ (zero_add a)).trans (congrArg (OrbitHom.of a) ?_)).symm
  exact (ShiftedHom.comp_mk₀ _ _ rfl f).trans
    ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (ShiftedHom.mk₀_comp _ rfl _ _).symm))

/-- A morphism of degree `a` is a morphism to the shift by `a`, followed by the isomorphism of the
shift with the object. -/
theorem map_shiftIso {X Y : C} (a : A) (f : X ⟶ Y⟦a⟧) :
    (functor C A).map f ≫ (shiftIso Y a).hom = OrbitHom.of (Y := Y) a f :=
  (OrbitHom.comp_of_of (Z := Y) _ _ (add_zero a)).trans <| congrArg (OrbitHom.of a) <|
    (ShiftedHom.mk₀_comp _ rfl _ _).trans (Category.comp_id f)

section Lift

omit [∀ a : A, (shiftFunctor C a).Additive]

variable {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]
  (e : ∀ a : A, shiftFunctor C a ⋙ F ≅ F)

open scoped Classical in
/-- The image of a morphism of the orbit category under the functor that `F` induces. -/
private def liftHom (X Y : C) : OrbitHom A X Y →+ (F.obj X ⟶ F.obj Y) :=
  DirectSum.toAddMonoid fun a => AddMonoidHom.mk'
    (fun f : ShiftedHom X Y a => F.map f ≫ (e a).hom.app Y) fun f g => by simp

private theorem liftHom_of {X Y : C} (a : A) (f : ShiftedHom X Y a) :
    liftHom F e X Y (OrbitHom.of a f) = F.map f ≫ (e a).hom.app Y := by
  classical
  exact DirectSum.toAddMonoid_of _ _ _

private theorem liftHom_comp [∀ a : A, (shiftFunctor C a).Additive]
    (h' : ∀ a b X, (e (a + b)).hom.app X =
      F.map ((shiftFunctorAdd C a b).hom.app X) ≫ (e b).hom.app (X⟦a⟧) ≫ (e a).hom.app X)
    {X Y Z : C} (f : OrbitHom A X Y) (g : OrbitHom A Y Z) :
    liftHom F e X Z (OrbitHom.comp f g) = liftHom F e X Y f ≫ liftHom F e Y Z g := by
  classical
  induction f using DirectSum.induction_on with
  | zero => simp
  | add f f' hf hf' =>
    rw [map_add, AddMonoidHom.add_apply, map_add, hf, hf', map_add, Preadditive.add_comp]
  | of a f =>
    induction g using DirectSum.induction_on with
    | zero => simp
    | add g g' hg hg' => rw [map_add, map_add, hg, hg', map_add, Preadditive.comp_add]
    | of b g =>
      refine (congrArg (liftHom F e X Z) (OrbitHom.comp_of_of f g rfl)).trans ?_
      refine (liftHom_of F e _ _).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·)
        (liftHom_of F e a f) (liftHom_of F e b g)).symm)
      have hg := (e a).hom.naturality_assoc g ((e b).hom.app Z)
      have := F.congr_map ((shiftFunctorAdd C b a).inv_hom_id_app Z)
      rw [F.map_comp, F.map_id] at this
      simp [ShiftedHom.comp, h', shiftFunctorAdd', ← hg, reassoc_of% this]

/-- An additive functor that does not change under the shifts factors through the orbit category. -/
theorem exists_lift [∀ a : A, (shiftFunctor C a).Additive]
    (h : ∀ X, (e 0).hom.app X = F.map ((shiftFunctorZero C A).hom.app X))
    (h' : ∀ a b X, (e (a + b)).hom.app X =
      F.map ((shiftFunctorAdd C a b).hom.app X) ≫ (e b).hom.app (X⟦a⟧) ≫ (e a).hom.app X) :
    ∃ (G : OrbitCategory C A ⥤ D) (i : functor C A ⋙ G ≅ F), ∀ X a,
      G.map (shiftIso X a).hom = i.hom.app (X⟦a⟧) ≫ (e a).hom.app X ≫ i.inv.app X := by
  have h0 {X Y : C} (f : X ⟶ Y) : liftHom F e X Y (OrbitHom.of 0 (.mk₀ 0 rfl f)) = F.map f := by
    rw [liftHom_of, h, ← F.map_comp]
    simp [ShiftedHom.mk₀, shiftFunctorZero']
  let G : OrbitCategory C A ⥤ D :=
    { obj := F.obj
      map {X Y} f := liftHom F e X Y f
      map_id (X : C) := (h0 (𝟙 X)).trans (F.map_id X)
      map_comp := liftHom_comp F e h' }
  refine ⟨G, NatIso.ofComponents (fun X => Iso.refl _) fun f => ?_, fun X a => ?_⟩
  · exact (Category.comp_id _).trans ((h0 f).trans (Category.id_comp _).symm)
  · refine (liftHom_of F e (Y := X) a (𝟙 (X⟦a⟧))).trans ?_
    rw [F.map_id, Category.id_comp]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end Lift

end General

section Shift

/-- The complex with the rational numbers in degree `0`. -/
private abbrev rat : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℚ ℚ)

/-- The complex with the rational numbers in degree `0` is not isomorphic to its shift. -/
theorem isEmpty_rat : IsEmpty (rat⟦(1 : ℤ)⟧ ≅ rat) where
  false i := by
    have h : Limits.IsZero ((rat⟦(1 : ℤ)⟧).X 0) :=
      (HomologicalComplex.isZero_single_obj_X _ _ _ 1 one_ne_zero).of_iso
        (rat.shiftFunctorObjXIso 1 0 1 rfl)
    have h' := (h.of_iso ((HomologicalComplex.eval _ _ 0).mapIso i.symm)).of_iso
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)).symm
    exact one_ne_zero (α := ℚ) (ModuleCat.subsingleton_of_isZero h' |>.elim _ _)

/-- It is isomorphic to its shift in the orbit category. -/
theorem nonempty_rat : Nonempty ((functor _ ℤ).obj (rat⟦(1 : ℤ)⟧) ≅ (functor _ ℤ).obj rat) :=
  ⟨shiftIso rat 1⟩

end Shift

section Pairs

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C (ZMod 2)]

/-- For the group with two elements, a morphism of the orbit category is a pair of morphisms
`X ⟶ Y` and `X ⟶ Y⟦1⟧` of `C`. -/
theorem existsUnique_pair {X Y : C} (F : OrbitHom (ZMod 2) X Y) :
    ∃! p : (X ⟶ Y) × (X ⟶ Y⟦(1 : ZMod 2)⟧),
      F = OrbitHom.of 0 (ShiftedHom.mk₀ 0 rfl p.1) + OrbitHom.of 1 p.2 := by
  have key (u : ShiftedHom X Y (0 : ZMod 2)) (v : ShiftedHom X Y (1 : ZMod 2)) :
      (OrbitHom.of 0 u + OrbitHom.of 1 v) 0 = u ∧ (OrbitHom.of 0 u + OrbitHom.of 1 v) 1 = v := by
    constructor
    · rw [DirectSum.add_apply, of_apply_same, of_apply_of_ne v (by decide), add_zero]
    · rw [DirectSum.add_apply, of_apply_same, of_apply_of_ne u (by decide), zero_add]
  let e := ShiftedHom.homEquiv (X := X) (Y := Y) (0 : ZMod 2) rfl
  refine ⟨(e.symm (F 0), F 1), ?_, fun p hp => ?_⟩
  · refine DFinsupp.ext fun a => ?_
    obtain ⟨h0, h1⟩ := key (e (e.symm (F 0))) (F 1)
    rcases (by decide +revert : a = 0 ∨ a = 1) with rfl | rfl
    · exact (e.apply_symm_apply _).symm.trans h0.symm
    · exact h1.symm
  · obtain ⟨h0, h1⟩ := key (e p.1) p.2
    have hp' : F = OrbitHom.of 0 (e p.1) + OrbitHom.of 1 p.2 := hp
    rw [hp', h0, h1, e.symm_apply_apply]

end Pairs

section Complex

/-- The element `0` of the group with two elements acts on `ℂ` by the identity, and the element `1`
by complex conjugation. -/
def conjHom (a : ZMod 2) : ℂ →+* ℂ :=
  if a = 0 then RingHom.id ℂ else starRingEnd ℂ

theorem conjHom_add (a b : ZMod 2) (z : ℂ) : conjHom (a + b) z = conjHom b (conjHom a z) := by
  have h : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a + b = 0 := by decide
  by_cases ha : a = 0
  · simp [conjHom, ha]
  · by_cases hb : b = 0
    · simp [conjHom, hb]
    · simp [conjHom, ha, hb, h a b ha hb]

theorem eqToHom_eq_one {X Y : SingleObj ℂ} (h : X = Y) : eqToHom h = (1 : ℂ) := by
  subst h
  rfl

/-- The category with one object and endomorphism ring `ℂ`, on which the group with two elements
acts by complex conjugation. -/
def conjShift : ShiftMkCore (SingleObj ℂ) (ZMod 2) where
  F a := SingleObj.mapHom ℂ ℂ (conjHom a)
  zero := Iso.refl _
  add a b := NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
    ((one_mul _).trans (conjHom_add a b f)).trans (mul_one _).symm
  assoc_hom_app a b c X := by
    rw [eqToHom_eq_one]
    change conjHom c 1 * 1 = 1 * 1 * (1 : ℂ)
    simp
  zero_add_hom_app a X := by
    rw [eqToHom_eq_one]
    change 1 = conjHom a 1 * (1 : ℂ)
    simp
  add_zero_hom_app a X := by
    rw [eqToHom_eq_one]
    change 1 = 1 * (1 : ℂ)
    simp

local instance : HasShift (SingleObj ℂ) (ZMod 2) := hasShiftMk _ _ conjShift

local instance (a : ZMod 2) : (shiftFunctor (SingleObj ℂ) a).Additive where
  map_add {_ _ f g} := map_add (conjHom a) f g

/-- The object of the orbit category. -/
abbrev pt : OrbitCategory (SingleObj ℂ) (ZMod 2) := (functor _ _).obj (SingleObj.star ℂ)

/-- A complex number as an endomorphism in degree `a` of the orbit category. -/
def num (a : ZMod 2) (z : ℂ) : pt ⟶ pt :=
  OrbitHom.of (X := SingleObj.star ℂ) (Y := SingleObj.star ℂ) a z

theorem shiftedHom_comp_eq (a b : ZMod 2) (z w : ℂ) :
    ShiftedHom.comp (X := SingleObj.star ℂ) (Y := SingleObj.star ℂ) (Z := SingleObj.star ℂ)
      (a := a) (b := b) z w rfl = (conjHom a w * z : ℂ) := by
  rw [ShiftedHom.comp, shiftFunctorAdd'_eq_shiftFunctorAdd]
  change 1 * conjHom a w * z = conjHom a w * z
  rw [one_mul]

theorem num_comp_num (a b : ZMod 2) (z w : ℂ) :
    num a z ≫ num b w = num (b + a) (conjHom a w * z) :=
  (OrbitHom.comp_of_of _ _ rfl).trans (congrArg (num (b + a)) (shiftedHom_comp_eq a b z w))

theorem shiftedHom_mk₀_eq :
    ShiftedHom.mk₀ (0 : ZMod 2) rfl (𝟙 (SingleObj.star ℂ)) = (1 : ℂ) := by
  simp [ShiftedHom.mk₀, shiftFunctorZero']
  rfl

theorem num_zero_one : num 0 1 = 𝟙 pt :=
  (congrArg (num 0) shiftedHom_mk₀_eq).symm

theorem num_neg (a : ZMod 2) (z : ℂ) : num a (-z) = -num a z :=
  map_neg (OrbitHom.of (X := SingleObj.star ℂ) (Y := SingleObj.star ℂ) a) z

/-- The number `i` and the complex conjugation `σ` are endomorphisms in the orbit category with
`i² = -1`, `σ² = 1` and `σ i = - i σ`, and `i σ` is not zero. -/
theorem conj_relations :
    num 0 Complex.I ≫ num 0 Complex.I = -𝟙 pt ∧ num 1 1 ≫ num 1 1 = 𝟙 pt ∧
      num 1 1 ≫ num 0 Complex.I = -(num 0 Complex.I ≫ num 1 1) ∧
      num 0 Complex.I ≫ num 1 1 ≠ 0 := by
  have h0 (z : ℂ) : conjHom 0 z = z := by simp [conjHom]
  have h1 (z : ℂ) : conjHom 1 z = starRingEnd ℂ z := by simp [conjHom]
  have h2 : (1 : ZMod 2) + 1 = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [num_comp_num, h0, Complex.I_mul_I, num_neg, add_zero, num_zero_one]
  · rw [num_comp_num, h1, map_one, mul_one, h2, num_zero_one]
  · rw [num_comp_num, num_comp_num, h0, h1, Complex.conj_I, mul_one, one_mul, num_neg, zero_add,
      add_zero]
  · rw [num_comp_num, h0, one_mul, add_zero]
    intro h
    exact Complex.I_ne_zero ((of_apply_same (X := SingleObj.star ℂ) (Y := SingleObj.star ℂ)
      (1 : ZMod 2) Complex.I).symm.trans
        (congrArg (fun F : OrbitHom (ZMod 2) (SingleObj.star ℂ) (SingleObj.star ℂ) => F 1) h))

end Complex

end Published.TensorCat.OrbitCategory.Sanity

end
