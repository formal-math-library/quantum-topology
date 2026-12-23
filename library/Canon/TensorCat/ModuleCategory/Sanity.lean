/-
Tests for the notions of `Canon.TensorCat.ModuleCategory`.
-/
import Canon.TensorCat.ModuleCategory
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.Lemmas.Semisimple.Projective
import Canon.Lemmas.TensorCat.ActionWitnesses
import Canon.Lemmas.TensorCat.DualNumberOpposite
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.ModuleCategory
import Canon.Lemmas.TensorCat.ModuleCategoryNonExact
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecGDual
import Canon.TensorCat.Witnesses.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# Tests for module categories

* Bilinear actions: the regular action of a linear monoidal category is bilinear, and for the
  regular action bilinearity is Mathlib's `MonoidalPreadditive` with `MonoidalLinear`; a bilinear
  action makes the module product of morphisms linear in each variable and sends zero
  morphisms to zero, and this is the same as additivity and linearity of the functors
  `c ⊙ₗ -` and `- ⊙ₗ m`; the trivial action and the evaluation action of all endofunctors are
  not bilinear.
* Module categories: a multitensor category is a module category over itself, and over any
  category with an exact linear monoidal functor to it; finite-dimensional vector spaces are
  one over graded vector spaces; acting on a fixed object
  preserves monomorphisms and epimorphisms, and for a multitensor acting category this
  exactness is the preservation of short exact sequences; the module product is then exact in
  the second variable too; all vector spaces, which are not locally finite, the modules over
  the dual numbers acting on themselves, whose tensor product is only right exact, their
  opposite, where it is only left exact, and the
  trivial action and the evaluation action of all endofunctors are not module categories.
* Exact module categories: a multitensor category is exact over itself, and vector spaces are
  exact over graded vector spaces; a module category all of whose objects are projective,
  such as a semisimple one, is exact; an exact module category over a category with
  projective unit has only projective objects, and over a category with enough projectives it
  has enough projectives and is finite as soon as it has finitely many simple objects; acting
  by any object of a multitensor category preserves projective objects; the modules over the
  dual numbers are a module category over vector spaces that is not exact.
-/

namespace TensorCat.ModuleCategorySanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂ u

section ActionLinear

variable (k : Type w) [Semiring k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]

/-- Example. The regular action of a linear monoidal category on itself, by its tensor
product, is bilinear. -/
theorem actionLinear_regular [MonoidalPreadditive C] [MonoidalLinear k C] : ActionLinear k C C :=
  inferInstance

/-- The notion of Mathlib given back: the tensor product of a linear monoidal category `C`
acts bilinearly on `C` itself exactly when `C` is `MonoidalPreadditive` and `MonoidalLinear`
over `k`. -/
theorem actionLinear_regular_iff :
    ActionLinear k C C ↔ ∃ _ : MonoidalPreadditive C, MonoidalLinear k C := by
  constructor
  · intro h
    have hp : MonoidalPreadditive C :=
      { whiskerLeft_zero := fun {X Y Z} => ActionLinear.actionHomRight_zero k X Y Z
        zero_whiskerRight := fun {X Y Z} => ActionLinear.zero_actionHomLeft k Y Z X
        whiskerLeft_add := fun {X _ _} f g => h.actionHomRight_add X f g
        add_whiskerRight := fun {X _ _} f g => h.add_actionHomLeft f g X }
    exact ⟨hp, ⟨fun X _ _ r f => h.actionHomRight_smul r X f,
      fun r _ _ f X => h.smul_actionHomLeft r f X⟩⟩
  · rintro ⟨_, _⟩
    infer_instance

/-- Example. The action of the finite-dimensional rational vector spaces on themselves by the
tensor product is bilinear. -/
theorem actionLinear_fgModuleCat_rat : ActionLinear ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) :=
  inferInstance

variable {C M} in
/-- For a bilinear action the module product of two morphisms is linear in the first one. -/
theorem actionHom_bilinear_left [MonoidalLeftAction C M] [ActionLinear k C M] (r : k)
    {c c' : C} (f f' : c ⟶ c') {m m' : M} (g : m ⟶ m') :
    (r • f + f') ⊙ₗₘ g = r • (f ⊙ₗₘ g) + f' ⊙ₗₘ g := by
  rw [ActionLinear.add_actionHom k, ActionLinear.smul_actionHom]

variable {C M} in
/-- For a bilinear action the module product of two morphisms is linear in the second one. -/
theorem actionHom_bilinear_right [MonoidalLeftAction C M] [ActionLinear k C M] (r : k)
    {c c' : C} (f : c ⟶ c') {m m' : M} (g g' : m ⟶ m') :
    f ⊙ₗₘ (r • g + g') = r • (f ⊙ₗₘ g) + f ⊙ₗₘ g' := by
  rw [ActionLinear.actionHom_add k, ActionLinear.actionHom_smul]

variable {C M} in
/-- A bilinear action sends the scalar `r` on an object of the acting category to the scalar
`r` on the module product. -/
theorem smul_id_actionHomLeft [MonoidalLeftAction C M] [ActionLinear k C M] (r : k) (c : C)
    (m : M) : (r • 𝟙 c) ⊵ₗ m = r • 𝟙 (c ⊙ₗ m) := by
  rw [ActionLinear.smul_actionHomLeft, id_actionHomLeft]

variable {C M} in
/-- A bilinear action sends the scalar `r` on an object of the acted category to the scalar
`r` on the module product. -/
theorem actionHomRight_smul_id [MonoidalLeftAction C M] [ActionLinear k C M] (r : k) (c : C)
    (m : M) : c ⊴ₗ (r • 𝟙 m) = r • 𝟙 (c ⊙ₗ m) := by
  rw [ActionLinear.actionHomRight_smul, actionHomRight_id]

variable {C M} in
/-- A bilinear action sends the zero morphisms of the acting category to zero. -/
theorem actionHomLeft_eq_zero [MonoidalLeftAction C M] [ActionLinear k C M] {c c' : C}
    (f : c ⟶ c') (hf : f = 0) (m : M) : f ⊵ₗ m = 0 := by
  rw [hf, ActionLinear.zero_actionHomLeft k]

variable {C M} in
/-- A bilinear action sends the zero morphisms of the acted category to zero. -/
theorem actionHomRight_eq_zero [MonoidalLeftAction C M] [ActionLinear k C M] (c : C)
    {m m' : M} (g : m ⟶ m') (hg : g = 0) : c ⊴ₗ g = 0 := by
  rw [hg, ActionLinear.actionHomRight_zero k]

/-- In Mathlib's terms: an action is bilinear exactly when the functors `c ⊙ₗ -` on `M` and
`- ⊙ₗ m` from `C` to `M` are additive and `k`-linear. -/
theorem actionLinear_iff_functor_linear [MonoidalLeftAction C M] :
    ActionLinear k C M ↔
      (∀ c : C, ∃ _ : (actionLeft M c).Additive, (actionLeft M c).Linear k) ∧
        ∀ m : M, ∃ _ : (actionRight C m).Additive, (actionRight C m).Linear k := by
  constructor
  · intro h
    exact ⟨fun c => ⟨⟨fun {_ _ f g} => h.actionHomRight_add c f g⟩,
        ⟨fun f r => h.actionHomRight_smul r c f⟩⟩,
      fun m => ⟨⟨fun {_ _ f g} => h.add_actionHomLeft f g m⟩,
        ⟨fun f r => h.smul_actionHomLeft r f m⟩⟩⟩
  · rintro ⟨h₁, h₂⟩
    exact
      { add_actionHomLeft := fun f g m => by
          obtain ⟨_, _⟩ := h₂ m
          exact (actionRight C m).map_add
        actionHomRight_add := fun c _ _ f g => by
          obtain ⟨_, _⟩ := h₁ c
          exact (actionLeft M c).map_add
        smul_actionHomLeft := fun r _ _ f m => by
          obtain ⟨_, _⟩ := h₂ m
          exact (actionRight C m).map_smul r f
        actionHomRight_smul := fun r c _ _ f => by
          obtain ⟨_, _⟩ := h₁ c
          exact (actionLeft M c).map_smul r f }

/-- Non-example. The trivial action `c ⊙ₗ m = m`, in which every morphism of `C` acts as an
identity, is not bilinear as soon as `M` has a nonzero object: the zero morphism of `C` acts as
an identity and not as zero. -/
theorem not_actionLinear_trivialAct (m : M) (hm : 𝟙 m ≠ 0) :
    ¬ ActionLinear k C (TrivialAct M) := by
  intro h
  exact hm (ActionLinear.zero_actionHomLeft (M := TrivialAct M) k (𝟙_ C) (𝟙_ C) m)

/-- Non-example. The trivial action of the finite-dimensional rational vector spaces on
themselves is not bilinear. -/
theorem not_actionLinear_trivialAct_rat :
    ¬ ActionLinear ℚ (FGModuleCat.{0} ℚ) (TrivialAct (FGModuleCat.{0} ℚ)) :=
  not_actionLinear_trivialAct ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (𝟙_ (FGModuleCat.{0} ℚ))
    (id_ne_zero_of_bijective_algebraMap (fgModuleCat_isFusion (k := ℚ)).unit_end)

/-- Non-example. The action of all endofunctors of `M` on `M` by evaluation, which is linear
in the acting variable, is not bilinear as soon as `M` has a nonzero object: the constant
endofunctor at that object is not additive. -/
theorem not_actionLinear_endoAct (m : M) (hm : 𝟙 m ≠ 0) : ¬ ActionLinear k (EndoAct M) M := by
  intro h
  exact hm ((EndoAct.actionHomRight_const_zero m).symm.trans
    (ActionLinear.actionHomRight_zero k _ m m))

/-- Non-example. The action of all endofunctors of the finite-dimensional rational vector
spaces by evaluation is not bilinear. -/
theorem not_actionLinear_endoAct_rat :
    ¬ ActionLinear ℚ (EndoAct (FGModuleCat.{0} ℚ)) (FGModuleCat.{0} ℚ) :=
  not_actionLinear_endoAct ℚ (FGModuleCat.{0} ℚ) (𝟙_ (FGModuleCat.{0} ℚ))
    (id_ne_zero_of_bijective_algebraMap (fgModuleCat_isFusion (k := ℚ)).unit_end)

end ActionLinear

section ModuleCategory

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Example. A multitensor category is a module category over itself: tensoring on the right
with a fixed object has both adjoints, hence is exact. -/
theorem isModuleCategory_regular [IsMultitensor k C] : IsModuleCategory k C C := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  exact
    { toIsLocallyFinite := inferInstance
      toActionLinear := actionLinear_self k C
      preservesFiniteLimits_actionRight := fun m => preservesFiniteLimits_tensorRight m
      preservesFiniteColimits_actionRight := fun m => preservesFiniteColimits_tensorRight m }

/-- Example. A multitensor category is an exact module category over itself: the tensor
product of a projective object with any object is projective. -/
theorem isExactModuleCategory_regular [IsMultitensor k C] : IsExactModuleCategory k C C := by
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  exact
    { toIsModuleCategory := isModuleCategory_regular k C
      projective_actionObj := fun P m hP => projective_tensorObj_of_projective P m hP }

/-- Example. The finite-dimensional rational vector spaces form a module category over
themselves. -/
theorem isModuleCategory_fgModuleCat_rat :
    IsModuleCategory ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) :=
  have := fgModuleCat_isMultitensor (k := ℚ)
  isModuleCategory_regular ℚ _

/-- Example. The finite-dimensional rational vector spaces form an exact module category over
themselves. -/
theorem isExactModuleCategory_fgModuleCat_rat :
    IsExactModuleCategory ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) :=
  have := fgModuleCat_isMultitensor (k := ℚ)
  isExactModuleCategory_regular ℚ _

variable {C} {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M]

/-- Exactness in the first variable: in a module category, acting on a fixed object sends
monomorphisms of `C` to monomorphisms. -/
theorem mono_actionHomLeft [h : IsModuleCategory k C M] {c c' : C} (f : c ⟶ c') [Mono f]
    (m : M) : Mono (f ⊵ₗ m) := by
  have := h.preservesFiniteLimits_actionRight m
  exact inferInstanceAs (Mono ((actionRight C m).map f))

/-- Exactness in the first variable: in a module category, acting on a fixed object sends
epimorphisms of `C` to epimorphisms. -/
theorem epi_actionHomLeft [h : IsModuleCategory k C M] {c c' : C} (f : c ⟶ c') [Epi f]
    (m : M) : Epi (f ⊵ₗ m) := by
  have := h.preservesFiniteColimits_actionRight m
  exact inferInstanceAs (Epi ((actionRight C m).map f))

/-- In a module category the morphism spaces of the acted category are finite-dimensional. -/
theorem finite_hom [h : IsModuleCategory k C M] (m m' : M) : Module.Finite k (m ⟶ m') :=
  h.finite_hom m m'

/-- Over a multitensor category the notion is the one of the source: a locally finite
category with a bilinear action such that acting on each fixed object sends short exact
sequences of the acting category to short exact sequences. -/
theorem isModuleCategory_iff_shortExact [IsMultitensor k C] :
    IsModuleCategory k C M ↔ IsLocallyFinite k M ∧ ∃ _ : ActionLinear k C M,
      ∀ (m : M) (S : ShortComplex C), S.ShortExact →
        (ShortComplex.mk (S.f ⊵ₗ m) (S.g ⊵ₗ m)
          (by rw [← comp_actionHomLeft, S.zero, ActionLinear.zero_actionHomLeft k])).ShortExact := by
  obtain ⟨aC, haC⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst haC
  constructor
  · intro h
    refine ⟨h.toIsLocallyFinite, h.toActionLinear, fun m S hS => ?_⟩
    obtain ⟨aM, haM⟩ := h.toIsLocallyFinite.abelian
    subst haM
    have : (actionRight C m).Additive := ⟨fun {_ _ f g} => h.add_actionHomLeft f g m⟩
    have := h.preservesFiniteLimits_actionRight m
    have := h.preservesFiniteColimits_actionRight m
    exact hS.map_of_exact (actionRight C m)
  · rintro ⟨hM, hA, hS⟩
    obtain ⟨aM, haM⟩ := hM.abelian
    subst haM
    have hadd : ∀ m : M, (actionRight C m).Additive :=
      fun m => ⟨fun {_ _ f g} => hA.add_actionHomLeft f g m⟩
    have key : ∀ m : M, PreservesFiniteLimits (actionRight C m) ∧
        PreservesFiniteColimits (actionRight C m) := fun m => by
      have := hadd m
      exact ((Functor.exact_tfae (actionRight C m)).out 0 3).1 (fun S hS' => hS m S hS')
    exact
      { toIsLocallyFinite := hM
        toActionLinear := hA
        preservesFiniteLimits_actionRight := fun m => (key m).1
        preservesFiniteColimits_actionRight := fun m => (key m).2 }

/-- The module product of a module category over a multitensor category is exact in the
second variable as well: acting by a fixed object preserves monomorphisms. -/
theorem mono_actionHomRight [IsMultitensor k C] [IsModuleCategory k C M] (c : C) {m m' : M}
    (g : m ⟶ m') [Mono g] : Mono (c ⊴ₗ g) := by
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  have := preservesFiniteLimits_actionLeft M c
  exact inferInstanceAs (Mono ((actionLeft M c).map g))

/-- The module product of a module category over a multitensor category is exact in the
second variable as well: acting by a fixed object preserves epimorphisms. -/
theorem epi_actionHomRight [IsMultitensor k C] [IsModuleCategory k C M] (c : C) {m m' : M}
    (g : m ⟶ m') [Epi g] : Epi (c ⊴ₗ g) := by
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  have := preservesFiniteColimits_actionLeft M c
  exact inferInstanceAs (Epi ((actionLeft M c).map g))

/-- The module product of a module category over a multitensor category is exact in the
second variable: acting by a fixed object of the acting category preserves finite limits and
finite colimits. -/
theorem preservesFiniteLimits_and_preservesFiniteColimits_actionLeft [IsMultitensor k C]
    [IsModuleCategory k C M] (c : C) :
    PreservesFiniteLimits (actionLeft M c) ∧ PreservesFiniteColimits (actionLeft M c) := by
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  exact ⟨preservesFiniteLimits_actionLeft M c, preservesFiniteColimits_actionLeft M c⟩

/-- In a module category over a multitensor category, acting by any object of the acting
category sends projective objects to projective objects. -/
theorem projective_actionObj_of_projective [IsMultitensor k C] [IsModuleCategory k C M]
    (c : C) (m : M) (hm : Projective m) : Projective (c ⊙ₗ m) := by
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  have := preservesFiniteColimits_actionLeft M (ᘁc)
  exact (actionLeftAdjunction M (ᘁc) c).map_projective m hm

/-- The notion of the source: a module category in which acting by a projective object of
the acting category gives projective objects. -/
theorem isExactModuleCategory_iff :
    IsExactModuleCategory k C M ↔
      IsModuleCategory k C M ∧ ∀ (P : C) (m : M), Projective P → Projective (P ⊙ₗ m) :=
  ⟨fun h => ⟨h.toIsModuleCategory, h.projective_actionObj⟩,
    fun ⟨h₁, h₂⟩ => { toIsModuleCategory := h₁, projective_actionObj := h₂ }⟩

/-- A module category all of whose objects are projective, such as a semisimple one, is
exact. -/
theorem isExactModuleCategory_of_forall_projective [IsModuleCategory k C M]
    (h : ∀ m : M, Projective m) : IsExactModuleCategory k C M :=
  ⟨fun P m _ => h (P ⊙ₗ m)⟩

/-- A semisimple module category is exact: every object of a semisimple abelian category is
projective. -/
theorem isExactModuleCategory_of_isSemisimple [h : IsModuleCategory k C M]
    [hs : IsSemisimple M] : IsExactModuleCategory k C M := by
  obtain ⟨aM, haM⟩ := h.toIsLocallyFinite.abelian
  subst haM
  exact ⟨fun P m _ =>
    CategoryTheory.Semisimple.projective_of_isSemisimple (fun X => hs.isSemisimpleObject X) _⟩

/-- In an exact module category over a category whose unit object is projective, every object
is projective. -/
theorem projective_of_projective_unit [IsExactModuleCategory k C M] (hu : Projective (𝟙_ C))
    (m : M) : Projective m :=
  IsExactModuleCategory.projective_of_projective_unit k C hu m

/-- An exact module category over a category with enough projectives has enough projectives:
if `P` is projective with an epimorphism onto the unit object, then `P ⊙ₗ m` is projective
with an epimorphism onto `𝟙_ C ⊙ₗ m ≅ m`. -/
theorem enoughProjectives_of_isExactModuleCategory [h : IsExactModuleCategory k C M]
    [EnoughProjectives C] : EnoughProjectives M := by
  refine ⟨fun m => ⟨?_⟩⟩
  have := epi_actionHomLeft k (Projective.π (𝟙_ C)) m
  exact
    { p := Projective.over (𝟙_ C) ⊙ₗ m
      projective := h.projective_actionObj _ m inferInstance
      f := Projective.π (𝟙_ C) ⊵ₗ m ≫ (λₗ m).hom }

/-- An exact module category over a category with enough projectives that has only finitely
many simple objects up to isomorphism is a finite abelian category. -/
theorem isFiniteAbelian_of_isExactModuleCategory [h : IsExactModuleCategory k C M]
    [EnoughProjectives C]
    (hM : ∃ (n : ℕ) (S : Fin n → M), (∀ i, Simple (S i)) ∧
      ∀ X : M, Simple X → ∃ i, Nonempty (X ≅ S i)) : IsFiniteAbelian k M :=
  { toIsLocallyFinite := h.toIsLocallyFinite
    enoughProjectives := enoughProjectives_of_isExactModuleCategory k (C := C)
    finite_simples := hM }

/-- Example. An exact linear monoidal functor `F` from `C` to a multitensor category `D` makes
`D` a module category over `C`, with module product `X ⊙ₗ Y = F X ⊗ Y`. -/
theorem exists_isModuleCategory_of_monoidal_functor {D : Type u₂} [Category.{v₂} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [IsMultitensor k D] (F : C ⥤ D)
    [F.Monoidal] [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] :
    ∃ _ : MonoidalLeftAction C D,
      (∀ (X : C) (Y : D), X ⊙ₗ Y = F.obj X ⊗ Y) ∧ IsModuleCategory k C D := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := D)
  let act : MonoidalLeftAction C D :=
    actionOfMonoidalFunctorToEndofunctorMop (F ⋙ curriedActionMop D D)
  refine ⟨act, fun X Y => rfl, ?_⟩
  exact
    { toIsLocallyFinite := inferInstance
      add_actionHomLeft := fun f g m => by
        change F.map (f + g) ▷ m = F.map f ▷ m + F.map g ▷ m
        rw [F.map_add, MonoidalPreadditive.add_whiskerRight]
      actionHomRight_add := fun c _ _ f g => by
        change F.obj c ◁ (f + g) = F.obj c ◁ f + F.obj c ◁ g
        rw [MonoidalPreadditive.whiskerLeft_add]
      smul_actionHomLeft := fun r _ _ f m => by
        change F.map (r • f) ▷ m = r • F.map f ▷ m
        rw [F.map_smul, MonoidalLinear.smul_whiskerRight]
      actionHomRight_smul := fun r c _ _ f => by
        change F.obj c ◁ (r • f) = r • F.obj c ◁ f
        rw [MonoidalLinear.whiskerLeft_smul]
      preservesFiniteLimits_actionRight := fun m => by
        have := preservesFiniteLimits_tensorRight m
        exact (comp_preservesFiniteLimits F (tensorRight m) :
          PreservesFiniteLimits (F ⋙ tensorRight m))
      preservesFiniteColimits_actionRight := fun m => by
        have := preservesFiniteColimits_tensorRight m
        exact (comp_preservesFiniteColimits F (tensorRight m) :
          PreservesFiniteColimits (F ⋙ tensorRight m)) }

/-- A bilinear action sends a zero object of the acting category to zero objects. -/
theorem isZero_actionObj [ActionLinear k C M] {c : C} (hc : IsZero c) (m : M) :
    IsZero (c ⊙ₗ m) := by
  rw [IsZero.iff_id_eq_zero, ← id_actionHomLeft, hc.eq_of_src (𝟙 c) 0,
    ActionLinear.zero_actionHomLeft k]

end ModuleCategory

section NonExamples

/-- Non-example. All vector spaces over a field, acted on by themselves through the tensor
product, do not form a module category: they are not locally finite. -/
theorem not_isModuleCategory_moduleCat (k : Type u) [Field k] :
    ¬ IsModuleCategory k (ModuleCat.{u} k) (ModuleCat.{u} k) :=
  fun h => moduleCat_not_isLocallyFinite k h.toIsLocallyFinite

/-- Non-example. All rational vector spaces do not form a module category over themselves. -/
theorem not_isModuleCategory_moduleCat_rat :
    ¬ IsModuleCategory ℚ (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) :=
  not_isModuleCategory_moduleCat ℚ

/-- Non-example. All rational vector spaces do not form an exact module category over
themselves, although the tensor product of any two of them is projective. -/
theorem not_isExactModuleCategory_moduleCat_rat :
    ¬ IsExactModuleCategory ℚ (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) :=
  fun h => not_isModuleCategory_moduleCat ℚ h.toIsModuleCategory

/-- Non-example. For no action of the finite-dimensional rational vector spaces on all
rational vector spaces is the latter category a module category. -/
theorem not_isModuleCategory_fgModuleCat_moduleCat_rat
    [MonoidalLeftAction (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)] :
    ¬ IsModuleCategory ℚ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) :=
  fun h => moduleCat_not_isLocallyFinite ℚ h.toIsLocallyFinite

/-- Non-example. The finitely generated modules over the rational dual numbers, acting on
themselves by the tensor product, do not form a module category: the tensor product is right
exact, but not exact, in the first variable. -/
theorem not_isModuleCategory_dualNumber_rat :
    ¬ IsModuleCategory ℚ (FGModuleCat.{0} (DualNumber ℚ)) (FGModuleCat.{0} (DualNumber ℚ)) :=
  not_isModuleCategory_dualNumber ℚ

section Opposite

attribute [local instance] opLinear

/-- Non-example. The opposite of the finitely generated modules over the rational dual numbers,
acting on itself by the tensor product, does not form a module category: the action is left
exact, but not right exact, in the first variable. -/
theorem not_isModuleCategory_dualNumber_op_rat :
    ¬ IsModuleCategory ℚ (FGModuleCat.{0} (DualNumber ℚ))ᵒᵖ
      (FGModuleCat.{0} (DualNumber ℚ))ᵒᵖ := fun h => by
  have := mono_epsIncl ℚ
  have := h.preservesFiniteColimits_actionRight (Opposite.op (epsObj ℚ))
  exact not_epi_epsIncl_op_whiskerRight ℚ
    (inferInstance : Epi ((actionRight (FGModuleCat.{0} (DualNumber ℚ))ᵒᵖ
      (Opposite.op (epsObj ℚ)) (D := (FGModuleCat.{0} (DualNumber ℚ))ᵒᵖ)).map (epsIncl ℚ).op))

end Opposite

/-- Non-example. The finite-dimensional rational vector spaces with the trivial action of
themselves do not form a module category: the action is not bilinear. -/
theorem not_isModuleCategory_trivialAct_rat :
    ¬ IsModuleCategory ℚ (FGModuleCat.{0} ℚ) (TrivialAct (FGModuleCat.{0} ℚ)) :=
  fun h => not_actionLinear_trivialAct_rat h.toActionLinear

/-- Non-example. The finite-dimensional rational vector spaces, acted on by all their
endofunctors through evaluation, do not form a module category: the action is exact and linear
in the acting variable, but not bilinear. -/
theorem not_isModuleCategory_endoAct_rat :
    ¬ IsModuleCategory ℚ (EndoAct (FGModuleCat.{0} ℚ)) (FGModuleCat.{0} ℚ) :=
  fun h => not_actionLinear_endoAct_rat h.toActionLinear

/-- Non-example. The finitely generated modules over the rational dual numbers do not form an
exact module category over themselves. -/
theorem not_isExactModuleCategory_dualNumber_rat :
    ¬ IsExactModuleCategory ℚ (FGModuleCat.{0} (DualNumber ℚ))
      (FGModuleCat.{0} (DualNumber ℚ)) :=
  not_isExactModuleCategory_dualNumber ℚ

/-- The finitely generated modules over the rational dual numbers carry an action of the
finite-dimensional rational vector spaces for which they are a module category, but not an
exact one. -/
theorem exists_isModuleCategory_not_isExactModuleCategory :
    ∃ _ : MonoidalLeftAction (FGModuleCat.{0} ℚ) (FGModuleCat.{0} (DualNumber ℚ)),
      IsModuleCategory ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} (DualNumber ℚ)) ∧
        ¬ IsExactModuleCategory ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} (DualNumber ℚ)) :=
  ⟨vecAction ℚ, isModuleCategory_vecAction ℚ, not_isExactModuleCategory_vecAction ℚ⟩

/-- Example. For a finite group `G`, the finite-dimensional vector spaces carry an action of
the `G`-graded vector spaces for which they are an exact module category. -/
theorem exists_isExactModuleCategory_vecG (k : Type u) [Field k] (G : Type u) [Group G]
    [Finite G] :
    ∃ _ : MonoidalLeftAction (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
        (FGModuleCat.{u} k),
      IsExactModuleCategory k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
        (FGModuleCat.{u} k) :=
  ⟨VecG.forgetAction k G, VecG.isExactModuleCategory_forgetAction k G⟩

/-- In an exact module category over the finite-dimensional vector spaces every object is
projective: the unit object of the acting category is. -/
theorem projective_of_isExactModuleCategory_fgModuleCat (k : Type u) [Field k] {M : Type u₂}
    [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction (FGModuleCat.{u} k) M]
    [IsExactModuleCategory k (FGModuleCat.{u} k) M] (m : M) : Projective m :=
  IsExactModuleCategory.projective_of_projective_unit k _ (projective_unit_fgModuleCat k) m

/-- A module category over the finite-dimensional vector spaces is exact exactly when all its
objects are projective. -/
theorem isExactModuleCategory_fgModuleCat_iff (k : Type u) [Field k] {M : Type u₂}
    [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction (FGModuleCat.{u} k) M]
    [IsModuleCategory k (FGModuleCat.{u} k) M] :
    IsExactModuleCategory k (FGModuleCat.{u} k) M ↔ ∀ m : M, Projective m :=
  ⟨fun _ m => projective_of_isExactModuleCategory_fgModuleCat k m,
    fun h => isExactModuleCategory_of_forall_projective k h⟩

end NonExamples

end TensorCat.ModuleCategorySanity
