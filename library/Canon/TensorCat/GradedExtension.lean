/-
Extensions of a fusion category by a group, with the identification of the trivial component.
-/
import Canon.Lemmas.TensorCat.GradedFamily
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.Functor
import Canon.TensorCat.Graded
import Canon.TensorCat.TC.Cells
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# Graded extensions

An extension of a fusion category `C` by a group `G` is a fusion category `D` with a faithful
`G`-grading and a tensor equivalence `ι` of `C` with the trivial component.

* `TensorCat.GradedExtension C G`: the extensions.
* `TensorCat.GradedExtension.IsEquivalent E E'`: a tensor equivalence of the categories that
  preserves the degrees and is compatible with the identifications with `C`.
* `TensorCat.GradedExtension.toBimod E`: the category `D` as a bimodule category over `C`, `C`
  acting by `ι c ⊗ x` and `x ⊗ ι c`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

variable {k : Type w} [Field k]

/-- A **`G`-extension** of a fusion category `C`: a fusion category `D` with a faithful grading by
`G` (`D` is the direct sum of components `D_g`, all nonzero, and `D_g ⊗ D_h` lies in `D_{gh}`),
together with a tensor equivalence `ι` of `C` with the component of the neutral element.

Convention: the notion is that of fusion categories, so `C` is typed as a finite tensor category but has no extension unless it is semisimple; `G` is any group; the equivalence is part of the data, unlike in `TensorCat.IsFaithfulExtension`.

See more: egno-tensor-categories p.282
See more: egno-tensor-categories p.328 -/
structure GradedExtension (C : FinTensorCat.{w, w, w + 1} k) (G : Type t) [Group G] where
  /-- The extended category. -/
  total : FinTensorCat.{w, w, w + 1} k
  /-- It is a fusion category. -/
  isFusion : IsFusion k total.carrier
  /-- The grading. -/
  grading : Grading G total.carrier
  /-- Every component is nonzero. -/
  isFaithful : grading.IsFaithful
  /-- The identification of `C` with the trivial component. -/
  ι : C.carrier ⥤ (grading.component 1).FullSubcategory
  /-- Its monoidal structure. -/
  [ιMonoidal : ι.Monoidal]
  /-- It is a tensor functor. -/
  ι_isTensorFunctor : IsTensorFunctor k ι
  /-- It is an equivalence. -/
  ι_isEquivalence : ι.IsEquivalence

namespace GradedExtension

variable {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]

/-- The identification with the trivial component is monoidal. -/
instance instιMonoidal (E : GradedExtension C G) : E.ι.Monoidal :=
  E.ιMonoidal

/-- The identification of `C` with the trivial component, as a functor into the extension. -/
abbrev incl (E : GradedExtension C G) : C.carrier ⥤ E.total.carrier :=
  E.ι ⋙ (E.grading.component 1).ι

/-- An extension is a `G`-extension in the sense of `TensorCat.IsFaithfulExtension`. -/
theorem isTensorEquivalent (E : GradedExtension C G) :
    IsTensorEquivalent k C.carrier (E.grading.component 1).FullSubcategory :=
  ⟨E.ι, E.ιMonoidal, E.ι_isTensorFunctor, E.ι_isEquivalence⟩

/-- Two extensions of `C` are **equivalent** when some tensor equivalence `F` of the categories
carries the component of each degree into the component of the same degree and satisfies
`F ∘ ι ≅ ι'` as tensor functors.

See more: egno-tensor-categories p.282 -/
def IsEquivalent (E E' : GradedExtension C G) : Prop :=
  ∃ (F : E.total.carrier ⥤ E'.total.carrier) (_ : F.Monoidal),
    IsTensorFunctor k F ∧ F.IsEquivalence ∧
      (∀ (g : G) (X : E.total.carrier), E.grading.component g X →
        E'.grading.component g (F.obj X)) ∧
      ∃ α : E.incl ⋙ F ≅ E'.incl, NatTrans.IsMonoidal α.hom

section MonoidalFunctor

variable {A B : Type*} [Category A] [MonoidalCategory A] [Category B] [MonoidalCategory B]
  (F : A ⥤ B) [F.Monoidal]

omit [MonoidalCategory A] [F.Monoidal] in
theorem middle_naturality {c c' d d' : A} {x x' : B} (f : c ⟶ c') (g : x ⟶ x') (h : d ⟶ d') :
    ((F.map f ▷ x ≫ F.obj c' ◁ g) ▷ F.obj d ≫ (F.obj c' ⊗ x') ◁ F.map h) ≫
        (α_ (F.obj c') x' (F.obj d')).hom =
      (α_ (F.obj c) x (F.obj d)).hom ≫ F.map f ▷ (x ⊗ F.obj d) ≫
        F.obj c' ◁ (g ▷ F.obj d ≫ x' ◁ F.map h) := by
  simp

theorem middle_pentagon_left (c c' : A) (x : B) (d : A) :
    (δ F c c' ▷ x ≫ (α_ _ _ x).hom) ▷ F.obj d ≫
        (α_ (F.obj c) (F.obj c' ⊗ x) (F.obj d)).hom ≫
          F.obj c ◁ (α_ (F.obj c') x (F.obj d)).hom =
      (α_ (F.obj (c ⊗ c')) x (F.obj d)).hom ≫
        δ F c c' ▷ (x ⊗ F.obj d) ≫ (α_ _ _ (x ⊗ F.obj d)).hom := by
  monoidal

theorem middle_pentagon_right (c : A) (x : B) (d d' : A) :
    (α_ (F.obj c) x (F.obj (d ⊗ d'))).hom ≫
        F.obj c ◁ (x ◁ δ F d d' ≫ (α_ x _ _).inv) =
      ((F.obj c ⊗ x) ◁ δ F d d' ≫ (α_ _ _ _).inv) ≫
        (α_ (F.obj c) x (F.obj d)).hom ▷ F.obj d' ≫
          (α_ (F.obj c) (x ⊗ F.obj d) (F.obj d')).hom := by
  monoidal

theorem middle_triangle_left (x : B) (d : A) :
    (α_ (F.obj (𝟙_ A)) x (F.obj d)).hom ≫ η F ▷ (x ⊗ F.obj d) ≫ (λ_ _).hom =
      (η F ▷ x ≫ (λ_ x).hom) ▷ F.obj d := by
  monoidal

theorem middle_triangle_right (c : A) (x : B) :
    (α_ (F.obj c) x (F.obj (𝟙_ A))).hom ≫ F.obj c ◁ (x ◁ η F ≫ (ρ_ x).hom) =
      (F.obj c ⊗ x) ◁ η F ≫ (ρ_ _).hom := by
  monoidal

end MonoidalFunctor

/-- The inclusion of the trivial component of a grading of a locally finite category is right
exact. -/
theorem preservesFiniteColimits_component_one_ι (k : Type w) [Field k] {A : Type (w + 1)}
    [Category.{w} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [IsLocallyFinite k A]
    (γ : Grading G A) : PreservesFiniteColimits (γ.component 1).ι := by
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := A)
  have := γ.isClosedUnderIsomorphisms 1
  have := γ.isClosedUnderKernels 1
  have := γ.isClosedUnderCokernels 1
  have : (γ.component 1).ContainsZero := GradedFamily.containsZero _ γ.biproduct_mem 1
  have : (γ.component 1).IsClosedUnderFiniteProducts :=
    GradedFamily.isClosedUnderFiniteProducts _ γ.biproduct_mem 1
  have := (γ.component 1).preservesCokernels_ι
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

theorem incl_isRightExactLinear (E : GradedExtension C G) :
    IsRightExactLinear k E.incl := by
  obtain ⟨hadd, hlin, -, -, hcol⟩ := E.ι_isTensorFunctor
  have := preservesFiniteColimits_component_one_ι k E.grading
  exact ⟨inferInstance, inferInstance, comp_preservesFiniteColimits _ _⟩

/-- An extension of `C` as a finite bimodule category over `C`: the whole category `D`, with
`c ⊙ x = ι c ⊗ x` and `x ⊙ c = x ⊗ ι c`, the associator being the middle associator.

See more: egno-tensor-categories p.282 -/
def toBimod (E : GradedExtension C G) : FinBimodCat k C C :=
  letI := endofunctorMonoidalCategory E.total.carrier
  letI : MonoidalLeftAction C.carrier E.total.carrier :=
    MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
      (E.incl ⋙ MonoidalLeftAction.curriedActionMop E.total.carrier E.total.carrier)
  letI : MonoidalRightAction C.carrier E.total.carrier :=
    MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
      (E.incl ⋙ MonoidalRightAction.curriedAction E.total.carrier E.total.carrier)
  { carrier := E.total.carrier
    bimodule :=
      { middleAssocIso c x d := α_ (E.incl.obj c) x (E.incl.obj d)
        middleAssocIso_hom_naturality f g h := by
          simp only [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def]
          exact middle_naturality E.incl f g h
        pentagon_left := middle_pentagon_left E.incl
        pentagon_right := middle_pentagon_right E.incl
        triangle_left := middle_triangle_left E.incl
        triangle_right := middle_triangle_right E.incl }
    isFiniteAbelian := E.total.isFiniteAbelian
    leftAction_bilinear :=
      ⟨fun c => E.total.tensor_bilinear.1 (E.incl.obj c),
        fun x => IsRightExactLinear.comp E.incl_isRightExactLinear (E.total.tensor_bilinear.2 x)⟩
    rightAction_bilinear :=
      ⟨fun c => E.total.tensor_bilinear.2 (E.incl.obj c),
        fun x => IsRightExactLinear.comp E.incl_isRightExactLinear
          (E.total.tensor_bilinear.1 x)⟩ }

/-- The left action `c ⊙ x = ι c ⊗ x` on the extended category. It is the one of `toBimod`, typed
on the extended category, where instance search finds it. -/
@[instance_reducible]
def leftAction (E : GradedExtension C G) : MonoidalLeftAction C.carrier E.total.carrier :=
  letI := endofunctorMonoidalCategory E.total.carrier
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    (E.incl ⋙ MonoidalLeftAction.curriedActionMop E.total.carrier E.total.carrier)

/-- The right action `x ⊙ c = x ⊗ ι c` on the extended category, that of `toBimod`. -/
@[instance_reducible]
def rightAction (E : GradedExtension C G) : MonoidalRightAction C.carrier E.total.carrier :=
  letI := endofunctorMonoidalCategory E.total.carrier
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (E.incl ⋙ MonoidalRightAction.curriedAction E.total.carrier E.total.carrier)

/-- The associator as middle associator of the two actions on the extended category. -/
@[instance_reducible]
def bimoduleCategory (E : GradedExtension C G) :
    letI := E.leftAction; letI := E.rightAction
    BimoduleCategory C.carrier C.carrier E.total.carrier :=
  letI := E.leftAction
  letI := E.rightAction
  { middleAssocIso c x d := α_ (E.incl.obj c) x (E.incl.obj d)
    middleAssocIso_hom_naturality f g h := by
      simp only [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def]
      exact middle_naturality E.incl f g h
    pentagon_left := middle_pentagon_left E.incl
    pentagon_right := middle_pentagon_right E.incl
    triangle_left := middle_triangle_left E.incl
    triangle_right := middle_triangle_right E.incl }

end GradedExtension

end TensorCat

end
