/-
Tests for the module endofunctors of a module category, their morphisms, and the tensor
product of the dual category.
-/
import Canon.TensorCat.ModuleEnd
import Canon.Lemmas.TensorCat.ActionWitnesses
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.ModuleCategory
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecGDual
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Tests for the dual category of a module category

* Objects. The module structure of a module endofunctor is an isomorphism that satisfies the
  pentagon and triangle diagrams of a module functor; module endofunctors are linear and send
  epimorphisms to epimorphisms. In the regular module category, tensoring on the right with an
  object is a module endofunctor, with the associativity constraint as module structure, and
  every module endofunctor is of this form. Tensoring abelian groups with the group of order
  two is one. Under the trivial action, relabelling graded lines along a bijection is one. A
  constant functor at a nonzero object is none, and reversing the sign of the degree of
  graded lines underlies none for the regular action.
* Morphisms. The morphisms from `- ⊗ X` to `- ⊗ Y` are the morphisms from `X` to `Y`. An
  endomorphism of the identity module functor commutes with the action; on graded lines it
  multiplies all lines by one scalar, so the natural transformation that kills all lines but
  one is none.
* Tensor product. It is composition of functors, `F ⊗ G = F ∘ G`, with the composite module
  structure and horizontal composition of morphisms; the unit is the identity functor. On the
  regular module category `(- ⊗ X) ⊗ (- ⊗ Y) ≅ - ⊗ (Y ⊗ X)`, and a linear monoidal category is
  tensor equivalent to the monoidal opposite of the dual of its regular module category. The
  dual of the vector spaces graded by a finite group, for an exact action on vector spaces, is
  the category of representations of the group with the opposite tensor product. The order
  is tested on two relabellings of graded lines that do not commute.
* Duals. An exact pairing of two module endofunctors is an adjunction of the functors under
  them, with the coevaluation as unit and the evaluation as counit. For a rigid category acting
  on itself the dual category is rigid: the duals of `- ⊗ X` are `- ⊗ Y` for the duals `Y` of
  `X`. The dual category need not be rigid: for the abelian groups acting on themselves
  `- ⊗ ℤ/2` has no right dual.
-/

namespace TensorCat.ModuleEndSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction GradedLines
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w v₁ u₁ v₂ u₂ v u

section Objects

variable {k : Type w} [Semiring k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

/-- The module structure of a module endofunctor is a natural isomorphism
`F (c ⊙ₗ m) ≅ c ⊙ₗ F m`. -/
theorem isIso_δₗ (F : ModuleEnd k C M) (c : C) (m : M) : IsIso (δₗ F.toFunctor c m) :=
  ⟨μₗ F.toFunctor c m, δₗ_comp_μₗ F.toFunctor c m, μₗ_comp_δₗ F.toFunctor c m⟩

/-- The module structure is compatible with the associativity constraints: the pentagon
diagram of a module functor. -/
theorem δₗ_pentagon (F : ModuleEnd k C M) (c c' : C) (m : M) :
    F.toFunctor.map (αₗ c c' m).hom ≫ δₗ F.toFunctor c (c' ⊙ₗ m) ≫ c ⊴ₗ δₗ F.toFunctor c' m =
      δₗ F.toFunctor (c ⊗ c') m ≫ (αₗ c c' (F.toFunctor.obj m)).hom :=
  (δₗ_associativity F.toFunctor c c' m).symm

/-- The module structure is compatible with the unit constraints: the triangle diagram of a
module functor. -/
theorem δₗ_triangle (F : ModuleEnd k C M) (m : M) :
    δₗ F.toFunctor (𝟙_ C) m ≫ (λₗ (F.toFunctor.obj m)).hom = F.toFunctor.map (λₗ m).hom :=
  δₗ_unitality_hom F.toFunctor m

/-- A module endofunctor is linear on morphisms. -/
theorem map_smul_add (F : ModuleEnd k C M) (r : k) {m m' : M} (f g : m ⟶ m') :
    F.toFunctor.map (r • f + g) = r • F.toFunctor.map f + F.toFunctor.map g := by
  rw [Functor.map_add, Functor.map_smul]

/-- A module endofunctor is right exact: it sends epimorphisms to epimorphisms. -/
theorem epi_map (F : ModuleEnd k C M) {m m' : M} (f : m ⟶ m') [Epi f] :
    Epi (F.toFunctor.map f) :=
  inferInstance

end Objects

section Regular

variable (k : Type w) [Ring k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

/-- Example. In the regular module category, tensoring on the right with an object `X` is a
module endofunctor, with the associativity constraint as module structure. -/
theorem rightMul_toFunctor_and_δₗ (X : C) :
    (rightMul k C X).toFunctor = tensorRight X ∧
      ∀ c m : C, δₗ (rightMul k C X).toFunctor c m = (α_ c m X).hom :=
  ⟨rfl, fun _ _ => rfl⟩

/-- Every module endofunctor of the regular module category is isomorphic to tensoring on the
right with its value on the unit object. -/
theorem nonempty_rightMul_iso (F : ModuleEnd k C C) :
    Nonempty (rightMul k C (F.toFunctor.obj (𝟙_ C)) ≅ F) :=
  ⟨rightMulObjIso k C F⟩

/-- The morphisms of module endofunctors from `- ⊗ X` to `- ⊗ Y` are the morphisms from `X` to
`Y`: each of them has the components `m ◁ f` for exactly one `f : X ⟶ Y`. -/
theorem existsUnique_natTrans_app_eq_whiskerLeft (X Y : C)
    (ν : rightMul k C X ⟶ rightMul k C Y) :
    ∃! f : X ⟶ Y, ∀ m : C, (ModuleEnd.natTrans ν).app m = m ◁ f := by
  obtain ⟨f, hf⟩ := (rightMulFunctor k C).map_surjective ν.mop
  have hν : rightMulMap k C f = ν := congrArg Quiver.Hom.unmop hf
  refine ⟨f, fun m => by rw [← hν]; rfl, fun g hg => ?_⟩
  refine (rightMulFunctor k C).map_injective (congrArg Quiver.Hom.mop ?_)
  rw [hν]
  ext m
  exact (hg m).symm

/-- The tensor product of the dual category composes functors: tensoring on the right with `Y`
and then with `X` is tensoring on the right with `Y ⊗ X`. -/
theorem nonempty_rightMul_tensor_iso (X Y : C) :
    Nonempty (rightMul k C X ⊗ rightMul k C Y ≅ rightMul k C (Y ⊗ X)) :=
  ⟨rightMulTensorIso k C Y X⟩

/-- The unit object of the dual category of the regular module category is tensoring on the
right with the unit object. -/
theorem nonempty_tensorUnit_iso_rightMul :
    Nonempty (𝟙_ (ModuleEnd k C C) ≅ rightMul k C (𝟙_ C)) :=
  ⟨rightMulUnitIso k C⟩

/-- A linear monoidal category in which tensoring on the right is right exact is tensor
equivalent to the monoidal opposite of the dual category of its regular module category, by
`X ↦ - ⊗ X`. -/
theorem isTensorEquivalent_mop_moduleEnd_regular (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [∀ X : C, PreservesFiniteColimits (tensorRight X)] :
    IsTensorEquivalent k C (ModuleEnd k C C)ᴹᵒᵖ :=
  isTensorEquivalent_mop_moduleEnd_self C

/-- The finite-dimensional rational vector spaces are tensor equivalent to the monoidal
opposite of the dual category of their regular module category. -/
theorem isTensorEquivalent_mop_moduleEnd_fgModuleCat_rat :
    IsTensorEquivalent ℚ (FGModuleCat.{0} ℚ)
      (ModuleEnd ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ))ᴹᵒᵖ := by
  obtain ⟨_⟩ := fgModuleCat_nonempty_rigidCategory (k := ℚ)
  have : ∀ X : FGModuleCat.{0} ℚ, PreservesFiniteColimits (tensorRight X) :=
    preservesFiniteColimits_tensorRight
  exact isTensorEquivalent_mop_moduleEnd_self _

end Regular

section Graded

/-- Example of the source, a dual category that is not the acting category. The
finite-dimensional vector spaces carry an action of the `G`-graded ones for which they are an
exact module category and for which the dual category is, with the opposite tensor product,
the category of finite-dimensional representations of `G`. -/
theorem exists_isExactModuleCategory_vecG_isTensorEquivalent_rep (k : Type u) [Field k]
    (G : Type v) [Group G] [Finite G] :
    ∃ (_ : MonoidalLeftAction (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
        (FGModuleCat.{u} k))
      (_ : IsExactModuleCategory k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
        (FGModuleCat.{u} k)),
      IsTensorEquivalent k (Action (FGModuleCat.{u} k) G)
        (ModuleEnd k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (FGModuleCat.{u} k))ᴹᵒᵖ :=
  ⟨VecG.forgetAction k G, VecG.isExactModuleCategory_forgetAction k G,
    VecG.isTensorEquivalent_rep_mop_moduleEnd k G⟩

end Graded

section Examples

/-- Example. Tensoring abelian groups with the group of order two is a module endofunctor of
the abelian groups acting on themselves; it is right exact and not left exact. -/
theorem exists_moduleEnd_tensorRight_zmod_two :
    ∃ F : ModuleEnd ℤ (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ),
      F.toFunctor = tensorRight (ModuleCat.of ℤ (ZMod 2)) := by
  have : ∀ X : ModuleCat.{0} ℤ, PreservesFiniteColimits (tensorRight X) := fun X => by
    have : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      (Adjunction.ofIsLeftAdjoint (tensorRight X)).leftAdjoint_preservesColimits
    exact PreservesFiniteColimits.mk fun J _ _ => inferInstance
  exact ⟨⟨tensorRight _, inferInstance, inferInstance, this _, tensorRightLeftLinear _⟩, rfl⟩

/-- Non-example. A constant functor at a nonzero object is not additive, so it underlies no
module endofunctor. -/
theorem not_exists_moduleEnd_const (k : Type w) [Semiring k] (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] (X : M) (hX : 𝟙 X ≠ 0) :
    ¬ ∃ F : ModuleEnd k C M, F.toFunctor = (Functor.const M).obj X := by
  rintro ⟨F, hF⟩
  have h : ∀ G : M ⥤ M, F.toFunctor = G → G.map (0 : X ⟶ X) = 0 := by
    rintro G rfl
    exact F.toFunctor.map_zero X X
  exact hX (h _ hF)

/-- Non-example. The constant functor at the unit object of the finite-dimensional rational
vector spaces underlies no module endofunctor of their regular module category. -/
theorem not_exists_moduleEnd_const_unit_rat :
    ¬ ∃ F : ModuleEnd ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ),
      F.toFunctor = (Functor.const (FGModuleCat.{0} ℚ)).obj (𝟙_ (FGModuleCat.{0} ℚ)) :=
  not_exists_moduleEnd_const ℚ _ _ _
    (id_ne_zero_of_bijective_algebraMap (fgModuleCat_isFusion (k := ℚ)).unit_end)

/-- Non-example. On the integer graded lines, reversing the sign of the degree is an additive
linear equivalence that underlies no module endofunctor of the regular module category: a
module functor has to shift all degrees by the same amount. -/
theorem not_exists_moduleEnd_relabel_neg :
    ¬ ∃ F : ModuleEnd ℚ RatIntLines RatIntLines, F.toFunctor = relabel _ fun a => -a := by
  rintro ⟨F, hF⟩
  have hdeg : ∀ X : RatIntLines, (F.toFunctor.obj X).deg = -X.deg := fun X => by rw [hF]; rfl
  have h1 := congrArg Lines.scalar
    (δₗ_comp_μₗ F.toFunctor (Lines.of (0 : ℤ →+ ℤ →+ Additive ℚˣ) 1) (Lines.of _ 0))
  have hne : (F.toFunctor.obj (Lines.of (0 : ℤ →+ ℤ →+ Additive ℚˣ) 1 ⊙ₗ Lines.of _ 0)).deg ≠
      (Lines.of (0 : ℤ →+ ℤ →+ Additive ℚˣ) 1 ⊙ₗ F.toFunctor.obj (Lines.of _ 0)).deg := by
    rw [hdeg]
    change -((1 : ℤ) + 0) ≠ 1 + (F.toFunctor.obj (Lines.of _ 0)).deg
    rw [hdeg]
    decide
  rw [Lines.scalar_comp, Lines.scalar_id, Lines.scalar_eq_zero _ hne, zero_mul] at h1
  exact zero_ne_one h1

end Examples

section Morphisms

/-- A natural transformation of the identity functor of the integer graded lines that is a
morphism of module endofunctors multiplies all lines by the same scalar. -/
theorem scalar_app_eq_of_natTrans_eq (ν : 𝟭 RatIntLines ⟶ 𝟭 RatIntLines)
    (f : 𝟙_ (ModuleEnd ℚ RatIntLines RatIntLines) ⟶ 𝟙_ (ModuleEnd ℚ RatIntLines RatIntLines))
    (hf : ModuleEnd.natTrans f = ν) (X : RatIntLines) :
    Lines.scalar (ν.app X) = Lines.scalar (ν.app (𝟙_ RatIntLines)) := by
  have hν : X ◁ ν.app (𝟙_ RatIntLines) = ν.app (X ⊗ 𝟙_ RatIntLines) := by
    subst hf
    exact (Category.id_comp _).symm.trans
      ((ModuleEnd.δₗ_natTrans f X (𝟙_ RatIntLines)).trans (Category.comp_id _))
  have h1 := congrArg Lines.scalar hν
  have h2 := congrArg Lines.scalar (ν.naturality (ρ_ X).hom)
  rw [Lines.scalar_whiskerLeft] at h1
  rw [Lines.scalar_comp, Lines.scalar_comp] at h2
  change Lines.scalar (ρ_ X).hom * _ = _ * Lines.scalar (ρ_ X).hom at h2
  rw [Lines.scalar_rightUnitor_hom, one_mul, mul_one] at h2
  exact h2.trans h1.symm

/-- Non-example. The natural transformation of the identity functor of the integer graded
lines that is the identity on the line of degree `0` and zero on the other lines is not a
morphism of module endofunctors. -/
theorem exists_natTrans_not_moduleHom :
    ∃ ν : 𝟭 RatIntLines ⟶ 𝟭 RatIntLines,
      ∀ f : 𝟙_ (ModuleEnd ℚ RatIntLines RatIntLines) ⟶ 𝟙_ (ModuleEnd ℚ RatIntLines RatIntLines),
        ModuleEnd.natTrans f ≠ ν := by
  refine ⟨degreeScalar _ fun a => if a = 0 then 1 else 0, fun f hf => ?_⟩
  have h := scalar_app_eq_of_natTrans_eq _ f hf (Lines.of _ 1)
  rw [scalar_degreeScalar_app, scalar_degreeScalar_app] at h
  exact zero_ne_one h

end Morphisms

section Monoidal

variable {k : Type w} [Semiring k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

/-- The tensor product of two module endofunctors is their composite, and its module structure
is the composite of the two module structures. -/
theorem tensorObj_obj_and_δₗ (F G : ModuleEnd k C M) (c : C) (m : M) :
    (F ⊗ G).toFunctor.obj m = F.toFunctor.obj (G.toFunctor.obj m) ∧
      δₗ (F ⊗ G).toFunctor c m =
        F.toFunctor.map (δₗ G.toFunctor c m) ≫ δₗ F.toFunctor c (G.toFunctor.obj m) :=
  ⟨rfl, rfl⟩

/-- The order of the tensor product: `F ⊗ G` applies `G` first and then `F`. -/
theorem tensorObj_toFunctor_obj (F G : ModuleEnd k C M) (m : M) :
    (F ⊗ G).toFunctor.obj m = F.toFunctor.obj (G.toFunctor.obj m) :=
  rfl

/-- An endomorphism of the unit object of the dual category is a natural endomorphism of the
identity functor that commutes with the action: its component at `c ⊙ₗ m` is the action of `c`
on its component at `m`. -/
theorem natTrans_app_actionObj (f : 𝟙_ (ModuleEnd k C M) ⟶ 𝟙_ (ModuleEnd k C M)) (c : C)
    (m : M) : (ModuleEnd.natTrans f).app (c ⊙ₗ m) = c ⊴ₗ (ModuleEnd.natTrans f).app m :=
  ((Category.id_comp _).symm.trans
    ((ModuleEnd.δₗ_natTrans f c m).trans (Category.comp_id _))).symm

/-- The unit object of the dual category is the identity functor with the identity module
structure. -/
theorem tensorUnit_toFunctor_and_δₗ (c : C) (m : M) :
    (𝟙_ (ModuleEnd k C M)).toFunctor = 𝟭 M ∧
      δₗ (𝟙_ (ModuleEnd k C M)).toFunctor c m = 𝟙 (c ⊙ₗ m) :=
  ⟨rfl, rfl⟩

/-- The tensor product of two morphisms is the horizontal composite of the natural
transformations. -/
theorem natTrans_tensorHom_app {F F' G G' : ModuleEnd k C M} (ν : F ⟶ F') (ξ : G ⟶ G') (m : M) :
    (ModuleEnd.natTrans (ν ⊗ₘ ξ)).app m =
      (ModuleEnd.natTrans ν).app (G.toFunctor.obj m) ≫
        F'.toFunctor.map ((ModuleEnd.natTrans ξ).app m) :=
  rfl

/-- The associativity constraint of the dual category has identity components. -/
theorem natTrans_associator_hom_app (F G H : ModuleEnd k C M) (m : M) :
    (ModuleEnd.natTrans (α_ F G H).hom).app m =
      𝟙 (F.toFunctor.obj (G.toFunctor.obj (H.toFunctor.obj m))) :=
  rfl

end Monoidal

section Order

/-- Example. Under the trivial action every relabelling of the integer graded lines along a
bijection underlies a module endofunctor. -/
theorem exists_moduleEnd_relabel_trivialAct (σ : ℤ ≃ ℤ) :
    ∃ F : ModuleEnd ℚ RatIntLines (TrivialAct RatIntLines),
      F.toFunctor = TrivialAct.functor (relabel _ σ) :=
  ⟨⟨TrivialAct.functor (relabel _ σ), inferInstance, inferInstance,
    TrivialAct.functor_preservesFiniteColimits _ (preservesFiniteColimits_relabel σ),
    TrivialAct.leftLinear _ _⟩, rfl⟩

/-- The order of the tensor product: if `F` shifts the degree of a graded line by one and `G`
reverses its sign, then `F ⊗ G` sends the line of degree `0` to the line of degree `1`, the
value of `F ∘ G`, and not to the line of degree `-1`, the value of `G ∘ F`. -/
theorem deg_tensorObj_of_toFunctor_eq :
    ∀ F G : ModuleEnd ℚ RatIntLines (TrivialAct RatIntLines),
      F.toFunctor = TrivialAct.functor (relabel _ fun a => a + 1) →
      G.toFunctor = TrivialAct.functor (relabel _ fun a => -a) →
      Lines.deg (TrivialAct.val ((F ⊗ G).toFunctor.obj (TrivialAct.of (Lines.of _ 0)))) = 1 := by
  rintro ⟨F, _, _, _, _⟩ ⟨G, _, _, _, _⟩ hF hG
  dsimp only at hF hG
  subst hF hG
  rfl

end Order

section Duals

variable {k : Type w} [Semiring k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

/-- Duals in the dual category are adjoint functors. If `F` and `G` are an exact pairing, with
coevaluation `𝟙 ⟶ F ⊗ G` and evaluation `G ⊗ F ⟶ 𝟙`, then the functor under `G` is left adjoint
to the functor under `F`; the unit of the adjunction is the coevaluation and its counit is the
evaluation. -/
theorem exists_adjunction_of_exactPairing (F G : ModuleEnd k C M) [ExactPairing F G] :
    ∃ adj : G.toFunctor ⊣ F.toFunctor,
      adj.unit = ModuleEnd.natTrans (η_ F G) ∧ adj.counit = ModuleEnd.natTrans (ε_ F G) := by
  refine ⟨{ unit := ModuleEnd.natTrans (η_ F G)
            counit := ModuleEnd.natTrans (ε_ F G)
            left_triangle_components := fun m => ?_
            right_triangle_components := fun m => ?_ }, rfl, rfl⟩
  · have h : (ModuleEnd.natTrans (G ◁ η_ F G ≫ (α_ G F G).inv ≫ ε_ F G ▷ G)).app m =
        (ModuleEnd.natTrans ((ρ_ G).hom ≫ (λ_ G).inv)).app m := by
      rw [ExactPairing.coevaluation_evaluation]
    simp only [ModuleEnd.natTrans_comp, NatTrans.comp_app, ModuleEnd.natTrans_whiskerLeft,
      ModuleEnd.natTrans_whiskerRight, ModuleEnd.natTrans_associator_inv,
      ModuleEnd.natTrans_rightUnitor_hom, ModuleEnd.natTrans_leftUnitor_inv] at h
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).symm.trans h).trans (Category.id_comp _)
  · have h : (ModuleEnd.natTrans (η_ F G ▷ F ≫ (α_ F G F).hom ≫ F ◁ ε_ F G)).app m =
        (ModuleEnd.natTrans ((λ_ F).hom ≫ (ρ_ F).inv)).app m := by
      rw [ExactPairing.evaluation_coevaluation]
    simp only [ModuleEnd.natTrans_comp, NatTrans.comp_app, ModuleEnd.natTrans_whiskerLeft,
      ModuleEnd.natTrans_whiskerRight, ModuleEnd.natTrans_associator_hom,
      ModuleEnd.natTrans_leftUnitor_hom, ModuleEnd.natTrans_rightUnitor_inv] at h
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).symm.trans h).trans (Category.id_comp _)

end Duals

section RegularDuals

variable (k : Type w) [Ring k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

/-- Example. In the regular module category, an exact pairing of `X` and `Y` gives an exact
pairing of the module endofunctors `- ⊗ Y` and `- ⊗ X`. -/
theorem nonempty_exactPairing_rightMul (X Y : C) [ExactPairing X Y] :
    Nonempty (ExactPairing (rightMul k C Y) (rightMul k C X)) := by
  refine ⟨{ coevaluation' := (rightMulUnitIso k C).hom ≫ rightMulMap k C (η_ X Y) ≫
              (rightMulTensorIso k C X Y).inv
            evaluation' := (rightMulTensorIso k C Y X).hom ≫ rightMulMap k C (ε_ X Y) ≫
              (rightMulUnitIso k C).inv
            coevaluation_evaluation' := ?_
            evaluation_coevaluation' := ?_ }⟩
  · ext m
    have h : m ◁ η_ X Y ▷ X ≫ m ◁ (α_ X Y X).hom ≫ m ◁ X ◁ ε_ X Y =
        m ◁ (λ_ X).hom ≫ m ◁ (ρ_ X).inv := by
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
        ExactPairing.evaluation_coevaluation, MonoidalCategory.whiskerLeft_comp]
    simp [reassoc_of% h]
  · ext m
    have h : m ◁ Y ◁ η_ X Y ≫ m ◁ (α_ Y X Y).inv ≫ m ◁ ε_ X Y ▷ Y =
        m ◁ (ρ_ Y).hom ≫ m ◁ (λ_ Y).inv := by
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
        ExactPairing.coevaluation_evaluation, MonoidalCategory.whiskerLeft_comp]
    simp [reassoc_of% h]

/-- Example. For a rigid monoidal category acting on itself the dual category is rigid: a
module endofunctor is isomorphic to `- ⊗ X` for an object `X`, and its duals are `- ⊗ Y` for
the duals `Y` of `X`. -/
theorem nonempty_rigidCategory_moduleEnd_regular [RigidCategory C] :
    Nonempty (RigidCategory (ModuleEnd k C C)) := by
  have hr : ∀ F : ModuleEnd k C C, Nonempty (HasRightDual F) := fun F => by
    obtain ⟨_⟩ := nonempty_exactPairing_rightMul k C (ᘁ(F.toFunctor.obj (𝟙_ C)))
      (F.toFunctor.obj (𝟙_ C))
    exact ⟨{ rightDual := rightMul k C (ᘁ(F.toFunctor.obj (𝟙_ C)))
             exact := exactPairingCongrLeft (rightMulObjIso k C F).symm }⟩
  have hl : ∀ F : ModuleEnd k C C, Nonempty (HasLeftDual F) := fun F => by
    obtain ⟨_⟩ := nonempty_exactPairing_rightMul k C (F.toFunctor.obj (𝟙_ C))
      ((F.toFunctor.obj (𝟙_ C))ᘁ)
    exact ⟨{ leftDual := rightMul k C ((F.toFunctor.obj (𝟙_ C))ᘁ)
             exact := exactPairingCongrRight (rightMulObjIso k C F).symm }⟩
  exact ⟨{ rightDual := fun F => (hr F).some, leftDual := fun F => (hl F).some }⟩

end RegularDuals

section Rigidity

/-- Example. The dual category of the finite-dimensional rational vector spaces acting on
themselves is rigid. -/
theorem nonempty_rigidCategory_moduleEnd_fgModuleCat_rat :
    Nonempty (RigidCategory (ModuleEnd ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ))) := by
  obtain ⟨_⟩ := fgModuleCat_nonempty_rigidCategory (k := ℚ)
  have : ∀ X : FGModuleCat.{0} ℚ, PreservesFiniteColimits (tensorRight X) :=
    preservesFiniteColimits_tensorRight
  exact nonempty_rigidCategory_moduleEnd_regular ℚ _

/-- Non-example. A module endofunctor of the abelian groups acting on themselves whose functor
is `- ⊗ ℤ/2` has no right dual in the dual category: the functor under a right dual would be
left adjoint to `- ⊗ ℤ/2`, which is not left exact. -/
theorem isEmpty_hasRightDual_of_toFunctor_eq_tensorRight_zmod_two
    (F : ModuleEnd ℤ (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ))
    (hF : F.toFunctor = tensorRight (ModuleCat.of ℤ (ZMod 2))) : IsEmpty (HasRightDual F) := by
  refine ⟨fun _ => ?_⟩
  obtain ⟨adj, -, -⟩ := exists_adjunction_of_exactPairing F (Fᘁ)
  have h1 : PreservesLimitsOfSize.{0, 0} F.toFunctor := adj.rightAdjoint_preservesLimits
  have h2 : ∀ G : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ, F.toFunctor = G →
      PreservesFiniteLimits G := by
    rintro G rfl
    exact ⟨fun J _ _ => inferInstance⟩
  exact not_preservesFiniteLimits_tensorRight_zmod_two (h2 _ hF)

/-- Non-example. The dual category of the abelian groups acting on themselves is not rigid. -/
theorem isEmpty_rigidCategory_moduleEnd_int :
    IsEmpty (RigidCategory (ModuleEnd ℤ (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ))) := by
  refine ⟨fun _ => ?_⟩
  obtain ⟨F, hF⟩ := exists_moduleEnd_tensorRight_zmod_two
  exact (isEmpty_hasRightDual_of_toFunctor_eq_tensorRight_zmod_two F hF).false inferInstance

end Rigidity

section Linear

variable {k : Type w} [Ring k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

/-- The notion of the source: for a bilinear action on a category with finite direct sums,
every right exact functor with a module structure underlies a module endofunctor with that
module structure. Additivity follows from right exactness and `k`-linearity from the module
structure: the scalar `a` on `m ≅ 𝟙_ C ⊙ₗ m` is the action of the scalar `a` on `𝟙_ C`. -/
theorem exists_moduleEnd_of_preservesFiniteColimits [HasZeroObject M] [HasBinaryBiproducts M]
    (F : M ⥤ M) [hc : PreservesFiniteColimits F] [hl : F.LeftLinear C] :
    ∃ G : ModuleEnd k C M, G.toFunctor = F ∧ HEq G.leftLinear hl := by
  have : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_initial_object
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  have ha : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
  have hid : ∀ (a : k) (m : M), F.map (a • 𝟙 m) = a • 𝟙 (F.obj m) := fun a m => by
    have h1 : F.map ((a • 𝟙 (𝟙_ C)) ⊵ₗ m) = a • 𝟙 (F.obj (𝟙_ C ⊙ₗ m)) := by
      have h := δₗ_naturality_left F (a • 𝟙 (𝟙_ C)) m
      rw [ActionLinear.smul_actionHomLeft a (𝟙 (𝟙_ C)) (F.obj m), id_actionHomLeft,
        Linear.comp_smul, Category.comp_id] at h
      rw [← cancel_mono (δₗ F (𝟙_ C) m), h, Linear.smul_comp, Category.id_comp]
    have h2 : a • 𝟙 m = (λₗ m).inv ≫ (a • 𝟙 (𝟙_ C)) ⊵ₗ m ≫ (λₗ m).hom := by
      rw [ActionLinear.smul_actionHomLeft, id_actionHomLeft, Linear.smul_comp,
        Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
    rw [h2, F.map_comp, F.map_comp, h1, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      ← F.map_comp, Iso.inv_hom_id, F.map_id]
  have hk : F.Linear k := ⟨fun {m m'} g a => by
    have : a • g = (a • 𝟙 m) ≫ g := by rw [Linear.smul_comp, Category.id_comp]
    rw [this, F.map_comp, hid, Linear.smul_comp, Category.id_comp]⟩
  exact ⟨⟨F, ha, hk, hc, hl⟩, rfl, HEq.rfl⟩

/-- For a bilinear action the tensor product of the dual category is linear in its first
variable on morphisms. -/
theorem tensorHom_bilinear_left {F F' G G' : ModuleEnd k C M} (r : k) (ν ν' : F ⟶ F')
    (ξ : G ⟶ G') : (r • ν + ν') ⊗ₘ ξ = r • (ν ⊗ₘ ξ) + ν' ⊗ₘ ξ := by
  rw [MonoidalPreadditive.add_tensor, tensorHom_def (r • ν), MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, ← tensorHom_def]

/-- For a bilinear action the tensor product of the dual category is linear in its second
variable on morphisms. -/
theorem tensorHom_bilinear_right {F F' G G' : ModuleEnd k C M} (r : k) (ν : F ⟶ F')
    (ξ ξ' : G ⟶ G') : ν ⊗ₘ (r • ξ + ξ') = r • (ν ⊗ₘ ξ) + ν ⊗ₘ ξ' := by
  rw [MonoidalPreadditive.tensor_add, tensorHom_def ν (r • ξ), MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul, ← tensorHom_def]

end Linear

end TensorCat.ModuleEndSanity
