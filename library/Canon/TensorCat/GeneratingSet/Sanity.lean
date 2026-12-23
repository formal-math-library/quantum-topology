/-
Tests of `TensorCat.IsGeneratingSet`.
-/
import Canon.TensorCat.GeneratingSet
import Canon.TensorCat.StrictMonoidal
import Canon.Lemmas.TensorCat.NatMax
import Canon.Lemmas.TensorCat.SemionSkel
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Free.Basic

/-!
# Tests of generating sets of a monoidal category

* `IsBuiltFrom S f` says, by an inductive definition, that the morphism `f` is obtained from
  morphisms of `S` and identities by composition and tensor product; a set is generating
  exactly when every morphism is built from it.
* The associativity and unit isomorphisms generate the free monoidal category on a type; the
  empty set generates the discrete monoidal category of a monoid; in the natural numbers with
  their order and the maximum, the steps `n ≤ n + 1` generate (composition is needed) and so
  do the morphisms out of `0` (the tensor product is needed).
* The empty set does not generate the natural numbers with the maximum: only identities are
  built from it.
* Every set containing a generating set is generating, the set of all morphisms is, and
  members that are built from the others may be left out; in Mathlib's terms, `S` is
  generating when the only monoidal class of morphisms containing it is the class of all
  morphisms.
* In a strict monoidal category (`TensorCat.IsStrictMonoidal`) the associativity and unit
  isomorphisms are built from every set; in the skeletal semion category, which is not
  strict, the associativity isomorphism of the non-trivial object is not built from the
  empty set, so that no set of identities generates it.
* The last section states the examples once more with their categories written out: the
  natural numbers with the maximum, with its morphisms, its tensor product and the three sets
  as explicit predicates; the discrete category of a monoid; the skeletal semion category.
-/

namespace TensorCat.GeneratingSetSanity

open CategoryTheory MonoidalCategory

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The morphisms built from a set `S` of morphisms of a monoidal category: the morphisms of
`S`, the identity morphisms, and the composites and the tensor products of morphisms that
are built from `S`. -/
inductive IsBuiltFrom (S : MorphismProperty C) : ∀ ⦃X Y : C⦄, (X ⟶ Y) → Prop
  | of ⦃X Y : C⦄ (f : X ⟶ Y) (hf : S f) : IsBuiltFrom S f
  | id (X : C) : IsBuiltFrom S (𝟙 X)
  | comp ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z) (hf : IsBuiltFrom S f)
      (hg : IsBuiltFrom S g) : IsBuiltFrom S (f ≫ g)
  | tensor ⦃X₁ Y₁ X₂ Y₂ : C⦄ (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (hf : IsBuiltFrom S f)
      (hg : IsBuiltFrom S g) : IsBuiltFrom S (f ⊗ₘ g)

/-- A set of morphisms is generating exactly when every morphism is built from it by
composition and tensor product, starting from its members and the identities. -/
theorem isGeneratingSet_iff_isBuiltFrom (S : MorphismProperty C) :
    IsGeneratingSet S ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsBuiltFrom S f := by
  constructor
  · intro h
    exact h (IsBuiltFrom S) (fun _ _ g hg => .of g hg) (fun A => .id A)
      (fun _ _ _ g h hg hh => .comp g h hg hh) (fun _ _ _ _ g h hg hh => .tensor g h hg hh)
  · intro h W hS hid hcomp htensor X Y f
    induction h f with
    | of f hf => exact hS f hf
    | id X => exact hid X
    | comp f g _ _ ihf ihg => exact hcomp f g ihf ihg
    | tensor f g _ _ ihf ihg => exact htensor f g ihf ihg

/-- A set that contains a generating set is a generating set. -/
theorem isGeneratingSet_mono {S T : MorphismProperty C} (h : S ≤ T) (hS : IsGeneratingSet S) :
    IsGeneratingSet T :=
  fun W hT hid hcomp htensor => hS W (fun _ _ f hf => hT f (h _ hf)) hid hcomp htensor

/-- The set of all morphisms is a generating set. -/
theorem isGeneratingSet_top : IsGeneratingSet (⊤ : MorphismProperty C) :=
  fun _ hT _ _ _ _ _ f => hT f trivial

/-- Members that can be built from the others may be left out of a generating set: if every
member of a generating set `T` is built from `S`, then `S` is generating. -/
theorem isGeneratingSet_of_isBuiltFrom {S T : MorphismProperty C}
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), T f → IsBuiltFrom S f) (hT : IsGeneratingSet T) :
    IsGeneratingSet S := by
  rw [isGeneratingSet_iff_isBuiltFrom]
  exact hT (IsBuiltFrom S) h (fun A => .id A) (fun _ _ _ g h hg hh => .comp g h hg hh)
    (fun _ _ _ _ g h hg hh => .tensor g h hg hh)

/-- The morphisms built from `S` form a monoidal class of morphisms in the sense of Mathlib:
it contains the identities and is closed under composition and whiskering. -/
theorem isMonoidal_isBuiltFrom (S : MorphismProperty C) :
    MorphismProperty.IsMonoidal (IsBuiltFrom S) where
  id_mem X := .id X
  comp_mem f g hf hg := .comp f g hf hg
  whiskerLeft X _ _ g hg := by
    rw [← id_tensorHom]
    exact .tensor _ _ (.id X) hg
  whiskerRight f hf Y := by
    rw [← tensorHom_id]
    exact .tensor _ _ hf (.id Y)

/-- A set `S` of morphisms is generating exactly when the only monoidal class of morphisms
containing `S` is the class of all morphisms. -/
theorem isGeneratingSet_iff_forall_isMonoidal (S : MorphismProperty C) :
    IsGeneratingSet S ↔ ∀ W : MorphismProperty C, W.IsMonoidal → S ≤ W → W = ⊤ := by
  constructor
  · intro h W hW hS
    refine top_unique fun X Y f _ => ?_
    exact h W (fun _ _ g hg => hS _ hg) (fun A => W.id_mem A)
      (fun _ _ _ g h hg hh => W.comp_mem g h hg hh)
      (fun _ _ _ _ g h hg hh => W.tensorHom_mem g h hg hh) f
  · intro h
    rw [isGeneratingSet_iff_isBuiltFrom]
    intro X Y f
    have h1 := h (IsBuiltFrom S) (isMonoidal_isBuiltFrom S) (fun _ _ g hg => .of g hg)
    rw [h1]
    trivial

/-- The identity of an equality of objects is built from every set. -/
theorem isBuiltFrom_eqToHom (S : MorphismProperty C) {X Y : C} (h : X = Y) :
    IsBuiltFrom S (eqToHom h) := by
  subst h
  exact .id X

/-- In a strict monoidal category the associativity and unit isomorphisms are built from
every set: they are identities. -/
theorem isBuiltFrom_of_isStrictMonoidal [IsStrictMonoidal C] (S : MorphismProperty C)
    (A B D : C) :
    IsBuiltFrom S (α_ A B D).hom ∧ IsBuiltFrom S (λ_ A).hom ∧ IsBuiltFrom S (ρ_ A).hom := by
  rw [IsStrictMonoidal.associator_eq, IsStrictMonoidal.unitor_unit_tensor_eq,
    IsStrictMonoidal.unitor_tensor_unit_eq]
  exact ⟨isBuiltFrom_eqToHom S _, isBuiltFrom_eqToHom S _, isBuiltFrom_eqToHom S _⟩

end General

section Free

open FreeMonoidalCategory

variable (B : Type u)

/-- The components of the associativity and unit isomorphisms of the free monoidal category
and of their inverses. -/
inductive IsStructural : MorphismProperty (FreeMonoidalCategory B)
  | associator_hom (X Y Z : FreeMonoidalCategory B) : IsStructural (α_ X Y Z).hom
  | associator_inv (X Y Z : FreeMonoidalCategory B) : IsStructural (α_ X Y Z).inv
  | leftUnitor_hom (X : FreeMonoidalCategory B) : IsStructural (λ_ X).hom
  | leftUnitor_inv (X : FreeMonoidalCategory B) : IsStructural (λ_ X).inv
  | rightUnitor_hom (X : FreeMonoidalCategory B) : IsStructural (ρ_ X).hom
  | rightUnitor_inv (X : FreeMonoidalCategory B) : IsStructural (ρ_ X).inv

/-- The associativity and unit isomorphisms and their inverses generate the free monoidal
category on a type. -/
theorem isGeneratingSet_free : IsGeneratingSet (IsStructural B) := by
  intro W hS hid hcomp htensor X Y f
  induction f using FreeMonoidalCategory.Hom.inductionOn with
  | id X => exact hid X
  | α_hom X Y Z => exact hS _ (.associator_hom X Y Z)
  | α_inv X Y Z => exact hS _ (.associator_inv X Y Z)
  | l_hom X => exact hS _ (.leftUnitor_hom X)
  | l_inv X => exact hS _ (.leftUnitor_inv X)
  | ρ_hom X => exact hS _ (.rightUnitor_hom X)
  | ρ_inv X => exact hS _ (.rightUnitor_inv X)
  | comp f g hf hg => exact hcomp f g hf hg
  | whiskerLeft X f hf =>
    rw [← id_tensorHom]
    exact htensor _ _ (hid X) hf
  | whiskerRight f Z hf =>
    rw [← tensorHom_id]
    exact htensor _ _ hf (hid Z)

end Free

/-- The empty set generates the discrete monoidal category of a monoid: all its morphisms
are identities. -/
theorem isGeneratingSet_bot_discrete (M : Type u) [Monoid M] :
    IsGeneratingSet (⊥ : MorphismProperty (Discrete M)) := by
  intro W _ hid _ _ X Y f
  obtain rfl : X = Y := Discrete.ext (Discrete.eq_of_hom f)
  rw [Subsingleton.elim f (𝟙 X)]
  exact hid X

/-- In the natural numbers with their order and the maximum, the steps `n ≤ n + 1` form a
generating set: every inequality is a composite of steps. -/
theorem isGeneratingSet_steps : IsGeneratingSet NatMax.steps := by
  intro W hS hid hcomp _ X Y f
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (NatMax.val_le_of_hom f)
  induction d generalizing Y with
  | zero =>
    obtain rfl : X = Y := NatMax.ext (by omega)
    rw [NatMax.hom_ext f (𝟙 X)]
    exact hid X
  | succ d ih =>
    have h1 : X.val ≤ (⟨X.val + d⟩ : NatMax).val := Nat.le_add_right _ _
    have h2 : (⟨X.val + d⟩ : NatMax).val ≤ Y.val := by
      change X.val + d ≤ Y.val
      omega
    rw [NatMax.hom_ext f (NatMax.homOfValLE h1 ≫ NatMax.homOfValLE h2)]
    exact hcomp _ _ (ih (NatMax.homOfValLE h1) rfl)
      (hS _ (show Y.val = X.val + d + 1 by omega))

/-- In the natural numbers with their order and the maximum, the morphisms out of `0` form a
generating set: the inequality `m ≤ n` is the tensor product of `0 ≤ n` and the identity of
`m`. -/
theorem isGeneratingSet_fromZero : IsGeneratingSet NatMax.fromZero := by
  intro W hS hid _ htensor X Y f
  have hX : (⟨0⟩ : NatMax) ⊗ X = X := NatMax.ext (Nat.zero_max X.val)
  have hY : Y ⊗ X = Y := NatMax.ext (max_eq_left (NatMax.val_le_of_hom f))
  have key : ∀ (A B : NatMax) (g : A ⟶ B), A = X → B = Y → W g → W f := by
    rintro A B g rfl rfl hg
    rwa [NatMax.hom_ext f g]
  exact key _ _ (NatMax.homOfValLE (Nat.zero_le Y.val) ⊗ₘ 𝟙 X) hX hY
    (htensor _ _ (hS _ rfl) (hid X))

/-- Only identities are built from the empty set in the natural numbers with the maximum, so
the empty set is not a generating set. -/
theorem not_isGeneratingSet_bot : ¬ IsGeneratingSet (⊥ : MorphismProperty NatMax) := by
  intro h
  have key := h (fun X Y _ => X.val = Y.val) (fun _ _ _ hf => hf.elim) (fun _ => rfl)
    (fun _ _ _ _ _ hf hg => hf.trans hg)
    (fun _ _ _ _ _ _ hf hg => by rw [NatMax.val_tensorObj, NatMax.val_tensorObj, hf, hg])
    (NatMax.homOfValLE (Nat.zero_le 1) : (⟨0⟩ : NatMax) ⟶ ⟨1⟩)
  exact absurd key (by decide)

/-- In the skeletal semion category, which is not strict, the associativity isomorphism of
the non-trivial object is not built from the empty set: every morphism built from the empty
set has scalar `1`, and this isomorphism has scalar `-1`. -/
theorem not_isBuiltFrom_bot_associator_semion :
    ¬ IsBuiltFrom ⊥ (α_ (⟨1⟩ : SemionSkel) ⟨1⟩ ⟨1⟩).hom := by
  intro h
  have key : ∀ ⦃X Y : SemionSkel⦄ (f : X ⟶ Y), IsBuiltFrom ⊥ f → SemionSkel.scalar f = 1 := by
    intro X Y f hf
    induction hf with
    | of f hf => exact hf.elim
    | id X => rfl
    | comp f g _ _ ihf ihg => rw [SemionSkel.scalar_comp, ihf, ihg, mul_one]
    | tensor f g _ _ ihf ihg => rw [SemionSkel.scalar_tensorHom, ihf, ihg, mul_one]
  have h1 := key _ h
  rw [SemionSkel.scalar_associator_one] at h1
  exact absurd h1 (by decide)

/-- The empty set does not generate the skeletal semion category, although the tensor product
of its objects is associative and unital on the nose: its associativity isomorphisms are not
all identities. -/
theorem not_isGeneratingSet_bot_semion :
    ¬ IsGeneratingSet (⊥ : MorphismProperty SemionSkel) := fun h =>
  not_isBuiltFrom_bot_associator_semion ((isGeneratingSet_iff_isBuiltFrom _).mp h _)

/-! ### The examples with their categories written out -/

section Explicit

/-- Example and non-example, with the category in the statement.  In the category `NatMax` of
the natural numbers, with exactly one morphism from `X` to `Y` when `X ≤ Y`, none otherwise,
and the maximum as tensor product: the steps from `X` to `X + 1` form a generating set, the
morphisms out of `0` form a generating set, and the identities do not. -/
theorem isGeneratingSet_natMax :
    (∀ X Y : NatMax, (Nonempty (X ⟶ Y) ↔ X.val ≤ Y.val) ∧ Subsingleton (X ⟶ Y) ∧
      (X ⊗ Y).val = max X.val Y.val) ∧
    IsGeneratingSet (fun (X Y : NatMax) (_ : X ⟶ Y) => Y.val = X.val + 1) ∧
    IsGeneratingSet (fun (X Y : NatMax) (_ : X ⟶ Y) => X.val = 0) ∧
    ¬ IsGeneratingSet (fun (X Y : NatMax) (_ : X ⟶ Y) => X.val = Y.val) := by
  refine ⟨fun X Y => ⟨⟨fun ⟨f⟩ => NatMax.val_le_of_hom f, fun h => ⟨NatMax.homOfValLE h⟩⟩,
    ⟨NatMax.hom_ext⟩, rfl⟩, isGeneratingSet_steps, isGeneratingSet_fromZero, fun h => ?_⟩
  refine not_isGeneratingSet_bot (isGeneratingSet_of_isBuiltFrom (fun X Y f hf => ?_) h)
  obtain rfl : X = Y := NatMax.ext hf
  rw [NatMax.hom_ext f (𝟙 X)]
  exact IsBuiltFrom.id X

/-- Example, with the category in the statement.  In the discrete monoidal category of a
monoid, whose only morphisms are identities, every set of morphisms is a generating set. -/
theorem isGeneratingSet_discrete (M : Type u) [Monoid M] (S : MorphismProperty (Discrete M)) :
    IsGeneratingSet S :=
  isGeneratingSet_mono bot_le (isGeneratingSet_bot_discrete M)

/-- Non-example, with the category in the statement.  In the skeletal semion category
`SemionSkel` the tensor product of objects is associative on the nose, the associativity
isomorphism of the non-trivial object is `-1`, and an empty set of morphisms is not a
generating set. -/
theorem not_isGeneratingSet_semionSkel :
    (∀ x y z : SemionSkel, (x ⊗ y) ⊗ z = x ⊗ (y ⊗ z)) ∧
    SemionSkel.scalar (α_ (⟨1⟩ : SemionSkel) ⟨1⟩ ⟨1⟩).hom = -1 ∧
    ∀ S : MorphismProperty SemionSkel, S = ⊥ → ¬ IsGeneratingSet S :=
  ⟨SemionSkel.tensorObj_assoc, SemionSkel.scalar_associator_one,
    fun _ hS => hS ▸ not_isGeneratingSet_bot_semion⟩

end Explicit

end TensorCat.GeneratingSetSanity
