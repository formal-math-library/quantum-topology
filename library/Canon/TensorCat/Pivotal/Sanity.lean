import Canon.TensorCat.Pivotal
import Canon.Lemmas.TensorCat.VecTrace
import Canon.Lemmas.TensorCat.PointedSkelRigid
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.TensorCat.PivotalCyclic
import Canon.Lemmas.TensorCat.TwistedPairs
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Data.ZMod.Basic

/-!
# Tests for pivotal categories, traces and dimensions

General properties come first: the traces are cyclic, the dimension of the unit object is the
identity, the pivotal isomorphism of a dual object is the inverse of the mate of that of the
object, the mate of an endomorphism has the two traces exchanged, and in a spherical category
traces and dimensions are multiplicative and invariant under duality. In a preadditive
category the traces are additive, linear over the scalars, and additive on direct sums, and
the dimension of a direct sum is the sum of the dimensions.

Two families of examples are used.

* Finite-dimensional vector spaces `FGModuleCat K`. They have exactly one pivotal structure,
  the canonical isomorphism from a space to its double dual; both traces are the trace of
  linear algebra and the dimension is the dimension of the space.
* The pointed category `TensorCat.PointedSkel k A` of a group `A`: its objects are the elements
  of `A`, its morphisms are scalars, and its pivotal structures are the characters `A →* kˣ`.
  For the pivotal structure with scalars `t(a)`, the left trace of a scalar `f` at the object
  `a` is `t(a)⁻¹ f` and the right trace is `t(a) f`, so the category is spherical exactly when
  `t² = 1`.

A third example, `TensorCat.TwistedPairs`, shows that sphericality is a condition on all
endomorphisms and not only on dimensions: all its dimensions are the identity, and it is not
spherical.
-/

namespace CategoryTheory

namespace PivotalSanity

open MonoidalCategory TensorCat PivotalCategoryB

universe w v u

/-! ### General properties -/

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The quantum trace is cyclic up to a double dual: for `c : V ⟶ W` and `a : W ⟶ Vᘁᘁ`, the
quantum traces of `c ≫ a` and of `a ≫ cᘁᘁ` agree. -/
theorem quantumTrace_comp_comm {V W : C} (c : V ⟶ W) (a : W ⟶ ((Vᘁ : C)ᘁ : C)) :
    quantumTraceB (c ≫ a) = quantumTraceB (a ≫ (cᘁ)ᘁ) := by
  have h2 := coevaluation_comp_rightAdjointMate c
  have h3 := rightAdjointMate_comp_evaluation (cᘁ)
  dsimp only [quantumTraceB]
  calc η_ V (Vᘁ : C) ≫ (c ≫ a) ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)
      = (η_ V (Vᘁ : C) ≫ c ▷ (Vᘁ : C)) ≫ a ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) := by
        simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
    _ = η_ W (Wᘁ : C) ≫ (W ◁ cᘁ ≫ a ▷ (Vᘁ : C)) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) := by
        rw [← h2]
        simp only [Category.assoc]
    _ = η_ W (Wᘁ : C) ≫ a ▷ (Wᘁ : C) ≫ ((Vᘁ : C)ᘁ : C) ◁ cᘁ ≫
          ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) := by
        rw [whisker_exchange]
        simp only [Category.assoc]
    _ = η_ W (Wᘁ : C) ≫ (a ≫ (cᘁ)ᘁ) ▷ (Wᘁ : C) ≫ ε_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C) := by
        rw [← h3]
        simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]

/-- The quantum trace is additive. -/
theorem quantumTrace_add [Preadditive C] [MonoidalPreadditive C] {X : C}
    (a b : X ⟶ ((Xᘁ : C)ᘁ : C)) : quantumTraceB (a + b) = quantumTraceB a + quantumTraceB b := by
  simp [quantumTraceB]

/-- The canonical comparison of double duals is an isomorphism. -/
theorem isIso_doubleDualTensorHom (X Y : C) : IsIso (doubleDualTensorHom X Y) := by
  have : IsIso ((rightDualTensorIso X Y).invᘁ) :=
    ⟨⟨(rightDualTensorIso X Y).homᘁ,
      by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id],
      by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]⟩⟩
  unfold doubleDualTensorHom
  infer_instance

/-- The quantum trace of a morphism `c : X ⊗ Y ⟶ (X ⊗ Y)ᘁᘁ` which the canonical comparison of
double duals turns into a tensor product `a ⊗ b` is the quantum trace of `a` followed by the
quantum trace of `b`, an endomorphism of the unit object, acting on the right. -/
theorem quantumTrace_tensor {X Y : C} (a : X ⟶ ((Xᘁ : C)ᘁ : C)) (b : Y ⟶ ((Yᘁ : C)ᘁ : C))
    (c : X ⊗ Y ⟶ (((X ⊗ Y)ᘁ : C)ᘁ : C)) (h : c ≫ doubleDualTensorHom X Y = a ⊗ₘ b) :
    quantumTraceB c = quantumTraceB (a ≫ (ρ_ ((Xᘁ : C)ᘁ : C)).inv ≫
      ((Xᘁ : C)ᘁ : C) ◁ quantumTraceB b ≫ (ρ_ ((Xᘁ : C)ᘁ : C)).hom) :=
  Pivotal.RigidDuals.loop_tensor a b c h

/-- When the endomorphisms of the unit object are the scalars, the quantum trace of a tensor
product is the product of the quantum traces. -/
theorem endScalar_quantumTrace_tensor (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (h : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X Y : C}
    (a : X ⟶ ((Xᘁ : C)ᘁ : C)) (b : Y ⟶ ((Yᘁ : C)ᘁ : C))
    (c : X ⊗ Y ⟶ (((X ⊗ Y)ᘁ : C)ᘁ : C)) (hc : c ≫ doubleDualTensorHom X Y = a ⊗ₘ b) :
    endScalar k (quantumTraceB c) =
      endScalar k (quantumTraceB a) * endScalar k (quantumTraceB b) := by
  have h1 : ∀ (s : k) (a : X ⟶ ((Xᘁ : C)ᘁ : C)), quantumTraceB (s • a) = s • quantumTraceB a :=
    fun s a => by simp [quantumTraceB]
  rw [quantumTrace_tensor a b c hc]
  conv_lhs => rw [← endScalar_smul_id_eq h (quantumTraceB b)]
  rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Iso.inv_hom_id, Linear.comp_smul, Category.comp_id, h1,
    endScalar_smul h, mul_comm]

variable [PivotalCategoryB C]

/-- The right trace of `f` is the quantum trace of `f` followed by the pivotal isomorphism. -/
theorem rightTrace_eq_quantumTrace {X : C} (f : X ⟶ X) :
    rightTrace f = quantumTraceB (f ≫ (pivotalIso X).hom) :=
  rfl

/-- The quantum trace of a morphism `a : X ⟶ Xᘁᘁ` is the right trace of `a` followed by the
inverse of the pivotal isomorphism. -/
theorem quantumTrace_eq_rightTrace {X : C} (a : X ⟶ ((Xᘁ : C)ᘁ : C)) :
    quantumTraceB a = rightTrace (a ≫ (pivotalIso X).inv) := by
  unfold rightTrace quantumTraceB
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The left trace is cyclic: `tr_L(f g) = tr_L(g f)`, also for morphisms between two
different objects. -/
theorem leftTrace_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    leftTrace (f ≫ g) = leftTrace (g ≫ f) := by
  have h1 : (pivotalIso X).inv ≫ f = (fᘁ)ᘁ ≫ (pivotalIso Y).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact pivotalIso_naturality f
  have h2 := coevaluation_comp_rightAdjointMate (fᘁ)
  have h3 := rightAdjointMate_comp_evaluation f
  dsimp only [leftTrace]
  calc η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ((pivotalIso X).inv ≫ f ≫ g) ≫ ε_ X (Xᘁ : C)
      = (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (fᘁ)ᘁ) ≫
          (Xᘁ : C) ◁ ((pivotalIso Y).inv ≫ g) ≫ ε_ X (Xᘁ : C) := by
        rw [← Category.assoc (pivotalIso X).inv, h1]
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    _ = η_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ (fᘁ ▷ ((Yᘁ : C)ᘁ : C) ≫
          (Xᘁ : C) ◁ ((pivotalIso Y).inv ≫ g)) ≫ ε_ X (Xᘁ : C) := by
        rw [h2]
        simp only [Category.assoc]
    _ = η_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ (Yᘁ : C) ◁ ((pivotalIso Y).inv ≫ g) ≫
          fᘁ ▷ X ≫ ε_ X (Xᘁ : C) := by
        rw [← whisker_exchange]
        simp only [Category.assoc]
    _ = η_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ (Yᘁ : C) ◁ ((pivotalIso Y).inv ≫ g ≫ f) ≫
          ε_ Y (Yᘁ : C) := by
        rw [h3]
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]

/-- The right trace is cyclic: `tr_R(f g) = tr_R(g f)`, also for morphisms between two
different objects. -/
theorem rightTrace_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    rightTrace (f ≫ g) = rightTrace (g ≫ f) := by
  rw [rightTrace_eq_quantumTrace, rightTrace_eq_quantumTrace, Category.assoc,
    quantumTrace_comp_comm, Category.assoc, ← pivotalIso_naturality, Category.assoc]

/-- The dimension is invariant under isomorphism. -/
theorem dim_eq_of_iso {X Y : C} (e : X ≅ Y) : dim X = dim Y := by
  unfold dim
  rw [← e.hom_inv_id, leftTrace_comp_comm, e.inv_hom_id]

/-- The right trace of the identity is invariant under isomorphism; in particular it is the
same for an object and its double dual. -/
theorem rightTrace_id_doubleDual (X : C) :
    rightTrace (𝟙 ((Xᘁ : C)ᘁ : C)) = rightTrace (𝟙 X) := by
  rw [← (pivotalIso X).inv_hom_id, rightTrace_comp_comm, (pivotalIso X).hom_inv_id]

/-- In a spherical category the dimension is also the right trace of the identity. -/
theorem dim_eq_rightTrace_id [IsSpherical C] (X : C) : dim X = rightTrace (𝟙 X) :=
  IsSpherical.leftTrace_eq_rightTrace (𝟙 X)

/-- In a pivotal category the right dual of an object is also a left dual of it. -/
theorem nonempty_exactPairing_rightDual (X : C) : Nonempty (ExactPairing (Xᘁ : C) X) :=
  ⟨exactPairingCongrRight (pivotalIso X)⟩

/-- A pivotal category is rigid: every object also has a left dual. -/
theorem nonempty_leftRigidCategory : Nonempty (LeftRigidCategory C) :=
  ⟨{ leftDual := fun X =>
      { leftDual := (Xᘁ : C), exact := exactPairingCongrRight (pivotalIso X) } }⟩

/-- The dimension of the unit object is the identity. -/
theorem dim_unit : dim (𝟙_ C) = 𝟙 (𝟙_ C) :=
  Pivotal.RigidDuals.loop_left_unit (fun X : C => pivotalIso X)
    (fun f => pivotalIso_naturality f) (fun X Y => pivotalIso_tensor X Y)

/-- The dimension of the double dual of an object is the dimension of the object. -/
theorem dim_doubleDual (X : C) : dim ((Xᘁ : C)ᘁ : C) = dim X :=
  (dim_eq_of_iso (pivotalIso X)).symm

/-- The pivotal isomorphism of a dual object is the inverse of the mate of the pivotal
isomorphism of the object. -/
theorem pivotalIso_rightDual_inv (X : C) :
    (pivotalIso (Xᘁ : C)).inv = ((pivotalIso X).hom)ᘁ :=
  Pivotal.RigidDuals.inv_rightDual (fun X : C => pivotalIso X)
    (fun f => pivotalIso_naturality f) (fun X Y => pivotalIso_tensor X Y) X

/-- The pivotal isomorphism of a double dual is the double mate of the pivotal isomorphism of
the object. -/
theorem pivotalIso_doubleDual_hom (X : C) :
    (pivotalIso ((Xᘁ : C)ᘁ : C)).hom = (((pivotalIso X).hom)ᘁ)ᘁ :=
  (cancel_epi (pivotalIso X).hom).1 (pivotalIso_naturality (pivotalIso X).hom)

/-- The left trace of the mate of an endomorphism is the right trace of the endomorphism. -/
theorem leftTrace_rightAdjointMate {X : C} (f : X ⟶ X) : leftTrace (fᘁ) = rightTrace f :=
  Pivotal.RigidDuals.loop_left_rightAdjointMate (fun X : C => pivotalIso X)
    (fun f => pivotalIso_naturality f) (fun X Y => pivotalIso_tensor X Y) f

/-- The right trace of the mate of an endomorphism is the left trace of the endomorphism. -/
theorem rightTrace_rightAdjointMate {X : C} (f : X ⟶ X) : rightTrace (fᘁ) = leftTrace f := by
  have h : (fᘁ)ᘁ = (pivotalIso X).inv ≫ f ≫ (pivotalIso X).hom := by
    rw [pivotalIso_naturality, Iso.inv_hom_id_assoc]
  rw [← leftTrace_rightAdjointMate, h, leftTrace_comp_comm, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The left trace of the double mate of an endomorphism is the left trace of the
endomorphism. -/
theorem leftTrace_rightAdjointMate_rightAdjointMate {X : C} (f : X ⟶ X) :
    leftTrace ((fᘁ)ᘁ) = leftTrace f := by
  rw [leftTrace_rightAdjointMate, rightTrace_rightAdjointMate]

/-- The right trace of the double mate of an endomorphism is the right trace of the
endomorphism. -/
theorem rightTrace_rightAdjointMate_rightAdjointMate {X : C} (f : X ⟶ X) :
    rightTrace ((fᘁ)ᘁ) = rightTrace f := by
  rw [rightTrace_rightAdjointMate, leftTrace_rightAdjointMate]

/-- A pivotal category is spherical exactly when the left trace of every endomorphism is the
left trace of its mate. -/
theorem isSpherical_iff_leftTrace_rightAdjointMate :
    IsSpherical C ↔ ∀ (X : C) (f : X ⟶ X), leftTrace f = leftTrace (fᘁ) :=
  ⟨fun h _ f => (h.leftTrace_eq_rightTrace f).trans (leftTrace_rightAdjointMate f).symm,
    fun h => ⟨fun f => (h _ f).trans (leftTrace_rightAdjointMate f)⟩⟩

/-- The dimension of the dual of an object is the right trace of the identity of the
object. -/
theorem dim_rightDual (X : C) : dim (Xᘁ : C) = rightTrace (𝟙 X) := by
  rw [← leftTrace_rightAdjointMate, rightAdjointMate_id]
  rfl

/-- In a spherical category an object and its dual have the same dimension. -/
theorem dim_rightDual_of_isSpherical [IsSpherical C] (X : C) : dim (Xᘁ : C) = dim X :=
  (dim_rightDual X).trans (IsSpherical.leftTrace_eq_rightTrace (𝟙 X)).symm

/-- The left trace of a tensor product `f ⊗ g` is the left trace of `g` preceded by the left
trace of `f`, an endomorphism of the unit object, acting on the left. -/
theorem leftTrace_tensorHom {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    leftTrace (f ⊗ₘ g) = leftTrace ((λ_ Y).inv ≫ leftTrace f ▷ Y ≫ (λ_ Y).hom ≫ g) :=
  Pivotal.RigidDuals.loop_left_tensorHom (fun X : C => pivotalIso X)
    (fun X Y => pivotalIso_tensor X Y) f g

/-- The right trace of a tensor product `f ⊗ g` is the right trace of `f` followed by the
right trace of `g`, an endomorphism of the unit object, acting on the right. -/
theorem rightTrace_tensorHom {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    rightTrace (f ⊗ₘ g) = rightTrace (f ≫ (ρ_ X).inv ≫ X ◁ rightTrace g ≫ (ρ_ X).hom) :=
  Pivotal.RigidDuals.loop_right_tensorHom (fun X : C => pivotalIso X)
    (fun X Y => pivotalIso_tensor X Y) f g

/-- In a spherical category the trace of a tensor product is the product of the traces. -/
theorem leftTrace_tensorHom_of_isSpherical [IsSpherical C] {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    leftTrace (f ⊗ₘ g) = leftTrace f ≫ leftTrace g := by
  have h : ∀ s : 𝟙_ C ⟶ 𝟙_ C,
      leftTrace (f ≫ (ρ_ X).inv ≫ X ◁ s ≫ (ρ_ X).hom) = leftTrace f ≫ s :=
    Pivotal.RigidDuals.loop_left_comp_rightUnitor_conj (fun X : C => pivotalIso X) f
  rw [IsSpherical.leftTrace_eq_rightTrace (f ⊗ₘ g), rightTrace_tensorHom,
    ← IsSpherical.leftTrace_eq_rightTrace, h, ← IsSpherical.leftTrace_eq_rightTrace]

/-- In a spherical category the dimension of a tensor product is the product of the
dimensions. -/
theorem dim_tensor_of_isSpherical [IsSpherical C] (X Y : C) : dim (X ⊗ Y) = dim X ≫ dim Y := by
  unfold dim
  rw [← leftTrace_tensorHom_of_isSpherical, id_tensorHom_id]

end General

/-! ### Additivity and linearity -/

section Additive

open Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C]

/-- The left trace is additive. -/
theorem leftTrace_add {X : C} (f g : X ⟶ X) :
    leftTrace (f + g) = leftTrace f + leftTrace g :=
  PivotalCategoryB.leftTrace_add f g

/-- The right trace is additive. -/
theorem rightTrace_add {X : C} (f g : X ⟶ X) :
    rightTrace (f + g) = rightTrace f + rightTrace g :=
  PivotalCategoryB.rightTrace_add f g

/-- The left trace is linear over the ring of scalars of a linear pivotal category. -/
theorem leftTrace_smul {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C] (c : k)
    {X : C} (f : X ⟶ X) : leftTrace (c • f) = c • leftTrace f :=
  PivotalCategoryB.leftTrace_smul c f

/-- The right trace is linear over the ring of scalars of a linear pivotal category. -/
theorem rightTrace_smul {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C] (c : k)
    {X : C} (f : X ⟶ X) : rightTrace (c • f) = c • rightTrace f :=
  PivotalCategoryB.rightTrace_smul c f

/-- The left trace is additive on direct sums: the left trace of `f ⊕ g` is the sum of the
left traces of `f` and `g`. -/
theorem leftTrace_biprod_map [HasBinaryBiproducts C] {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    leftTrace (biprod.map f g) = leftTrace f + leftTrace g := by
  rw [biprod.map_eq, leftTrace_add, leftTrace_comp_comm, leftTrace_comp_comm biprod.snd,
    Category.assoc, Category.assoc, biprod.inl_fst, biprod.inr_snd, Category.comp_id,
    Category.comp_id]

/-- The right trace is additive on direct sums: the right trace of `f ⊕ g` is the sum of the
right traces of `f` and `g`. -/
theorem rightTrace_biprod_map [HasBinaryBiproducts C] {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    rightTrace (biprod.map f g) = rightTrace f + rightTrace g := by
  rw [biprod.map_eq, rightTrace_add, rightTrace_comp_comm, rightTrace_comp_comm biprod.snd,
    Category.assoc, Category.assoc, biprod.inl_fst, biprod.inr_snd, Category.comp_id,
    Category.comp_id]

/-- The dimension is additive on direct sums. -/
theorem dim_biprod [HasBinaryBiproducts C] (X Y : C) : dim (X ⊞ Y) = dim X + dim Y := by
  have h : biprod.map (𝟙 X) (𝟙 Y) = 𝟙 (X ⊞ Y) := by ext <;> simp
  unfold dim
  rw [← leftTrace_biprod_map, h]

end Additive

section Scalar

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (k : Type w) [Field k] [Preadditive C] [Linear k C] [PivotalCategoryB C]

/-- When the endomorphisms of the unit object are the scalars, the left trace is its scalar
trace times the identity of the unit object. -/
theorem scalarTrace_smul_id (h : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X : C}
    (f : X ⟶ X) : scalarTrace k f • 𝟙 (𝟙_ C) = leftTrace f :=
  endScalar_smul_id_eq h (leftTrace f)

/-- When the endomorphisms of the unit object are the scalars, the dimension is its scalar
dimension times the identity of the unit object. -/
theorem scalarDim_smul_id (h : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) :
    scalarDim k X • 𝟙 (𝟙_ C) = dim X :=
  endScalar_smul_id_eq h (dim X)

/-- The scalar trace is `0` when the left trace is not a scalar multiple of the identity of
the unit object. -/
theorem scalarTrace_eq_zero {X : C} (f : X ⟶ X)
    (h : ¬ ∃ a : k, a • 𝟙 (𝟙_ C) = leftTrace f) : scalarTrace k f = 0 := by
  unfold scalarTrace endScalar
  rw [dif_neg]
  rintro ⟨a, ha, -⟩
  exact h ⟨a, ha⟩

/-- When the endomorphisms of the unit object are the scalars, the scalar dimension of the
unit object is `1`. -/
theorem scalarDim_unit (h : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    scalarDim k (𝟙_ C) = 1 := by
  unfold scalarDim
  rw [dim_unit]
  exact endScalar_id k (id_ne_zero_of_bijective_algebraMap h)

/-- In a spherical category an object and its dual have the same scalar dimension. -/
theorem scalarDim_rightDual_of_isSpherical [IsSpherical C] (X : C) :
    scalarDim k (Xᘁ : C) = scalarDim k X := by
  unfold scalarDim
  rw [dim_rightDual_of_isSpherical]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- When the endomorphisms of the unit object are the scalars, the scalar trace of a tensor
product is the product of the scalar traces. -/
theorem scalarTrace_tensorHom (h : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X Y : C}
    (f : X ⟶ X) (g : Y ⟶ Y) :
    scalarTrace k (f ⊗ₘ g) = scalarTrace k f * scalarTrace k g := by
  have h1 : ∀ (c : k) (g : Y ⟶ Y), leftTrace (c • g) = c • leftTrace g := fun c g => by
    simp [leftTrace]
  unfold scalarTrace
  rw [leftTrace_tensorHom]
  conv_lhs => rw [← endScalar_smul_id_eq h (leftTrace f)]
  rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id_assoc, h1, endScalar_smul h]

/-- When the endomorphisms of the unit object are the scalars, the scalar dimension of a
tensor product is the product of the scalar dimensions. -/
theorem scalarDim_tensor (h : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X Y : C) :
    scalarDim k (X ⊗ Y) = scalarDim k X * scalarDim k Y := by
  have h1 := scalarTrace_tensorHom k h (𝟙 X) (𝟙 Y)
  rw [id_tensorHom_id] at h1
  exact h1

end Scalar

/-! ### Finite-dimensional vector spaces -/

section Vec

variable {K : Type u} [Field K]

/-- Finite-dimensional vector spaces have a pivotal structure: the canonical isomorphisms from
the spaces to their double duals. -/
theorem exists_pivotalCategory_vec :
    ∃ P : PivotalCategoryB (FGModuleCat.{u} K), ∀ V : FGModuleCat.{u} K,
      (P.pivotalIso V).hom.hom.hom = Module.Dual.eval K V :=
  ⟨{ pivotalIso := fun V => fgModuleCatDoubleDualIso K V
     pivotalIso_naturality := fun f => fgModuleCatDoubleDualIso_naturality K f
     pivotalIso_tensor := fun X Y => fgModuleCatDoubleDualIso_tensor K X Y },
    fun _ => rfl⟩

/-- For finite-dimensional vector spaces the canonical comparison of double duals sends the
evaluation at a tensor `x ⊗ y` to the tensor product of the evaluations at `x` and at `y`. -/
theorem doubleDualTensorHom_vec (V W : FGModuleCat.{u} K) :
    (fgModuleCatDoubleDualIso K (V ⊗ W)).hom ≫ doubleDualTensorHom V W =
      (fgModuleCatDoubleDualIso K V).hom ⊗ₘ (fgModuleCatDoubleDualIso K W).hom :=
  fgModuleCatDoubleDualIso_tensor K V W

variable [PivotalCategoryB (FGModuleCat.{u} K)]

/-- Finite-dimensional vector spaces have only one pivotal structure: the pivotal isomorphism
of a space is its canonical isomorphism to the double dual. -/
theorem pivotalIso_vec (V : FGModuleCat.{u} K) :
    pivotalIso V = fgModuleCatDoubleDualIso K V :=
  fgModuleCat_doubleDualIso_unique K (fun V => pivotalIso V)
    (fun f => pivotalIso_naturality f) (fun X Y => pivotalIso_tensor X Y) V

/-- The pivotal isomorphism of a finite-dimensional vector space is the evaluation map to the
double dual, which sends a vector to the evaluation at this vector. -/
theorem pivotalIso_vec_hom (V : FGModuleCat.{u} K) :
    (pivotalIso V).hom.hom.hom = Module.Dual.eval K V := by
  rw [pivotalIso_vec]
  rfl

/-- The left trace of an endomorphism of a finite-dimensional vector space is its trace. -/
theorem leftTrace_vec {V : FGModuleCat.{u} K} (f : V ⟶ V) :
    leftTrace f = LinearMap.trace K V f.hom.hom • 𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
  unfold leftTrace
  rw [pivotalIso_vec]
  exact fgModuleCat_loop_left K V f

/-- The right trace of an endomorphism of a finite-dimensional vector space is its trace. -/
theorem rightTrace_vec {V : FGModuleCat.{u} K} (f : V ⟶ V) :
    rightTrace f = LinearMap.trace K V f.hom.hom • 𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
  unfold rightTrace
  rw [pivotalIso_vec]
  exact fgModuleCat_loop_right K V f

/-- Finite-dimensional vector spaces form a spherical category. -/
theorem isSpherical_vec : IsSpherical (FGModuleCat.{u} K) :=
  ⟨fun f => (leftTrace_vec f).trans (rightTrace_vec f).symm⟩

/-- The dimension of a finite-dimensional vector space is its dimension, as a scalar
endomorphism of the ground field. -/
theorem dim_vec (V : FGModuleCat.{u} K) :
    dim V = (Module.finrank K V : K) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
  have h := leftTrace_vec (𝟙 V)
  rw [FGModuleCat.hom_hom_id, LinearMap.trace_id] at h
  exact h

/-- The scalar trace of an endomorphism of a finite-dimensional vector space is its trace. -/
theorem scalarTrace_vec {V : FGModuleCat.{u} K} (f : V ⟶ V) :
    scalarTrace K f = LinearMap.trace K V f.hom.hom := by
  have h1 : 𝟙 (𝟙_ (FGModuleCat.{u} K)) ≠ 0 := fun h =>
    one_ne_zero (α := K) (fgModuleCat_smul_id_unit_injective K
      (show (1 : K) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) = (0 : K) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) by
        rw [h, smul_zero, smul_zero]))
  unfold scalarTrace
  rw [leftTrace_vec f]
  exact endScalar_smul_id K h1 _

/-- The scalar dimension of a finite-dimensional vector space is its dimension. -/
theorem scalarDim_vec (V : FGModuleCat.{u} K) :
    scalarDim K V = (Module.finrank K V : K) := by
  have h := scalarTrace_vec (𝟙 V)
  rw [FGModuleCat.hom_hom_id, LinearMap.trace_id] at h
  exact h

/-- The scalar dimension of the space `ℚ³` is `3`. -/
theorem scalarDim_vec_three [PivotalCategoryB (FGModuleCat.{0} ℚ)] :
    scalarDim ℚ (FGModuleCat.of ℚ (Fin 3 → ℚ)) = 3 := by
  rw [scalarDim_vec]
  change ((Module.finrank ℚ (Fin 3 → ℚ) : ℕ) : ℚ) = 3
  rw [Module.finrank_fin_fun]
  norm_num

/-- The quantum trace of a morphism `a : V ⟶ Vᘁᘁ` of finite-dimensional vector spaces is the
trace of `a` followed by the inverse of the pivotal isomorphism. -/
theorem quantumTrace_vec {V : FGModuleCat.{u} K}
    (a : V ⟶ ((Vᘁ : FGModuleCat.{u} K)ᘁ : FGModuleCat.{u} K)) :
    quantumTraceB a =
      LinearMap.trace K V (a ≫ (pivotalIso V).inv).hom.hom • 𝟙 (𝟙_ (FGModuleCat.{u} K)) :=
  (quantumTrace_eq_rightTrace a).trans (rightTrace_vec _)

/-- The dimension of the ground field, the unit object of vector spaces, is the identity. -/
theorem dim_vec_unit : dim (𝟙_ (FGModuleCat.{u} K)) = 𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
  rw [dim_vec]
  change ((Module.finrank K K : ℕ) : K) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) = _
  rw [Module.finrank_self, Nat.cast_one, one_smul]

/-- The dimension of a tensor product of vector spaces is the product of the dimensions. -/
theorem dim_vec_tensor (V W : FGModuleCat.{u} K) : dim (V ⊗ W) = dim V ≫ dim W := by
  rw [dim_vec, dim_vec, dim_vec, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
  change ((Module.finrank K (TensorProduct K V W) : ℕ) : K) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) = _
  rw [Module.finrank_tensorProduct, Nat.cast_mul]

/-- The dimension of the dual of a vector space is the dimension of the space. -/
theorem dim_vec_dual (V : FGModuleCat.{u} K) : dim (Vᘁ : FGModuleCat.{u} K) = dim V := by
  rw [dim_vec, dim_vec]
  change ((Module.finrank K (Module.Dual K V) : ℕ) : K) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) = _
  rw [Subspace.dual_finrank_eq]

end Vec

/-! ### The pointed category of a group -/

section Pointed

variable {k : Type w} [CommRing k] {A : Type u} [Group A]

/-- The pivotal structure of the pointed category of a group `A` given by a character
`χ : A →* kˣ`: the pivotal isomorphism of the object `a` is the scalar `χ(a)`. -/
@[reducible] def pointedPivotal (χ : A →* kˣ) : PivotalCategoryB (PointedSkel k A) where
  pivotalIso X := PointedSkel.scalarIso (inv_inv X.as).symm (χ X.as)
  pivotalIso_naturality {X Y} f := PointedSkel.hom_ext (by
    by_cases h : X.as = Y.as
    · simp [h, mul_comm]
    · simp [PointedSkel.val_eq_zero f h])
  pivotalIso_tensor X Y := PointedSkel.hom_ext (by simp [doubleDualTensorHom])

/-- A family of invertible scalars is the family of pivotal isomorphisms of a pivotal
structure on the pointed category exactly when it is multiplicative. -/
theorem exists_pivotal_pointed_iff (t : A → kˣ) :
    (∃ P : PivotalCategoryB (PointedSkel k A), ∀ X : PointedSkel k A,
        (P.pivotalIso X).hom.1 = t X.as) ↔ ∀ x y : A, t (x * y) = t x * t y := by
  constructor
  · rintro ⟨P, hP⟩ x y
    have h := congrArg Subtype.val (P.pivotalIso_tensor (⟨x⟩ : PointedSkel k A) ⟨y⟩)
    simp only [doubleDualTensorHom, PointedSkel.comp_val, PointedSkel.rightAdjointMate_val,
      PointedSkel.rightDualTensorIso_inv_val, PointedSkel.rightDualTensorIso_hom_val,
      PointedSkel.tensorHom_val, mul_one, hP] at h
    exact Units.ext h
  · intro h
    have h1 : t 1 = 1 := by
      have := h 1 1
      rw [one_mul] at this
      exact (mul_eq_left.mp this.symm)
    exact ⟨pointedPivotal ⟨⟨t, h1⟩, h⟩, fun X => rfl⟩

/-- The quantum trace of a scalar `a : X ⟶ Xᘁᘁ` is that scalar. -/
theorem quantumTrace_pointed {X : PointedSkel k A}
    (a : X ⟶ ((Xᘁ : PointedSkel k A)ᘁ : PointedSkel k A)) : (quantumTraceB a).1 = a.1 := by
  simp [quantumTraceB]

/-- In the pointed category the canonical comparison of double duals is the scalar `1`. -/
theorem doubleDualTensorHom_pointed (X Y : PointedSkel k A) :
    (doubleDualTensorHom X Y).1 = 1 := by
  simp [doubleDualTensorHom]

variable [PivotalCategoryB (PointedSkel k A)]

/-- The scalars of the pivotal isomorphisms of the pointed category are multiplicative. -/
theorem pivotalIso_pointed_tensor (X Y : PointedSkel k A) :
    (pivotalIso (X ⊗ Y)).hom.1 = (pivotalIso X).hom.1 * (pivotalIso Y).hom.1 := by
  have h := congrArg Subtype.val (pivotalIso_tensor X Y)
  simpa [doubleDualTensorHom] using h

/-- The left trace of a scalar `f` at an object of the pointed category is `f` times the
scalar of the inverse of the pivotal isomorphism. -/
theorem leftTrace_pointed {X : PointedSkel k A} (f : X ⟶ X) :
    (leftTrace f).1 = (pivotalIso X).inv.1 * f.1 := by
  simp [leftTrace]

/-- The right trace of a scalar `f` at an object of the pointed category is `f` times the
scalar of the pivotal isomorphism. -/
theorem rightTrace_pointed {X : PointedSkel k A} (f : X ⟶ X) :
    (rightTrace f).1 = (pivotalIso X).hom.1 * f.1 := by
  simp [rightTrace, mul_comm]

/-- The dimension of an object of the pointed category is the scalar of the inverse of its
pivotal isomorphism. -/
theorem dim_pointed (X : PointedSkel k A) : (dim X).1 = (pivotalIso X).inv.1 := by
  simp [dim, leftTrace]

/-- The pointed category is spherical exactly when the scalar of every pivotal isomorphism
squares to `1`. -/
theorem isSpherical_pointed_iff :
    IsSpherical (PointedSkel k A) ↔
      ∀ X : PointedSkel k A, (pivotalIso X).hom.1 * (pivotalIso X).hom.1 = 1 := by
  have hinv : ∀ X : PointedSkel k A, (pivotalIso X).hom.1 * (pivotalIso X).inv.1 = 1 :=
    fun X => congrArg Subtype.val (pivotalIso X).hom_inv_id
  constructor
  · intro h X
    have h' := congrArg Subtype.val (h.leftTrace_eq_rightTrace (𝟙 X))
    rw [leftTrace_pointed, rightTrace_pointed, PointedSkel.id_val, mul_one, mul_one] at h'
    have h'' := hinv X
    rw [h'] at h''
    exact h''
  · intro h
    refine ⟨fun {X} f => PointedSkel.hom_ext ?_⟩
    rw [leftTrace_pointed, rightTrace_pointed]
    have h' : (pivotalIso X).inv.1 = (pivotalIso X).hom.1 := by
      calc (pivotalIso X).inv.1
          = (pivotalIso X).hom.1 * (pivotalIso X).hom.1 * (pivotalIso X).inv.1 := by
            rw [h X, one_mul]
        _ = (pivotalIso X).hom.1 := by rw [mul_assoc, hinv, mul_one]
    rw [h']

/-- Objects of the pointed category with the same label have pivotal isomorphisms with the
same scalar. -/
theorem pivotalIso_pointed_congr {X Y : PointedSkel k A} (h : X.as = Y.as) :
    (pivotalIso X).hom.1 = (pivotalIso Y).hom.1 := by
  have h' := congrArg Subtype.val (pivotalIso_naturality (PointedSkel.ofScalar h (1 : k)))
  simpa using h'.symm

/-- The pivotal isomorphism of the unit object of the pointed category has scalar `1`. -/
theorem pivotalIso_pointed_unit : (pivotalIso (𝟙_ (PointedSkel k A))).hom.1 = 1 := by
  have h1 := pivotalIso_pointed_tensor (𝟙_ (PointedSkel k A)) (𝟙_ (PointedSkel k A))
  rw [pivotalIso_pointed_congr (X := 𝟙_ (PointedSkel k A) ⊗ 𝟙_ (PointedSkel k A))
    (Y := 𝟙_ (PointedSkel k A)) (mul_one _)] at h1
  have h2 : (pivotalIso (𝟙_ (PointedSkel k A))).hom.1 * (pivotalIso (𝟙_ (PointedSkel k A))).inv.1
      = 1 := congrArg Subtype.val (pivotalIso (𝟙_ (PointedSkel k A))).hom_inv_id
  calc (pivotalIso (𝟙_ (PointedSkel k A))).hom.1
      = (pivotalIso (𝟙_ (PointedSkel k A))).hom.1 * (pivotalIso (𝟙_ (PointedSkel k A))).hom.1 *
          (pivotalIso (𝟙_ (PointedSkel k A))).inv.1 := by rw [mul_assoc, h2, mul_one]
    _ = 1 := by rw [← h1, h2]

/-- The pivotal isomorphisms of an object of the pointed category and of its dual have inverse
scalars. -/
theorem pivotalIso_pointed_dual (X : PointedSkel k A) :
    (pivotalIso (Xᘁ : PointedSkel k A)).hom.1 * (pivotalIso X).hom.1 = 1 := by
  rw [← pivotalIso_pointed_tensor, pivotalIso_pointed_congr
    (X := (Xᘁ : PointedSkel k A) ⊗ X) (Y := 𝟙_ (PointedSkel k A)) (inv_mul_cancel _),
    pivotalIso_pointed_unit]

/-- In the pointed category the right trace of the identity of an object is the dimension of
the dual object. -/
theorem rightTrace_id_pointed (X : PointedSkel k A) :
    (rightTrace (𝟙 X)).1 = (dim (Xᘁ : PointedSkel k A)).1 := by
  have h2 : (pivotalIso (Xᘁ : PointedSkel k A)).hom.1 * (pivotalIso (Xᘁ : PointedSkel k A)).inv.1
      = 1 := congrArg Subtype.val (pivotalIso (Xᘁ : PointedSkel k A)).hom_inv_id
  rw [rightTrace_pointed, dim_pointed, PointedSkel.id_val, mul_one]
  calc (pivotalIso X).hom.1
      = (pivotalIso (Xᘁ : PointedSkel k A)).hom.1 * (pivotalIso X).hom.1 *
          (pivotalIso (Xᘁ : PointedSkel k A)).inv.1 := by
        rw [mul_comm (pivotalIso (Xᘁ : PointedSkel k A)).hom.1, mul_assoc, h2, mul_one]
    _ = (pivotalIso (Xᘁ : PointedSkel k A)).inv.1 := by rw [pivotalIso_pointed_dual, one_mul]

/-- The dimension of the unit object of the pointed category is `1`. -/
theorem dim_pointed_unit : (dim (𝟙_ (PointedSkel k A))).1 = 1 := by
  have h2 : (pivotalIso (𝟙_ (PointedSkel k A))).hom.1 * (pivotalIso (𝟙_ (PointedSkel k A))).inv.1
      = 1 := congrArg Subtype.val (pivotalIso (𝟙_ (PointedSkel k A))).hom_inv_id
  rw [pivotalIso_pointed_unit, one_mul] at h2
  rw [dim_pointed, h2]

/-- The dimension of a tensor product in the pointed category is the product of the
dimensions. -/
theorem dim_pointed_tensor (X Y : PointedSkel k A) :
    (dim (X ⊗ Y)).1 = (dim X).1 * (dim Y).1 := by
  have hinv : ∀ Z : PointedSkel k A, (pivotalIso Z).hom.1 * (pivotalIso Z).inv.1 = 1 :=
    fun Z => congrArg Subtype.val (pivotalIso Z).hom_inv_id
  rw [dim_pointed, dim_pointed, dim_pointed]
  calc (pivotalIso (X ⊗ Y)).inv.1
      = ((pivotalIso X).hom.1 * (pivotalIso X).inv.1) *
          ((pivotalIso Y).hom.1 * (pivotalIso Y).inv.1) * (pivotalIso (X ⊗ Y)).inv.1 := by
        rw [hinv, hinv, one_mul, one_mul]
    _ = ((pivotalIso (X ⊗ Y)).hom.1 * (pivotalIso (X ⊗ Y)).inv.1) *
          ((pivotalIso X).inv.1 * (pivotalIso Y).inv.1) := by
        rw [pivotalIso_pointed_tensor]
        ring
    _ = (pivotalIso X).inv.1 * (pivotalIso Y).inv.1 := by rw [hinv, one_mul]

end Pointed

section PointedScalar

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]

/-- Over a field, the scalar trace of a scalar `f` at an object of the pointed category is
`f` times the scalar of the inverse of the pivotal isomorphism. -/
theorem scalarTrace_pointed {X : PointedSkel k A} (f : X ⟶ X) :
    scalarTrace k f = (pivotalIso X).inv.1 * f.1 := by
  have h : leftTrace f = ((pivotalIso X).inv.1 * f.1) • 𝟙 (𝟙_ (PointedSkel k A)) :=
    PointedSkel.hom_ext (by rw [leftTrace_pointed]; simp)
  unfold scalarTrace
  rw [h]
  exact endScalar_smul_id k (PointedSkel.id_ne_zero _) _

/-- Over a field, the scalar dimension of an object of the pointed category is the scalar of
the inverse of its pivotal isomorphism. -/
theorem scalarDim_pointed (X : PointedSkel k A) : scalarDim k X = (pivotalIso X).inv.1 := by
  have h := scalarTrace_pointed (𝟙 X)
  rw [PointedSkel.id_val, mul_one] at h
  exact h

end PointedScalar

/-! ### A pivotal category that is not spherical

The group is `ℤ/3`, the scalars are `ℤ/7`, and the character is `x ↦ 2^x` (`2` is a primitive
cube root of unity modulo `7`). -/

section Example

/-- The unit `2` of `ℤ/7`, a primitive cube root of unity. -/
def two : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

/-- The character `x ↦ 2^x` of `ℤ/3` with values in `(ℤ/7)ˣ`. -/
def chi : Multiplicative (ZMod 3) →* (ZMod 7)ˣ where
  toFun x := two ^ (Multiplicative.toAdd x).val
  map_one' := by decide
  map_mul' := by decide

/-- The pointed category of `ℤ/3` with scalars in `ℤ/7`, as a type of its own, which carries
the pivotal structure of the character `x ↦ 2^x`. -/
def PointedChi : Type := PointedSkel (ZMod 7) (Multiplicative (ZMod 3))

instance pointedChiCategory : Category PointedChi :=
  inferInstanceAs (Category (PointedSkel (ZMod 7) (Multiplicative (ZMod 3))))

instance pointedChiMonoidal : MonoidalCategory PointedChi :=
  inferInstanceAs (MonoidalCategory (PointedSkel (ZMod 7) (Multiplicative (ZMod 3))))

instance pointedChiRigid : RightRigidCategory PointedChi :=
  inferInstanceAs (RightRigidCategory (PointedSkel (ZMod 7) (Multiplicative (ZMod 3))))

instance pointedChiPivotal : PivotalCategoryB PointedChi :=
  pointedPivotal chi

/-- The object of degree `x` of the example category. -/
def ob (x : ZMod 3) : PointedChi :=
  (⟨Multiplicative.ofAdd x⟩ : PointedSkel (ZMod 7) (Multiplicative (ZMod 3)))

/-- The morphism of the example category with a given scalar, from an object to itself. -/
def scalarEnd (x : ZMod 3) (c : ZMod 7) : ob x ⟶ ob x :=
  (PointedSkel.ofScalar rfl c :
    (⟨Multiplicative.ofAdd x⟩ : PointedSkel (ZMod 7) (Multiplicative (ZMod 3))) ⟶ ⟨_⟩)

/-- The scalar of a morphism of the example category. -/
def scalarOf {X Y : PointedChi} (f : X ⟶ Y) : ZMod 7 :=
  Subtype.val (p := fun c : ZMod 7 =>
    c ∈ PointedSkel.homSubmodule (k := ZMod 7) (A := Multiplicative (ZMod 3)) X Y) f

/-- The left trace of the identity of the object of degree `1` is `2⁻¹ = 4`. -/
theorem leftTrace_ob_one : scalarOf (leftTrace (𝟙 (ob 1))) = 4 := by
  decide

/-- The right trace of the identity of the object of degree `1` is `2`. -/
theorem rightTrace_ob_one : scalarOf (rightTrace (𝟙 (ob 1))) = 2 := by
  decide

/-- The dimensions of the three objects: `1`, `4` and `2`. -/
theorem dim_ob_values :
    scalarOf (dim (ob 0)) = 1 ∧ scalarOf (dim (ob 1)) = 4 ∧ scalarOf (dim (ob 2)) = 2 := by
  decide

/-- The traces of the scalar `3` at the object of degree `2`: on the left `2 · 3 = 6`, on
the right `4 · 3 = 5`. -/
theorem traces_ob_two :
    scalarOf (leftTrace (scalarEnd 2 3)) = 6 ∧ scalarOf (rightTrace (scalarEnd 2 3)) = 5 := by
  decide

/-- The quantum trace of the pivotal isomorphism of the object of degree `1` is `2`, and the
quantum trace of three times it is `6`. -/
theorem quantumTrace_ob_one :
    scalarOf (quantumTraceB (pivotalIso (ob 1)).hom) = 2 ∧
      scalarOf (quantumTraceB (scalarEnd 1 3 ≫ (pivotalIso (ob 1)).hom)) = 6 := by
  decide

/-- The example is not spherical. -/
theorem not_isSpherical_pointedChi : ¬ IsSpherical PointedChi := by
  intro h
  have h' := congrArg scalarOf (h.leftTrace_eq_rightTrace (𝟙 (ob 1)))
  revert h'
  decide

/-- The constant scalars `2` do not form a pivotal structure on the pointed category of `ℤ/3`
over `ℤ/7`: they are not multiplicative. -/
theorem not_exists_pivotal_const :
    ¬ ∃ P : PivotalCategoryB (PointedSkel (ZMod 7) (Multiplicative (ZMod 3))),
        ∀ X, (P.pivotalIso X).hom.1 = 2 := by
  rintro ⟨P, hP⟩
  have h := @pivotalIso_pointed_tensor _ _ _ _ P (⟨1⟩ : PointedSkel (ZMod 7) _) ⟨1⟩
  rw [hP, hP] at h
  revert h
  decide

end Example

section Twisted

/-- With any pivotal structure the category of twisted pairs is not spherical, although the left
and the right trace of every identity agree: at the odd object the two traces of the
endomorphism `(true, false)` are `(false, true)` and `(true, false)`. -/
theorem not_isSpherical_twistedPairs [PivotalCategoryB TwistedPairs] :
    ¬ IsSpherical TwistedPairs := by
  intro h
  let a : TwistedPairs := ⟨true⟩
  let f : a ⟶ a := ⟨(true, false), rfl⟩
  have h1 := congrArg TwistedPairs.Hom.val (pivotalIso a).hom_inv_id
  have h2 := congrArg TwistedPairs.Hom.val (h.leftTrace_eq_rightTrace f)
  change TwistedPairs.mul (pivotalIso a).hom.val (pivotalIso a).inv.val = (true, true) at h1
  change TwistedPairs.mul (true, true) (TwistedPairs.mul
      (_root_.Prod.swap (TwistedPairs.mul (pivotalIso a).inv.val (true, false))) (true, true)) =
    TwistedPairs.mul (true, true) (TwistedPairs.mul
      (TwistedPairs.mul (true, false) (pivotalIso a).hom.val) (true, true)) at h2
  revert h1 h2
  generalize (pivotalIso a).hom.val = p
  generalize (pivotalIso a).inv.val = q
  revert p q
  decide

end Twisted

end PivotalSanity

end CategoryTheory
