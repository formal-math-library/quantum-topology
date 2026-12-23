/-
Tests for the negligible tensor ideal.
-/
import Canon.TensorCat.NegligibleIdeal
import Canon.Lemmas.Checks.NegligibleMorphism
import Canon.Lemmas.TensorCat.TensorIdeal
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.TensorCat.AdditiveSpherical
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.Hopf.FDRep.Pivotal
import Canon.Lemmas.Hopf.FDRepPivotal
import Canon.Lemmas.Hopf.Adjoint
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Contraction

/-!
# Tests for `CategoryTheory.TensorIdeal.negligible`

The negligible ideal is determined by its members: a tensor ideal whose members are exactly the
negligible morphisms is the negligible ideal, and without such an ideal the negligible ideal is
zero.  Its members are always negligible.  In a spherical category the members are exactly the
negligible morphisms of Barrett–Westbury and Etingof–Ostrik, which form a tensor ideal there,
and the ideal contains every tensor ideal made of negligible morphisms.  The side of the trace
does not matter: the negligible morphisms of the right trace form a tensor ideal exactly when
those of the left trace do, and the ideal is the same.  The negligible ideal is contained in the
ideal `ofTrace` of the left trace, and equal to it when the negligible morphisms form a tensor
ideal.  Between direct sums of indecomposable objects the members are the matrices without an
isomorphism of objects of non-zero dimension, and the quotient by the ideal is non-degenerate.
In a non-degenerate category the negligible ideal is zero; an object whose identity is a
member has dimension zero, and for an object whose endomorphisms are scalars the converse holds
in a spherical category; the identity of the unit object is a member only in the zero category.

The ideal `ofTrace` of an arbitrary cyclic trace is tested first: its members have trace zero
against every morphism in the opposite direction, and it is the largest tensor ideal with this
property.

Three examples.  For the ground field itself as Hopf algebra, that is, for vector spaces, the
negligible ideal is zero.  For the group algebra of the group of order two over a field of
characteristic two the identity of the regular representation is a non-zero member (every
endomorphism of a projective representation has trace zero), while the identity of the trivial
representation is not a member: the ideal is neither zero nor everything.  In the linear
category of the ordered group of the integers the morphism from `0` to `1` is a non-zero member
although every object has dimension one: a negligible morphism need not factor through an
object of dimension zero.
-/

namespace CategoryTheory

namespace TensorIdeal

section OfTraceTests

universe w' w v u

open MonoidalCategory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {M : Type w'} [AddCommGroup M] [Module k M]
  (tr : ∀ X : C, (X ⟶ X) →ₗ[k] M)
  (hcyc : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))

/-- Membership in the ideal of a cyclic trace, spelled out. -/
theorem mem_ofTrace_iff {X Y : C} (f : X ⟶ Y) :
    f ∈ (ofTrace tr hcyc).hom X Y ↔
      ∀ (W Z : C) (g : (W ⊗ Y) ⊗ Z ⟶ (W ⊗ X) ⊗ Z), tr _ ((W ◁ f) ▷ Z ≫ g) = 0 :=
  Iff.rfl

/-- A member of the ideal of a cyclic trace has trace zero against every morphism in the
opposite direction. -/
theorem trace_comp_eq_zero_of_mem_ofTrace {X Y : C} {f : X ⟶ Y}
    (hf : f ∈ (ofTrace tr hcyc).hom X Y) (g : Y ⟶ X) : tr X (f ≫ g) = 0 := by
  have h := hf (𝟙_ C) (𝟙_ C)
    ((ρ_ (𝟙_ C ⊗ Y)).hom ≫ (λ_ Y).hom ≫ g ≫ (λ_ X).inv ≫ (ρ_ (𝟙_ C ⊗ X)).inv)
  have e : (𝟙_ C ◁ f) ▷ 𝟙_ C ≫
        (ρ_ (𝟙_ C ⊗ Y)).hom ≫ (λ_ Y).hom ≫ g ≫ (λ_ X).inv ≫ (ρ_ (𝟙_ C ⊗ X)).inv =
      ((ρ_ (𝟙_ C ⊗ X)).hom ≫ (λ_ X).hom) ≫ ((f ≫ g) ≫ (λ_ X).inv ≫ (ρ_ (𝟙_ C ⊗ X)).inv) := by
    simp
  rw [e, hcyc] at h
  simpa using h

/-- The ideal of a cyclic trace is the largest tensor ideal whose members have trace zero
against every morphism in the opposite direction. -/
theorem le_ofTrace (J : TensorIdeal k C)
    (hJ : ∀ (X Y : C) (f : X ⟶ Y), f ∈ J.hom X Y → ∀ g : Y ⟶ X, tr X (f ≫ g) = 0) (X Y : C) :
    J.hom X Y ≤ (ofTrace tr hcyc).hom X Y := by
  intro f hf W Z g
  exact hJ _ _ _ (J.whiskerRight_mem (J.whiskerLeft_mem W hf) Z) g

/-- If the morphisms with trace zero against every morphism in the opposite direction are
closed under tensoring with objects on both sides, they are exactly the members of the ideal of
the trace. -/
theorem mem_ofTrace_iff_of_whisker_closed
    (hl : ∀ (W X Y : C) (f : X ⟶ Y), (∀ g : Y ⟶ X, tr X (f ≫ g) = 0) →
      ∀ g : W ⊗ Y ⟶ W ⊗ X, tr (W ⊗ X) (W ◁ f ≫ g) = 0)
    (hr : ∀ (Z X Y : C) (f : X ⟶ Y), (∀ g : Y ⟶ X, tr X (f ≫ g) = 0) →
      ∀ g : Y ⊗ Z ⟶ X ⊗ Z, tr (X ⊗ Z) (f ▷ Z ≫ g) = 0)
    {X Y : C} (f : X ⟶ Y) :
    f ∈ (ofTrace tr hcyc).hom X Y ↔ ∀ g : Y ⟶ X, tr X (f ≫ g) = 0 :=
  ⟨fun hf => trace_comp_eq_zero_of_mem_ofTrace tr hcyc hf,
    fun hf W Z g => hr Z _ _ (W ◁ f) (hl W X Y f hf) g⟩

end OfTraceTests

section Tests

universe w v u

open MonoidalCategory

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Nothing is chosen in the definition: a tensor ideal whose members are exactly the negligible
morphisms, those with left trace zero against every morphism in the opposite direction, is the
negligible ideal. -/
theorem eq_negligible_of_mem_iff (J : TensorIdeal k C)
    (hJ : ∀ (X Y : C) (f : X ⟶ Y), f ∈ J.hom X Y ↔
      ∀ g : Y ⟶ X, PivotalCategoryB.leftTrace (f ≫ g) = 0) :
    J = negligible k C :=
  (negligible_eq_of_forall_mem_iff J hJ).symm

/-- The default: when the negligible morphisms are not the members of any tensor ideal, the only
members of the negligible ideal are the zero morphisms. -/
theorem mem_negligible_iff_eq_zero_of_not_exists
    (h : ¬ ∃ J : TensorIdeal k C, ∀ (X Y : C) (f : X ⟶ Y), f ∈ J.hom X Y ↔
      ∀ g : Y ⟶ X, PivotalCategoryB.leftTrace (f ≫ g) = 0)
    {X Y : C} (f : X ⟶ Y) : f ∈ (negligible k C).hom X Y ↔ f = 0 := by
  rw [negligible_eq_bot_of_not_exists h, mem_bot_iff]

/-- A member of the negligible ideal is a negligible morphism: its composite with any morphism
in the opposite direction has left trace zero. -/
theorem leftTrace_comp_eq_zero_of_mem_negligible {X Y : C} {f : X ⟶ Y}
    (hf : f ∈ (negligible k C).hom X Y) (g : Y ⟶ X) :
    PivotalCategoryB.leftTrace (f ≫ g) = 0 :=
  leftTrace_comp_of_mem_negligible hf g

/-- In a spherical category the members of the negligible ideal are exactly the negligible
morphisms of the sources: those whose composite with every morphism in the opposite direction
has trace zero. -/
theorem mem_negligible_iff_of_isSpherical [IsSpherical C] {X Y : C} (f : X ⟶ Y) :
    f ∈ (negligible k C).hom X Y ↔ ∀ g : Y ⟶ X, PivotalCategoryB.leftTrace (f ≫ g) = 0 :=
  mem_negligible_iff_forall_leftTrace_comp_eq_zero f

/-- Lemma 2.3 of Etingof and Ostrik: in a spherical category exactly one tensor ideal has the
negligible morphisms for its members.  So the choice in the definition is among one ideal, and the
zero ideal is not taken by default. -/
theorem existsUnique_tensorIdeal_of_isSpherical [IsSpherical C] :
    ∃! J : TensorIdeal k C, ∀ (X Y : C) (f : X ⟶ Y),
      f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, PivotalCategoryB.leftTrace (f ≫ g) = 0 :=
  ⟨negligible k C, fun _ _ => mem_negligible_iff_of_isSpherical k C,
    fun J hJ => eq_negligible_of_mem_iff k C J hJ⟩

/-- Theorem 2.9 of Barrett and Westbury: the quotient of an additive spherical category by the
negligible ideal is a non-degenerate additive spherical category. -/
theorem quotient_negligible_isNonDegenerate [IsAdditiveSpherical k C] :
    IsAdditiveSpherical k (negligible k C).Quotient ∧ IsNonDegenerate (negligible k C).Quotient :=
  ⟨IsAdditiveSpherical.negligible_quotient k C,
    IsAdditiveSpherical.negligible_quotient_isNonDegenerate k C⟩

/-- In a spherical category the negligible morphisms form a tensor ideal: the tensor product of
a negligible morphism with any morphism, on either side, is a member of the negligible ideal,
hence negligible. -/
theorem tensorHom_mem_negligible_of_isSpherical [IsSpherical C] {X Y Z T : C} {f : X ⟶ Y}
    (hf : ∀ g : Y ⟶ X, PivotalCategoryB.leftTrace (f ≫ g) = 0) (b : Z ⟶ T) :
    f ⊗ₘ b ∈ (negligible k C).hom (X ⊗ Z) (Y ⊗ T) ∧
      b ⊗ₘ f ∈ (negligible k C).hom (Z ⊗ X) (T ⊗ Y) :=
  (negligible k C).tensor_mem ((mem_negligible_iff_of_isSpherical k C f).2 hf) b

/-- In a spherical category the negligible ideal contains every tensor ideal made of negligible
morphisms. -/
theorem le_negligible_of_isSpherical [IsSpherical C] (J : TensorIdeal k C)
    (hJ : ∀ (X Y : C) (f : X ⟶ Y), f ∈ J.hom X Y →
      ∀ g : Y ⟶ X, PivotalCategoryB.leftTrace (f ≫ g) = 0) (X Y : C) :
    J.hom X Y ≤ (negligible k C).hom X Y :=
  fun f hf => (mem_negligible_iff_of_isSpherical k C f).2 (hJ X Y f hf)

/-- The side of the trace does not matter: the morphisms with left trace zero against every
morphism in the opposite direction form a tensor ideal exactly when those with right trace zero
against every morphism in the opposite direction do. -/
theorem exists_leftTrace_iff_exists_rightTrace :
    (∃ J : TensorIdeal k C, ∀ (X Y : C) (f : X ⟶ Y), f ∈ J.hom X Y ↔
      ∀ g : Y ⟶ X, PivotalCategoryB.leftTrace (f ≫ g) = 0) ↔
    ∃ J : TensorIdeal k C, ∀ (X Y : C) (f : X ⟶ Y), f ∈ J.hom X Y ↔
      ∀ g : Y ⟶ X, PivotalCategoryB.rightTrace (f ≫ g) = 0 :=
  ⟨fun ⟨J, hJ⟩ => ⟨J, J.forall_mem_iff_leftTrace_iff_forall_mem_iff_rightTrace.1 hJ⟩,
    fun ⟨J, hJ⟩ => ⟨J, J.forall_mem_iff_leftTrace_iff_forall_mem_iff_rightTrace.2 hJ⟩⟩

/-- The side of the trace does not matter: when the morphisms with right trace zero against
every morphism in the opposite direction form a tensor ideal, they are the members of the
negligible ideal. -/
theorem mem_negligible_iff_rightTrace_of_exists
    (h : ∃ J : TensorIdeal k C, ∀ (X Y : C) (f : X ⟶ Y), f ∈ J.hom X Y ↔
      ∀ g : Y ⟶ X, PivotalCategoryB.rightTrace (f ≫ g) = 0)
    {X Y : C} (f : X ⟶ Y) :
    f ∈ (negligible k C).hom X Y ↔ ∀ g : Y ⟶ X, PivotalCategoryB.rightTrace (f ≫ g) = 0 := by
  obtain ⟨J, hJ⟩ := h
  rw [negligible_eq_of_forall_mem_iff J
    (J.forall_mem_iff_leftTrace_iff_forall_mem_iff_rightTrace.2 hJ)]
  exact hJ X Y f

/-- The negligible ideal is contained in the ideal `ofTrace` of the left trace, the largest
tensor ideal made of negligible morphisms. -/
theorem negligible_le_ofTrace (X Y : C) :
    (negligible k C).hom X Y ≤
      (ofTrace (k := k) (M := (𝟙_ C ⟶ 𝟙_ C))
        (fun X : C =>
          { toFun := fun f : X ⟶ X => PivotalCategoryB.leftTrace f
            map_add' := fun f g => PivotalCategoryB.leftTrace_add f g
            map_smul' := fun a f => PivotalCategoryB.leftTrace_smul a f })
        (fun f g => PivotalCategoryB.leftTrace_comp_comm f g)).hom X Y :=
  le_ofTrace _ _ (negligible k C)
    (fun _ _ _ hf => leftTrace_comp_eq_zero_of_mem_negligible k C hf) X Y

/-- When the negligible morphisms form a tensor ideal, the negligible ideal is the ideal
`ofTrace` of the left trace: its members are the morphisms all of whose two-sided tensor
multiples are negligible. -/
theorem negligible_eq_ofTrace_of_exists
    (h : ∃ J : TensorIdeal k C, ∀ (X Y : C) (f : X ⟶ Y), f ∈ J.hom X Y ↔
      ∀ g : Y ⟶ X, PivotalCategoryB.leftTrace (f ≫ g) = 0) :
    negligible k C =
      ofTrace (k := k) (M := (𝟙_ C ⟶ 𝟙_ C))
        (fun X : C =>
          { toFun := fun f : X ⟶ X => PivotalCategoryB.leftTrace f
            map_add' := fun f g => PivotalCategoryB.leftTrace_add f g
            map_smul' := fun a f => PivotalCategoryB.leftTrace_smul a f })
        (fun f g => PivotalCategoryB.leftTrace_comp_comm f g) := by
  obtain ⟨J, hJ⟩ := h
  rw [negligible_eq_of_forall_mem_iff J hJ]
  refine ext' fun X Y => le_antisymm (le_ofTrace _ _ J (fun X Y f hf => (hJ X Y f).1 hf) X Y) ?_
  intro f hf
  exact (hJ X Y f).2 (trace_comp_eq_zero_of_mem_ofTrace _ _ hf)

/-- In a non-degenerate category the negligible ideal is zero. -/
theorem negligible_eq_bot_of_isNonDegenerate (h : IsNonDegenerate C) (X Y : C) :
    (negligible k C).hom X Y = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  exact (Submodule.mem_bot k).2
    ((h X Y).1 f (leftTrace_comp_eq_zero_of_mem_negligible k C hf))

/-- An object whose identity is a member of the negligible ideal has dimension zero. -/
theorem dim_eq_zero_of_id_mem_negligible {X : C} (h : 𝟙 X ∈ (negligible k C).hom X X) :
    PivotalCategoryB.dim X = 0 := by
  have := leftTrace_comp_eq_zero_of_mem_negligible k C h (𝟙 X)
  simpa [PivotalCategoryB.dim] using this

/-- Non-example: the identity of an object of non-zero dimension is not a member. -/
theorem id_not_mem_negligible_of_dim_ne_zero {X : C} (h : PivotalCategoryB.dim X ≠ 0) :
    𝟙 X ∉ (negligible k C).hom X X :=
  fun hX => h (dim_eq_zero_of_id_mem_negligible k C hX)

/-- In a spherical category, an object all of whose endomorphisms are scalar multiples of the
identity has a negligible identity exactly when its dimension is zero. -/
theorem id_mem_negligible_iff_dim_eq_zero [IsSpherical C] {X : C}
    (hX : ∀ g : X ⟶ X, ∃ c : k, g = c • 𝟙 X) :
    𝟙 X ∈ (negligible k C).hom X X ↔ PivotalCategoryB.dim X = 0 := by
  refine ⟨dim_eq_zero_of_id_mem_negligible k C, fun h => ?_⟩
  rw [mem_negligible_iff_of_isSpherical]
  intro g
  obtain ⟨c, rfl⟩ := hX g
  rw [Category.id_comp, PivotalCategoryB.leftTrace_smul]
  change c • PivotalCategoryB.dim X = 0
  rw [h, smul_zero]

/-- The identity of the unit object is a member of the negligible ideal only when it is zero,
that is, only in the zero category. -/
theorem id_tensorUnit_mem_negligible_iff :
    𝟙 (𝟙_ C) ∈ (negligible k C).hom (𝟙_ C) (𝟙_ C) ↔ 𝟙 (𝟙_ C) = 0 := by
  constructor
  · intro h
    have h0 := dim_eq_zero_of_id_mem_negligible k C h
    have := PivotalCategoryB.isIso_dim_unit (C := C)
    have e : PivotalCategoryB.dim (𝟙_ C) ≫ inv (PivotalCategoryB.dim (𝟙_ C)) = 0 := by
      have := congrArg (fun t => t ≫ inv (PivotalCategoryB.dim (𝟙_ C))) h0
      simpa using this
    exact (IsIso.hom_inv_id (PivotalCategoryB.dim (𝟙_ C))).symm.trans e
  · intro h
    rw [h]
    exact Submodule.zero_mem _

end Tests

section Indecomposable

universe w v u

open MonoidalCategory Limits

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Lemma 2.2 of Etingof and Ostrik: in a spherical category over an algebraically closed field a
morphism between direct sums of indecomposable objects is a member of the negligible ideal exactly
when none of its components is an isomorphism of objects of non-zero dimension. -/
theorem mem_negligible_iff_components {k : Type w} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
    {I J : Type} [Finite I] [Finite J] {X : I → C} {Y : J → C}
    [∀ i, Module.Finite k (X i ⟶ X i)] (hX : ∀ i, Indecomposable (X i))
    (hY : ∀ j, Indecomposable (Y j)) (f : ⨁ X ⟶ ⨁ Y) :
    f ∈ (negligible k C).hom _ _ ↔
      ∀ i j, ¬ IsIso (biproduct.ι X i ≫ f ≫ biproduct.π Y j) ∨ PivotalCategoryB.dim (X i) = 0 :=
  Checks.mem_negligible_biproduct_iff hX hY f

end Indecomposable

section Examples

universe u

open MonoidalCategory TensorProduct

variable (k : Type u) [Field k]

/-- Over the ground field as Hopf algebra every scalar acts on a representation by scalar
multiplication. -/
theorem groundField_rho_apply (M : Hopf.FDRep k k) (c : k) (v : M.V) : M.ρ c v = c • v := by
  have h := M.ρ.commutes c
  rw [Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [h, Module.algebraMap_end_apply]

/-- Example: in the category of finite-dimensional vector spaces, presented as the
representations of the ground field, the negligible ideal is zero. -/
theorem negligible_eq_bot_groundField (M N : Hopf.FDRep k k) :
    (@negligible k _ (Hopf.FDRep k k) _ _ _ _ _ _ _
      (Hopf.FDRep.pivotalCategory (Hopf.isPivotalElem_one_iff.2 fun _ => rfl))).hom M N = ⊥ := by
  have hpiv : Hopf.IsPivotalElem k (1 : k) := Hopf.isPivotalElem_one_iff.2 fun _ => rfl
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hne
  have hv : ∃ v, f.1 v ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Hopf.FDRep.hom_ext (LinearMap.ext h))
  obtain ⟨v, hv⟩ := hv
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k N.V, φ (f.1 v) ≠ 0 := by
    by_contra h
    push Not at h
    exact hv ((Module.forall_dual_apply_eq_zero_iff k _).1 h)
  let g : N ⟶ M := ⟨dualTensorHom k N.V M.V (φ ⊗ₜ[k] v), fun a => by
    ext w
    simp [groundField_rho_apply, dualTensorHom_apply, smul_smul, mul_comm]⟩
  have h0 : @PivotalCategoryB.leftTrace _ _ _ _ (Hopf.FDRep.pivotalCategory hpiv) _ (f ≫ g) = 0 :=
    @leftTrace_comp_eq_zero_of_mem_negligible k _ (Hopf.FDRep k k) _ _ _ _ _ _ _
      (Hopf.FDRep.pivotalCategory hpiv) _ _ f hf g
  rw [Hopf.FDRep.leftTrace_eq, HopfAlgebra.antipode_one, Hopf.quantumTrace_one_left] at h0
  have h1 := (smul_eq_zero.1 h0).resolve_right Hopf.FDRep.id_unit_ne_zero
  have e : (f ≫ g).1 = dualTensorHom k M.V M.V ((φ ∘ₗ f.1) ⊗ₜ[k] v) := by
    ext w
    simp [g, Hopf.FDRep.comp_val, dualTensorHom_apply]
  rw [e, LinearMap.trace_eq_contract_apply] at h1
  simp at h1
  exact hφ h1

/-- In characteristic two, an endomorphism `h` that commutes with an involution `s` has trace
zero as soon as the identity is `u + s u s` for some endomorphism `u`. -/
theorem trace_eq_zero_of_comm_involution {V : Type*} [AddCommGroup V] [Module k V]
    [CharP k 2] (s u h : Module.End k V) (hs : s * s = 1) (hu : u + s * u * s = 1)
    (hh : h * s = s * h) : LinearMap.trace k V h = 0 := by
  have h1 : LinearMap.trace k V (h * (s * u * s)) = LinearMap.trace k V (h * u) := by
    have e1 : h * (s * u * s) = (h * s * u) * s := by simp only [mul_assoc]
    rw [e1, LinearMap.trace_mul_comm, ← mul_assoc, ← mul_assoc, ← hh, mul_assoc h s s, hs, mul_one]
  have h2 : h = h * u + h * (s * u * s) := by rw [← mul_add, hu, mul_one]
  rw [h2, map_add, h1, ← two_smul k, CharTwo.two_eq_zero, zero_smul]

/-- The projection of the group algebra of the group of order two onto the line spanned by the
unit element, along the line spanned by the generator. -/
noncomputable def cyclicTwoProj : Module.End k (MonoidAlgebra k (Multiplicative (ZMod 2))) :=
  MonoidAlgebra.lsingle (1 : Multiplicative (ZMod 2)) ∘ₗ Finsupp.lapply 1 ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- The projection onto the line of the unit and its conjugate by the generator add up to the
identity of the group algebra of the group of order two. -/
theorem cyclicTwoProj_add :
    cyclicTwoProj k +
      Algebra.lmul k _ (MonoidAlgebra.of k _ (Multiplicative.ofAdd (1 : ZMod 2))) *
        cyclicTwoProj k *
        Algebra.lmul k _ (MonoidAlgebra.of k _ (Multiplicative.ofAdd (1 : ZMod 2))) = 1 := by
  apply MonoidAlgebra.lhom_ext'
  intro g
  ext a
  simp only [cyclicTwoProj, LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
    Module.End.mul_apply, Module.End.one_apply]
  have hg : g = 1 ∨ g = Multiplicative.ofAdd 1 := by revert g; decide
  have ha : a = 1 ∨ a = Multiplicative.ofAdd 1 := by revert a; decide
  have h11 : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  rcases hg with rfl | rfl <;> rcases ha with rfl | rfl <;> simp [h11, h1, h1.symm]

/-- The generator of the group of order two acts on every representation as an involution. -/
theorem cyclicTwo_rho_mul_self {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : MonoidAlgebra k (Multiplicative (ZMod 2)) →ₐ[k] Module.End k V) :
    ρ (MonoidAlgebra.of k _ (Multiplicative.ofAdd (1 : ZMod 2))) *
      ρ (MonoidAlgebra.of k _ (Multiplicative.ofAdd (1 : ZMod 2))) = 1 := by
  rw [← map_mul, ← map_mul, show (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1
    from by decide, map_one, map_one]

/-- The pivotal structure of the unit of a Hopf algebra with involutive antipode is spherical:
both traces are the ordinary trace. -/
theorem isSpherical_pivotalCategory_one {A : Type u} [Ring A] [HopfAlgebra k A]
    (hpiv : Hopf.IsPivotalElem k (1 : A)) :
    @IsSpherical (Hopf.FDRep k A) _ _ _ (Hopf.FDRep.pivotalCategory hpiv) :=
  @IsSpherical.mk _ _ _ _ (Hopf.FDRep.pivotalCategory hpiv) fun {M} f => by
    rw [Hopf.FDRep.leftTrace_eq, Hopf.FDRep.rightTrace_eq, HopfAlgebra.antipode_one]

/-- Example: over a field of characteristic two, the identity of the regular representation of
the group of order two is a member of the negligible ideal. -/
theorem id_regular_mem_negligible [CharP k 2] :
    𝟙 (⟨MonoidAlgebra k (Multiplicative (ZMod 2)), Algebra.lmul k _⟩ :
        Hopf.FDRep k (MonoidAlgebra k (Multiplicative (ZMod 2)))) ∈
      (@negligible k _ (Hopf.FDRep k (MonoidAlgebra k (Multiplicative (ZMod 2))))
        _ _ _ _ _ _ _
        (Hopf.FDRep.pivotalCategory
          (Hopf.isPivotalElem_one_iff.2 Hopf.monoidAlgebra_antipode_antipode))).hom _ _ := by
  have hpiv : Hopf.IsPivotalElem k (1 : MonoidAlgebra k (Multiplicative (ZMod 2))) :=
    Hopf.isPivotalElem_one_iff.2 Hopf.monoidAlgebra_antipode_antipode
  rw [@mem_negligible_iff_of_isSpherical k _ (Hopf.FDRep k (MonoidAlgebra k (Multiplicative (ZMod 2))))
    _ _ _ _ _ _ _ (Hopf.FDRep.pivotalCategory hpiv) (isSpherical_pivotalCategory_one k hpiv)]
  intro g
  rw [Hopf.FDRep.leftTrace_eq, HopfAlgebra.antipode_one, Hopf.quantumTrace_one_left]
  have key := trace_eq_zero_of_comm_involution k
    (Algebra.lmul k _ (MonoidAlgebra.of k _ (Multiplicative.ofAdd (1 : ZMod 2))))
    (cyclicTwoProj k) ((𝟙 _ ≫ g).1) (cyclicTwo_rho_mul_self k (Algebra.lmul k _))
    (cyclicTwoProj_add k)
    ((𝟙 _ ≫ g).2 (MonoidAlgebra.of k _ (Multiplicative.ofAdd (1 : ZMod 2))))
  exact (congrArg (fun t : k => t • 𝟙 (𝟙_ (Hopf.FDRep k _))) key).trans (zero_smul _ _)

/-- The identity of the regular representation of the group of order two is not zero, so in
characteristic two the negligible ideal of its representations is not the zero ideal. -/
theorem id_regular_ne_zero :
    𝟙 (⟨MonoidAlgebra k (Multiplicative (ZMod 2)), Algebra.lmul k _⟩ :
        Hopf.FDRep k (MonoidAlgebra k (Multiplicative (ZMod 2)))) ≠ 0 := fun h =>
  one_ne_zero (α := MonoidAlgebra k (Multiplicative (ZMod 2)))
    (LinearMap.congr_fun (congrArg Subtype.val h) (1 : MonoidAlgebra k (Multiplicative (ZMod 2))))

/-- Non-example: the identity of the trivial representation of the group of order two is not
a member of the negligible ideal, in any characteristic. -/
theorem id_trivial_not_mem_negligible :
    𝟙 (𝟙_ (Hopf.FDRep k (MonoidAlgebra k (Multiplicative (ZMod 2))))) ∉
      (@negligible k _ (Hopf.FDRep k (MonoidAlgebra k (Multiplicative (ZMod 2))))
        _ _ _ _ _ _ _
        (Hopf.FDRep.pivotalCategory
          (Hopf.isPivotalElem_one_iff.2 Hopf.monoidAlgebra_antipode_antipode))).hom _ _ :=
  fun h => Hopf.FDRep.id_unit_ne_zero
    ((@id_tensorUnit_mem_negligible_iff k _ (Hopf.FDRep k (MonoidAlgebra k (Multiplicative (ZMod 2))))
      _ _ _ _ _ _ _ (Hopf.FDRep.pivotalCategory
        (Hopf.isPivotalElem_one_iff.2 Hopf.monoidAlgebra_antipode_antipode))).1 h)

/-- The regular representation of the group of order two over the field with two elements has
a negligible identity. -/
theorem id_regular_mem_negligible_zmodTwo :
    𝟙 (⟨MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)), Algebra.lmul (ZMod 2) _⟩ :
        Hopf.FDRep (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))) ∈
      (@negligible (ZMod 2) _
        (Hopf.FDRep (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))))
        _ _ _ _ _ _ _
        (Hopf.FDRep.pivotalCategory
          (Hopf.isPivotalElem_one_iff.2 Hopf.monoidAlgebra_antipode_antipode))).hom _ _ :=
  id_regular_mem_negligible (ZMod 2)

/-- The trivial representation of the group of order two over the field with two elements does
not have a negligible identity. -/
theorem id_trivial_not_mem_negligible_zmodTwo :
    𝟙 (𝟙_ (Hopf.FDRep (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))))) ∉
      (@negligible (ZMod 2) _
        (Hopf.FDRep (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))))
        _ _ _ _ _ _ _
        (Hopf.FDRep.pivotalCategory
          (Hopf.isPivotalElem_one_iff.2 Hopf.monoidAlgebra_antipode_antipode))).hom _ _ :=
  id_trivial_not_mem_negligible (ZMod 2)

/-- Example: in the linear category of the ordered group of the integers, every morphism from
the object `0` to the object `1` is a member of the negligible ideal: there is no non-zero
morphism back. -/
theorem mem_negligible_ofLE (f : (⟨0⟩ : (TensorCat.HomSystem.ofLE k k ℤ).Cat) ⟶ ⟨1⟩) :
    f ∈ (negligible k (TensorCat.HomSystem.ofLE k k ℤ).Cat).hom ⟨0⟩ ⟨1⟩ := by
  rw [mem_negligible_iff_of_isSpherical]
  intro g
  rw [TensorCat.HomSystem.eq_zero_of_not_le g (by norm_num : ¬ ((1 : ℤ) ≤ 0)),
    Limits.comp_zero]
  exact TensorCat.HomSystem.hom_ext (TensorCat.HomSystem.leftTrace_val _)

/-- There is a non-zero morphism from the object `0` to the object `1` of the linear category
of the ordered group of the integers, and every object of this category has dimension one, the
identity of the unit object, which is not zero: a negligible morphism need not factor through
an object of dimension zero. -/
theorem exists_ne_zero_and_dim_ofLE :
    (∃ f : (⟨0⟩ : (TensorCat.HomSystem.ofLE k k ℤ).Cat) ⟶ ⟨1⟩, f ≠ 0) ∧
      ∀ X : (TensorCat.HomSystem.ofLE k k ℤ).Cat,
        PivotalCategoryB.dim X = 𝟙 (𝟙_ (TensorCat.HomSystem.ofLE k k ℤ).Cat) ∧
          PivotalCategoryB.dim X ≠ 0 := by
  refine ⟨⟨TensorCat.HomSystem.homMk 1
    (TensorCat.HomSystem.mem_ofLE_of_le (by norm_num : (0 : ℤ) ≤ 1) 1),
    fun h => one_ne_zero (α := k) (congrArg Subtype.val h)⟩, fun X => ?_⟩
  have e : PivotalCategoryB.dim X = 𝟙 (𝟙_ (TensorCat.HomSystem.ofLE k k ℤ).Cat) :=
    TensorCat.HomSystem.hom_ext (TensorCat.HomSystem.leftTrace_val _)
  exact ⟨e, fun h => one_ne_zero (α := k) (congrArg Subtype.val (e.symm.trans h))⟩

/-- Over the rational numbers, every morphism from the object `0` to the object `1` of the
linear category of the ordered group of the integers is a member of the negligible ideal. -/
theorem mem_negligible_ofLE_rat :
    ∀ f : (⟨0⟩ : (TensorCat.HomSystem.ofLE ℚ ℚ ℤ).Cat) ⟶ ⟨1⟩,
      f ∈ (negligible ℚ (TensorCat.HomSystem.ofLE ℚ ℚ ℤ).Cat).hom ⟨0⟩ ⟨1⟩ :=
  mem_negligible_ofLE ℚ

end Examples

end TensorIdeal

end CategoryTheory
