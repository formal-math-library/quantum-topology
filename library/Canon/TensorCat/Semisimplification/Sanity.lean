/-
Tests for the semisimplification of a spherical tensor category.
-/
import Canon.TensorCat.Semisimplification
import Canon.TensorCat.NegligibleIdeal.Sanity
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.Lemmas.TensorCat.CharacterLines

/-!
# Tests for the semisimplification

* The semisimplification is the quotient by the negligible ideal.  Its functor from `C` is
  bijective on objects and surjective on morphisms, it identifies two morphisms of a spherical
  category exactly when their difference has trace zero against every morphism in the opposite
  direction, and it carries tensor products and associators to those of the semisimplification.
* The semisimplification of an additive spherical category is additive spherical and
  non-degenerate; an object with only scalar endomorphisms becomes a zero object exactly when
  its dimension is zero; the functor is faithful when the category is non-degenerate.
* For the representations of the group of order two in characteristic two the semisimplification
  is semisimple with one simple object, the unit.
* Examples: the pointed category of the group of integers with the sign character, which is
  its own semisimplification; the representations of the group of order two over the field
  with two elements, where the regular representation becomes zero and the trivial one does
  not; the linear category of the ordered group of integers, whose semisimplification has no
  non-zero morphism between different objects.
-/

namespace TensorCat.SemisimplificationSanity

open CategoryTheory MonoidalCategory TensorIdeal PivotalCategoryB

universe w v u

section General

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The semisimplification is the quotient by the tensor ideal of negligible morphisms. -/
theorem semisimplification_eq :
    Semisimplification k C = (TensorIdeal.negligible k C).Quotient :=
  rfl

/-- The semisimplification functor: the identity on objects, and on morphisms the passage to
classes modulo negligible morphisms. -/
noncomputable abbrev functor : C ⥤ Semisimplification k C :=
  (TensorIdeal.negligible k C).quotientFunctor

/-- The semisimplification has the objects of `C`. -/
theorem functor_obj_bijective : Function.Bijective (functor k C).obj :=
  ⟨fun _ _ h => congrArg CategoryTheory.Quotient.as h,
    (TensorIdeal.negligible k C).quotientFunctor_obj_surjective⟩

/-- Every morphism of the semisimplification is the class of a morphism of `C`. -/
theorem functor_map_surjective (X Y : C) :
    Function.Surjective ((functor k C).map : (X ⟶ Y) → _) :=
  (TensorIdeal.negligible k C).quotientFunctor_map_surjective X Y

/-- Two morphisms of a spherical category have the same class in the semisimplification exactly
when the trace of their difference composed with any morphism in the opposite direction is
zero. -/
theorem functor_map_eq_iff [IsSpherical C] {X Y : C} (f g : X ⟶ Y) :
    (functor k C).map f = (functor k C).map g ↔ ∀ h : Y ⟶ X, leftTrace ((f - g) ≫ h) = 0 := by
  rw [(TensorIdeal.negligible k C).quotientFunctor_map_eq_iff,
    mem_negligible_iff_forall_leftTrace_comp_eq_zero]

/-- The tensor product of the semisimplification is induced by the one of `C`. -/
theorem functor_map_tensorHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (functor k C).map (f ⊗ₘ g) = (functor k C).map f ⊗ₘ (functor k C).map g :=
  (TensorIdeal.negligible k C).quotientFunctor_map_tensorHom f g

/-- The associator of the semisimplification is the class of the associator of `C`. -/
theorem functor_map_associator_hom (X Y Z : C) :
    (functor k C).map (α_ X Y Z).hom =
      (α_ ((functor k C).obj X) ((functor k C).obj Y) ((functor k C).obj Z)).hom :=
  (TensorIdeal.negligible k C).quotientFunctor_map_associator_hom X Y Z

/-- The semisimplification of an additive spherical category is additive spherical. -/
theorem isAdditiveSpherical [IsAdditiveSpherical k C] :
    IsAdditiveSpherical k (Semisimplification k C) :=
  IsAdditiveSpherical.negligible_quotient k C

/-- The semisimplification of an additive spherical category is non-degenerate: its only
negligible morphisms are the zero morphisms. -/
theorem isNonDegenerate [IsAdditiveSpherical k C] : IsNonDegenerate (Semisimplification k C) :=
  IsAdditiveSpherical.negligible_quotient_isNonDegenerate k C

/-- In a spherical category, an object all of whose endomorphisms are scalar multiples of the
identity becomes a zero object of the semisimplification exactly when its dimension is zero. -/
theorem isZero_functor_obj_iff [IsSpherical C] {X : C} (hX : ∀ g : X ⟶ X, ∃ c : k, g = c • 𝟙 X) :
    Limits.IsZero ((functor k C).obj X) ↔ dim X = 0 := by
  have e : 𝟙 ((functor k C).obj X) = (functor k C).map (𝟙 X) := ((functor k C).map_id X).symm
  rw [Limits.IsZero.iff_id_eq_zero, e,
    (TensorIdeal.negligible k C).quotientFunctor_map_eq_zero_iff,
    id_mem_negligible_iff_dim_eq_zero k C hX]

/-- The semisimplification functor of a non-degenerate spherical category is faithful: such a
category is its own semisimplification. -/
theorem functor_map_injective [IsSpherical C] (hC : IsNonDegenerate C) (X Y : C) :
    Function.Injective ((functor k C).map : (X ⟶ Y) → _) := by
  intro f g h
  exact sub_eq_zero.1 ((hC X Y).1 (f - g) ((functor_map_eq_iff k C f g).1 h))

end General

section Examples

/-- The pointed category of the group of integers with the sign character, a spherical
category in which the objects of odd degree have dimension `-1`, is non-degenerate and so is
its own semisimplification: the functor is injective on morphisms. -/
theorem functor_map_injective_signLines (X Y : SignLines) :
    Function.Injective ((functor ℚ SignLines).map : (X ⟶ Y) → _) :=
  haveI := SignLines.isSpherical
  functor_map_injective ℚ SignLines SignLines.isNonDegenerate X Y

/-- In the linear category of the ordered group of integers there is a non-zero morphism from
`0` to `1`. -/
theorem exists_ne_zero_ofLE :
    ∃ f : (⟨0⟩ : (HomSystem.ofLE ℚ ℚ ℤ).Cat) ⟶ ⟨1⟩, f ≠ 0 :=
  ⟨HomSystem.homMk 1 (HomSystem.mem_ofLE_of_le (by norm_num : (0 : ℤ) ≤ 1) 1),
    fun h => one_ne_zero (α := ℚ) (congrArg Subtype.val h)⟩

/-- In the semisimplification of the linear category of the ordered group of integers every
morphism between two different objects is zero. -/
theorem eq_zero_ofLE (X Y : Semisimplification ℚ (HomSystem.ofLE ℚ ℚ ℤ).Cat) (f : X ⟶ Y)
    (hXY : X.as.as ≠ Y.as.as) : f = 0 := by
  obtain ⟨f, rfl⟩ :=
    (TensorIdeal.negligible ℚ (HomSystem.ofLE ℚ ℚ ℤ).Cat).quotientFunctor_map_surjective
      X.as Y.as f
  refine ((TensorIdeal.negligible ℚ _).quotientFunctor_map_eq_zero_iff f).2
    ((mem_negligible_iff_forall_leftTrace_comp_eq_zero f).2 fun g => ?_)
  rcases lt_or_gt_of_ne hXY with h | h
  · rw [HomSystem.eq_zero_of_not_le g (not_le.2 h), Limits.comp_zero]
    exact HomSystem.hom_ext (HomSystem.leftTrace_val _)
  · rw [HomSystem.eq_zero_of_not_le f (not_le.2 h), Limits.zero_comp]
    exact HomSystem.hom_ext (HomSystem.leftTrace_val _)

/-- A morphism between the images of two objects of the linear category of the ordered group
of integers under the semisimplification functor is zero or an isomorphism. -/
theorem eq_zero_or_isIso_functor_ofLE (x y : (HomSystem.ofLE ℚ ℚ ℤ).Cat)
    (f : (functor ℚ (HomSystem.ofLE ℚ ℚ ℤ).Cat).obj x ⟶
      (functor ℚ (HomSystem.ofLE ℚ ℚ ℤ).Cat).obj y) : f = 0 ∨ IsIso f := by
  by_cases hxy : x.as = y.as
  · obtain ⟨f₀, rfl⟩ := functor_map_surjective ℚ (HomSystem.ofLE ℚ ℚ ℤ).Cat x y f
    by_cases h0 : f₀.1 = 0
    · left
      have e : f₀ = 0 := HomSystem.hom_ext h0
      rw [e, Functor.map_zero]
    · right
      refine ⟨⟨(functor ℚ (HomSystem.ofLE ℚ ℚ ℤ).Cat).map
        (HomSystem.homMk (f₀.1)⁻¹ (HomSystem.mem_ofLE_of_le (le_of_eq hxy.symm) _)), ?_, ?_⟩⟩
      · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
        exact congrArg _ (HomSystem.hom_ext (mul_inv_cancel₀ h0))
      · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
        exact congrArg _ (HomSystem.hom_ext (inv_mul_cancel₀ h0))
  · exact Or.inl (eq_zero_ofLE _ _ f hxy)

/-- In the semisimplification of the linear category of the ordered group of integers every
morphism is zero or an isomorphism; the category itself has a non-zero morphism from `0` to
`1`, which is not an isomorphism. -/
theorem eq_zero_or_isIso_ofLE (X Y : Semisimplification ℚ (HomSystem.ofLE ℚ ℚ ℤ).Cat)
    (f : X ⟶ Y) : f = 0 ∨ IsIso f :=
  eq_zero_or_isIso_functor_ofLE X.as Y.as f

/-- In the semisimplification of the linear category of the ordered group of integers no
identity morphism is zero: every object has dimension one. -/
theorem id_ne_zero_ofLE (X : Semisimplification ℚ (HomSystem.ofLE ℚ ℚ ℤ).Cat) : 𝟙 X ≠ 0 := by
  intro h
  have h' : (TensorIdeal.negligible ℚ (HomSystem.ofLE ℚ ℚ ℤ).Cat).quotientFunctor.map (𝟙 X.as) =
      0 :=
    ((TensorIdeal.negligible ℚ (HomSystem.ofLE ℚ ℚ ℤ).Cat).quotientFunctor.map_id X.as).trans h
  have h1 := congrArg Subtype.val
    ((mem_negligible_iff_forall_leftTrace_comp_eq_zero (𝟙 X.as)).1
      (((TensorIdeal.negligible ℚ _).quotientFunctor_map_eq_zero_iff (𝟙 X.as)).1 h') (𝟙 X.as))
  rw [HomSystem.leftTrace_val] at h1
  simp at h1

end Examples

section CharTwo

/-- The pivotal structure of the representations of the group of order two over the field with
two elements whose pivotal element is the unit. -/
noncomputable local instance :
    PivotalCategoryB
      (Hopf.FDRep (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))) :=
  Hopf.FDRep.pivotalCategory (Hopf.isPivotalElem_one_iff.2 Hopf.monoidAlgebra_antipode_antipode)

/-- In the semisimplification of the representations of the group of order two over the field
with two elements, the regular representation is a zero object. -/
theorem isZero_functor_obj_regular :
    Limits.IsZero
      ((functor (ZMod 2) (Hopf.FDRep (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))))).obj
        ⟨MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)), Algebra.lmul (ZMod 2) _⟩) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  exact ((functor (ZMod 2) _).map_id _).symm.trans
    (((TensorIdeal.negligible (ZMod 2) _).quotientFunctor_map_eq_zero_iff _).2
      id_regular_mem_negligible_zmodTwo)

/-- In the semisimplification of the representations of the group of order two over the field
with two elements, every non-zero morphism out of the unit object is split: it has a left
inverse, as in a semisimple category.  The category itself does not have this property: the norm
element spans a trivial subrepresentation of the regular one which is no direct summand. -/
theorem exists_comp_eq_id_of_ne_zero :
    ∀ (X : Semisimplification (ZMod 2)
        (Hopf.FDRep (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))))
      (f : 𝟙_ _ ⟶ X), f ≠ 0 → ∃ g : X ⟶ 𝟙_ _, f ≫ g = 𝟙 _ := by
  have : IsSpherical (Hopf.FDRep (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))) :=
    Hopf.FDRep.isSpherical_of_isInvolutory Hopf.monoidAlgebra_antipode_antipode
  intro X f hf
  obtain ⟨f₀, rfl⟩ := functor_map_surjective (ZMod 2)
    (Hopf.FDRep (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))) (𝟙_ _) X.as f
  have h0 : ¬ ∀ g : X.as ⟶ 𝟙_ _, leftTrace ((f₀ - 0) ≫ g) = 0 := fun hall =>
    hf (((functor_map_eq_iff (ZMod 2) _ f₀ 0).2 hall).trans (Functor.map_zero _ _ _))
  obtain ⟨g₀, hg₀⟩ := not_forall.1 h0
  rw [sub_zero] at hg₀
  refine ⟨(functor (ZMod 2) _).map g₀, ?_⟩
  refine ((functor (ZMod 2) _).map_comp f₀ g₀).symm.trans ?_
  refine (congrArg _ ?_).trans ((functor (ZMod 2) _).map_id _)
  have hne : f₀ ≫ g₀ ≠ 0 := fun e => hg₀ (by rw [e, leftTrace_zero])
  refine Subtype.ext (LinearMap.ext_ring ?_)
  have h2 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  refine h2 _ fun e => hne (Subtype.ext (LinearMap.ext_ring e))

/-- In the semisimplification of the representations of the group of order two over the field
with two elements, the trivial representation is not a zero object. -/
theorem not_isZero_functor_obj_trivial :
    ¬ Limits.IsZero
      ((functor (ZMod 2) (Hopf.FDRep (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))))).obj
        (𝟙_ _)) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  intro h
  exact id_trivial_not_mem_negligible_zmodTwo
    (((TensorIdeal.negligible (ZMod 2) _).quotientFunctor_map_eq_zero_iff _).1
      (((functor (ZMod 2) _).map_id _).trans h))


/-- In characteristic two, a linear map that commutes with a differential without homology has
trace zero. -/
theorem trace_eq_zero_of_ker_eq_range {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V]
    [Module K V] (D h : Module.End K V) (hD : LinearMap.ker D = LinearMap.range D)
    (hh : h * D = D * h) : LinearMap.trace K V h = 0 := by
  obtain ⟨s, hs⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  obtain ⟨P, hP⟩ := LinearMap.exists_extend s
  have hDD : ∀ v, D (D v) = 0 := fun v =>
    LinearMap.mem_ker.1 (hD.symm ▸ LinearMap.mem_range_self D v)
  have hDP : ∀ v ∈ LinearMap.range D, D (P v) = v := fun v hv => by
    rw [show P v = s ⟨v, hv⟩ from LinearMap.congr_fun hP ⟨v, hv⟩]
    exact congrArg Subtype.val (LinearMap.congr_fun hs ⟨v, hv⟩)
  have hu : D * (P * (1 - P * D)) + P * (1 - P * D) * D = 1 := by
    refine LinearMap.ext fun v => ?_
    have hv : v - P (D v) ∈ LinearMap.range D := by
      rw [← hD, LinearMap.mem_ker, map_sub, hDP _ (LinearMap.mem_range_self D v), sub_self]
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.sub_apply,
      Module.End.one_apply, hDP _ hv, hDD, map_zero, sub_zero, sub_add_cancel]
  have h1 : LinearMap.trace K V (h * (P * (1 - P * D) * D)) =
      LinearMap.trace K V (h * (D * (P * (1 - P * D)))) := by
    rw [← mul_assoc, LinearMap.trace_mul_comm, ← mul_assoc, ← hh, mul_assoc]
  rw [← mul_one h, ← hu, mul_add, map_add, h1, CharTwo.add_self_eq_zero]

/-- A representation of the group of order two over the field with two elements either has the
trivial one as a direct summand, or all its endomorphisms have trace zero: the first case is the
one in which some fixed vector is no image of the difference of the generator and the identity. -/
theorem exists_comp_eq_id_or_leftTrace_eq_zero
    (M : Hopf.FDRep (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))) :
    (∃ (f : 𝟙_ _ ⟶ M) (g : M ⟶ 𝟙_ _), f ≫ g = 𝟙 _) ∨ ∀ g : M ⟶ M, leftTrace g = 0 := by
  let t : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)) :=
    MonoidAlgebra.of (ZMod 2) _ (Multiplicative.ofAdd 1)
  let D : Module.End (ZMod 2) M.V := M.ρ t - 1
  have htt : M.ρ t * M.ρ t = 1 := by
    rw [← map_mul, ← map_mul, show (Multiplicative.ofAdd (1 : ZMod 2)) *
      Multiplicative.ofAdd 1 = 1 from by decide, map_one, map_one]
  have hle : LinearMap.range D ≤ LinearMap.ker D := by
    rintro w ⟨v, rfl⟩
    have h2 : D * D = 0 := by
      simp only [D, sub_mul, mul_sub, htt, mul_one, one_mul]
      rw [sub_sub_sub_eq, ← two_smul (ZMod 2) (1 : Module.End (ZMod 2) M.V),
        ← two_smul (ZMod 2) (M.ρ t)]
      simp [CharTwo.two_eq_zero]
    exact LinearMap.congr_fun h2 v
  by_cases hlt : LinearMap.ker D ≤ LinearMap.range D
  · refine Or.inr fun g => ?_
    have hc : g.1 * M.ρ t = M.ρ t * g.1 := g.2 t
    rw [Hopf.FDRep.leftTrace_eq, HopfAlgebra.antipode_one, Hopf.quantumTrace_one_left,
      trace_eq_zero_of_ker_eq_range D g.1 (le_antisymm hlt hle)
        (by simp only [D, mul_sub, sub_mul, mul_one, one_mul, hc]), zero_smul]
  · obtain ⟨v, hv, hv'⟩ := SetLike.not_le_iff_exists.1 hlt
    obtain ⟨φ, hφv, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv' inferInstance
    have hφD : ∀ w, φ (M.ρ t w) = φ w := fun w => by
      rw [← sub_eq_zero, ← map_sub]
      exact (Submodule.mem_bot (ZMod 2)).1 (hφ ▸ Submodule.mem_map_of_mem ⟨w, rfl⟩)
    have hvt : M.ρ t v = v := sub_eq_zero.1 hv
    have hgen : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
    have h2 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
    have hsingle : ∀ a (c : ZMod 2), M.ρ (MonoidAlgebra.single a c) v = c • v ∧
        ∀ w, φ (M.ρ (MonoidAlgebra.single a c) w) = c * φ w := by
      intro a c
      have e : MonoidAlgebra.single a c = c • MonoidAlgebra.of (ZMod 2) _ a := by
        rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', mul_one]
      refine ⟨?_, fun w => ?_⟩ <;>
        rw [e, map_smul, LinearMap.smul_apply] <;> rcases hgen a with rfl | rfl
      · rw [map_one, map_one, Module.End.one_apply]
      · exact congrArg (c • ·) hvt
      · rw [map_one, map_one, Module.End.one_apply, map_smul, smul_eq_mul]
      · rw [map_smul, smul_eq_mul]; exact congrArg (c * ·) (hφD w)
    refine Or.inl ⟨⟨LinearMap.toSpanSingleton (ZMod 2) M.V v, fun a => ?_⟩, ⟨φ, fun a => ?_⟩, ?_⟩
    · induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
      | single a c =>
        refine LinearMap.ext_ring ?_
        show (LinearMap.toSpanSingleton (ZMod 2) M.V v)
          (Bialgebra.counitAlgHom (ZMod 2) _ (MonoidAlgebra.single a c) * 1) =
            M.ρ (MonoidAlgebra.single a c) ((LinearMap.toSpanSingleton (ZMod 2) M.V v) 1)
        simp [(hsingle a c).1]
    · induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
      | single a c =>
        refine LinearMap.ext fun w => ?_
        show φ (M.ρ (MonoidAlgebra.single a c) w) =
          Bialgebra.counitAlgHom (ZMod 2) _ (MonoidAlgebra.single a c) * φ w
        simp [(hsingle a c).2 w]
    · exact Subtype.ext (LinearMap.ext_ring
        ((congrArg φ (one_smul (ZMod 2) v)).trans (h2 _ hφv)))

/-- The semisimplification of the representations of the group of order two over the field with
two elements is semisimple with one simple object, the unit: every non-zero object receives a
non-zero morphism from the unit, and every non-zero morphism out of the unit is split. -/
theorem exists_ne_zero_and_exists_comp_eq_id :
    ∀ X : Semisimplification (ZMod 2)
        (Hopf.FDRep (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))),
      (¬ Limits.IsZero X → ∃ f : 𝟙_ _ ⟶ X, f ≠ 0) ∧
        ∀ f : 𝟙_ _ ⟶ X, f ≠ 0 → ∃ g : X ⟶ 𝟙_ _, f ≫ g = 𝟙 _ := by
  intro X
  refine ⟨fun hX => ?_, exists_comp_eq_id_of_ne_zero X⟩
  have : IsSpherical (Hopf.FDRep (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))) :=
    Hopf.FDRep.isSpherical_of_isInvolutory Hopf.monoidAlgebra_antipode_antipode
  obtain ⟨M⟩ := X
  rcases exists_comp_eq_id_or_leftTrace_eq_zero M with ⟨f, g, hfg⟩ | hz
  · refine ⟨(functor (ZMod 2) _).map f, fun h0 => not_isZero_functor_obj_trivial ?_⟩
    rw [Limits.IsZero.iff_id_eq_zero]
    exact ((functor (ZMod 2) _).map_id _).symm.trans ((congrArg _ hfg.symm).trans
      (((functor (ZMod 2) _).map_comp f g).trans
        ((congrArg (fun a => a ≫ (functor (ZMod 2) _).map g) h0).trans Limits.zero_comp)))
  · refine absurd ((Limits.IsZero.iff_id_eq_zero _).2 ?_) hX
    exact ((functor (ZMod 2) _).map_id M).symm.trans
      (((functor_map_eq_iff (ZMod 2) _ (𝟙 M) 0).2 fun g => by
        rw [sub_zero, Category.id_comp]; exact hz g).trans (Functor.map_zero _ _ _))

end CharTwo

end TensorCat.SemisimplificationSanity
