/-
Tests for noetherian abelian ribbon categories with finite-dimensional morphism spaces.
-/
import Canon.TensorCat.NoetherianRibbon
import Canon.CategoryTheory.Monoidal.Ribbon.Coend
import Canon.Lemmas.TensorCat.CyclicTwoRep
import Canon.Lemmas.TensorCat.FDRepSkeleton
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.VecG.CyclicThreeComplex
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.SimpleFamily
import Canon.Lemmas.TensorCat.VecG.SmallSkeleton
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecRibbon
import Mathlib.Algebra.Field.Equiv
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Tests for `TensorCat.IsNoetherianAbelianRibbon`

* What the notion contains: the endomorphisms of the unit object are a field in which every
  element is a square (`isField_end_unit`, `exists_mul_self_eq_end_unit`), and the scalars act
  on morphisms as these endomorphisms do (`smul_eq_unit_action`).
* The convention of the twist: `θ` satisfies the law of the source's twist `ν`,
  `c² = (ν_X⁻¹ ⊗ ν_Y⁻¹) ∘ ν_{X ⊗ Y}` (`double_braiding_eq_twist`), and its inverse can take
  its place only when the double braidings are involutions
  (`double_braiding_sq_eq_id_of_symm`).
* The class `CategoryTheory.RibbonCategory.StandingSetting`, which states the same setting
  for a ribbon category given by instances, agrees with the notion for the twists of those
  instances (`standingSetting_iff`).
* Examples: the graded vector spaces of an abelian 3-cocycle `(ω, c)` with the twist `c g g`
  are such a category exactly when every scalar is a square and the group is small
  (`isNoetherianAbelianRibbon_twist_iff`); so for a finite group over an algebraically closed
  field (`isNoetherianAbelianRibbon_twist`), among them the semion, with the twist `i` on its
  generator, the super vector spaces, the toric code and the three anyons of the cyclic group
  of order three.
* The category need not be semisimple, nor have finitely many simple objects: the
  finite-dimensional representations of a group over a field in which every element is a
  square, the modules of its group algebra, are such a category for the trivial twist, in
  every characteristic (`isNoetherianAbelianRibbon_fdRep`); over the field with two elements
  the regular representation of the group of order two is not a direct sum of simple objects
  (`isNoetherianAbelianRibbon_fdRep_cyclicTwo`); the complex vector spaces graded by the
  integers have infinitely many classes of simple objects
  (`isNoetherianAbelianRibbon_vecG_int`).
* Non-examples: the real super vector spaces, since `-1` is not a square
  (`not_isNoetherianAbelianRibbon_sVec_real`); the semion with the identity in the place of
  the twist (`not_isNoetherianAbelianRibbon_semion_refl`); the three anyons of the cyclic
  group of order three with the inverse of their twist
  (`not_isNoetherianAbelianRibbon_symm_cyclicThree`); the vector spaces graded by a group that
  is not a set for the universe of the scalars (`not_isNoetherianAbelianRibbon_large`).
-/

namespace TensorCat

namespace NoetherianRibbonSanity

open CategoryTheory MonoidalCategory groupCohomology groupCohomology.mulAbelianCocycles₃

universe w v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The endomorphisms of the unit object are a field. -/
theorem isField_end_unit (h : IsNoetherianAbelianRibbon k θ) : IsField (End (𝟙_ C)) :=
  (RingEquiv.ofBijective (algebraMap k (End (𝟙_ C))) h.2.2.2.1).symm.toMulEquiv.isField
    (Field.toIsField k)

/-- Every endomorphism of the unit object is a square. -/
theorem exists_mul_self_eq_end_unit (h : IsNoetherianAbelianRibbon k θ) (f : End (𝟙_ C)) :
    ∃ g : End (𝟙_ C), g * g = f := by
  obtain ⟨a, rfl⟩ := h.2.2.2.1.2 f
  obtain ⟨b, rfl⟩ := h.2.2.2.2.1 a
  exact ⟨algebraMap k (End (𝟙_ C)) b, (map_mul _ b b).symm⟩

/-- The scalars act on morphisms as the endomorphisms of the unit object do: `a • f` is `f`
tensored on the left with the endomorphism `a • 𝟙` of the unit object. -/
theorem smul_eq_unit_action (h : IsNoetherianAbelianRibbon k θ) (a : k) {X Y : C} (f : X ⟶ Y) :
    a • f = (λ_ X).inv ≫ (algebraMap k (End (𝟙_ C)) a ⊗ₘ f) ≫ (λ_ Y).hom := by
  obtain ⟨_, _⟩ := h.2.2.1
  rw [Algebra.algebraMap_eq_smul_one, End.one_def, MonoidalCategory.tensorHom_def,
    MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp,
    Linear.smul_comp, Linear.comp_smul, leftUnitor_naturality, Iso.inv_hom_id_assoc]

omit [Preadditive C] [RightRigidCategory C] in
/-- The double braiding commutes with the tensor product of two components of an automorphism
of the identity functor. -/
theorem double_braiding_comm (θ : 𝟭 C ≅ 𝟭 C) (X Y : C) :
    ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) =
      (θ.hom.app X ⊗ₘ θ.hom.app Y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom := by
  have e1 := BraidedCategory.braiding_naturality (θ.hom.app X) (θ.hom.app Y)
  have e2 := BraidedCategory.braiding_naturality (θ.hom.app Y) (θ.hom.app X)
  simp only [Functor.id_obj] at e1 e2
  rw [Category.assoc, ← e2, ← reassoc_of% e1]

/-- The twist convention. The twist `θ` satisfies the law of the twist `ν` of the source:
`c_{Y,X} ∘ c_{X,Y} = (θ_X⁻¹ ⊗ θ_Y⁻¹) ∘ θ_{X ⊗ Y}`. -/
theorem double_braiding_eq_twist (h : IsNoetherianAbelianRibbon k θ) (X Y : C) :
    (β_ X Y).hom ≫ (β_ Y X).hom =
      θ.hom.app (X ⊗ Y) ≫ (θ.inv.app X ⊗ₘ θ.inv.app Y) := by
  have hT : (θ.hom.app X ⊗ₘ θ.hom.app Y) ≫ (θ.inv.app X ⊗ₘ θ.inv.app Y) = 𝟙 (X ⊗ Y) := by
    rw [tensorHom_comp_tensorHom]
    simp
  have h1 : θ.hom.app (X ⊗ Y) =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) := h.1.1 X Y
  rw [h1, Category.assoc, Category.assoc]
  exact ((congrArg (fun t => (β_ X Y).hom ≫ (β_ Y X).hom ≫ t) hT).trans (by simp)).symm

/-- The inverse of the twist can take the place of the twist only when every double braiding
is an involution. -/
theorem double_braiding_sq_eq_id_of_symm (h : IsNoetherianAbelianRibbon k θ)
    (h' : IsNoetherianAbelianRibbon k θ.symm) (X Y : C) :
    ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  have h1 : θ.hom.app (X ⊗ Y) =
      ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) := by
    rw [Category.assoc]
    exact h.1.1 X Y
  have h2 : θ.inv.app (X ⊗ Y) =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ.inv.app X ⊗ₘ θ.inv.app Y) := h'.1.1 X Y
  have h3 : θ.hom.app (X ⊗ Y) ≫ θ.inv.app (X ⊗ Y) = 𝟙 _ := by
    rw [← NatTrans.comp_app, Iso.hom_inv_id]
    rfl
  rw [h1, h2, double_braiding_comm] at h3
  have hT : (θ.inv.app X ⊗ₘ θ.inv.app Y) ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) = 𝟙 (X ⊗ Y) := by
    rw [tensorHom_comp_tensorHom]
    simp
  have key := congrArg
    (fun f => (θ.inv.app X ⊗ₘ θ.inv.app Y) ≫ f ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y)) h3
  simpa [reassoc_of% hT, hT] using key

end General

section Link

/-- For a ribbon category given by instances, with an abelian structure and a compatible
linear structure over `k`, the class `RibbonCategory.StandingSetting` holds exactly when the
twists of the ribbon structure, as an automorphism of the identity functor, make the category
a noetherian abelian ribbon category with finite-dimensional morphism spaces. -/
theorem standingSetting_iff (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [RibbonCategory C] [Abelian C]
    [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] :
    RibbonCategory.StandingSetting k C ↔
      IsNoetherianAbelianRibbon k (NatIso.ofComponents (F := 𝟭 C) (G := 𝟭 C)
        BalancedCategory.twist fun f => BalancedCategory.twist_naturality f) := by
  have hribbon : IsRibbon (NatIso.ofComponents (F := 𝟭 C) (G := 𝟭 C)
      BalancedCategory.twist fun f => BalancedCategory.twist_naturality f) :=
    ⟨fun X Y => BalancedCategory.twist_tensor X Y,
      fun X => (RibbonCategory.twist_rightDual X).symm⟩
  constructor
  · intro h
    exact ⟨hribbon, ⟨inferInstance, rfl⟩, ⟨inferInstance, inferInstance⟩, h.bijective_smul_id,
      h.isSquare, h.finiteDimensional_hom, h.isNoetherianObject, h.small_skeleton⟩
  · intro h
    exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

end Link

section Examples

open VecG

variable {k : Type u} [Field k] {G : Type v} [CommGroup G]

/-- The graded vector spaces of an abelian 3-cocycle `(ω, c)` on an abelian group `G`, with
the twist `c g g`, are a noetherian abelian ribbon category with finite-dimensional morphism
spaces exactly when every scalar is a square and `G` is small for the universe of the
scalars. -/
theorem isNoetherianAbelianRibbon_twist_iff (ζ : mulAbelianCocycles₃ G kˣ) :
    IsNoetherianAbelianRibbon k (twist ζ) ↔ (∀ a : k, IsSquare a) ∧ Small.{u} G := by
  constructor
  · intro h
    exact ⟨h.2.2.2.2.1, small_of_small_skeleton (toCocycle ζ) h.2.2.2.2.2.2.2⟩
  · rintro ⟨hsq, hG⟩
    have hT : IsTensor k (VecG k (toCocycle ζ)) := isTensor
    exact ⟨isRibbon_twist ζ, hT.abelian, ⟨inferInstance, inferInstance⟩, unit_end, hsq,
      finite_hom, isNoetherianObject (toCocycle ζ), small_skeleton (toCocycle ζ)⟩

/-- Over an algebraically closed field, the graded vector spaces of an abelian 3-cocycle on a
finite abelian group, with the twist `c g g`, are a noetherian abelian ribbon category with
finite-dimensional morphism spaces. -/
theorem isNoetherianAbelianRibbon_twist [IsAlgClosed k] [Finite G]
    (ζ : mulAbelianCocycles₃ G kˣ) : IsNoetherianAbelianRibbon k (twist ζ) :=
  (isNoetherianAbelianRibbon_twist_iff ζ).2
    ⟨fun a => (IsAlgClosed.exists_eq_mul_self a).imp fun _ h => h, inferInstance⟩

end Examples

section Concrete

open VecG

/-- The semion, a ribbon category that is not symmetric: the braiding of its generator with
itself and the twist of its generator are the imaginary unit `i`. -/
theorem isNoetherianAbelianRibbon_semion :
    IsNoetherianAbelianRibbon ℂ (twist semion) ∧
      (β_ (single ℂ (toCocycle semion) genTwo) (single ℂ (toCocycle semion) genTwo)).hom =
        (imagUnit : ℂ) • 𝟙 _ ∧
      (twist semion).hom.app (single ℂ (toCocycle semion) genTwo) =
        (imagUnit : ℂ) • 𝟙 (single ℂ (toCocycle semion) genTwo) := by
  refine ⟨isNoetherianAbelianRibbon_twist semion, ?_, ?_⟩
  · rw [braiding_single_self, semion_braid, if_pos ⟨rfl, rfl⟩]
  · rw [twist_hom_app_single, semion_braid, if_pos ⟨rfl, rfl⟩]

/-- The complex super vector spaces, with the twist `-1` on the odd line. -/
theorem isNoetherianAbelianRibbon_sVec :
    IsNoetherianAbelianRibbon ℂ (twist (sVecCocycle ℂ)) ∧
      (twist (sVecCocycle ℂ)).hom.app (single ℂ (toCocycle (sVecCocycle ℂ)) genTwo) =
        (-1 : ℂ) • 𝟙 (single ℂ (toCocycle (sVecCocycle ℂ)) genTwo) := by
  refine ⟨isNoetherianAbelianRibbon_twist (sVecCocycle ℂ), ?_⟩
  rw [twist_hom_app_single, sVecCocycle_braid]
  have h : (genTwo.toAdd * genTwo.toAdd : ZMod 2) = 1 := by decide
  rw [h, zsign_one, Units.val_neg, Units.val_one]

/-- The toric code and the three anyons of the cyclic group of order three. -/
theorem isNoetherianAbelianRibbon_toric_and_cyclicThree :
    IsNoetherianAbelianRibbon ℂ (twist (toricCocycle ℂ)) ∧
      IsNoetherianAbelianRibbon ℂ (twist cyclicThreeComplex) :=
  ⟨isNoetherianAbelianRibbon_twist (toricCocycle ℂ),
    isNoetherianAbelianRibbon_twist cyclicThreeComplex⟩

/-- Every scalar must be a square. The real super vector spaces are not such a category:
`-1` is not a square of a real number. -/
theorem not_isNoetherianAbelianRibbon_sVec_real :
    ¬ IsNoetherianAbelianRibbon ℝ (twist (sVecCocycle ℝ)) := by
  intro h
  obtain ⟨b, hb⟩ := ((isNoetherianAbelianRibbon_twist_iff (sVecCocycle ℝ)).1 h).1 (-1)
  nlinarith [mul_self_nonneg b]

/-- The automorphism `θ` must be a twist. The semion with the identity in the place of the
twist is not such a category: the double braiding of its generator with itself is `-1`. -/
theorem not_isNoetherianAbelianRibbon_semion_refl :
    ¬ IsNoetherianAbelianRibbon ℂ (Iso.refl (𝟭 (VecG ℂ (toCocycle semion)))) := by
  intro h
  have h1 := h.1.1 (single ℂ (toCocycle semion) genTwo) (single ℂ (toCocycle semion) genTwo)
  rw [braiding_single_self, semion_braid, if_pos ⟨rfl, rfl⟩] at h1
  have h2 : 𝟙 (single ℂ (toCocycle semion) genTwo ⊗ single ℂ (toCocycle semion) genTwo) =
      ((imagUnit : ℂ) * (imagUnit : ℂ)) • 𝟙 _ := by
    simpa [smul_smul] using h1
  obtain ⟨m⟩ := nonempty_single_tensor_single_iso (k := ℂ) (ω := toCocycle semion)
    genTwo genTwo
  have : Simple (single ℂ (toCocycle semion) genTwo ⊗ single ℂ (toCocycle semion) genTwo) :=
    Simple.of_iso m
  have h3 : (1 : ℂ) = (imagUnit : ℂ) * (imagUnit : ℂ) :=
    smul_id_injective_of_simple _ ((one_smul ℂ _).trans h2)
  simp [imagUnit] at h3
  norm_num at h3

/-- The twist convention. The three anyons of the cyclic group of order three with the
inverse of their twist are not such a category: the double braiding of the generator with
itself is not an involution. -/
theorem not_isNoetherianAbelianRibbon_symm_cyclicThree :
    ¬ IsNoetherianAbelianRibbon ℂ (twist cyclicThreeComplex).symm := by
  intro h
  let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  have h1 := double_braiding_sq_eq_id_of_symm (isNoetherianAbelianRibbon_twist cyclicThreeComplex)
    h (single ℂ (toCocycle cyclicThreeComplex) g) (single ℂ (toCocycle cyclicThreeComplex) g)
  rw [braiding_single_self, cyclicThreeComplex_braid] at h1
  have hg : (g.toAdd.val * g.toAdd.val : ℕ) = 1 := by decide
  rw [hg, pow_one] at h1
  simp only [Linear.comp_smul, Category.comp_id, smul_smul] at h1
  have h2 : 𝟙 (single ℂ (toCocycle cyclicThreeComplex) g ⊗
      single ℂ (toCocycle cyclicThreeComplex) g) = ((cubeRootUnit ^ 4 : ℂˣ) : ℂ) • 𝟙 _ := by
    refine h1.symm.trans ?_
    congr 1
    push_cast
    ring
  obtain ⟨m⟩ := nonempty_single_tensor_single_iso (k := ℂ) (ω := toCocycle cyclicThreeComplex)
    g g
  have : Simple (single ℂ (toCocycle cyclicThreeComplex) g ⊗
      single ℂ (toCocycle cyclicThreeComplex) g) := Simple.of_iso m
  have h3 : (1 : ℂ) = ((cubeRootUnit ^ 4 : ℂˣ) : ℂ) :=
    smul_id_injective_of_simple _ ((one_smul ℂ _).trans h2)
  have h4 : cubeRootUnit ^ 4 = cubeRootUnit ^ 0 := by
    rw [pow_zero]
    exact (Units.ext h3).symm
  exact absurd (cubeRootUnit_pow_eq_pow_iff.1 h4) (by decide)

/-- The isomorphism classes of objects must form a set. The complex vector spaces graded by a
group that is not small, with the trivial braiding, are not such a category. -/
theorem not_isNoetherianAbelianRibbon_large :
    ¬ IsNoetherianAbelianRibbon ℂ
      (twist (1 : mulAbelianCocycles₃ (Multiplicative (Type →₀ ℤ)) ℂˣ)) := by
  intro h
  have hG := ((isNoetherianAbelianRibbon_twist_iff _).1 h).2
  have hf : Function.Injective fun X : Type =>
      Multiplicative.ofAdd (Finsupp.single X (1 : ℤ)) := fun X Y hXY =>
    Finsupp.single_left_injective one_ne_zero (Multiplicative.ofAdd.injective hXY)
  exact not_small_type.{0, 0} (small_of_injective hf)

end Concrete

section Representations

/-- The modules of a group algebra. The finite-dimensional representations of a group `G`
over a field `k` in which every element is a square, with the symmetric braiding and the
trivial twist, are a noetherian abelian ribbon category with finite-dimensional morphism
spaces, whatever the characteristic of `k`. -/
theorem isNoetherianAbelianRibbon_fdRep (k : Type u) [Field k] (G : Type u) [Group G]
    (hsq : ∀ a : k, IsSquare a) : IsNoetherianAbelianRibbon k (Iso.refl (𝟭 (FDRep k G))) :=
  ⟨isRibbon_refl_of_symmetric, ⟨inferInstance, rfl⟩, ⟨inferInstance, inferInstance⟩,
    fdRep_unit_end_bijective k G, hsq, fun _ _ => inferInstance, fdRep_isNoetherianObject k G,
    fdRep_small_skeleton k G⟩

/-- A category of the notion that is not semisimple. The representations of the group of
order two over the field with two elements are a noetherian abelian ribbon category with
finite-dimensional morphism spaces. The regular representation, the plane on which the
generator swaps the two coordinates, is not a direct sum of simple objects, so that the
category is not semisimple. -/
theorem isNoetherianAbelianRibbon_fdRep_cyclicTwo :
    IsNoetherianAbelianRibbon (ZMod 2)
        (Iso.refl (𝟭 (FDRep (ZMod 2) (Multiplicative (ZMod 2))))) ∧
      ¬ IsSemisimpleObject (swapPlane (ZMod 2)) ∧
      ¬ IsSemisimple (FDRep (ZMod 2) (Multiplicative (ZMod 2))) := by
  have h : ¬ IsSemisimpleObject (swapPlane (ZMod 2)) := fun h =>
    swapPlane_not_exists_bicone_simple (ZMod 2) h.exists_bicone
  exact ⟨isNoetherianAbelianRibbon_fdRep (ZMod 2) _
    fun a => ⟨a, (by decide : ∀ a : ZMod 2, a = a * a) a⟩, h,
    fun hs => h (hs.isSemisimpleObject _)⟩

/-- A category of the notion with infinitely many classes of simple objects: the complex
vector spaces graded by the integers, with the trivial braiding and the trivial twist. The
lines of distinct degrees are simple objects that are pairwise not isomorphic. -/
theorem isNoetherianAbelianRibbon_vecG_int :
    IsNoetherianAbelianRibbon ℂ
        (VecG.twist (1 : mulAbelianCocycles₃ (Multiplicative ℤ) ℂˣ)) ∧
      Infinite (SimpleClass
        (VecG ℂ (toCocycle (1 : mulAbelianCocycles₃ (Multiplicative ℤ) ℂˣ)))) :=
  ⟨(isNoetherianAbelianRibbon_twist_iff _).2
    ⟨fun a => (IsAlgClosed.exists_eq_mul_self a).imp fun _ h => h, inferInstance⟩,
    Infinite.of_injective _ (VecG.simpleClassEquiv ℂ _).injective⟩

end Representations

end NoetherianRibbonSanity

end TensorCat
