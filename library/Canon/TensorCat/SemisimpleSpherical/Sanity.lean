import Canon.TensorCat.SemisimpleSpherical
import Canon.ModifiedTrace
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.Hopf.FDRepGroupAlgebra
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Lemmas.TensorCat.SplittingNonDegenerate
import Canon.Lemmas.TensorCat.SplittingSimple
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.TensorCat.VecSpherical
import Canon.Lemmas.TemperleyLieb.SphericalQuotient
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for simple objects, semisimple spherical categories and their dimension

Four families of examples are used.

* Finite-dimensional vector spaces `FGModuleCat k`, as a linear category: the simple objects
  are the lines, they are the simple objects of Mathlib, and the ground field alone is a
  splitting family, while the empty family and the family of the ground field and the plane are
  not.
* The pointed category `TensorCat.Pointed c` of an abelian group `G` over a field `k`, with the
  pivotal structure of a character `κ` with values `±1`: it is a semisimple spherical category,
  finite exactly when `G` is finite, every object is simple, the dimension of the object of
  degree `g` is `κ g`, and the dimension of the category is the order of `G`.
* The finite-dimensional representations `Hopf.FDRep k k[G]` of a finite group `G` over an
  algebraically closed field in which the order of `G` is not zero, where simple objects need
  not have dimension `±1`: they form a finite semisimple spherical category, its dimension is
  again the order of `G`, and it is `6 = 1 + 1 + 4` for the symmetric group on three letters.
* The idempotent completion of the Temperley–Lieb category with loop value `q + q⁻¹`, where `q ^ 2`
  is a primitive `r`-th root of unity, divided by its negligible morphisms: a finite semisimple
  spherical category whose simple objects are given by the first `r - 1` Jones–Wenzl idempotents,
  of dimension `-2 r / (q - q⁻¹) ^ 2`.

In an additive spherical category an object is simple exactly when its algebra of endomorphisms
is isomorphic to that of the unit object, the field `F` of Barrett and Westbury.  Outside the
examples above their simple objects and those of Mathlib differ in both directions: the complex
numbers, in the `ℝ`-linear category of complex vector spaces, are simple for Mathlib only, and
the objects of the linear category of the order of the integers are simple for Barrett and
Westbury only.

A semisimple spherical category has no negligible morphism but zero, so that its simple objects
have non-zero dimensions; an additive spherical category with a splitting set has both properties
and is semisimple.  The quotient of an additive spherical category by its negligible morphisms,
which is non-degenerate by Theorem 2.9 of Barrett and Westbury, is therefore semisimple spherical
exactly when it has a splitting set.  A pivotal category with every other property of a semisimple
spherical category is spherical exactly when the objects of its splitting set have the dimensions
of their duals.

Barrett and Westbury define the dimension of finite semisimple spherical categories only.  Müger
adds the formal value `∞` for infinitely many simple objects; `muegerDim_eq` gives his dimension
back, and it tells the dimension `∞` of an infinite category from a dimension that is zero.

The sum `PivotalCategoryB.categoryDim` of the squares of the dimensions of a family of objects is
tested at the end: it is the dimension of the category for every system of representatives of
the simple objects, and for no other family in general (a missing or a repeated simple object
changes it); its values show that the dimensions are left dimensions and are squared.
-/

namespace CategoryTheory

namespace SemisimpleSphericalSanity

open MonoidalCategory TensorCat
open scoped TensorProduct

universe w v u

/-! ### Simple objects -/

section Simple

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- An object is simple exactly when its endomorphisms form a space of dimension one. -/
theorem isSimpleObject_iff_finrank (X : C) :
    IsSimpleObject k X ↔ Module.finrank k (X ⟶ X) = 1 :=
  bijective_algebraMap_end_iff_finrank X

/-- An object is simple exactly when its identity is not zero and every endomorphism is a
scalar multiple of the identity. -/
theorem isSimpleObject_iff_forall_exists_smul (X : C) :
    IsSimpleObject k X ↔ 𝟙 X ≠ 0 ∧ ∀ f : X ⟶ X, ∃ a : k, a • 𝟙 X = f :=
  ⟨fun h => ⟨id_ne_zero_of_bijective_algebraMap h, exists_smul_id_eq h⟩,
    fun h => bijective_algebraMap_end_of_forall_exists_smul h.1 h.2⟩

/-- An object isomorphic to a simple object is simple. -/
theorem isSimpleObject_of_iso {X Y : C} (h : IsSimpleObject k X) (e : X ≅ Y) :
    IsSimpleObject k Y :=
  bijective_algebraMap_end_of_iso h e

/-- A zero object is not simple. -/
theorem not_isSimpleObject_of_isZero {X : C} (h : Limits.IsZero X) : ¬ IsSimpleObject k X :=
  fun hX => id_ne_zero_of_bijective_algebraMap hX (h.eq_of_src _ _)

/-- Schur's lemma: over an algebraically closed field, in a linear category with kernels, a
simple object in the sense of Mathlib with finite-dimensional endomorphisms is simple. -/
theorem isSimpleObject_of_simple [IsAlgClosed k] [Limits.HasKernels C] (X : C) [Simple X]
    [FiniteDimensional k (X ⟶ X)] : IsSimpleObject k X :=
  bijective_algebraMap_end_of_simple k X

/-- The simple objects of Barrett and Westbury are the simple objects of Geer, Patureau-Mirand
and Virelizier, `ModifiedTrace.IsSimple`: both ask that the endomorphisms be the scalars. -/
theorem isSimpleObject_iff_modifiedTrace_isSimple (X : C) :
    IsSimpleObject k X ↔ ModifiedTrace.IsSimple k X :=
  Iff.rfl

end Simple

section SimpleVec

variable (k : Type u) [Field k]

/-- A finite-dimensional vector space is simple exactly when it is a line. -/
theorem isSimpleObject_fgModuleCat_iff (V : FGModuleCat.{u} k) :
    IsSimpleObject k V ↔ Module.finrank k V = 1 :=
  fgModuleCat_bijective_algebraMap_end_iff V

/-- For finite-dimensional vector spaces, over any field, the simple objects are the simple
objects of Mathlib. -/
theorem isSimpleObject_fgModuleCat_iff_simple (V : FGModuleCat.{u} k) :
    IsSimpleObject k V ↔ Simple V :=
  (isSimpleObject_fgModuleCat_iff k V).trans (fgModuleCat_simple_iff_finrank_eq_one V).symm

/-- The unit object of the category of finite-dimensional vector spaces is simple. -/
theorem isSimpleObject_fgModuleCat_unit : IsSimpleObject k (𝟙_ (FGModuleCat.{u} k)) :=
  fgModuleCat_unit_end

/-- The plane `ℚ²` is not simple: its endomorphisms are the two-by-two matrices. -/
theorem not_isSimpleObject_fgModuleCat_plane :
    ¬ IsSimpleObject ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ)) := by
  rw [isSimpleObject_fgModuleCat_iff]
  change Module.finrank ℚ (Fin 2 → ℚ) ≠ 1
  rw [Module.finrank_fin_fun]
  decide

/-- The zero space is not simple: its only endomorphism is zero. -/
theorem not_isSimpleObject_fgModuleCat_zero :
    ¬ IsSimpleObject ℚ (FGModuleCat.of ℚ PUnit.{1}) := by
  rw [isSimpleObject_fgModuleCat_iff]
  change Module.finrank ℚ PUnit.{1} ≠ 1
  rw [Module.finrank_zero_of_subsingleton]
  decide

end SimpleVec

section SimpleMathlib

/-- The complex numbers, an object of the `ℝ`-linear category of complex vector spaces, are
simple in the sense of Mathlib and not in the sense of Barrett and Westbury: multiplication by
`i` is an endomorphism that is not a real multiple of the identity. -/
theorem simple_and_not_isSimpleObject_complex :
    Simple (ModuleCat.of ℂ ℂ) ∧ ¬ IsSimpleObject ℝ (ModuleCat.of ℂ ℂ) := by
  refine ⟨inferInstance, fun h => ?_⟩
  obtain ⟨a, ha⟩ := h.2 (ModuleCat.ofHom (Complex.I • LinearMap.id))
  rw [Algebra.algebraMap_eq_smul_one] at ha
  have h1 : a • (1 : ℂ) = Complex.I • (1 : ℂ) :=
    congrArg (fun f : End (ModuleCat.of ℂ ℂ) => (ModuleCat.Hom.hom f) (1 : ℂ)) ha
  have h2 := congrArg Complex.im h1
  rw [Complex.real_smul, mul_one, Complex.ofReal_im, smul_eq_mul, mul_one, Complex.I_im] at h2
  exact zero_ne_one h2

/-- In the linear category of the order of the integers every object is simple, its
endomorphisms being the scalars, and none is simple in the sense of Mathlib: the non-zero
morphism from the preceding object is a monomorphism and not an isomorphism. -/
theorem isSimpleObject_and_not_simple_ofLE (k : Type u) [Field k]
    (X : (HomSystem.ofLE k k ℤ).Cat) : IsSimpleObject k X ∧ ¬ Simple X := by
  refine ⟨HomSystem.bijective_algebraMap_end _ X, fun hX => ?_⟩
  let Y : (HomSystem.ofLE k k ℤ).Cat := ⟨X.as - 1⟩
  let f : Y ⟶ X := HomSystem.homMk 1 (HomSystem.mem_ofLE_of_le (sub_one_lt X.as).le 1)
  have hmono : Mono f := ⟨fun g h hgh => HomSystem.hom_ext (by
    have := congrArg Subtype.val hgh
    simpa [f] using this)⟩
  have hf : f ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  have hiso : IsIso f := (Simple.mono_isIso_iff_nonzero f).2 hf
  have hinv : inv f = 0 := HomSystem.eq_zero_of_not_le _ (not_le.2 (sub_one_lt X.as))
  have h1 := congrArg Subtype.val (IsIso.hom_inv_id f)
  rw [hinv] at h1
  simp at h1

end SimpleMathlib

/-! ### Splitting families -/

section Splitting

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {J : Type*} {S : J → C}

/-- The identity of a member of a splitting family is not zero. -/
theorem id_ne_zero_of_isSplittingFamily (h : IsSplittingFamily k S) (j : J) : 𝟙 (S j) ≠ 0 :=
  h.id_ne_zero j

/-- Every member of a splitting family is simple (Barrett–Westbury, Lemma 2.11). -/
theorem isSimpleObject_of_isSplittingFamily (h : IsSplittingFamily k S) (j : J) :
    IsSimpleObject k (S j) :=
  h.isSimpleObject j

/-- Every simple object is isomorphic to exactly one member of a splitting family
(Barrett–Westbury, Lemma 2.11). -/
theorem existsUnique_iso_of_isSplittingFamily (h : IsSplittingFamily k S) {X : C}
    (hX : IsSimpleObject k X) : ∃! j, Nonempty (X ≅ S j) :=
  h.existsUnique_iso hX

/-- There is no non-zero morphism between distinct members of a splitting family. -/
theorem eq_zero_of_isSplittingFamily (h : IsSplittingFamily k S) {i j : J} (hij : i ≠ j)
    (g : S i ⟶ S j) : g = 0 :=
  h.eq_zero_of_ne hij g

/-- Every morphism is a finite sum of composites through members of a splitting family:
composition is onto. -/
theorem exists_sum_comp_eq_of_isSplittingFamily (h : IsSplittingFamily k S) {X Y : C}
    (f : X ⟶ Y) :
    ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ Y)), ∑ m, (a m).2.1 ≫ (a m).2.2 = f :=
  h.exists_sum_comp_eq f

/-- The splitting condition in elementary terms: the members are simple, there is no non-zero
morphism between distinct members, and the identity of every object is a finite sum of
composites through members. -/
theorem isSplittingFamily_iff :
    IsSplittingFamily k S ↔ (∀ j, IsSimpleObject k (S j)) ∧
      (∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0) ∧
      ∀ X : C, ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)),
        ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X := by
  refine ⟨fun h => ⟨isSimpleObject_of_isSplittingFamily k h,
    fun _ _ hij g => eq_zero_of_isSplittingFamily k h hij g,
    Splitting.exists_sum_comp_eq_id h.2.2⟩,
    fun h => ⟨fun j => ⟨⟨𝟙 (S j), 0, id_ne_zero_of_bijective_algebraMap (h.1 j)⟩⟩,
      fun i j ⟨e⟩ => ?_, Splitting.bijective_of_orthogonal h.1 h.2.1 h.2.2⟩⟩
  by_contra hij
  apply id_ne_zero_of_bijective_algebraMap (h.1 i)
  rw [← e.hom_inv_id, h.2.1 i j hij e.hom, Limits.zero_comp]

/-- The members of a splitting family are pairwise non-isomorphic because composition is
injective: the condition on isomorphisms in the definition follows from the other two. -/
theorem isSplittingFamily_iff_bijective :
    IsSplittingFamily k S ↔ (∀ j, Nontrivial (End (S j))) ∧
      ∀ X Y : C, Function.Bijective (compositionSum k S X Y) := by
  refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun i j ⟨e⟩ => ?_, h.2⟩⟩
  by_contra hij
  have h0 : 𝟙 (S i) ≠ 0 := by
    intro h0
    obtain ⟨a, b, hab⟩ := (h.1 i).exists_pair_ne
    apply hab
    have ha : a = a ≫ 𝟙 (S i) := (Category.comp_id a).symm
    have hb : b = b ≫ 𝟙 (S i) := (Category.comp_id b).symm
    rw [ha, hb, h0, Limits.comp_zero, Limits.comp_zero]
  exact Splitting.not_injective_of_iso hij e h0 (h.2 (S i) (S i)).1

/-- Any system of representatives of the isomorphism classes of simple objects is a splitting
family, if there is a splitting family at all. -/
theorem isSplittingFamily_of_complete (h : IsSplittingFamily k S) {J' : Type*} {S' : J' → C}
    (hs : ∀ j, IsSimpleObject k (S' j)) (hinj : ∀ i j, Nonempty (S' i ≅ S' j) → i = j)
    (hc : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S' j)) :
    IsSplittingFamily k S' :=
  h.of_complete hs hinj hc

/-- Two splitting families are in bijection, corresponding members being isomorphic: the
splitting family is fixed by the category up to isomorphism of its members. -/
theorem exists_equiv_of_isSplittingFamily (h : IsSplittingFamily k S) {J' : Type*}
    {S' : J' → C} (h' : IsSplittingFamily k S') :
    ∃ e : J ≃ J', ∀ j, Nonempty (S j ≅ S' (e j)) :=
  exists_equiv_of_forall_exists_iso (P := IsSimpleObject k)
    (isSimpleObject_of_isSplittingFamily k h) h.2.1
    (fun _ hX => (existsUnique_iso_of_isSplittingFamily k h hX).exists)
    (isSimpleObject_of_isSplittingFamily k h') h'.2.1
    (fun _ hX => (existsUnique_iso_of_isSplittingFamily k h' hX).exists)

/-- A family that splits a category with a non-zero object has a member. -/
theorem nonempty_of_isSplittingFamily (h : IsSplittingFamily k S) {X : C} (hX : 𝟙 X ≠ 0) :
    Nonempty J :=
  Splitting.nonempty_of_surjective hX (h.2.2 X X).2

/-- In a linear category with a splitting family the simple objects are the simple objects of
Mathlib: the objects whose non-zero subobjects are the whole object. -/
theorem isSimpleObject_iff_simple (h : IsSplittingFamily k S) (X : C) :
    IsSimpleObject k X ↔ Simple X :=
  Splitting.bijective_algebraMap_end_iff_simple (isSimpleObject_of_isSplittingFamily k h)
    (fun _ _ hij g => eq_zero_of_isSplittingFamily k h hij g)
    (Splitting.exists_sum_comp_eq_id h.2.2) X

end Splitting

section SplittingVec

/-- The ground field alone is a splitting family of the category of finite-dimensional vector
spaces: every linear map is a sum of maps of rank one. -/
theorem isSplittingFamily_fgModuleCat (k : Type u) [Field k] :
    IsSplittingFamily k fun _ : Unit => FGModuleCat.of k k :=
  (isSplittingFamily_iff k).2
    ⟨fun _ => (fgModuleCat_bijective_algebraMap_end_iff _).2 (Module.finrank_self k),
      fun i j hij => absurd (Subsingleton.elim i j) hij,
      fgModuleCat_exists_sum_comp_eq_id _ () (Iso.refl _)⟩

/-- The empty family does not split the category of finite-dimensional vector spaces. -/
theorem not_isSplittingFamily_fgModuleCat_empty :
    ¬ IsSplittingFamily ℚ (fun a : Empty => (a.elim : FGModuleCat.{0} ℚ)) := fun h =>
  (nonempty_of_isSplittingFamily ℚ h (fgModuleCatPair_id_ne_zero (k := ℚ) true)).elim
    fun a => a.elim

/-- The ground field and the plane together do not split the category of finite-dimensional
vector spaces: composition is onto, but the identity of the ground field is a composite through
either of them. -/
theorem not_isSplittingFamily_fgModuleCatPair : ¬ IsSplittingFamily ℚ (fgModuleCatPair ℚ) := by
  intro h
  obtain ⟨p, q, p', q', hpq, h0⟩ := fgModuleCatPair_comp_eq (k := ℚ)
  exact Splitting.not_injective_of_comp_eq (S := fgModuleCatPair ℚ) (by decide : true ≠ false)
    p q p' q' hpq h0 (h.2.2 _ _).1

end SplittingVec

/-! ### Semisimple spherical categories and their dimension -/

section Spherical

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The unit object of a semisimple spherical category is simple. -/
theorem isSimpleObject_unit (hC : IsSemisimpleSpherical k C) : IsSimpleObject k (𝟙_ C) :=
  hC.1.algebraMap_bijective

/-- In an additive spherical category, whose ground field is the ring `F` of endomorphisms of
the unit object, an object is simple exactly when its algebra of endomorphisms is isomorphic to
`F`: the condition `End(a) ≅ F` of Barrett and Westbury. -/
theorem isSimpleObject_iff_nonempty_algEquiv_end_unit [hC : IsAdditiveSpherical k C] (X : C) :
    IsSimpleObject k X ↔ Nonempty (End X ≃ₐ[k] End (𝟙_ C)) := by
  let e₁ : k ≃ₐ[k] End (𝟙_ C) :=
    AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙_ C))) hC.algebraMap_bijective
  refine ⟨fun h => ⟨(AlgEquiv.ofBijective (Algebra.ofId k (End X)) h).symm.trans e₁⟩, ?_⟩
  rintro ⟨e⟩
  have h : ⇑(algebraMap k (End X)) = ⇑(e₁.trans e.symm) := by
    funext a
    exact ((e₁.trans e.symm).commutes a).symm
  change Function.Bijective ⇑(algebraMap k (End X))
  rw [h]
  exact (e₁.trans e.symm).bijective

/-- In a semisimple spherical category zero is the only negligible morphism, a morphism being
negligible when it pairs to zero with every morphism in the opposite direction. -/
theorem eq_zero_of_mem_negligible (hC : IsSemisimpleSpherical k C) {X Y : C} {f : X ⟶ Y}
    (hf : f ∈ (TensorIdeal.negligible k C).hom X Y) : f = 0 :=
  haveI := hC.1.toIsSpherical
  (hC.2.1 X Y).1 f ((TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero f).1 hf)

/-- In a semisimple spherical category a simple object has non-zero dimension: its endomorphisms
are scalars, so if its dimension were zero its identity would pair to zero with each of them and
would be a negligible morphism, hence zero. -/
theorem scalarDim_ne_zero_of_isSimpleObject (hC : IsSemisimpleSpherical k C) {X : C}
    (hX : IsSimpleObject k X) : PivotalCategoryB.scalarDim k X ≠ 0 := by
  intro h0
  have hunit := hC.1.algebraMap_bijective
  have hdim : PivotalCategoryB.leftTrace (𝟙 X) = 0 := by
    have h := TensorCat.endScalar_smul_id_eq hunit (PivotalCategoryB.dim X)
    rw [show TensorCat.endScalar k (PivotalCategoryB.dim X) = PivotalCategoryB.scalarDim k X
      from rfl, h0, zero_smul] at h
    exact h.symm
  have hid : 𝟙 X = 0 := by
    refine (hC.2.1 X X).1 (𝟙 X) fun g => ?_
    obtain ⟨a, rfl⟩ := hX.2 g
    rw [Category.id_comp, Algebra.algebraMap_eq_smul_one, PivotalCategoryB.leftTrace_smul]
    change a • PivotalCategoryB.leftTrace (𝟙 X) = 0
    rw [hdim, smul_zero]
  have h10 : (1 : k) = 0 := hX.1 (by rw [map_one, map_zero]; exact hid)
  exact one_ne_zero h10

variable (C) in
/-- Non-degeneracy follows from the other conditions: no simple object of a category with a
splitting set has dimension zero, so an additive spherical category is semisimple as soon as it has
a splitting set. -/
theorem isSemisimpleSpherical_iff_exists_isSplittingFamily :
    IsSemisimpleSpherical k C ↔
      IsAdditiveSpherical k C ∧ ∃ A : Set C, IsSplittingFamily k fun a : A => (a : C) :=
  isSemisimpleSpherical_iff

variable (C) in
/-- The quotient of an additive spherical category by its negligible morphisms is additive,
spherical and non-degenerate (Barrett–Westbury, Theorem 2.9), so it is a semisimple spherical
category exactly when it has a splitting set of objects. -/
theorem isSemisimpleSpherical_negligible_quotient_iff [IsAdditiveSpherical k C] :
    IsSemisimpleSpherical k (TensorIdeal.negligible k C).Quotient ↔
      ∃ J : Set (TensorIdeal.negligible k C).Quotient,
        IsSplittingFamily k fun a : J => (a : (TensorIdeal.negligible k C).Quotient) :=
  ⟨fun h => h.2.2, fun h => ⟨IsAdditiveSpherical.negligible_quotient k C,
    IsAdditiveSpherical.negligible_quotient_isNonDegenerate k C, h⟩⟩

/-- A pivotal category that has every property of a semisimple spherical category except,
possibly, the equality of the two traces is spherical exactly when each object of its splitting
set has the dimension of its dual: a morphism is a sum of composites through the set, both
traces are cyclic, and the endomorphisms of a member are scalars. -/
theorem isSemisimpleSpherical_iff_scalarDim_rightDual
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) (hnd : IsNonDegenerate C) {J : Set C}
    (hJ : IsSplittingFamily k fun a : J => (a : C)) :
    IsSemisimpleSpherical k C ↔
      ∀ a ∈ J, PivotalCategoryB.scalarDim k (aᘁ : C) = PivotalCategoryB.scalarDim k a := by
  refine ⟨fun h a _ => ?_, fun h => ?_⟩
  · have := h.1.toIsSpherical
    exact PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hunit a
  have hmate : ∀ {X : C} (f : X ⟶ X),
      PivotalCategoryB.leftTrace (fᘁ) = PivotalCategoryB.rightTrace f := fun f =>
    Pivotal.RigidDuals.loop_left_rightAdjointMate (fun X : C => PivotalCategoryB.pivotalIso X)
      (fun f => PivotalCategoryB.pivotalIso_naturality f)
      (fun X Y => PivotalCategoryB.pivotalIso_tensor X Y) f
  have hcomm : ∀ {X Y : C} (p : X ⟶ Y) (q : Y ⟶ X),
      PivotalCategoryB.rightTrace (p ≫ q) = PivotalCategoryB.rightTrace (q ≫ p) := by
    intro X Y p q
    rw [← hmate, ← hmate, comp_rightAdjointMate, comp_rightAdjointMate,
      PivotalCategoryB.leftTrace_comp_comm]
  have hid : ∀ a : J, PivotalCategoryB.rightTrace (𝟙 (a : C)) =
      PivotalCategoryB.leftTrace (𝟙 (a : C)) := by
    intro a
    have ha := h a a.2
    rw [PivotalCategoryB.scalarDim_rightDual k hunit] at ha
    rw [← endScalar_smul_id_eq hunit (PivotalCategoryB.rightTrace (𝟙 (a : C))), ha]
    exact endScalar_smul_id_eq hunit (PivotalCategoryB.dim (a : C))
  suffices hs : IsSpherical C from
    ⟨{ toIsSpherical := hs, algebraMap_bijective := hunit, finite_hom := hfin }, hnd, J, hJ⟩
  refine ⟨fun {X} f => ?_⟩
  obtain ⟨n, a, rfl⟩ := hJ.exists_sum_comp_eq f
  have hL := map_sum (AddMonoidHom.mk' (PivotalCategoryB.leftTrace (C := C) (X := X))
    PivotalCategoryB.leftTrace_add) (fun m => (a m).2.1 ≫ (a m).2.2) Finset.univ
  have hR := map_sum (AddMonoidHom.mk' (PivotalCategoryB.rightTrace (C := C) (X := X))
    PivotalCategoryB.rightTrace_add) (fun m => (a m).2.1 ≫ (a m).2.2) Finset.univ
  rw [AddMonoidHom.mk'_apply] at hL hR
  rw [hL, hR]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [PivotalCategoryB.leftTrace_comp_comm, hcomm]
  obtain ⟨c, hc⟩ := hJ.exists_smul_id_eq _ ((a m).2.2 ≫ (a m).2.1)
  rw [← hc, PivotalCategoryB.leftTrace_smul, PivotalCategoryB.rightTrace_smul, hid]

/-- A semisimple spherical category has a set of simple objects that contains exactly one
isomorphic copy of every simple object (Barrett–Westbury, Lemma 2.11). -/
theorem exists_set_of_isSemisimpleSpherical (hC : IsSemisimpleSpherical k C) :
    ∃ J : Set C, (∀ a ∈ J, IsSimpleObject k a) ∧
      ∀ X : C, IsSimpleObject k X → ∃! a, a ∈ J ∧ Nonempty (X ≅ a) := by
  obtain ⟨J, hJ⟩ := hC.2.2
  refine ⟨J, fun a ha => isSimpleObject_of_isSplittingFamily k hJ ⟨a, ha⟩, fun X hX => ?_⟩
  obtain ⟨j, hj, huniq⟩ := existsUnique_iso_of_isSplittingFamily k hJ hX
  exact ⟨j.1, ⟨j.2, hj⟩, fun a ha => congrArg Subtype.val (huniq ⟨a, ha.1⟩ ha.2)⟩

/-- In a semisimple spherical category every system of representatives of the isomorphism
classes of simple objects is a splitting family. -/
theorem isSplittingFamily_of_isSemisimpleSpherical (hC : IsSemisimpleSpherical k C)
    {J : Type*} {S : J → C} (hS : ∀ j, IsSimpleObject k (S j))
    (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j)) :
    IsSplittingFamily k S := by
  obtain ⟨J₀, hJ₀⟩ := hC.2.2
  exact isSplittingFamily_of_complete k hJ₀ hS hSinj hSall

/-- A semisimple spherical category is finite exactly when a system of representatives of the
isomorphism classes of its simple objects is finite. -/
theorem isFiniteSemisimpleSpherical_iff_finite (hC : IsSemisimpleSpherical k C)
    {J : Type*} {S : J → C} (hS : ∀ j, IsSimpleObject k (S j))
    (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j)) :
    IsFiniteSemisimpleSpherical k C ↔ Finite J :=
  ⟨fun h => (finite_image_quotient_iff hS hSinj hSall).1 h.2,
    fun h => ⟨hC, (finite_image_quotient_iff hS hSinj hSall).2 h⟩⟩

/-- In a semisimple spherical category the product of the dimensions of two objects `a` and
`b` is the sum over the members `c` of a splitting family of the dimension of `c` times the
dimension of the space of morphisms from `c` to `a ⊗ b` (Barrett–Westbury, Lemma 2.14). -/
theorem scalarDim_mul_scalarDim_eq_finsum (hC : IsSemisimpleSpherical k C) {J : Type*}
    {S : J → C} (hS : IsSplittingFamily k S) (a b : C) :
    PivotalCategoryB.scalarDim k a * PivotalCategoryB.scalarDim k b =
      ∑ᶠ j, PivotalCategoryB.scalarDim k (S j) * (Module.finrank k (S j ⟶ a ⊗ b) : k) := by
  have hunit := hC.1.algebraMap_bijective
  have := hC.1.finite_hom
  rw [← PivotalCategoryB.scalarDim_tensor k hunit]
  exact Splitting.apply_id_eq_finsum (isSimpleObject_of_isSplittingFamily k hS)
    (fun i j hij g => eq_zero_of_isSplittingFamily k hS hij g)
    (fun X f => PivotalCategoryB.scalarTrace k f)
    (fun X f g => PivotalCategoryB.scalarTrace_add k hunit f g)
    (fun X b f => PivotalCategoryB.scalarTrace_smul k hunit b f)
    (fun X Y f g => PivotalCategoryB.scalarTrace_comp_comm k f g)
    (Splitting.exists_sum_comp_eq_id hS.2.2 (a ⊗ b))

/-- The scalar that the definition of the dimension of the category reads off the dimension of
an object, through the bijection from the ground field to the endomorphisms of the unit object,
is the scalar dimension of the object. -/
theorem ringEquiv_symm_dim [hC : IsAdditiveSpherical k C] (X : C) :
    (RingEquiv.ofBijective (algebraMap k (End (𝟙_ C))) hC.algebraMap_bijective).symm
      (PivotalCategoryB.dim X) = PivotalCategoryB.scalarDim k X :=
  ringEquiv_ofBijective_symm_apply _ _

/-- The dimension of an additive spherical category is the sum of the squares of the dimensions
of the members of any system of representatives of the isomorphism classes of simple objects.
In particular it does not depend on the object chosen in each class (Barrett–Westbury,
Definition 2.13). -/
theorem categoryDim_eq_finsum [hC : IsAdditiveSpherical k C] {J : Type*} {S : J → C}
    (hS : ∀ j, IsSimpleObject k (S j)) (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j)) :
    IsAdditiveSpherical.categoryDim k C = ∑ᶠ j, PivotalCategoryB.scalarDim k (S j) ^ 2 :=
  IsAdditiveSpherical.categoryDim_eq_finsum hS hSinj hSall

/-- For a finite system of representatives of the isomorphism classes of simple objects the
dimension of the category is the finite sum of the squares of the dimensions of its members. -/
theorem categoryDim_eq_sum [IsAdditiveSpherical k C] {J : Type*} [Fintype J] {S : J → C}
    (hS : ∀ j, IsSimpleObject k (S j)) (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j)) :
    IsAdditiveSpherical.categoryDim k C = ∑ j, PivotalCategoryB.scalarDim k (S j) ^ 2 := by
  rw [categoryDim_eq_finsum k hS hSinj hSall, finsum_eq_sum_of_fintype]

/-- The dimension of the category is the sum `PivotalCategoryB.categoryDim` of the squares of
the dimensions of a family, for any system of representatives of the isomorphism classes of
simple objects. -/
theorem categoryDim_eq_categoryDim [IsAdditiveSpherical k C] {J : Type*} {S : J → C}
    (hS : ∀ j, IsSimpleObject k (S j)) (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j)) :
    IsAdditiveSpherical.categoryDim k C = PivotalCategoryB.categoryDim k S :=
  categoryDim_eq_finsum k hS hSinj hSall

/-- The dimension of a semisimple spherical category is the sum of the squares of the
dimensions of the members of a splitting family. -/
theorem categoryDim_eq_finsum_of_isSplittingFamily [IsAdditiveSpherical k C] {J : Type*}
    {S : J → C} (h : IsSplittingFamily k S) :
    IsAdditiveSpherical.categoryDim k C = ∑ᶠ j, PivotalCategoryB.scalarDim k (S j) ^ 2 :=
  categoryDim_eq_finsum k (isSimpleObject_of_isSplittingFamily k h) h.2.1
    fun _ hX => (existsUnique_iso_of_isSplittingFamily k h hX).exists

/-- An additive spherical category in which every simple object is isomorphic to the unit
object has dimension `1`. -/
theorem categoryDim_eq_one [hC : IsAdditiveSpherical k C]
    (h : ∀ X : C, IsSimpleObject k X → Nonempty (X ≅ 𝟙_ C)) :
    IsAdditiveSpherical.categoryDim k C = 1 := by
  rw [categoryDim_eq_finsum k (S := fun _ : Unit => 𝟙_ C) (fun _ => hC.algebraMap_bijective)
    (fun _ _ _ => rfl) (fun X hX => ⟨(), h X hX⟩), finsum_unique,
    PivotalCategoryB.scalarDim_unit k hC.algebraMap_bijective, one_pow]

/-- In a finite semisimple spherical category, where Barrett and Westbury define it, the
dimension `K` is the sum of the squares of the dimensions over a finite set of simple objects
with one member in each isomorphism class (Barrett–Westbury, Definition 2.13). -/
theorem exists_finset_categoryDim_eq_sum [IsAdditiveSpherical k C]
    (hC : IsFiniteSemisimpleSpherical k C) :
    ∃ J : Finset C, (∀ a ∈ J, IsSimpleObject k a) ∧
      (∀ X : C, IsSimpleObject k X → ∃! a, a ∈ J ∧ Nonempty (X ≅ a)) ∧
      IsAdditiveSpherical.categoryDim k C = ∑ a ∈ J, PivotalCategoryB.scalarDim k a ^ 2 := by
  obtain ⟨J, hJ, huniq⟩ := exists_set_of_isSemisimpleSpherical k hC.1
  have hinj : ∀ i j : J, Nonempty ((i : C) ≅ j) → i = j := fun i j hij =>
    Subtype.ext ((huniq i (hJ i i.2)).unique ⟨i.2, ⟨Iso.refl _⟩⟩ ⟨j.2, hij⟩)
  have hall : ∀ X : C, IsSimpleObject k X → ∃ j : J, Nonempty (X ≅ j) := fun X hX => by
    obtain ⟨a, ⟨ha, e⟩, -⟩ := huniq X hX
    exact ⟨⟨a, ha⟩, e⟩
  have hfin : J.Finite := Set.finite_coe_iff.1
    ((isFiniteSemisimpleSpherical_iff_finite k hC.1 (S := fun a : J => (a : C))
      (fun a => hJ a a.2) hinj hall).1 hC)
  refine ⟨hfin.toFinset, fun a ha => hJ a (hfin.mem_toFinset.1 ha), fun X hX => ?_, ?_⟩
  · simpa only [hfin.mem_toFinset] using huniq X hX
  · rw [categoryDim_eq_finsum k (S := fun a : J => (a : C)) (fun a => hJ a a.2) hinj hall,
      finsum_set_coe_eq_finsum_mem (f := fun a => PivotalCategoryB.scalarDim k a ^ 2)]
    exact finsum_mem_eq_finite_toFinset_sum _ hfin

/-- The squares of the dimensions of simple objects are not zero in a semisimple spherical category.
So its dimension is `∞` exactly when it has infinitely many simple objects up to isomorphism. -/
theorem extendedDim_eq_top_iff [hA : IsAdditiveSpherical k C] (hC : IsSemisimpleSpherical k C) :
    IsAdditiveSpherical.extendedDim k C = ⊤ ↔ ¬ IsFiniteSemisimpleSpherical k C := by
  have hs : ∀ c ∈ _root_.Quotient.mk (isIsomorphicSetoid C) '' {X : C | IsSimpleObject k X},
      (RingEquiv.ofBijective (algebraMap k (End (𝟙_ C))) hA.algebraMap_bijective).symm
        (PivotalCategoryB.dim (_root_.Quotient.out c)) ^ 2 ≠ 0 := by
    rintro _ ⟨X, hX, rfl⟩
    rw [ringEquiv_symm_dim]
    obtain ⟨e⟩ := _root_.Quotient.exact
      (_root_.Quotient.out_eq (_root_.Quotient.mk (isIsomorphicSetoid C) X))
    exact pow_ne_zero 2
      (scalarDim_ne_zero_of_isSimpleObject k hC (isSimpleObject_of_iso k hX e.symm))
  unfold IsAdditiveSpherical.extendedDim
  dsimp only
  rw [Set.inter_eq_left.2 fun c hc => Function.mem_support.2 (hs c hc)]
  split_ifs with h
  · exact ⟨fun h' => absurd h' WithTop.coe_ne_top, fun h' => absurd ⟨hC, h⟩ h'⟩
  · exact ⟨fun _ hf => h hf.2, fun _ => rfl⟩

/-- The dimension of a finite semisimple spherical category is a number, and not `∞`. -/
theorem extendedDim_eq_categoryDim [IsAdditiveSpherical k C]
    (hC : IsFiniteSemisimpleSpherical k C) :
    IsAdditiveSpherical.extendedDim k C = (IsAdditiveSpherical.categoryDim k C : k) := by
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1 fun h => (extendedDim_eq_top_iff k hC.1).1 h hC
  rw [IsAdditiveSpherical.categoryDim, ← hd, WithTop.untopD_coe]

/-- A semisimple spherical category with infinitely many simple objects up to isomorphism has the
dimension `∞`, for which `categoryDim` has the default `0`.  So a category in which it is not `0` is
finite. -/
theorem isFiniteSemisimpleSpherical_of_categoryDim_ne_zero [IsAdditiveSpherical k C]
    (hC : IsSemisimpleSpherical k C) (h : IsAdditiveSpherical.categoryDim k C ≠ 0) :
    IsFiniteSemisimpleSpherical k C := by
  by_contra hfin
  rw [IsAdditiveSpherical.categoryDim, (extendedDim_eq_top_iff k hC).2 hfin] at h
  exact h rfl

/-- **Müger's dimension.**  Müger (*From subfactors to categories and topology I*, Definition 2.5)
gives every semisimple category a dimension: the sum of the squares of the dimensions of a system
of representatives of the isomorphism classes of simple objects if the system is finite, and the
formal value `∞` if it is infinite.  So a dimension that is zero is told from an infinite one. -/
theorem muegerDim_eq [IsAdditiveSpherical k C] (hC : IsSemisimpleSpherical k C) {J : Type*}
    {S : J → C} (hS : ∀ j, IsSimpleObject k (S j)) (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j)) :
    (∀ [Fintype J], IsAdditiveSpherical.extendedDim k C =
      (∑ j, PivotalCategoryB.scalarDim k (S j) ^ 2 : k)) ∧
      ∀ [Infinite J], IsAdditiveSpherical.extendedDim k C = ⊤ := by
  have hfin := isFiniteSemisimpleSpherical_iff_finite k hC hS hSinj hSall
  refine ⟨fun {_} => ?_, fun {_} => (extendedDim_eq_top_iff k hC).2 fun h => ?_⟩
  · rw [extendedDim_eq_categoryDim k (hfin.2 inferInstance), categoryDim_eq_sum k hS hSinj hSall]
  · have := hfin.1 h
    exact not_finite J

/-! ### Simple objects in the sense of Mathlib -/

/-- A semisimple spherical category is finite exactly when it has finitely many isomorphism
classes of simple objects in the sense of Mathlib. -/
theorem isFiniteSemisimpleSpherical_iff_finite_simpleClass (hC : IsSemisimpleSpherical k C) :
    IsFiniteSemisimpleSpherical k C ↔ Finite (TensorCat.SimpleClass C) := by
  obtain ⟨J₀, h⟩ := hC.2.2
  exact ⟨fun hf => (Splitting.finite_image_quotient_iff_finite_simpleClass
      (isSimpleObject_of_isSplittingFamily k h)
      (fun _ _ hij g => eq_zero_of_isSplittingFamily k h hij g)
      (Splitting.exists_sum_comp_eq_id h.2.2)).1 hf.2,
    fun hf => ⟨hC, (Splitting.finite_image_quotient_iff_finite_simpleClass
      (isSimpleObject_of_isSplittingFamily k h)
      (fun _ _ hij g => eq_zero_of_isSplittingFamily k h hij g)
      (Splitting.exists_sum_comp_eq_id h.2.2)).2 hf⟩⟩

/-- The dimension of a semisimple spherical category is the sum of the squares of the
dimensions of the chosen representatives of the isomorphism classes of simple objects in the
sense of Mathlib. -/
theorem categoryDim_eq_finsum_simpleClass [IsAdditiveSpherical k C]
    (hC : IsSemisimpleSpherical k C) :
    IsAdditiveSpherical.categoryDim k C =
      ∑ᶠ a : TensorCat.SimpleClass C, PivotalCategoryB.scalarDim k a.out ^ 2 := by
  obtain ⟨J₀, h⟩ := hC.2.2
  rw [categoryDim_eq_finsum_of_isSplittingFamily k h]
  exact Splitting.finsum_scalarDim_sq_eq_finsum_simpleClass
    (isSimpleObject_of_isSplittingFamily k h)
    (fun _ _ hij g => eq_zero_of_isSplittingFamily k h hij g)
    (Splitting.exists_sum_comp_eq_id h.2.2) (isSimpleObject_of_isSplittingFamily k h) h.2.1
    fun _ hX => (existsUnique_iso_of_isSplittingFamily k h hX).exists

end Spherical

/-! ### Finite-dimensional vector spaces -/

section SphericalVec

variable (K : Type u) [Field K] [PivotalCategoryB (FGModuleCat.{u} K)]

/-- Finite-dimensional vector spaces over a field, with their pivotal structure, form a finite
semisimple spherical category: the ground field alone is a splitting set. -/
theorem isFiniteSemisimpleSpherical_fgModuleCat :
    IsFiniteSemisimpleSpherical K (FGModuleCat.{u} K) := by
  refine ⟨⟨fgModuleCat_isAdditiveSpherical, fgModuleCat_isNonDegenerate,
    {FGModuleCat.of K K}, (isSplittingFamily_iff K).2 ⟨fun a => ?_, fun i j hij => ?_, ?_⟩⟩, ?_⟩
  · rw [show (a : FGModuleCat.{u} K) = FGModuleCat.of K K from a.2]
    exact (fgModuleCat_bijective_algebraMap_end_iff _).2 (Module.finrank_self K)
  · exact absurd (Subtype.ext (i.2.trans j.2.symm)) hij
  · exact fgModuleCat_exists_sum_comp_eq_id _ ⟨FGModuleCat.of K K, rfl⟩ (Iso.refl _)
  · exact (finite_image_quotient_iff (P := IsSimpleObject K)
      (S := fun _ : Unit => FGModuleCat.of K K)
      (fun _ => (fgModuleCat_bijective_algebraMap_end_iff _).2 (Module.finrank_self K))
      (fun _ _ _ => rfl) (fun V hV => by
        have := (isSimpleObject_fgModuleCat_iff_simple K V).1 hV
        exact ⟨(), fgModuleCat_simple_iso V⟩)).2 inferInstance

/-- Finite-dimensional vector spaces over `ℚ` form a semisimple spherical category, and yet the
ground field and the plane together are not one of the sets `J` of the definition: composition
through them is onto but not one-to-one.  The set `J` is thus constrained by the definition; its
members are simple objects (Barrett–Westbury, Lemma 2.11). -/
theorem isSemisimpleSpherical_fgModuleCat_and_not_pair [PivotalCategoryB (FGModuleCat.{0} ℚ)] :
    IsSemisimpleSpherical ℚ (FGModuleCat.{0} ℚ) ∧ ¬ IsSplittingFamily ℚ (fgModuleCatPair ℚ) :=
  ⟨(isFiniteSemisimpleSpherical_fgModuleCat ℚ).1, not_isSplittingFamily_fgModuleCatPair⟩

/-- The category of finite-dimensional vector spaces has dimension `1`: every simple object is
isomorphic to the ground field, of dimension `1`. -/
theorem categoryDim_fgModuleCat [IsAdditiveSpherical K (FGModuleCat.{u} K)] :
    IsAdditiveSpherical.categoryDim K (FGModuleCat.{u} K) = 1 :=
  categoryDim_eq_one K fun V hV => by
    have := (isSimpleObject_fgModuleCat_iff_simple K V).1 hV
    exact fgModuleCat_simple_iso V

end SphericalVec

/-! ### The pointed category of an abelian group -/

section Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] (c : Bicharacter G k)

/-- Every object of the pointed category over a field is simple. -/
theorem isSimpleObject_pointed (x : Pointed c) : IsSimpleObject k x :=
  Pointed.bijective_algebraMap_end x

/-- The objects of the pointed category, one of each degree, form a splitting family. -/
theorem isSplittingFamily_pointed : IsSplittingFamily k fun g : G => (⟨g⟩ : Pointed c) :=
  (isSplittingFamily_iff k).2 ⟨fun _ => isSimpleObject_pointed c _,
    fun i j hij f => Pointed.eq_zero_of_deg_ne f hij,
    fun z => ⟨1, fun _ => ⟨z.deg, 𝟙 z, 𝟙 z⟩, by simp⟩⟩

variable (κ : G → kˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)

/-- The pointed category of an abelian group over a field, with the pivotal structure of a
character with values `±1`, is a semisimple spherical category. -/
theorem isSemisimpleSpherical_pointed (h2 : ∀ g, κ g * κ g = 1) :
    let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
    IsSemisimpleSpherical k (Pointed c) := by
  intro _
  refine ⟨@IsAdditiveSpherical.mk k _ (Pointed c) _ _ _ _ _ _ _ _
      (Pointed.isSpherical_pivotalOfCharacter κ hκ h2) (Pointed.bijective_algebraMap_end _)
      Pointed.finite_hom,
    fun x y => ⟨fun f hf => Pointed.eq_zero_of_forall_leftTrace_comp_eq_zero κ hκ f hf,
      fun g hg => Pointed.eq_zero_of_forall_leftTrace_comp_eq_zero' κ hκ g hg⟩, Set.univ, ?_⟩
  refine (isSplittingFamily_iff k).2 ⟨fun _ => isSimpleObject_pointed c _,
    fun i j hij f => Pointed.eq_zero_of_deg_ne f fun h => hij (Subtype.ext ?_),
    fun z => ⟨1, fun _ => ⟨⟨z, Set.mem_univ z⟩, 𝟙 z, 𝟙 z⟩, by simp⟩⟩
  obtain ⟨⟨a⟩, _⟩ := i
  obtain ⟨⟨b⟩, _⟩ := j
  exact congrArg Pointed.mk h

/-- With the pivotal structure of a character that takes a value other than `±1` the pointed
category is not spherical, hence not a semisimple spherical category. -/
theorem not_isSemisimpleSpherical_pointed {g : G} (hg : κ g * κ g ≠ 1) :
    let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
    ¬ IsSemisimpleSpherical k (Pointed c) := by
  intro _ h
  exact hg (Pointed.mul_self_eq_one_of_isSpherical κ hκ h.1.toIsSpherical g)

/-- The isomorphism classes of simple objects of the pointed category correspond to the
elements of the group: there are finitely many exactly when the group is finite. -/
theorem finite_simple_classes_pointed_iff :
    (_root_.Quotient.mk (isIsomorphicSetoid (Pointed c)) '' {X | IsSimpleObject k X}).Finite ↔
      Finite G :=
  finite_image_quotient_iff (P := IsSimpleObject k) (S := fun g : G => (⟨g⟩ : Pointed c))
    (fun _ => isSimpleObject_pointed c _) (fun _ _ ⟨e⟩ => Pointed.deg_eq_of_iso e)
    (fun X _ => ⟨X.deg, ⟨Iso.refl _⟩⟩)

/-- The pointed category of a finite abelian group over a field, with the pivotal structure of
a character with values `±1`, is a finite semisimple spherical category. -/
theorem isFiniteSemisimpleSpherical_pointed [Finite G] (h2 : ∀ g, κ g * κ g = 1) :
    let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
    IsFiniteSemisimpleSpherical k (Pointed c) :=
  ⟨isSemisimpleSpherical_pointed c κ hκ h2, (finite_simple_classes_pointed_iff c).2 inferInstance⟩

/-- Finitely many simple objects are not enough: the pointed category of a finite group with the
pivotal structure of a character that takes a value other than `±1` has them, but it is not
spherical, so it is no finite semisimple spherical category. -/
theorem finite_and_not_isFiniteSemisimpleSpherical_pointed [Finite G] {g : G}
    (hg : κ g * κ g ≠ 1) :
    let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
    (_root_.Quotient.mk (isIsomorphicSetoid (Pointed c)) '' {X | IsSimpleObject k X}).Finite ∧
      ¬ IsFiniteSemisimpleSpherical k (Pointed c) := by
  intro _
  exact ⟨(finite_simple_classes_pointed_iff c).2 inferInstance,
    fun h => not_isSemisimpleSpherical_pointed c κ hκ hg h.1⟩

/-- The pointed category of an infinite abelian group is semisimple spherical but not
finite. -/
theorem not_isFiniteSemisimpleSpherical_pointed [Infinite G] :
    let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
    ¬ IsFiniteSemisimpleSpherical k (Pointed c) := by
  intro _ h
  have := (finite_simple_classes_pointed_iff c).1 h.2
  exact not_finite G

/-- The dimension of the pointed category, for the pivotal structure of a character `κ` with
values `±1`, is the sum over the group of the squares of the scalars `(κ g)⁻¹`, the dimensions
of the objects of degree `g`. -/
theorem categoryDim_pointed :
    let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
    ∀ [IsAdditiveSpherical k (Pointed c)],
      IsAdditiveSpherical.categoryDim k (Pointed c) = ∑ᶠ g, ((↑(κ g)⁻¹ : k)) ^ 2 := by
  intro _ _
  rw [categoryDim_eq_finsum k (S := fun g : G => (⟨g⟩ : Pointed c))
    (fun _ => isSimpleObject_pointed c _) (fun _ _ ⟨e⟩ => Pointed.deg_eq_of_iso e)
    (fun X _ => ⟨X.deg, ⟨Iso.refl _⟩⟩)]
  exact finsum_congr fun g => by rw [Pointed.scalarDim_pivotalOfCharacter]

/-- The dimension of the pointed category of a finite abelian group, for a character with
values `±1`, is the order of the group. -/
theorem categoryDim_pointed_eq_card [Finite G] (h2 : ∀ g, κ g * κ g = 1) :
    let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
    ∀ [IsAdditiveSpherical k (Pointed c)],
      IsAdditiveSpherical.categoryDim k (Pointed c) = (Nat.card G : k) := by
  intro _ _
  have := Fintype.ofFinite G
  rw [categoryDim_pointed c κ hκ, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  have h1 : ∀ g, ((↑(κ g)⁻¹ : k)) ^ 2 = 1 := fun g => by
    rw [inv_eq_of_mul_eq_one_left (h2 g), sq, ← Units.val_mul, h2 g, Units.val_one]
  rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]

end Pointed

section Examples

/-- The pointed category of `ℤ/2` over `ℚ` with the pivotal structure of the sign character is
a finite semisimple spherical category. -/
theorem isFiniteSemisimpleSpherical_sign :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
      Pointed.signCharacter Pointed.signCharacter_add
    IsFiniteSemisimpleSpherical ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) :=
  isFiniteSemisimpleSpherical_pointed _ _ _ Pointed.signCharacter_mul_self

/-- For the sign character the object of degree `1` has dimension `-1`. -/
theorem scalarDim_sign_one :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
      Pointed.signCharacter Pointed.signCharacter_add
    PivotalCategoryB.scalarDim ℚ (⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) = -1 := by
  intro _
  rw [Pointed.scalarDim_pivotalOfCharacter]
  change ((Pointed.signCharacter 1)⁻¹ : ℚˣ) = (-1 : ℚ)
  rw [Pointed.signCharacter_one]
  norm_num

/-- The dimension of the pointed category of `ℤ/2` with the sign character is
`1² + (-1)² = 2`. -/
theorem categoryDim_sign :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
      Pointed.signCharacter Pointed.signCharacter_add
    ∀ [IsAdditiveSpherical ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))],
      IsAdditiveSpherical.categoryDim ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) = 2 := by
  intro _ _
  rw [categoryDim_pointed_eq_card _ _ _ Pointed.signCharacter_mul_self, Nat.card_zmod]
  norm_num

/-- The pointed category of `ℤ` over `ℚ` with the trivial pivotal structure is a semisimple
spherical category that is not finite. -/
theorem not_isFiniteSemisimpleSpherical_int :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ ℤ)
      (fun _ => (1 : ℚˣ)) (fun _ _ => (one_mul 1).symm)
    IsSemisimpleSpherical ℚ (Pointed (Pointed.trivialBicharacter ℚ ℤ)) ∧
      ¬ IsFiniteSemisimpleSpherical ℚ (Pointed (Pointed.trivialBicharacter ℚ ℤ)) :=
  ⟨isSemisimpleSpherical_pointed _ _ _ fun _ => one_mul 1,
    not_isFiniteSemisimpleSpherical_pointed _ _ _⟩

/-- The pointed category of `ℤ` has infinitely many simple objects, all of dimension `1`.  Its
dimension is `∞`, which has no value in `ℚ`, and the default `0` stands in its place. -/
theorem categoryDim_int :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ ℤ)
      (fun _ => (1 : ℚˣ)) (fun _ _ => (one_mul 1).symm)
    ∃ _ : IsAdditiveSpherical ℚ (Pointed (Pointed.trivialBicharacter ℚ ℤ)),
      IsAdditiveSpherical.extendedDim ℚ (Pointed (Pointed.trivialBicharacter ℚ ℤ)) = ⊤ ∧
        IsAdditiveSpherical.categoryDim ℚ (Pointed (Pointed.trivialBicharacter ℚ ℤ)) = 0 := by
  intro _
  have := not_isFiniteSemisimpleSpherical_int.1.1
  have h : IsAdditiveSpherical.extendedDim ℚ (Pointed (Pointed.trivialBicharacter ℚ ℤ)) = ⊤ :=
    (extendedDim_eq_top_iff ℚ not_isFiniteSemisimpleSpherical_int.1).2
      not_isFiniteSemisimpleSpherical_int.2
  exact ⟨this, h, by rw [IsAdditiveSpherical.categoryDim, h, WithTop.untopD_top]⟩

/-- A finite semisimple spherical category can have dimension zero, so the hypothesis `K ≠ 0`
of Barrett and Westbury is more than finiteness: over the field with two elements the pointed
category of `ℤ/2` has dimension `1 + 1 = 0`, the number and not the value for `∞`. -/
theorem categoryDim_zmod_two_eq_zero :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter (ZMod 2) (ZMod 2))
      (fun _ => (1 : (ZMod 2)ˣ)) (fun _ _ => (one_mul 1).symm)
    IsFiniteSemisimpleSpherical (ZMod 2) (Pointed (Pointed.trivialBicharacter (ZMod 2) (ZMod 2))) ∧
      ∃ _ : IsAdditiveSpherical (ZMod 2) (Pointed (Pointed.trivialBicharacter (ZMod 2) (ZMod 2))),
        IsAdditiveSpherical.extendedDim (ZMod 2)
            (Pointed (Pointed.trivialBicharacter (ZMod 2) (ZMod 2))) = (0 : ZMod 2) ∧
          IsAdditiveSpherical.categoryDim (ZMod 2)
            (Pointed (Pointed.trivialBicharacter (ZMod 2) (ZMod 2))) = 0 := by
  intro _
  have hC : IsFiniteSemisimpleSpherical (ZMod 2)
      (Pointed (Pointed.trivialBicharacter (ZMod 2) (ZMod 2))) :=
    isFiniteSemisimpleSpherical_pointed _ _ _ fun _ => one_mul 1
  have := hC.1.1
  have h : IsAdditiveSpherical.categoryDim (ZMod 2)
      (Pointed (Pointed.trivialBicharacter (ZMod 2) (ZMod 2))) = 0 := by
    rw [categoryDim_pointed_eq_card _ _ _ fun _ => one_mul 1, Nat.card_zmod]
    exact ZMod.natCast_self 2
  exact ⟨hC, this, by rw [extendedDim_eq_categoryDim _ hC, h], h⟩

local instance : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

/-- Over the field with five elements the pointed category of the group of units, written
additively, with the pivotal structure of the tautological character is no finite semisimple
spherical category, although it has four simple objects: `2 * 2 ≠ 1`. -/
theorem not_isFiniteSemisimpleSpherical_units :
    let _ := Pointed.pivotalOfCharacter
      (b := Pointed.trivialBicharacter (ZMod 5) (Additive (ZMod 5)ˣ))
      (fun u => Additive.toMul u) (fun _ _ => rfl)
    ¬ IsFiniteSemisimpleSpherical (ZMod 5)
      (Pointed (Pointed.trivialBicharacter (ZMod 5) (Additive (ZMod 5)ˣ))) := by
  exact (finite_and_not_isFiniteSemisimpleSpherical_pointed
    (Pointed.trivialBicharacter (ZMod 5) (Additive (ZMod 5)ˣ))
    (fun u : Additive (ZMod 5)ˣ => Additive.toMul u) (fun _ _ => rfl)
    (g := Additive.ofMul (ZMod.unitOfCoprime 2 (by decide))) (by decide)).2

/-- The pointed category of `ℤ` over `ℚ` with the pivotal structure of the character
`n ↦ 2 ^ n` is not a semisimple spherical category: its left and right traces differ. -/
theorem not_isSemisimpleSpherical_twoPowB :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ ℤ)
      Pointed.twoPowCharacter Pointed.twoPowCharacter_add
    ¬ IsSemisimpleSpherical ℚ (Pointed (Pointed.trivialBicharacter ℚ ℤ)) :=
  not_isSemisimpleSpherical_pointed _ _ _ Pointed.twoPowCharacter_one_mul_self

/-- Something that fails although it is spherical: the linear category of the order of the
integers, with addition as tensor product, is an additive spherical category in which every
object is simple, and it is not semisimple spherical, being degenerate. -/
theorem not_isSemisimpleSpherical_ofLE :
    IsAdditiveSpherical ℚ (HomSystem.ofLE ℚ ℚ ℤ).Cat ∧
      ¬ IsSemisimpleSpherical ℚ (HomSystem.ofLE ℚ ℚ ℤ).Cat := by
  refine ⟨{ algebraMap_bijective := HomSystem.bijective_algebraMap_end _ _
            finite_hom := HomSystem.finite_hom _ }, fun h => ?_⟩
  obtain ⟨f, hf, hf'⟩ :=
    HomSystem.exists_ne_zero_forall_leftTrace_comp_eq_zero_ofLE (k := ℚ) (S := ℚ)
  exact hf ((h.2.1 _ _).1 f hf')

end Examples

/-! ### Representations of a finite group -/

section GroupAlgebra

/-- The finite-dimensional representations of a finite group `G` over an algebraically closed
field in which the order of `G` is not zero, with the pivotal structure of the unit element of
the group algebra, form a finite semisimple spherical category (Barrett–Westbury,
Proposition 6.8 for group algebras). -/
theorem isFiniteSemisimpleSpherical_fdRep_monoidAlgebra (k : Type u) [Field k] [IsAlgClosed k]
    (G : Type v) [Group G] [Finite G] (hG : (Nat.card G : k) ≠ 0) :
    let _ := Hopf.FDRep.pivotalCategory
      (Hopf.isPivotalElem_one_iff.2 (Hopf.isInvolutory_monoidAlgebra k G))
    IsFiniteSemisimpleSpherical k (Hopf.FDRep k (MonoidAlgebra k G)) :=
  Hopf.FDRep.isFiniteSemisimpleSpherical_monoidAlgebra k G hG

/-- The dimension of the category of finite-dimensional representations of a finite group `G`
over an algebraically closed field in which the order of `G` is not zero, with the pivotal
structure of the unit element of the group algebra, is the order of `G`: the squares of the
dimensions of the simple representations add up to the order of the group. -/
theorem categoryDim_fdRep_monoidAlgebra (k : Type u) [Field k] [IsAlgClosed k] (G : Type v)
    [Group G] [Finite G] (hG : (Nat.card G : k) ≠ 0) :
    let _ := Hopf.FDRep.pivotalCategory
      (Hopf.isPivotalElem_one_iff.2 (Hopf.isInvolutory_monoidAlgebra k G))
    ∃ _ : IsAdditiveSpherical k (Hopf.FDRep k (MonoidAlgebra k G)),
      IsAdditiveSpherical.categoryDim k (Hopf.FDRep k (MonoidAlgebra k G)) = (Nat.card G : k) :=
  have := (isFiniteSemisimpleSpherical_fdRep_monoidAlgebra k G hG).1.1
  ⟨this, Hopf.FDRep.categoryDim_monoidAlgebra k G hG⟩

/-- The finite-dimensional complex representations of the symmetric group on three letters,
with the pivotal structure of the unit element of the group algebra, form an additive spherical
category of dimension `6`, the order of the group: the simple representations have dimensions
`1`, `1` and `2`, and `6 = 1 + 1 + 4`. -/
theorem categoryDim_fdRep_perm :
    ∃ hg : Hopf.IsPivotalElem ℂ (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))),
      let _ := Hopf.FDRep.pivotalCategory hg
      ∃ _ : IsAdditiveSpherical ℂ (Hopf.FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))),
        IsAdditiveSpherical.categoryDim ℂ
          (Hopf.FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) = 6 := by
  have hinv := Hopf.isInvolutory_monoidAlgebra ℂ (Equiv.Perm (Fin 3))
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  let _ := Hopf.FDRep.pivotalCategory (Hopf.isPivotalElem_one_iff.2 hinv)
  have hC : IsAdditiveSpherical ℂ (Hopf.FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) :=
    Hopf.FDRep.isAdditiveSpherical hinv
  refine ⟨Hopf.isPivotalElem_one_iff.2 hinv, hC, ?_⟩
  rw [Hopf.FDRep.categoryDim_monoidAlgebra ℂ (Equiv.Perm (Fin 3)) (by rw [hcard]; norm_num),
    hcard]
  norm_num

end GroupAlgebra

/-! ### The Temperley–Lieb category at a root of unity -/

section TemperleyLieb

open TemperleyLiebB

variable {K : Type u} [Field K] {q : K} {r : ℕ} (hq : IsPrimitiveRoot (q ^ 2) r) (hr : 2 ≤ r)

include hq hr

/-- Let `q ^ 2` be a primitive `r`-th root of unity in a field, `r ≥ 2`, and take the idempotent
completion of the Temperley–Lieb category with loop value `q + q⁻¹`, divided by its negligible
morphisms.  The objects given by the Jones–Wenzl idempotents on `0, …, r - 2` strands are a
splitting family. -/
theorem isSplittingFamily_temperleyLieb :
    let N := TensorIdeal.negligible K (Idempotents.Karoubi (TLCat K (q + q⁻¹)))
    IsSplittingFamily K fun a : Fin (r - 1) =>
      N.quotientFunctor.obj (jwKaroubi K (q + q⁻¹) a) := by
  have h0 : q * q⁻¹ = 1 := mul_inv_cancel₀ fun h =>
    hq.ne_zero (by omega) (by rw [h, zero_pow two_ne_zero])
  obtain ⟨o, hsc, hne, hdec⟩ := negligibleQuotient_schur K (q + q⁻¹) (r - 1)
    (eval_S_ne_zero_of_lt_pred h0 hq hr) (eval_S_natPred_eq_zero h0 hq hr)
  refine (isSplittingFamily_iff K).2 ⟨fun i => ?_, fun i j hij g => o.eq_zero hij g, fun X => ?_⟩
  · exact bijective_algebraMap_end_of_forall_exists_smul (hne i) fun f =>
      (hsc i f).imp fun a ha => ha.symm
  · obtain ⟨D⟩ := hdec X
    exact ⟨D.n, fun m => ⟨D.idx m, D.π m, D.ι m⟩, D.total⟩

/-- **The Temperley–Lieb category at a root of unity.**  Let `q ^ 2` be a primitive `r`-th root of
unity in a field, `r ≥ 2`.  The idempotent completion of the Temperley–Lieb category with loop
value `q + q⁻¹`, divided by its negligible morphisms, is a semisimple spherical category.  Its
simple objects are, up to isomorphism and without repetition, the `r - 1` objects given by the
Jones–Wenzl idempotents on `0, …, r - 2` strands. -/
theorem isSemisimpleSpherical_temperleyLieb :
    let N := TensorIdeal.negligible K (Idempotents.Karoubi (TLCat K (q + q⁻¹)))
    IsSemisimpleSpherical K N.Quotient ∧ ∀ X : N.Quotient, IsSimpleObject K X ↔
      ∃! a : Fin (r - 1), Nonempty (X ≅ N.quotientFunctor.obj (jwKaroubi K (q + q⁻¹) a)) := by
  intro N
  have hS := isSplittingFamily_temperleyLieb hq hr
  refine ⟨(isSemisimpleSpherical_negligible_quotient_iff K _).2 ⟨Set.range fun a : Fin (r - 1) =>
    N.quotientFunctor.obj (jwKaroubi K (q + q⁻¹) a), ?_⟩, fun X => ⟨fun hX =>
      existsUnique_iso_of_isSplittingFamily K hS hX, fun ⟨i, ⟨e⟩, _⟩ => isSimpleObject_of_iso K
        (isSimpleObject_of_isSplittingFamily K hS i) e.symm⟩⟩
  refine isSplittingFamily_of_complete K hS ?_ ?_ fun X hX => ?_
  · rintro ⟨_, i, rfl⟩
    exact isSimpleObject_of_isSplittingFamily K hS i
  · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hij
    obtain rfl := hS.2.1 i j hij
    rfl
  · obtain ⟨i, hi, -⟩ := existsUnique_iso_of_isSplittingFamily K hS hX
    exact ⟨⟨_, i, rfl⟩, hi⟩

/-- This semisimple spherical category is finite. -/
theorem isFiniteSemisimpleSpherical_temperleyLieb :
    IsFiniteSemisimpleSpherical K
      (TensorIdeal.negligible K (Idempotents.Karoubi (TLCat K (q + q⁻¹)))).Quotient :=
  have hS := isSplittingFamily_temperleyLieb hq hr
  (isFiniteSemisimpleSpherical_iff_finite K (isSemisimpleSpherical_temperleyLieb hq hr).1
    (isSimpleObject_of_isSplittingFamily K hS) hS.2.1 fun _ hX =>
      (existsUnique_iso_of_isSplittingFamily K hS hX).exists).2 inferInstance

/-- The dimension of this category is `-2 r / (q - q⁻¹) ^ 2`: the dimension of the simple object
of the Jones–Wenzl idempotent on `a` strands is the quantum integer
`(q ^ (a + 1) - q ^ (-a - 1)) / (q - q⁻¹)`. -/
theorem categoryDim_temperleyLieb :
    ∃ _ : IsAdditiveSpherical K
        (TensorIdeal.negligible K (Idempotents.Karoubi (TLCat K (q + q⁻¹)))).Quotient,
      IsAdditiveSpherical.categoryDim K
        (TensorIdeal.negligible K (Idempotents.Karoubi (TLCat K (q + q⁻¹)))).Quotient =
          -2 * r / (q - q⁻¹) ^ 2 := by
  have := (isSemisimpleSpherical_temperleyLieb hq hr).1.1
  refine ⟨this, ?_⟩
  have hS := isSplittingFamily_temperleyLieb hq hr
  have h0 : q * q⁻¹ = 1 := mul_inv_cancel₀ fun h =>
    hq.ne_zero (by omega) (by rw [h, zero_pow two_ne_zero])
  have hne : q - q⁻¹ ≠ 0 := fun h => hq.ne_one (by omega) <| by
    rw [sq, ← h0]
    exact congrArg _ (sub_eq_zero.1 h)
  rw [categoryDim_eq_finsum_of_isSplittingFamily K hS, finsum_eq_sum_of_fintype,
    eq_div_iff (pow_ne_zero 2 hne), Finset.sum_mul]
  have h1 : ∀ i : Fin (r - 1), PivotalCategoryB.scalarDim K ((TensorIdeal.negligible K
      (Idempotents.Karoubi (TLCat K (q + q⁻¹)))).quotientFunctor.obj
        (jwKaroubi K (q + q⁻¹) i)) ^ 2 * (q - q⁻¹) ^ 2 =
      (q ^ 2) ^ (i + 1 : ℕ) + ((q ^ 2)⁻¹) ^ (i + 1 : ℕ) - 2 := fun i => by
    rw [PivotalCategoryB.scalarDim, dim_quotientFunctor_obj_jwKaroubi K _ fun l hl =>
      eval_S_ne_zero_of_lt_pred h0 hq hr l (hl.trans i.2),
      endScalar_smul_id K (IsAdditiveSpherical.id_tensorUnit_ne_zero K _), ← mul_pow,
      QuantumInteger.eval_S_mul_sub h0, sub_sq, mul_assoc, ← mul_pow, h0, one_pow, mul_one,
      ← inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm 2, sub_add_eq_add_sub]
  have h2 : ∀ ζ : K, IsPrimitiveRoot ζ r → ∑ i : Fin (r - 1), ζ ^ (i + 1 : ℕ) = -1 := fun ζ hζ => by
    have h3 := hζ.geom_sum_eq_zero (by omega)
    rw [show r = r - 1 + 1 by omega, Finset.sum_range_succ', pow_zero,
      ← Fin.sum_univ_eq_sum_range fun i => ζ ^ (i + 1)] at h3
    exact eq_neg_of_add_eq_zero_left h3
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    h2 _ hq, h2 _ hq.inv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega)]
  push_cast
  ring

end TemperleyLieb

/-! ### The sum of the squares of the dimensions of a family of objects -/

section Family

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]

/-- For a finite family of objects the sum of the squares of the dimensions is a finite sum. -/
theorem familyDim_eq_sum {J : Type*} [Fintype J] (S : J → C) :
    PivotalCategoryB.categoryDim k S = ∑ j, PivotalCategoryB.scalarDim k (S j) ^ 2 :=
  finsum_eq_sum_of_fintype _

/-- The empty family has the sum `0`. -/
theorem familyDim_of_isEmpty {J : Type*} [IsEmpty J] (S : J → C) :
    PivotalCategoryB.categoryDim k S = 0 :=
  finsum_of_isEmpty _

/-- The sum of a family does not change when the family is reindexed along a bijection and its
members are replaced by isomorphic objects. -/
theorem familyDim_eq_of_equiv {J J' : Type*} {S : J → C} {S' : J' → C} (e : J ≃ J')
    (he : ∀ j, Nonempty (S j ≅ S' (e j))) :
    PivotalCategoryB.categoryDim k S' = PivotalCategoryB.categoryDim k S := by
  unfold PivotalCategoryB.categoryDim
  rw [← finsum_comp_equiv e]
  exact finsum_congr fun j => by rw [PivotalCategoryB.scalarDim_eq_of_iso k (he j).some]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- In an additive spherical category the family of the unit object alone has the sum `1`. -/
theorem familyDim_unit [hC : IsAdditiveSpherical k C] :
    PivotalCategoryB.categoryDim k (fun _ : Unit => 𝟙_ C) = 1 := by
  unfold PivotalCategoryB.categoryDim
  rw [finsum_unique, PivotalCategoryB.scalarDim_unit k hC.algebraMap_bijective, one_pow]

/-- **Independence of the representatives.**  Two systems of representatives of the isomorphism
classes of simple objects of an additive spherical category have the same sum, the dimension of
the category. -/
theorem familyDim_eq_of_complete [IsAdditiveSpherical k C] {J J' : Type*} {S : J → C}
    {S' : J' → C} (hS : ∀ j, IsSimpleObject k (S j))
    (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j))
    (hS' : ∀ j, IsSimpleObject k (S' j)) (hS'inj : ∀ i j, Nonempty (S' i ≅ S' j) → i = j)
    (hS'all : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S' j)) :
    PivotalCategoryB.categoryDim k S = PivotalCategoryB.categoryDim k S' :=
  (categoryDim_eq_categoryDim k hS hSinj hSall).symm.trans
    (categoryDim_eq_categoryDim k hS' hS'inj hS'all)

end Family

section FamilyPointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] (c : Bicharacter G k)
  (κ : G → kˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)

/-- In the pointed category with the pivotal structure of a character `κ`, the sum of a family
of objects is the sum of the squares of the scalars `(κ g)⁻¹` over the degrees `g` of its
members. -/
theorem familyDim_pointed {J : Type*} (S : J → Pointed c) :
    let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
    PivotalCategoryB.categoryDim k S = ∑ᶠ j, ((↑(κ (S j).deg)⁻¹ : k)) ^ 2 := by
  intro _
  exact finsum_congr fun j => by rw [Pointed.scalarDim_pivotalOfCharacter]

/-- For the sign character of `ℤ/2` the family of the two objects has the sum
`1² + (-1)² = 2`, the dimension of the category. -/
theorem familyDim_sign :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
      Pointed.signCharacter Pointed.signCharacter_add
    PivotalCategoryB.categoryDim ℚ
      (fun g : ZMod 2 => (⟨g⟩ : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))) = 2 := by
  intro _
  rw [familyDim_pointed, finsum_eq_sum_of_fintype]
  have h2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h2, Finset.sum_pair (by decide)]
  change (((Pointed.signCharacter 0)⁻¹ : ℚˣ) : ℚ) ^ 2 +
    (((Pointed.signCharacter 1)⁻¹ : ℚˣ) : ℚ) ^ 2 = 2
  rw [Pointed.signCharacter_zero, Pointed.signCharacter_one]
  norm_num

/-- Something that fails: a family that is not a system of representatives of the simple objects
does not give the dimension of the category.  For the sign character of `ℤ/2`, where the
category has dimension `2`, the family of the unit object alone has the sum `1`. -/
theorem familyDim_sign_unit :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
      Pointed.signCharacter Pointed.signCharacter_add
    PivotalCategoryB.categoryDim ℚ
      (fun _ : Unit => (⟨0⟩ : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))) = 1 := by
  intro _
  rw [familyDim_pointed, finsum_unique]
  change (((Pointed.signCharacter 0)⁻¹ : ℚˣ) : ℚ) ^ 2 = 1
  rw [Pointed.signCharacter_zero]
  norm_num

/-- Something that fails: a family in which a simple object is repeated does not give the
dimension of the category either.  For the sign character of `ℤ/2` the family of the objects of
degrees `0`, `1`, `1` has the sum `3`. -/
theorem familyDim_sign_repeated :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
      Pointed.signCharacter Pointed.signCharacter_add
    PivotalCategoryB.categoryDim ℚ
      (![⟨0⟩, ⟨1⟩, ⟨1⟩] : Fin 3 → Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) = 3 := by
  intro _
  rw [familyDim_pointed, finsum_eq_sum_of_fintype, Fin.sum_univ_three]
  change (((Pointed.signCharacter 0)⁻¹ : ℚˣ) : ℚ) ^ 2 +
    (((Pointed.signCharacter 1)⁻¹ : ℚˣ) : ℚ) ^ 2 + (((Pointed.signCharacter 1)⁻¹ : ℚˣ) : ℚ) ^ 2 = 3
  rw [Pointed.signCharacter_zero, Pointed.signCharacter_one]
  norm_num

/-- The dimensions are the left dimensions.  For the character `n ↦ 2ⁿ` of `ℤ`, whose pivotal
structure is not spherical, the objects of degrees `0` and `1` have the left dimensions `1` and
`1/2`, and their family has the sum `1 + 1/4 = 5/4`; the right dimensions `1` and `2` would give
`5`. -/
theorem familyDim_twoPow :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ ℤ)
      Pointed.twoPowCharacter Pointed.twoPowCharacter_add
    PivotalCategoryB.categoryDim ℚ
      (![⟨0⟩, ⟨1⟩] : Fin 2 → Pointed (Pointed.trivialBicharacter ℚ ℤ)) = 5 / 4 := by
  intro _
  rw [familyDim_pointed, finsum_eq_sum_of_fintype, Fin.sum_univ_two]
  change (((Pointed.twoPowCharacter 0)⁻¹ : ℚˣ) : ℚ) ^ 2 +
    (((Pointed.twoPowCharacter 1)⁻¹ : ℚˣ) : ℚ) ^ 2 = 5 / 4
  simp only [Pointed.twoPowCharacter, Units.val_inv_eq_inv_val]
  norm_num

/-- The stated default: the family of all objects of the pointed category of `ℤ`, with the
trivial pivotal structure, has infinitely many members of dimension `1`, and its sum is `0`. -/
theorem familyDim_int :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ ℤ)
      (fun _ => (1 : ℚˣ)) (fun _ _ => (one_mul 1).symm)
    PivotalCategoryB.categoryDim ℚ
      (fun n : ℤ => (⟨n⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ))) = 0 := by
  intro _
  rw [familyDim_pointed]
  refine finsum_of_infinite_support ?_
  have h : (Function.support fun _ : ℤ => (((1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) ^ 2) = Set.univ :=
    Set.eq_univ_of_forall fun n => by simp
  rw [h]
  exact Set.infinite_univ

end FamilyPointed

end SemisimpleSphericalSanity

end CategoryTheory
