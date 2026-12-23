/-
Tests for categorifications of a based ring and their equivalence.
-/
import Canon.TensorCat.CategorificationEquivalence
import Canon.RingTheory.ZPlusRing
import Canon.TensorCat.Categorification
import Canon.TensorCat.GrothendieckEquivalence
import Canon.Lemmas.BundledBasedRing.Examples
import Canon.Lemmas.Grothendieck.BasedRing
import Canon.Lemmas.Grothendieck.BasedRingStar
import Canon.Lemmas.Grothendieck.Fusion
import Canon.Lemmas.Grothendieck.SimpleClasses
import Canon.Lemmas.TambaraYamagami.Categorification
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.VecExtension
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.TensorCat.Basic.Sanity
import Canon.TensorCat.Grothendieck.Sanity

/-!
# Tests for categorifications of a based ring and their equivalence

* In a categorification of a based ring the morphism spaces are finite dimensional, the
  members of the basis correspond to the classes of the simple objects, the class of every
  object has non-negative coordinates in the basis, and the based ring has finite rank: it is
  a multifusion ring.
* Finite-dimensional vector spaces over any field categorify the integers with the basis `1`,
  the isomorphism being inverse to the dimension. The group ring of an infinite group, a based
  ring of infinite rank, has no categorification.
* Over an algebraically closed field the isomorphism of a categorification carries the
  involution of the based ring to duality, and every multifusion category is the category of a
  categorification of a based ring, namely of its Grothendieck ring with the classes of the
  simple objects. The category need not be a fusion category: pairs of vector spaces are one.
* For a finite group `G`, commutative or not, and a 3-cocycle `ω`, the graded vector spaces
  `Vec_G^ω` categorify the group ring of `G`; the group elements correspond to the
  one-dimensional objects.
* The structure and the proposition `TensorCat.IsCategorification` determine each other.
* Equivalence of categorifications is reflexive, symmetric and transitive; it implies tensor
  equivalence of the categories and says that the equivalence carries an object with the
  class of `r` to one with the class of `r`.
* Over the real numbers, real and complex finite-dimensional vector spaces are two
  categorifications of the integers that are not equivalent, although both isomorphisms to
  the Grothendieck rings are inverse to the dimension.
* Over an algebraically closed field the category `TY(G, χ, τ)` categorifies the
  Tambara–Yamagami ring of a finite commutative group `G`; in characteristic zero the ring of
  the symmetric group on three letters has no categorification, and the ring of a group with
  at most two elements has exactly two categorifications up to equivalence.
* Equivalence of categorifications is finer than tensor equivalence of their categories: the
  Tambara–Yamagami ring of the Klein four-group has two inequivalent categorifications with
  tensor equivalent categories.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w x v u

/-- In a locally finite linear monoidal category the class of every object is a sum of classes
of simple objects. -/
theorem GrothendieckRing.mk_mem_closure_simpleClasses_of_isLocallyFinite (k : Type w) [Field k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsLocallyFinite k C] (X : C) :
    (GrothendieckRing.mk X : GrothendieckRing C) ∈
      AddSubmonoid.closure (GrothendieckRing.simpleClasses C) := by
  have hfl := IsLocallyFinite.hasFiniteLength (k := k) (C := C)
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact GrothendieckRing.mk_mem_closure_simpleClasses (hfl X)

namespace Categorification

section Consequences

variable {k : Type w} [Field k] {R : BundledBasedRing.{x}}
  (𝒞 : Categorification.{w, x, v, u} k R)

include 𝒞

/-- The morphism spaces of a categorification are finite dimensional. -/
theorem finite_hom (X Y : 𝒞.carrier) : Module.Finite k (X ⟶ Y) :=
  have := 𝒞.isMultifusion
  IsLocallyFinite.finite_hom X Y

/-- The isomorphism of a categorification maps the set of members of the basis of the based
ring onto the set of classes of simple objects. -/
theorem image_range_basis :
    𝒞.iso '' Set.range R.basis = GrothendieckRing.simpleClasses 𝒞.carrier :=
  𝒞.map_basis

/-- The class of every simple object of a categorification is the image of a member of the
basis of the based ring. -/
theorem mk_mem_image_of_simple (X : 𝒞.carrier) [Simple X] :
    GrothendieckRing.mk X ∈ 𝒞.iso '' Set.range R.basis := by
  rw [𝒞.image_range_basis]
  exact ⟨X, inferInstance, rfl⟩

/-- Every member of the basis of the based ring goes to the class of a simple object. -/
theorem exists_simple_of_index (i : R.Index) :
    ∃ X : 𝒞.carrier, Simple X ∧ 𝒞.iso (R.basis i) = GrothendieckRing.mk X := by
  have h : 𝒞.iso (R.basis i) ∈ GrothendieckRing.simpleClasses 𝒞.carrier :=
    𝒞.image_range_basis ▸ Set.mem_image_of_mem _ (Set.mem_range_self i)
  exact h

/-- The class of every object of a categorification has non-negative coordinates in the basis
of the based ring: it is a sum of members of the basis. -/
theorem repr_symm_mk_nonneg (X : 𝒞.carrier) (i : R.Index) :
    0 ≤ R.basis.repr (𝒞.iso.symm (GrothendieckRing.mk X)) i := by
  classical
  have := 𝒞.isMultifusion
  refine AddSubmonoid.closure_induction
    (motive := fun y _ => 0 ≤ R.basis.repr (𝒞.iso.symm y) i) (fun y hy => ?_) ?_
    (fun y z _ _ hy hz => ?_)
    (GrothendieckRing.mk_mem_closure_simpleClasses_of_isLocallyFinite k X)
  · rw [← 𝒞.image_range_basis] at hy
    obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hy
    rw [RingEquiv.symm_apply_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> norm_num
  · rw [map_zero, map_zero]
    exact le_rfl
  · rw [map_add, map_add]
    exact add_nonneg hy hz

/-- A based ring with a categorification has finite rank. -/
theorem finite_index : Finite R.Index := by
  have := 𝒞.isMultifusion
  have h : (𝒞.iso '' Set.range R.basis).Finite := by
    rw [𝒞.image_range_basis]
    exact GrothendieckRing.finite_simpleClasses k 𝒞.carrier
  have := (h.of_finite_image 𝒞.iso.injective.injOn).to_subtype
  exact Finite.of_injective_finite_range R.basis.injective

/-- A based ring with a categorification is a multifusion ring. -/
theorem isMultifusionRing : IsMultifusionRing R.basis :=
  R.isMultifusionRing_iff.2 𝒞.finite_index

/-- Two categorifications of the same based ring have Grothendieck equivalent categories,
whether they are equivalent or not. -/
theorem isGrothendieckEquivalent (𝒟 : Categorification.{w, x, v, u} k R) :
    IsGrothendieckEquivalent 𝒞.carrier 𝒟.carrier := by
  refine ⟨𝒞.iso.symm.trans 𝒟.iso, ?_⟩
  rw [← 𝒞.image_range_basis, ← 𝒟.image_range_basis, Set.image_image]
  refine Set.image_congr fun b _ => ?_
  simp

end Consequences

section Vec

variable (k : Type u) [Field k]

/-- Example. Finite-dimensional vector spaces over a field `k` categorify the based ring of
integers, with the basis `1`; the isomorphism is inverse to the dimension. -/
noncomputable def vec : Categorification.{u, 0, u, u + 1} k BundledBasedRing.int where
  carrier := FGModuleCat.{u} k
  isMultifusion := fgModuleCat_isMultifusion
  iso := GrothendieckRing.intEquivFGModuleCat k
  map_basis := by
    rw [BundledBasedRing.range_basis_int]
    exact GrothendieckRing.intEquivFGModuleCat_image k

/-- Value. In the categorification by vector spaces the class of a vector space corresponds
to its dimension. -/
theorem vec_iso_symm_mk (V : FGModuleCat.{u} k) :
    (vec k).iso.symm (GrothendieckRing.mk V) = (Module.finrank k V : ℤ) :=
  GrothendieckRing.intEquivFGModuleCat_symm_mk k V

/-- Value. In the categorification by vector spaces the integer `n ≥ 0` is the class of the
space `kⁿ`. -/
theorem vec_iso_natCast (n : ℕ) :
    (vec k).iso (n : ℤ) = GrothendieckRing.mk (FGModuleCat.of k (Fin n → k)) := by
  have h := vec_iso_symm_mk k (FGModuleCat.of k (Fin n → k))
  have h2 : (Module.finrank k (FGModuleCat.of k (Fin n → k)) : ℤ) = n := by
    change (Module.finrank k (Fin n → k) : ℤ) = n
    rw [Module.finrank_fin_fun]
  rw [h2] at h
  exact ((RingEquiv.symm_apply_eq _).1 h).symm

end Vec

section NonExamples

variable (k : Type w) [Field k]

/-- Non-example. The group ring of an infinite group, a based ring of infinite rank, has no
categorification. -/
theorem isEmpty_groupRing_of_infinite (G : Type x) [Group G] [Infinite G] :
    IsEmpty (Categorification.{w, x, v, u} k (BundledBasedRing.groupRing G)) :=
  ⟨fun 𝒞 => not_finite_iff_infinite.2 ‹Infinite G› 𝒞.finite_index⟩

/-- Non-example. The ring of Laurent polynomials with integer coefficients, as the group ring
of the infinite cyclic group with the powers of the variable as its basis, has no
categorification. -/
theorem isEmpty_groupRing_int :
    IsEmpty (Categorification.{w, 0, v, u} k
      (BundledBasedRing.groupRing (Multiplicative ℤ))) :=
  isEmpty_groupRing_of_infinite k (Multiplicative ℤ)

end NonExamples

section AlgClosed

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- Over an algebraically closed field the isomorphism of a categorification carries the
involution of the based ring to duality: if it sends the member `b i` of the basis to the class
of a simple object `X`, then it sends `b (i*)` to the class of any right dual of `X`. So
matching the bases, which is all that the structure asks of the isomorphism, already matches
the involutions. -/
theorem iso_basis_star {R : BundledBasedRing.{x}} (𝒞 : Categorification.{w, x, v, u} k R)
    (i : R.Index) (X D : 𝒞.carrier) [Simple X] [ExactPairing X D]
    (hi : 𝒞.iso (R.basis i) = GrothendieckRing.mk X) :
    𝒞.iso (R.basis (R.star i)) = GrothendieckRing.mk D :=
  have := 𝒞.isMultifusion
  have : IsSemisimple 𝒞.carrier := IsMultifusion.toIsSemisimple (k := k)
  GrothendieckRing.ringEquiv_basis_star k R.basis R.star_involutive R.tau_mul_of_ne 𝒞.iso
    𝒞.map_basis i X D hi

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsMultifusion k C]

/-- Example. Over an algebraically closed field a multifusion category categorifies its own
Grothendieck ring: for a basis `b` of the Grothendieck ring whose members are the classes of
the simple objects, the category with the identity isomorphism is a categorification of the
based ring made of the Grothendieck ring and `b`. -/
noncomputable def ofBasis {ι : Type u} (b : Module.Basis ι ℤ (GrothendieckRing C))
    (hb : Set.range b = GrothendieckRing.simpleClasses C) :
    Categorification.{w, u, v, u} k
      (BundledBasedRing.ofIsBasedRing b (GrothendieckRing.isBasedRing_of_range_eq k b hb)) where
  carrier := C
  isMultifusion := inferInstance
  iso := RingEquiv.refl _
  map_basis := (Set.image_id _).trans hb

/-- Value. The involution of the based ring made of the Grothendieck ring of a multifusion
category is duality: if `b i` is the class of a simple object `X`, then `b (i*)` is the class
of any right dual of `X`. -/
theorem ofBasis_basis_star {ι : Type u} (b : Module.Basis ι ℤ (GrothendieckRing C))
    (hb : Set.range b = GrothendieckRing.simpleClasses C) (i : ι) (X D : C) [Simple X]
    [ExactPairing X D] (hi : b i = GrothendieckRing.mk X) :
    b ((BundledBasedRing.ofIsBasedRing b
      (GrothendieckRing.isBasedRing_of_range_eq k b hb)).star i) = GrothendieckRing.mk D :=
  @iso_basis_star k _ _ _ (ofBasis C b hb) i X D ‹Simple X› ‹ExactPairing X D› hi

/-- Example. Over an algebraically closed field every multifusion category is the category of
a categorification of some based ring. -/
theorem exists_isTensorEquivalent_carrier :
    ∃ (R : BundledBasedRing.{u}) (𝒞 : Categorification.{w, u, v, u} k R),
      IsTensorEquivalent k C 𝒞.carrier := by
  have : IsSemisimple C := IsMultifusion.toIsSemisimple (k := k)
  obtain ⟨b, hb⟩ := GrothendieckRing.exists_basis_range_eq_simpleClasses k (C := C)
  exact ⟨_, ofBasis C b hb, IsTensorEquivalent.refl k C⟩

end AlgClosed

section Pair

/-- Non-example. Over an algebraically closed field the category of a categorification need
not be a fusion category: the pairs of finite-dimensional vector spaces `Vec ⊕ Vec`, with the
componentwise tensor product, categorify their Grothendieck ring, and their unit object
`(k, k)` is the sum of the two simple objects `(k, 0)` and `(0, k)`. So a categorification is a
multifusion category, as in the source, and asking for a fusion category would be narrower. -/
theorem exists_not_isFusion (k : Type u) [Field k] [IsAlgClosed k] :
    ∃ (R : BundledBasedRing.{u + 1}) (𝒞 : Categorification.{u, u + 1, u, u + 1} k R),
      ¬ IsFusion k 𝒞.carrier := by
  have := BasicSanity.isMultifusion_pairFGModuleCat k
  have : IsSemisimple (Discrete WalkingPair ⥤ FGModuleCat.{u} k) :=
    IsMultifusion.toIsSemisimple (k := k)
  obtain ⟨b, hb⟩ := GrothendieckRing.exists_basis_range_eq_simpleClasses k
    (C := Discrete WalkingPair ⥤ FGModuleCat.{u} k)
  exact ⟨_, ofBasis _ b hb, BasicSanity.not_isFusion_pairFGModuleCat k⟩

end Pair

section VecG

variable (k : Type u) [Field k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- Example. For a finite group `G`, commutative or not, and a 3-cocycle `ω` with values in
`kˣ`, the category `Vec_G^ω` of `G`-graded vector spaces with the associativity constraint
given by `ω` categorifies the group ring of `G` with the basis of group elements. -/
noncomputable def vecG : Categorification k (BundledBasedRing.groupRing G) where
  carrier := VecG k ω
  isMultifusion := (VecG.isFusion (k := k) (ω := ω)).toIsMultifusion
  iso := (GrothendieckRing.Sanity.vecG_exists_ringEquiv k ω).choose
  map_basis := by
    rw [BundledBasedRing.range_basis_groupRing]
    exact (GrothendieckRing.Sanity.vecG_exists_ringEquiv k ω).choose_spec.2

/-- Value. In the categorification of the group ring by `Vec_G^ω` the group element `g`
corresponds to the class of the one-dimensional object of degree `g`. -/
theorem vecG_iso_of (g : G) :
    (vecG k ω).iso (MonoidAlgebra.of ℤ G g) = GrothendieckRing.mk (VecG.single k ω g) :=
  (GrothendieckRing.Sanity.vecG_exists_ringEquiv k ω).choose_spec.1 g

end VecG

section Link

variable {k : Type w} [Field k] {R : BundledBasedRing.{x}}

/-- A categorification in the sense of the structure is one in the sense of the proposition
`TensorCat.IsCategorification` on its category, its isomorphism and the set of members of the
basis. -/
theorem isCategorification (𝒞 : Categorification.{w, x, v, u} k R) :
    IsCategorification k 𝒞.carrier (Set.range R.basis) 𝒞.iso :=
  ⟨𝒞.isMultifusion.toIsMultitensor, 𝒞.isMultifusion.toIsSemisimple, 𝒞.isMultifusion,
    𝒞.map_basis⟩

/-- Conversely, a category and an isomorphism that satisfy `TensorCat.IsCategorification` for
the set of members of the basis form a categorification in the sense of the structure. -/
noncomputable def ofIsCategorification {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] (i : R.carrier ≃+* GrothendieckRing C)
    (h : IsCategorification k C (Set.range R.basis) i) : Categorification.{w, x, v, u} k R where
  carrier := C
  isMultifusion := h.2.2.1
  iso := i
  map_basis := h.2.2.2

/-- The two notions of categorification agree: a category with an isomorphism satisfies
`TensorCat.IsCategorification` for the set of members of the basis if and only if some
categorification in the sense of the structure has this category and this isomorphism, that is
the category is multifusion and the isomorphism maps the basis onto the simple classes. -/
theorem isCategorification_iff {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] (i : R.carrier ≃+* GrothendieckRing C) :
    IsCategorification k C (Set.range R.basis) i ↔
      IsMultifusion k C ∧ i '' Set.range R.basis = GrothendieckRing.simpleClasses C :=
  ⟨fun h => ⟨(ofIsCategorification i h).isMultifusion, h.2.2.2⟩,
    fun h => ⟨h.1.toIsMultitensor, h.1.toIsSemisimple, h.1, h.2⟩⟩

end Link

section Equivalent

variable {k : Type w} [Field k] {R : BundledBasedRing.{x}}

/-- Equivalence of categorifications is reflexive. -/
theorem isEquivalent_refl (𝒞 : Categorification.{w, x, v, u} k R) : 𝒞.IsEquivalent 𝒞 :=
  ⟨𝟭 𝒞.carrier, inferInstance, inferInstance, IsTensorFunctor.id k 𝒞.carrier, by
    rw [GrothendieckRing.map_id]
    rfl⟩

/-- Equivalence of categorifications is symmetric: the inverse of a tensor equivalence that
respects the isomorphisms to the Grothendieck rings respects them too. -/
theorem isEquivalent_symm {𝒞 𝒟 : Categorification.{w, x, v, u} k R} (h : 𝒞.IsEquivalent 𝒟) :
    𝒟.IsEquivalent 𝒞 := by
  obtain ⟨F, hM, hE, hT, hF⟩ := h
  let e := F.asEquivalence
  let _ : e.functor.Monoidal := hM
  have : e.functor.Additive := hT.additive
  have : e.functor.Linear k := hT.linear
  let _ := e.inverseMonoidal
  refine ⟨e.inverse, inferInstance, inferInstance, IsTensorFunctor.of_isEquivalence e.inverse, ?_⟩
  have key : (GrothendieckRing.map e.inverse).comp (GrothendieckRing.map F) =
      RingHom.id (GrothendieckRing 𝒞.carrier) :=
    GrothendieckRing.ringHom_ext fun X => by
      rw [RingHom.comp_apply, GrothendieckRing.map_mk, GrothendieckRing.map_mk,
        RingHom.id_apply]
      exact GrothendieckRing.mk_eq_of_iso (e.unitIso.app X).symm
  rw [← hF, ← RingHom.comp_assoc, key, RingHom.id_comp]

/-- Equivalence of categorifications is transitive. -/
theorem isEquivalent_trans {𝒞 𝒟 ℰ : Categorification.{w, x, v, u} k R}
    (h₁ : 𝒞.IsEquivalent 𝒟) (h₂ : 𝒟.IsEquivalent ℰ) : 𝒞.IsEquivalent ℰ := by
  obtain ⟨F, hM, hE, hT, hF⟩ := h₁
  obtain ⟨G, hM', hE', hT', hG⟩ := h₂
  refine ⟨F ⋙ G, inferInstance, inferInstance, hT.comp hT', ?_⟩
  rw [GrothendieckRing.map_comp, RingHom.comp_assoc, hF, hG]

/-- Equivalent categorifications have tensor equivalent categories. -/
theorem isTensorEquivalent_of_isEquivalent {𝒞 𝒟 : Categorification.{w, x, v, u} k R}
    (h : 𝒞.IsEquivalent 𝒟) : IsTensorEquivalent k 𝒞.carrier 𝒟.carrier := by
  obtain ⟨F, hM, hE, hT, -⟩ := h
  exact ⟨F, hM, hT, hE⟩

/-- Two categorifications are equivalent exactly when some tensor equivalence between their
categories preserves labels: an object and its image correspond to the same element of the
ring. -/
theorem isEquivalent_iff_exists_label_preserving (𝒞 𝒟 : Categorification.{w, x, v, u} k R) :
    𝒞.IsEquivalent 𝒟 ↔ ∃ (F : 𝒞.carrier ⥤ 𝒟.carrier) (_ : F.Monoidal),
      IsTensorFunctor k F ∧ F.IsEquivalence ∧
        ∀ X : 𝒞.carrier, 𝒟.iso.symm (GrothendieckRing.mk (F.obj X)) =
          𝒞.iso.symm (GrothendieckRing.mk X) := by
  constructor
  · rintro ⟨F, hM, hE, hT, hF⟩
    refine ⟨F, hM, hT, hE, fun X => ?_⟩
    rw [← GrothendieckRing.map_mk, RingEquiv.symm_apply_eq]
    have h1 := congrFun (congrArg DFunLike.coe hF) (𝒞.iso.symm (GrothendieckRing.mk X))
    rw [RingHom.comp_apply, RingHom.coe_coe, RingEquiv.apply_symm_apply, RingHom.coe_coe] at h1
    exact h1
  · rintro ⟨F, hM, hT, hE, hF⟩
    refine ⟨F, hM, hE, hT, ?_⟩
    have key : ((𝒟.iso.symm : GrothendieckRing 𝒟.carrier →+* R.carrier).comp
        (GrothendieckRing.map F)) = (𝒞.iso.symm : GrothendieckRing 𝒞.carrier →+* R.carrier) :=
      GrothendieckRing.ringHom_ext fun X => by
        rw [RingHom.comp_apply, GrothendieckRing.map_mk]
        exact hF X
    ext r
    have h1 := congrFun (congrArg DFunLike.coe key) (𝒞.iso r)
    rw [RingHom.comp_apply, RingHom.coe_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply,
      RingEquiv.symm_apply_eq] at h1
    exact h1

end Equivalent

section RealComplex

/-- Example. Finite-dimensional complex vector spaces, as a linear category over the real
numbers, categorify the based ring of integers over the real numbers. -/
noncomputable def complexOverReal : Categorification.{0, 0, 0, 1} ℝ BundledBasedRing.int where
  carrier := FGModuleCat.{0} ℂ
  isMultifusion :=
    have := finite_real_complex
    isMultifusion_fgModuleCat_of_finite ℝ ℂ
  iso := GrothendieckRing.intEquivFGModuleCat ℂ
  map_basis := by
    rw [BundledBasedRing.range_basis_int]
    exact GrothendieckRing.intEquivFGModuleCat_image ℂ

/-- Non-example. Over the real numbers, the categorifications of the integers by real and by
complex vector spaces are not equivalent: the endomorphisms of the unit object are the real
numbers in one and the complex numbers in the other. -/
theorem not_isEquivalent_vec_complexOverReal : ¬ (vec ℝ).IsEquivalent complexOverReal := by
  intro h
  have h1 : IsTensorEquivalent ℝ (FGModuleCat.{0} ℝ) (FGModuleCat.{0} ℂ) :=
    isTensorEquivalent_of_isEquivalent h
  have := fgModuleCat_isTensor (k := ℝ)
  have h2 : IsTensor ℝ (FGModuleCat.{0} ℂ) := h1.isTensor
  exact not_surjective_algebraMap_real_complex
    ((fgModuleCat_unit_end_bijective_iff ℝ ℂ).1 h2.unit_end).2

/-- Non-example. Two categorifications of the same based ring need not be equivalent. -/
theorem exists_not_isEquivalent :
    ∃ 𝒞 𝒟 : Categorification.{0, 0, 0, 1} ℝ BundledBasedRing.int, ¬ 𝒞.IsEquivalent 𝒟 :=
  ⟨vec ℝ, complexOverReal, not_isEquivalent_vec_complexOverReal⟩

end RealComplex

section TambaraYamagami

open TambaraYamagami

universe uG

/-- Example. Over an algebraically closed field, the Tambara–Yamagami category `TY(G, χ, τ)`
of a finite commutative group `G` is, up to tensor equivalence, the category of a
categorification of the Tambara–Yamagami ring of `G`. -/
theorem exists_tambaraYamagami {k : Type w} [Field k] [IsAlgClosed k] {G : Type uG}
    [CommGroup G] [Fintype G] [DecidableEq G] (d : Datum k G) :
    ∃ 𝒞 : Categorification.{w, uG, max uG w, uG + 1} k (FusionRing G),
      IsTensorEquivalent k (TY d).1 𝒞.carrier :=
  (exists_categorification_of_datum d).imp fun _ h => h.1

/-- Non-example. Over an algebraically closed field of characteristic zero, the
Tambara–Yamagami ring of the symmetric group on three letters has no categorification. -/
theorem isEmpty_tambaraYamagami_perm (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] :
    IsEmpty (Categorification.{w, 0, w, 1} k (FusionRing (Equiv.Perm (Fin 3)))) := by
  refine ⟨fun 𝒞 => ?_⟩
  have h := (classification_of_realizations k (Equiv.Perm (Fin 3))
    exists_realization_of_categorification exists_hasParam).1.1 ⟨𝒞⟩
  have h1 := h (Equiv.swap 0 1) (Equiv.swap 1 2)
  revert h1
  decide

/-- Value. Over an algebraically closed field of characteristic zero, the Tambara–Yamagami
ring of a commutative group with at most two elements has exactly two categorifications up
to equivalence. For the trivial group this ring is the group ring of a group of order two,
and for a group of order two it is the Ising fusion ring. -/
theorem card_quot_isEquivalent_tambaraYamagami (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (G : Type uG) [CommGroup G] [Finite G] (h : Nat.card G ≤ 2) :
    Nat.card (Quot (IsEquivalent.{w, uG, max uG w, uG + 1} (k := k) (R := FusionRing G))) = 2 :=
  FusionRing.card_quot_isEquivalent_of_card_le_two k G h

/-- Non-example. Over an algebraically closed field of characteristic zero, the
Tambara–Yamagami ring of a finite commutative group has two categorifications that are not
equivalent. -/
theorem exists_not_isEquivalent_tambaraYamagami (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (G : Type uG) [CommGroup G] [Finite G] :
    ∃ 𝒞 𝒟 : Categorification.{w, uG, max uG w, uG + 1} k (FusionRing G), ¬ 𝒞.IsEquivalent 𝒟 :=
  FusionRing.exists_not_isEquivalent k G

/-- Value. Equivalence of categorifications is finer than tensor equivalence of their
categories, as for the group ring of a group `G`, whose categorifications are parametrised by
`H³(G, kˣ)` and their categories by the quotient of `H³(G, kˣ)` by the outer automorphisms of
`G`: over an algebraically closed field in which `2 ≠ 0`, the Tambara–Yamagami ring of the
Klein four-group has two categorifications whose categories are tensor equivalent and which are
not equivalent, because the tensor equivalences between them permute the basis. -/
theorem exists_isTensorEquivalent_not_isEquivalent (k : Type w) [Field k] [IsAlgClosed k]
    (h2 : (2 : k) ≠ 0) :
    ∃ 𝒞 𝒟 : Categorification.{w, 0, w, 1} k (FusionRing (Multiplicative (ZMod 2 × ZMod 2))),
      IsTensorEquivalent k 𝒞.carrier 𝒟.carrier ∧ ¬ 𝒞.IsEquivalent 𝒟 :=
  FusionRing.exists_isTensorEquivalent_not_isEquivalent_klein h2

end TambaraYamagami

end Categorification

end TensorCat
