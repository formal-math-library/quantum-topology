import Canon.TensorCat.SUType
import Canon.TensorCat.UnitaryEquivalence.Sanity
import Canon.QuantumGroup.OqSL.Sanity
import Canon.QuantumGroup.OqSL.VectorComodule.Sanity
import Canon.Lemmas.Comodule.Dimension
import Canon.Lemmas.Comodule.Simple
import Canon.Lemmas.Grothendieck.ClassIso
import Canon.Lemmas.Grothendieck.Multiplicity
import Canon.Lemmas.Grothendieck.SimpleClasses
import Canon.Lemmas.Hecke.Seminormal.AdmissibleField
import Canon.Lemmas.KazhdanWenzl.IsTensor
import Canon.Lemmas.KazhdanWenzl.Reconstruction
import Canon.Lemmas.KazhdanWenzl.WordSemisimple
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.Unitary
import Canon.Lemmas.TensorCat.UnitaryIso
import Canon.TensorCat.Witnesses.UnitaryComodSL

/-!
# Tests for categories of `SU(d)`-type

The laws of a rigid C*-tensor category, which the definition asks first
(`TensorCat.IsRigidCStar`).
Examples: finite-dimensional Hilbert spaces with the adjoint of linear maps; the unitary
representations of a finite group with the adjoint of intertwiners; every C*-fusion category.
Properties, each proved for these laws and restated for the categories of `SU(d)`-type: for a
fusion category the laws are those of a C*-fusion category; `f† ∘ f = 0` only for `f = 0`, and
`g† ∘ g` has the kernel of `g`; the Hermitian forms on the morphisms out of a simple object are
positive definite; isomorphic objects are unitarily isomorphic; the associativity and unit
isomorphisms are unitary.

Categories of `SU(d)`-type.
Examples: finite-dimensional Hilbert spaces are of `SU(1)`-type, the representations of the
trivial group; for every `d` the unitary representations of `SU(d)`, as the unitary comodules of
the coordinate ring `O(SL_d)` (Hilbert spaces with a coaction whose matrix of coefficients is
carried to its transpose by the conjugate transpose of the coordinates), with the maps of
comodules and their Hilbert space adjoints, are of `SU(d)`-type, and not of `SU(1)`-type for
`d ≥ 2`.
Non-examples: Hilbert spaces are not of `SU(d)`-type for `d ≥ 2`; Hilbert spaces with the adjoint
twisted by a multiplicative sign of the objects satisfy every law but the positivity of `f† ∘ f`
between different objects, have the fusion rules of `SU(1)` and are not of `SU(1)`-type; Hilbert
spaces with the adjoint for the inner products rescaled by `dim X + 1`, which is positive and
does not commute with the tensor product, are not of `SU(1)`-type.
Properties: a category is of `SU(1)`-type exactly when it is a semisimple rigid C*-tensor
category whose simple objects are all isomorphic to the unit object; `d = 0` gives the same
notion as `d = 1`; the unit object of a category of `SU(d)`-type is simple; for `d ≥ 2` such a
category has a simple object that is not isomorphic to the unit object, so it is not of
`SU(1)`-type, and by the theorem of Kazhdan and Wenzl it is equivalent, as a tensor category, to
a twist of the comodules of `O_q(SL_d)`.
-/

namespace TensorCat.SUTypeSanity

open CategoryTheory MonoidalCategory DaggerCategory QuantumGroup
open scoped TensorProduct

universe w v u v' u'

/-! ### The laws of a rigid C*-tensor category -/

section RigidCStar

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]

/-- For a fusion category with a dagger, to be a rigid C*-tensor category is to be a C*-fusion
category: the two sets of laws agree. -/
theorem isRigidCStar_iff_isCStarFusion [IsFusion ℂ C] :
    IsRigidCStar C ↔ IsCStarFusion C := by
  constructor
  · rintro ⟨-, h0, hp, ht, ha, hl, hr⟩
    exact
      { eq_zero_of_dagger_comp_self := fun f hf => h0 f hf
        exists_comp_dagger_eq := fun f => hp f
        dagger_tensorHom := fun f g => ht f g
        dagger_associator := ha
        dagger_leftUnitor := hl
        dagger_rightUnitor := hr
        cstarPositive := hp }
  · intro h
    exact ⟨IsFusion.toIsTensor, fun _ _ f hf => IsUnitaryFusion.eq_zero_of_dagger_comp_self f hf,
      h.cstarPositive, fun _ _ _ _ f g => IsUnitaryFusion.dagger_tensorHom f g,
      IsUnitaryFusion.dagger_associator, IsUnitaryFusion.dagger_leftUnitor,
      IsUnitaryFusion.dagger_rightUnitor⟩

/-- In a rigid C*-tensor category `f† ∘ f = 0` only for `f = 0`: the law of the definition,
which is about `f ∘ f†`, holds on the other side as well. -/
theorem eq_zero_of_comp_dagger_self (hC : IsRigidCStar C) {X Y : C} (f : X ⟶ Y)
    (h : f ≫ dagger f = 0) : f = 0 := by
  have h' : dagger (dagger f) ≫ dagger f = 0 := by rw [dagger_dagger, h]
  exact (dagger_eq_zero_iff f).1 (hC.2.1 (dagger f) h')

/-- In a rigid C*-tensor category a morphism killed by `g† ∘ g` is killed by `g`. -/
theorem comp_eq_zero_of_comp_comp_dagger (hC : IsRigidCStar C) {X Y Z : C} (f : X ⟶ Y)
    (g : Y ⟶ Z) (h : f ≫ g ≫ dagger g = 0) : f ≫ g = 0 := by
  apply eq_zero_of_comp_dagger_self hC
  have h1 : (f ≫ g) ≫ dagger (f ≫ g) = (f ≫ g ≫ dagger g) ≫ dagger f := by
    rw [dagger_comp]
    simp only [Category.assoc]
  rw [h1, h, Limits.zero_comp]

/-- In a rigid C*-tensor category the Hermitian form `⟨f, f⟩ 𝟙 = f† ∘ f` on the morphisms out of
a simple object is positive definite: `f† ∘ f = r • 𝟙` with `r > 0` for every `f ≠ 0`. -/
theorem exists_pos_comp_dagger_self (hC : IsRigidCStar C) {S X : C} [Simple S]
    {f : S ⟶ X} (hf : f ≠ 0) : ∃ r : ℝ, 0 < r ∧ f ≫ dagger f = (r : ℂ) • 𝟙 S := by
  have hT : IsTensor ℂ C := hC.1
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels ℂ C
  have hfin : FiniteDimensional ℂ (S ⟶ S) := IsLocallyFinite.finite_hom (k := ℂ) S S
  obtain ⟨g, hg⟩ := hC.2.2.1 f
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ g
  have h1 : f ≫ dagger f = ((Complex.normSq c : ℝ) : ℂ) • 𝟙 S := by
    rw [hg, ← hc, DaggerCategory.dagger_smul, DaggerCategory.dagger_id, Linear.smul_comp,
      Linear.comp_smul, Category.comp_id, smul_smul, Complex.normSq_eq_conj_mul_self, mul_comm]
  refine ⟨Complex.normSq c, lt_of_le_of_ne (Complex.normSq_nonneg c) fun h0 => hf ?_, h1⟩
  apply eq_zero_of_comp_dagger_self hC f
  rw [h1, ← h0, Complex.ofReal_zero, zero_smul]

/-- In a rigid C*-tensor category isomorphic objects are unitarily isomorphic. -/
theorem exists_unitary_iso (hC : IsRigidCStar C) {X Y : C} (e : X ≅ Y) :
    ∃ u : X ≅ Y, dagger u.hom = u.inv :=
  have : IsTensor ℂ C := hC.1
  exists_unitary_iso_of_isCStarPositive hC.2.2.1 e

/-- In a rigid C*-tensor category the associativity and unit isomorphisms are unitary, composed
with their daggers they give identities, and the dagger of a tensor product of morphisms is the
tensor product of the daggers. -/
theorem structure_unitary (hC : IsRigidCStar C) (X Y Z : C) {W : C} (f : W ⟶ X)
    (g : Y ⟶ Z) :
    (α_ X Y Z).hom ≫ dagger (α_ X Y Z).hom = 𝟙 _ ∧ (λ_ X).hom ≫ dagger (λ_ X).hom = 𝟙 _ ∧
      (ρ_ X).hom ≫ dagger (ρ_ X).hom = 𝟙 _ ∧ dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g := by
  obtain ⟨-, -, -, ht, ha, hl, hr⟩ := hC
  refine ⟨?_, ?_, ?_, ht f g⟩
  · rw [ha, Iso.hom_inv_id]
  · rw [hl, Iso.hom_inv_id]
  · rw [hr, Iso.hom_inv_id]

end RigidCStar

/-! ### Hilbert spaces and unitary representations -/

section Examples

open UnitaryEquivalenceSanity

/-- Finite-dimensional Hilbert spaces with the adjoint of linear maps form a rigid C*-tensor
category. -/
theorem isRigidCStar_fdHilb :
    @IsRigidCStar FdHilb _ _ _ _ FdHilb.adjointDagger := by
  let := FdHilb.adjointDagger
  refine ⟨IsFusion.toIsTensor, fun _ _ f hf => FdHilb.eq_zero_of_adjoint_comp_self f hf,
    fun X Y f => ?_, fun _ _ _ _ f g => FdHilb.adjoint_tensorHom f g,
    FdHilb.adjoint_associator_hom, FdHilb.adjoint_leftUnitor_hom,
    FdHilb.adjoint_rightUnitor_hom⟩
  obtain ⟨g, hg, h, -⟩ := FdHilb.exists_adjoint_eq_self_and_comp_adjoint_eq_and_commute f
  refine ⟨g, ?_⟩
  change f ≫ FdHilb.adjoint f = g ≫ FdHilb.adjoint g
  rw [hg, h]

/-- The unitary representations of a finite group on finite-dimensional Hilbert spaces, with the
adjoint of intertwiners, form a rigid C*-tensor category. -/
theorem exists_isRigidCStar_unitaryRep (G : Type) [Group G] [Finite G] :
    ∃ D : DaggerCategory (UnitaryRep G),
      (∀ {X Y : UnitaryRep G} (f : X ⟶ Y), D.dagger f = UnitaryRep.adjoint f) ∧
        @IsRigidCStar (UnitaryRep G) _ _ _ _ D := by
  obtain ⟨D, hD, h⟩ := exists_isCStarFusion_unitaryRep G
  exact ⟨D, hD, (@isRigidCStar_iff_isCStarFusion _ _ _ _ _ D _).2 h⟩

end Examples

/-! ### Categories with one class of simple objects -/

section OneClass

open GrothendieckRing

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [IsSemisimple C]

include k in
/-- If the class of every object of a semisimple tensor category is a multiple of the identity,
every simple object is isomorphic to the unit object. -/
theorem nonempty_iso_unit_of_forall_mk (h : ∀ X : C, ∃ n : ℕ, (mk X : GrothendieckRing C) = n • 1)
    (X : C) [Simple X] : Nonempty (X ≅ 𝟙_ C) := by
  have hunit : Simple (𝟙_ C) := simple_unit k
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  have hfin : ∀ Y Z : C, Module.Finite k (Y ⟶ Z) := IsLocallyFinite.finite_hom
  obtain ⟨m, hm⟩ := exists_addMonoidHom_finrank_hom k X
  obtain ⟨n, hn⟩ := h X
  have h1 := congrArg m hn
  rw [← mk_unit, map_nsmul, hm, hm] at h1
  have hpos : 0 < Module.finrank k (X ⟶ X) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨𝟙 _, id_nonzero _⟩
  have h2 : Module.finrank k (X ⟶ 𝟙_ C) ≠ 0 := fun h0 => by
    rw [h0, Nat.cast_zero, smul_zero] at h1
    exact hpos.ne' (by exact_mod_cast h1)
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero h2)
  have := isIso_of_hom_simple hf
  exact ⟨asIso f⟩

include k in
/-- If every simple object of a semisimple tensor category is isomorphic to the unit object, the
identity is the only class of a simple object. -/
theorem simpleClasses_eq_of_forall_iso_unit (h : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C)) :
    simpleClasses C = {1} := by
  ext x
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨e⟩ := h X hX
    rw [Set.mem_singleton_iff, mk_eq_of_iso e, mk_unit]
  · rintro rfl
    exact ⟨𝟙_ C, simple_unit k, mk_unit.symm⟩

include k in
/-- If the identity is the only class of a simple object, every simple object is isomorphic to
the unit object. -/
theorem nonempty_iso_unit_of_simpleClasses_eq (h : simpleClasses C = {1}) (X : C) (hX : Simple X) :
    Nonempty (X ≅ 𝟙_ C) := by
  have h1 : (mk X : GrothendieckRing C) ∈ simpleClasses C := ⟨X, hX, rfl⟩
  rw [h, Set.mem_singleton_iff, ← mk_unit] at h1
  exact nonempty_iso_of_mk_eq k h1

include k in
/-- If the identity is the only class of a simple object, the Grothendieck ring is the ring of
integers. -/
theorem intCast_bijective_of_simpleClasses_eq (h : simpleClasses C = {1}) :
    Function.Bijective (Int.castRingHom (GrothendieckRing C)) := by
  have hunit : Simple (𝟙_ C) := simple_unit k
  have hfin : ∀ Y Z : C, Module.Finite k (Y ⟶ Z) := IsLocallyFinite.finite_hom
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨m, hm⟩ := exists_addMonoidHom_finrank_hom k (𝟙_ C)
    have h1 := congrArg m hz
    have h2 : (Int.castRingHom (GrothendieckRing C)) z = z • mk (𝟙_ C) := by
      rw [mk_unit, eq_intCast, zsmul_eq_mul, mul_one]
    rw [h2, map_zsmul, hm, map_zero, smul_eq_mul] at h1
    have hpos : 0 < Module.finrank k (𝟙_ C ⟶ 𝟙_ C) :=
      Module.finrank_pos_iff_exists_ne_zero.2 ⟨𝟙 _, id_nonzero _⟩
    rcases mul_eq_zero.1 h1 with h3 | h3
    · exact h3
    · exact absurd (by exact_mod_cast h3) hpos.ne'
  · intro x
    have hx : x ∈ Submodule.span ℤ (simpleClasses C) := by
      rw [span_simpleClasses_of_isLocallyFinite k C]
      exact Submodule.mem_top
    rw [h] at hx
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨z, by rw [eq_intCast, zsmul_eq_mul, mul_one]⟩

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsTensor k D] [IsSemisimple D]

include k in
/-- Two semisimple tensor categories in each of which the identity is the only class of a simple
object have isomorphic Grothendieck rings, by an isomorphism that matches the classes of the
simple objects. -/
theorem exists_ringEquiv_of_simpleClasses_eq (hD : simpleClasses D = {1})
    (hC : simpleClasses C = {1}) :
    ∃ i : GrothendieckRing D ≃+* GrothendieckRing C, i '' simpleClasses D = simpleClasses C := by
  refine ⟨(RingEquiv.ofBijective _ (intCast_bijective_of_simpleClasses_eq k hD)).symm.trans
    (RingEquiv.ofBijective _ (intCast_bijective_of_simpleClasses_eq k hC)), ?_⟩
  rw [hD, hC, Set.image_singleton, map_one]

end OneClass

/-! ### The trivial group -/

section Trivial

variable {k : Type u} [Field k] {A : Type v} [Ring A] [HopfAlgebra k A]

/-- When the coordinate ring is the ground field, so that the group is trivial, a comodule is a
vector space with the coaction `v ↦ v ⊗ 1`. -/
theorem coact_eq_of_surjective (h : Function.Surjective (algebraMap k A)) (M : FDComod k A)
    (v : M) : M.coact v = v ⊗ₜ[k] (1 : A) := by
  have key : ∀ t : M ⊗[k] A, ∃ w : M, t = w ⊗ₜ[k] (1 : A) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
    | tmul m a =>
      obtain ⟨c, rfl⟩ := h a
      exact ⟨c • m, by
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']⟩
    | add a b ha hb =>
      obtain ⟨w, rfl⟩ := ha
      obtain ⟨w', rfl⟩ := hb
      exact ⟨w + w', (TensorProduct.add_tmul _ _ _).symm⟩
  obtain ⟨w, hw⟩ := key (M.coact v)
  have h1 := M.counit_apply v
  rw [hw, LinearMap.lTensor_tmul, Bialgebra.counit_one] at h1
  have h2 := congrArg (TensorProduct.rid k M) h1
  rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, one_smul, one_smul] at h2
  rw [hw, h2]

/-- The only irreducible representation of the trivial group is the trivial one. -/
theorem nonempty_iso_unit_of_surjective (h : Function.Surjective (algebraMap k A))
    (M : FDComod k A) [Simple M] : Nonempty (M ≅ 𝟙_ (FDComod k A)) := by
  have hM : Module.finrank k M ≠ 0 := FDComod.finrank_ne_zero_of_simple M
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero hM)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k M, φ v ≠ 0 := by
    by_contra hcon
    exact hv ((Module.forall_dual_apply_eq_zero_iff k v).1 fun φ =>
      not_not.1 fun hφ => hcon ⟨φ, hφ⟩)
  let f : M ⟶ 𝟙_ (FDComod k A) := FDComod.ofHom φ (by
    ext w
    change (FDComod.unitObj k A).coact (φ w) = φ.rTensor A (M.coact w)
    rw [coact_eq_of_surjective h, coact_eq_of_surjective h M, LinearMap.rTensor_tmul])
  have hf : f ≠ 0 := fun h0 => hφ (by
    have h1 : FDComod.Hom.toLinearMap f v = FDComod.Hom.toLinearMap (0 : M ⟶ 𝟙_ (FDComod k A)) v :=
      by rw [h0]
    exact h1)
  have := isIso_of_hom_simple hf
  exact ⟨asIso f⟩

/-- The representation rings of `SL_0` and `SL_1`, which are the trivial group, have the
identity as their only class of an irreducible representation. -/
theorem simpleClasses_oqSL_of_le_one {d : ℕ} (hd : d ≤ 1) :
    GrothendieckRing.simpleClasses (FDComod ℂ (OqSL ℂ 1 d).1) = {1} := by
  have hT : IsTensor ℂ (FDComod ℂ (OqSL ℂ 1 d).1) := OqSL.isTensor 1 d
  have hS : IsSemisimple (FDComod ℂ (OqSL ℂ 1 d).1) := OqSL.isSemisimple_fdComod 1 d
    (HeckeAlgebraB.ContentRep.admissible_sq_of_sq_eq_one 1 (one_pow 2))
  have hsurj : Function.Surjective (algebraMap ℂ (OqSL ℂ 1 d).1) := by
    interval_cases d
    · exact (OqSL.Sanity.algebraMap_bijective_zero 1).2
    · exact (OqSL.Sanity.algebraMap_bijective_one 1).2
  exact simpleClasses_eq_of_forall_iso_unit ℂ fun X _ => nonempty_iso_unit_of_surjective hsurj X

end Trivial

/-! ### Categories of `SU(d)`-type -/

section SUType

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]

/-- A category of `SU(d)`-type is a rigid C*-tensor category. -/
theorem isRigidCStar_of_isSUType {d : ℕ} (h : IsSUType d C) : IsRigidCStar C :=
  h.1

/-- A category of `SU(d)`-type is semisimple. -/
theorem isSemisimple_of_isSUType {d : ℕ} (h : IsSUType d C) : IsSemisimple C := by
  obtain ⟨-, i, hi⟩ := h
  exact hi.2.1

/-- The unit object of a category of `SU(d)`-type is simple. -/
theorem simple_unit_of_isSUType {d : ℕ} (h : IsSUType d C) : Simple (𝟙_ C) := by
  have h1 : IsTensor ℂ C := (isRigidCStar_of_isSUType h).1
  have h2 := isSemisimple_of_isSUType h
  exact simple_unit ℂ

/-- In a category of `SU(d)`-type the involution is positive on both sides: `f ∘ f† = 0` only for
`f = 0`, and `f† ∘ f = 0` only for `f = 0`. -/
theorem eq_zero_of_dagger_comp_self_of_isSUType {d : ℕ} (h : IsSUType d C) {X Y : C} (f : X ⟶ Y) :
    (dagger f ≫ f = 0 → f = 0) ∧ (f ≫ dagger f = 0 → f = 0) :=
  ⟨h.1.2.1 f, eq_zero_of_comp_dagger_self h.1 f⟩

/-- In a category of `SU(d)`-type a morphism killed by `g† ∘ g` is killed by `g`. -/
theorem comp_eq_zero_of_comp_comp_dagger_of_isSUType {d : ℕ} (h : IsSUType d C) {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g ≫ dagger g = 0) : f ≫ g = 0 :=
  comp_eq_zero_of_comp_comp_dagger h.1 f g hfg

/-- In a category of `SU(d)`-type the Hermitian form `⟨f, f⟩ 𝟙 = f† ∘ f` on the morphisms out of a
simple object is positive definite. -/
theorem exists_pos_comp_dagger_self_of_isSUType {d : ℕ} (h : IsSUType d C) {S X : C} [Simple S]
    {f : S ⟶ X} (hf : f ≠ 0) : ∃ r : ℝ, 0 < r ∧ f ≫ dagger f = (r : ℂ) • 𝟙 S :=
  exists_pos_comp_dagger_self h.1 hf

/-- In a category of `SU(d)`-type isomorphic objects are unitarily isomorphic. -/
theorem exists_unitary_iso_of_isSUType {d : ℕ} (h : IsSUType d C) {X Y : C} (e : X ≅ Y) :
    ∃ u : X ≅ Y, dagger u.hom = u.inv :=
  exists_unitary_iso h.1 e

/-- In a category of `SU(d)`-type the associativity and unit isomorphisms are unitary, and the
involution of a tensor product of morphisms is the tensor product of the involutions. -/
theorem structure_unitary_of_isSUType {d : ℕ} (h : IsSUType d C) (X Y Z : C) {W : C} (f : W ⟶ X)
    (g : Y ⟶ Z) :
    (α_ X Y Z).hom ≫ dagger (α_ X Y Z).hom = 𝟙 _ ∧ (λ_ X).hom ≫ dagger (λ_ X).hom = 𝟙 _ ∧
      (ρ_ X).hom ≫ dagger (ρ_ X).hom = 𝟙 _ ∧ dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g :=
  structure_unitary h.1 X Y Z f g

/-- For a fusion category, to be of `SU(d)`-type is to be a C*-fusion category with the fusion
rules of `SU(d)`: the laws of a rigid C*-tensor category are then those of
`TensorCat.IsCStarFusion`. -/
theorem isSUType_iff_isCStarFusion_and_exists {d : ℕ} [IsFusion ℂ C] :
    IsSUType d C ↔ IsCStarFusion C ∧
      ∃ i : GrothendieckRing (FDComod ℂ (OqSL ℂ 1 d).1) ≃+* GrothendieckRing C,
        IsSemisimpleCategorification ℂ C (GrothendieckRing.simpleClasses (FDComod ℂ (OqSL ℂ 1 d).1)) i :=
  and_congr isRigidCStar_iff_isCStarFusion Iff.rfl

/-- **The trivial group.** A category is of `SU(1)`-type, or of `SU(0)`-type, exactly when it is
a semisimple rigid C*-tensor category in which every simple object is isomorphic to the unit
object: the fusion rules of the representations of the trivial group. -/
theorem isSUType_iff_of_le_one {d : ℕ} (hd : d ≤ 1) :
    IsSUType d C ↔
      IsRigidCStar C ∧ IsSemisimple C ∧ ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C) := by
  have hT : IsTensor ℂ (FDComod ℂ (OqSL ℂ 1 d).1) := OqSL.isTensor 1 d
  have hS : IsSemisimple (FDComod ℂ (OqSL ℂ 1 d).1) := OqSL.isSemisimple_fdComod 1 d
    (HeckeAlgebraB.ContentRep.admissible_sq_of_sq_eq_one 1 (one_pow 2))
  constructor
  · rintro ⟨hC, i, hi⟩
    obtain ⟨hM, hss, hi⟩ := hi
    have hTC : IsTensor ℂ C := hC.1
    refine ⟨hC, hss, fun X hX => ?_⟩
    have hcl : GrothendieckRing.simpleClasses C = {1} := by
      rw [← hi, simpleClasses_oqSL_of_le_one hd, Set.image_singleton, map_one]
    exact nonempty_iso_unit_of_simpleClasses_eq ℂ hcl X hX
  · rintro ⟨hC, hss, h⟩
    have hTC : IsTensor ℂ C := hC.1
    have hcl := simpleClasses_eq_of_forall_iso_unit ℂ h
    obtain ⟨i, hi⟩ :=
      exists_ringEquiv_of_simpleClasses_eq ℂ (simpleClasses_oqSL_of_le_one hd) hcl
    exact ⟨hC, i, ⟨inferInstance, hss, hi⟩⟩

/-- The value outside the range of the source: for `d = 0` the notion is that of `d = 1`. -/
theorem isSUType_zero_iff_one : IsSUType 0 C ↔ IsSUType 1 C :=
  (isSUType_iff_of_le_one (Nat.zero_le 1)).trans (isSUType_iff_of_le_one le_rfl).symm

/-- A category of `SU(d)`-type with `d ≥ 2` has a simple object that is not isomorphic to the
unit object: the object whose class corresponds to the vector representation, which has
dimension `d`. -/
theorem exists_simple_not_iso_unit_of_isSUType {d : ℕ} (hd : 2 ≤ d) (h : IsSUType d C) :
    ∃ X : C, Simple X ∧ IsEmpty (X ≅ 𝟙_ C) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hC, i, hi⟩ := h
  obtain ⟨hM, hss, hi⟩ := hi
  have hV : Simple (OqSL.vectorComodule (1 : ℂˣ) d) := OqSL.VectorComoduleSanity.simple_one d
  have h1 : i (GrothendieckRing.mk (OqSL.vectorComodule (1 : ℂˣ) d)) ∈
      GrothendieckRing.simpleClasses C := by
    rw [← hi]
    exact Set.mem_image_of_mem i ⟨_, hV, rfl⟩
  obtain ⟨X, hX, hXmk⟩ := h1
  refine ⟨X, hX, ⟨fun e => ?_⟩⟩
  have h2 : i (GrothendieckRing.mk (OqSL.vectorComodule (1 : ℂˣ) d)) = i 1 := by
    rw [hXmk, GrothendieckRing.mk_eq_of_iso e, GrothendieckRing.mk_unit, map_one]
  have h3 := i.injective h2
  rw [← GrothendieckRing.mk_unit] at h3
  have h4 := FDComod.finrank_eq_of_mk_eq h3
  rw [OqSL.VectorComoduleSanity.finrank_vectorComodule, FDComod.finrank_tensorUnit] at h4
  omega

/-- The type determines whether the group is trivial: a category of `SU(1)`-type is not of
`SU(d)`-type for `d ≥ 2`. -/
theorem not_isSUType_of_isSUType_one {d : ℕ} (hd : 2 ≤ d) (h : IsSUType 1 C) : ¬ IsSUType d C :=
  fun h' => by
    obtain ⟨X, hX, hne⟩ := exists_simple_not_iso_unit_of_isSUType hd h'
    obtain ⟨e⟩ := ((isSUType_iff_of_le_one le_rfl).1 h).2.2 X hX
    exact hne.false e

/-- **The theorem of Kazhdan and Wenzl** for categories of `SU(d)`-type, `d ≥ 2`: such a
category is equivalent, as a tensor category, to the finite-dimensional comodules of
`O_q(SL_d)`, for a `q` that is not a root of unity or has square `1`, with the associativity
isomorphisms twisted by the carry cocycle of a `d`-th root of unity. -/
theorem exists_isTensorEquivalent_twist_of_isSUType {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (h : IsSUType d C) :
    ∃ (q : ℂˣ) (ζ : ℂˣ) (hζ : ζ ^ d = 1), (¬ IsOfFinOrder q ∨ q ^ 2 = 1) ∧
      IsTensorEquivalent ℂ C ((OqSL.centerGrading q d).Twist (groupCohomology.carryCocycle₃ d ζ)
        (groupCohomology.isMulCocycle₃_carryCocycle₃ hζ)).1 := by
  obtain ⟨hC, i, hi⟩ := h
  have hTC : IsTensor ℂ C := hC.1
  exact KazhdanWenzl.exists_isTensorEquivalent_carryTwist_of_isSemisimpleCategorification d hd C i hi

end SUType

/-! ### Hilbert spaces -/

section Hilbert

open UnitaryEquivalenceSanity

/-- The class of a finite-dimensional Hilbert space is its dimension. -/
theorem exists_mk_fdHilb_eq (X : FdHilb) :
    ∃ n : ℕ, (GrothendieckRing.mk X : GrothendieckRing FdHilb) = n • 1 := by
  have := IsLocallyFinite.hasFiniteBiproducts ℂ FdHilb
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := FdHilb.exists_bicone_unit X
  refine ⟨n, ?_⟩
  rw [GrothendieckRing.mk_eq_of_iso e, GrothendieckRing.mk_eq_sum_of_bicone b hb,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, GrothendieckRing.mk_unit]

/-- Finite-dimensional Hilbert spaces with the adjoint of linear maps, the unitary
representations of the trivial group `SU(1)`, are of `SU(1)`-type. -/
theorem isSUType_one_fdHilb : @IsSUType 1 FdHilb _ _ _ _ FdHilb.adjointDagger :=
  (@isSUType_iff_of_le_one FdHilb _ _ _ _ FdHilb.adjointDagger 1 le_rfl).2
    ⟨isRigidCStar_fdHilb, inferInstance, fun X _ =>
      nonempty_iso_unit_of_forall_mk ℂ exists_mk_fdHilb_eq X⟩

/-- There is a category of `SU(1)`-type. -/
theorem exists_isSUType_one :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : DaggerCategory C), IsSUType 1 C :=
  ⟨FdHilb, inferInstance, inferInstance, inferInstance, inferInstance, FdHilb.adjointDagger,
    isSUType_one_fdHilb⟩

/-- Hilbert spaces are not of `SU(d)`-type for `d ≥ 2`: their simple objects are all isomorphic
to the unit object. -/
theorem not_isSUType_fdHilb {d : ℕ} (hd : 2 ≤ d) :
    ¬ @IsSUType d FdHilb _ _ _ _ FdHilb.adjointDagger := fun h => by
  obtain ⟨X, hX, hne⟩ :=
    @exists_simple_not_iso_unit_of_isSUType FdHilb _ _ _ _ FdHilb.adjointDagger d hd h
  obtain ⟨e⟩ := nonempty_iso_unit_of_forall_mk ℂ exists_mk_fdHilb_eq X
  exact hne.false e

/-- The fusion rules alone do not make a category of `SU(1)`-type: Hilbert spaces with the
sign-twisted adjoint are a tensor category that categorifies the representation ring of `SU(1)`,
and the twisted adjoint is not positive. -/
theorem exists_isSemisimpleCategorification_and_not_isSUType :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : DaggerCategory C),
      IsTensor ℂ C ∧
        (∃ i : GrothendieckRing (FDComod ℂ (OqSL ℂ 1 1).1) ≃+* GrothendieckRing C,
          IsSemisimpleCategorification ℂ C
            (GrothendieckRing.simpleClasses (FDComod ℂ (OqSL ℂ 1 1).1)) i) ∧
        ¬ IsSUType 1 C :=
  ⟨FdHilb, inferInstance, inferInstance, inferInstance, inferInstance, FdHilb.signTwistedDagger,
    inferInstance, isSUType_one_fdHilb.2, fun h =>
      isProperMonoidalDagger_and_not_isCStarFusion_signTwistedDagger.2
        ((@isRigidCStar_iff_isCStarFusion _ _ _ _ _ FdHilb.signTwistedDagger _).1 h.1)⟩

/-- The laws of a unitary fusion category without the positivity of `f† ∘ f`, of which only
`f† ∘ f = 0 → f = 0` is kept, do not make a category of `SU(1)`-type, even with the fusion rules
of `SU(1)`: Hilbert spaces with the sign-twisted adjoint satisfy them, and there `f† ∘ f` is a
negative multiple of the identity for a map `f` from a line to a plane, so it is no `g† ∘ g`:
the involution is not that of a C*-category. -/
theorem exists_isProperMonoidalDagger_and_isSemisimpleCategorification_and_not_isSUType :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : IsFusion ℂ C) (_ : DaggerCategory C),
      FurtherNotions.IsProperMonoidalDagger C ∧
        (∃ (X Y : C) (f : X ⟶ Y), ∀ g : X ⟶ X, f ≫ dagger f ≠ g ≫ dagger g) ∧
        (∃ i : GrothendieckRing (FDComod ℂ (OqSL ℂ 1 1).1) ≃+* GrothendieckRing C,
          IsSemisimpleCategorification ℂ C
            (GrothendieckRing.simpleClasses (FDComod ℂ (OqSL ℂ 1 1).1)) i) ∧
        ¬ IsSUType 1 C :=
  ⟨FdHilb, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    FdHilb.signTwistedDagger, isProperMonoidalDagger_and_not_isCStarFusion_signTwistedDagger.1,
    FdHilb.exists_comp_signTwistedDagger_ne, isSUType_one_fdHilb.2, fun h =>
      isProperMonoidalDagger_and_not_isCStarFusion_signTwistedDagger.2
        ((@isRigidCStar_iff_isCStarFusion _ _ _ _ _ FdHilb.signTwistedDagger _).1 h.1)⟩

/-- A positive involution that does not commute with the tensor product does not make a category
of `SU(1)`-type: Hilbert spaces with the adjoint for the inner products rescaled by
`dim X + 1`. -/
theorem isCStarPositive_and_not_isSUType_weightedDagger :
    @IsCStarPositive FdHilb _ _ _ weightedDagger ∧
      ¬ @IsSUType 1 FdHilb _ _ _ _ weightedDagger :=
  ⟨isCStarPositive_weightedDagger, fun h => not_isUnitaryFusion_weightedDagger
    (@IsCStarFusion.toIsUnitaryFusion FdHilb _ _ _ _ _ weightedDagger
      ((@isRigidCStar_iff_isCStarFusion _ _ _ _ _ weightedDagger _).1 h.1))⟩

end Hilbert

/-! ### The unitary comodules of `O(SL_d)` -/

section UnitaryComodules

/-- **The unitary representations of `SU(d)` form a category of `SU(d)`-type**, for every `d`:
the finite-dimensional Hilbert spaces with a coaction of the coordinate ring `O(SL_d)` whose
matrix of coefficients is carried to its transpose by the conjugate transpose of `O(SL_d)`, with
the maps of comodules and their Hilbert space adjoints. -/
theorem isSUType_unitaryComod (d : ℕ) :
    IsSUType d (UnitaryComod (OqSL ℂ 1 d).1 (OqSL.conjTransposeOne d)) := by
  have hE := OqSL.isTensorEquivalent_unitaryComod d
  have hT : IsTensor ℂ (UnitaryComod (OqSL ℂ 1 d).1 (OqSL.conjTransposeOne d)) :=
    hE.isTensor_iff.2 (OqSL.isTensor 1 d)
  have hss : IsSemisimple (UnitaryComod (OqSL ℂ 1 d).1 (OqSL.conjTransposeOne d)) :=
    hE.isSemisimple_iff.2 (OqSL.isSemisimple_fdComod 1 d
      (HeckeAlgebraB.ContentRep.admissible_sq_of_sq_eq_one 1 (one_pow 2)))
  obtain ⟨i, hi⟩ := GrothendieckRing.exists_ringEquiv_symm hE.exists_ringEquiv
  exact ⟨⟨hT, fun _ _ f h => UnitaryComod.eq_zero_of_adjoint_comp_self f h,
    fun _ _ f => UnitaryComod.exists_comp_adjoint_eq f,
    fun _ _ _ _ f g => UnitaryComod.adjoint_tensorHom f g, UnitaryComod.adjoint_associator_hom,
    UnitaryComod.adjoint_leftUnitor_hom, UnitaryComod.adjoint_rightUnitor_hom⟩,
    i, ⟨hT, hss, hi⟩⟩

/-- There is a category of `SU(d)`-type for every `d`. -/
theorem exists_isSUType (d : ℕ) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : DaggerCategory C), IsSUType d C :=
  ⟨UnitaryComod (OqSL ℂ 1 d).1 (OqSL.conjTransposeOne d), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, isSUType_unitaryComod d⟩

/-- The unitary comodules of `O(SL_d)` are not of `SU(1)`-type for `d ≥ 2`: the number `d` of a
category of `SU(d)`-type is not a decoration. -/
theorem not_isSUType_one_unitaryComod {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsSUType 1 (UnitaryComod (OqSL ℂ 1 d).1 (OqSL.conjTransposeOne d)) := fun h =>
  not_isSUType_of_isSUType_one hd h (isSUType_unitaryComod d)

/-- In the category of `SU(d)`-type of the unitary comodules of `O(SL_d)` the involution is the
adjoint for the inner products of the objects: `⟪f† y, x⟫ = ⟪y, f x⟫`. -/
theorem isSUType_unitaryComod_and_inner_dagger (d : ℕ) :
    IsSUType d (UnitaryComod (OqSL ℂ 1 d).1 (OqSL.conjTransposeOne d)) ∧
      ∀ {U V : UnitaryComod (OqSL ℂ 1 d).1 (OqSL.conjTransposeOne d)} (f : U ⟶ V) (x : U.X)
        (y : V.X), inner ℂ (UnitaryComod.homLinearMap
          (dagger (C := UnitaryComod (OqSL ℂ 1 d).1 (OqSL.conjTransposeOne d)) f) y) x =
            inner ℂ y (UnitaryComod.homLinearMap f x) :=
  ⟨isSUType_unitaryComod d, fun _ x y => LinearMap.adjoint_inner_left _ x y⟩

end UnitaryComodules

end TensorCat.SUTypeSanity
