/-
Tests for categorifications of a ring with a distinguished basis.
-/
import Canon.TensorCat.Categorification
import Canon.TensorCat.CategorificationEquivalence
import Canon.AlgebraicGroup.RepresentationRingSL
import Canon.Lemmas.KazhdanWenzl.WordGrothendieck
import Mathlib.Analysis.Complex.Polynomial.Basic
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.SimpleBicone
import Canon.TensorCat.Grothendieck.Sanity
import Canon.RingTheory.ZPlusRing
import Canon.Lemmas.Grothendieck.BasedRing
import Canon.Lemmas.Grothendieck.SimpleClasses
import Canon.Lemmas.Grothendieck.SimpleSpan
import Canon.Lemmas.Grothendieck.VecGGroupRing
import Canon.Lemmas.TensorCat.CyclicTwoRep
import Canon.Lemmas.TensorCat.CategorificationIff
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.MonoidRep
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.Witnesses.PairCategory

namespace TensorCat

namespace IsCategorification

namespace Sanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w x v u

section UnitClass

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] [IsSemisimple C]

include k in
/-- In a semisimple multitensor category an object with the class of a simple object is
isomorphic to a simple object: the number of its simple summands is read off from its class. -/
theorem exists_iso_simple_of_mk_eq {X Y : C} (hX : Simple X)
    (h : (GrothendieckRing.mk Y : GrothendieckRing C) = GrothendieckRing.mk X) :
    ∃ Z : C, Simple Z ∧ Nonempty (Y ≅ Z) := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨b, hb, -⟩ :=
    GrothendieckRing.Sanity.multitensor_exists_basis_simpleClasses k (C := C)
  obtain ⟨n, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := exists_bicone_simple k Y
  let ε : GrothendieckRing C →ₗ[ℤ] ℤ := b.constr ℤ fun _ => 1
  have hε : ∀ Z : C, Simple Z → ε (GrothendieckRing.mk Z) = 1 := fun Z hZ => by
    have h1 := b.constr_basis ℤ (fun _ => (1 : ℤ)) ⟨GrothendieckRing.mk Z, Z, hZ, rfl⟩
    rwa [hb] at h1
  have hn : (n : ℤ) = 1 := by
    rw [← hε X hX, ← h, GrothendieckRing.mk_eq_of_iso e,
      GrothendieckRing.Sanity.mk_bicone c hc, map_sum,
      Finset.sum_congr rfl fun j _ => hε (S j) (hS j)]
    simp
  obtain rfl : n = 1 := by exact_mod_cast hn
  exact ⟨S 0, hS 0, ⟨e ≪≫
    { hom := c.π 0
      inv := c.ι 0
      hom_inv_id := by simpa using (IsBilimit.total hc)
      inv_hom_id := by simp }⟩⟩

/-- Over an algebraically closed field, in a semisimple multitensor category whose unit object
has the class of a simple object the endomorphisms of the unit object are the scalars. -/
theorem bijective_algebraMap_end_unit_of_mk_eq [IsAlgClosed k] {X : C} (hX : Simple X)
    (h : (GrothendieckRing.mk (𝟙_ C) : GrothendieckRing C) = GrothendieckRing.mk X) :
    Function.Bijective (algebraMap k (End (𝟙_ C))) := by
  obtain ⟨Z, hZ, ⟨e⟩⟩ := exists_iso_simple_of_mk_eq k hX h
  have hu : Simple (𝟙_ C) := Simple.of_iso e
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have hd : finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 := finrank_endomorphism_simple_eq_one k (𝟙_ C)
  have h1 : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0 := id_nonzero _
  refine ⟨fun a b hab => ?_, fun f => ?_⟩
  · have h2 : (a - b) • (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact hab
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right h1)
  · obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) h1).1 hd f
    exact ⟨a, ha⟩

end UnitClass

section Consequences

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {R : Type x} [Ring R] {S : Set R} {i : R ≃+* GrothendieckRing C}

/-- Property. The set that goes onto the simple classes of a multitensor category spans the ring
as an abelian group. -/
theorem span_eq_top (hm : IsMultitensor k C)
    (h : i '' S = GrothendieckRing.simpleClasses C) : Submodule.span ℤ S = ⊤ := by
  have := hm
  have h3 := h
  refine Submodule.span_eq_top_of_ringEquiv_image i ?_
  rw [h3]
  exact GrothendieckRing.span_simpleClasses_of_isLocallyFinite k C

/-- Property. The set that goes onto the simple classes of a semisimple multitensor category is
linearly independent over `ℤ`. -/
theorem linearIndependent (hm : IsMultitensor k C) (hs : IsSemisimple C)
    (h : i '' S = GrothendieckRing.simpleClasses C) :
    LinearIndependent ℤ (fun b : S => (b : R)) := by
  have := hm
  have := hs
  have h3 := h
  refine LinearIndependent.of_ringEquiv_image i ?_
  rw [h3]
  exact GrothendieckRing.linearIndependent_simpleClasses k C

/-- Property. A set that goes onto the simple classes is a basis of the ring over `ℤ`: both
notions, stated for an arbitrary set of elements of a ring, give back a ring with a
distinguished basis. -/
theorem exists_basis (hm : IsMultitensor k C) (hs : IsSemisimple C)
    (h : i '' S = GrothendieckRing.simpleClasses C) :
    ∃ b : Basis S ℤ R, ∀ x : S, b x = (x : R) := by
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range fun b : S => (b : R)) := by
    rw [Subtype.range_coe, span_eq_top hm h]
  exact ⟨Basis.mk (linearIndependent hm hs h) hsp, fun x => by rw [Basis.mk_apply]⟩

/-- Property. The identity of the ring is a sum of members of the set that goes onto the simple
classes. -/
theorem one_mem_closure (hm : IsMultitensor k C)
    (h : i '' S = GrothendieckRing.simpleClasses C) :
    (1 : R) ∈ AddSubmonoid.closure S := by
  have := hm
  have h3 := h
  let := IsLocallyFinite.toAbelian k C
  have h1 := GrothendieckRing.mk_mem_closure_simpleClasses (Y := 𝟙_ C)
    (IsLocallyFinite.hasFiniteLength k _)
  rw [GrothendieckRing.mk_unit, ← h3] at h1
  have h2 : (1 : GrothendieckRing C) ∈
      (AddSubmonoid.closure S).map (i : R →+ GrothendieckRing C) := by
    rw [AddMonoidHom.map_mclosure]
    exact h1
  obtain ⟨r, hr, hr1⟩ := h2
  have hr2 : r = 1 := i.injective (hr1.trans (map_one i).symm)
  rw [← hr2]
  exact hr

/-- Property. The product of two members of the set that goes onto the simple classes is a sum
of members of the set: the structure constants are non-negative, as in a based ring. -/
theorem mul_mem_closure (hm : IsMultitensor k C)
    (h : i '' S = GrothendieckRing.simpleClasses C) {a b : R} (ha : a ∈ S)
    (hb : b ∈ S) : a * b ∈ AddSubmonoid.closure S := by
  have := hm
  have h3 := h
  obtain ⟨X, -, hX⟩ : i a ∈ GrothendieckRing.simpleClasses C :=
    h3 ▸ Set.mem_image_of_mem i ha
  obtain ⟨Y, -, hY⟩ : i b ∈ GrothendieckRing.simpleClasses C :=
    h3 ▸ Set.mem_image_of_mem i hb
  let := IsLocallyFinite.toAbelian k C
  have h1 := GrothendieckRing.mk_mem_closure_simpleClasses (Y := X ⊗ Y)
    (IsLocallyFinite.hasFiniteLength k _)
  rw [GrothendieckRing.mk_tensor, ← hX, ← hY, ← h3] at h1
  have h2 : i a * i b ∈ (AddSubmonoid.closure S).map (i : R →+ GrothendieckRing C) := by
    rw [AddMonoidHom.map_mclosure]
    exact h1
  obtain ⟨r, hr, hr1⟩ := h2
  have hr2 : r = a * b := i.injective (hr1.trans (map_mul i a b).symm)
  rw [← hr2]
  exact hr

/-- Property. When the category is a tensor category the identity of the ring is a member of
the distinguished set, as the unit object of a semisimple tensor category is simple: the based
ring is unital. -/
theorem one_mem (hT : IsTensor k C) (hs : IsSemisimple C)
    (h : i '' S = GrothendieckRing.simpleClasses C) : (1 : R) ∈ S := by
  have := hT
  have := hs
  have h3 := h
  have h1 : (1 : GrothendieckRing C) ∈ GrothendieckRing.simpleClasses C :=
    ⟨𝟙_ C, simple_unit_of_isSemisimple k, GrothendieckRing.mk_unit.symm⟩
  rw [← h3] at h1
  obtain ⟨r, hr, hr1⟩ := h1
  rwa [i.injective (hr1.trans (map_one i).symm)] at hr

/-- Property. Over an algebraically closed field the categorifications of a unital based ring
are fusion categories, and only those: the identity is a member of the distinguished
set exactly when the endomorphisms of the unit object are the scalars. -/
theorem isTensor_iff_one_mem [IsAlgClosed k] (h : IsCategorification k C S i) :
    IsTensor k C ↔ (1 : R) ∈ S := by
  refine ⟨fun hT => one_mem hT h.isSemisimple h.image_eq, fun h1 => ?_⟩
  obtain ⟨hm, hs, -, h3⟩ := h
  obtain ⟨X, hX, hX1⟩ : (1 : GrothendieckRing C) ∈ GrothendieckRing.simpleClasses C :=
    map_one i ▸ h3 ▸ Set.mem_image_of_mem i h1
  exact { hm with
    unit_end := bijective_algebraMap_end_unit_of_mk_eq k hX
      (GrothendieckRing.mk_unit.trans hX1) }

/-- Property. The definition of the source. Over an algebraically closed field, for a
distinguished set that contains the identity a categorification is a fusion category with an
isomorphism that maps the set onto the classes of the simple objects. -/
theorem iff_isFusion [IsAlgClosed k] (h1 : (1 : R) ∈ S) :
    IsCategorification k C S i ↔
      IsFusion k C ∧ i '' S = GrothendieckRing.simpleClasses C := by
  constructor
  · intro h
    exact ⟨{ h.isMultifusion with
      unit_end := ((isTensor_iff_one_mem h).2 h1).unit_end }, h.image_eq⟩
  · intro h
    exact ⟨h.1.toIsMultitensor, h.1.toIsSemisimple, h.1.toIsMultifusion, h.2⟩

/-- Property. The distinguished set of a categorification is finite: only based rings of finite
rank have categorifications. -/
theorem finite (h : IsCategorification k C S i) : S.Finite :=
  IsCategorification.finite h

/-- Link. A semisimple categorification is a categorification exactly when the distinguished
set is finite. -/
theorem iff_finite (h : IsSemisimpleCategorification k C S i) :
    IsCategorification k C S i ↔ S.Finite :=
  ⟨finite, h.isCategorification⟩

/-- Link. Over an algebraically closed field the semisimple categorifications of finite rank are
the categorifications of unital based rings, those whose identity is in the basis. -/
theorem isSemisimpleCategorification_and_finite_iff [IsAlgClosed k] :
    IsSemisimpleCategorification k C S i ∧ S.Finite ↔
      IsCategorification k C S i ∧ (1 : R) ∈ S :=
  ⟨fun ⟨h, hS⟩ => ⟨h.isCategorification hS, one_mem h.1 h.2.1 h.2.2⟩,
    fun ⟨h, h1⟩ => ⟨⟨(isTensor_iff_one_mem h).2 h1, h.isSemisimple, h.image_eq⟩, finite h⟩⟩

/-- Property. In a semisimple categorification the identity is a member of the distinguished
set: the based ring is unital. -/
theorem semisimple_one_mem (h : IsSemisimpleCategorification k C S i) : (1 : R) ∈ S :=
  one_mem h.1 h.2.1 h.2.2

/-- Non-example. The ring `ℤ` with the distinguished set `{2}` has no categorification: the
set does not span. -/
theorem not_int_two (i : ℤ ≃+* GrothendieckRing C) :
    ¬ IsCategorification k C ({2} : Set ℤ) i := by
  intro h
  have h1 : (1 : ℤ) ∈ Submodule.span ℤ ({2} : Set ℤ) :=
    span_eq_top h.isMultifusion.toIsMultitensor h.image_eq ▸ Submodule.mem_top
  obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.1 h1
  rw [smul_eq_mul] at hn
  omega

/-- Non-example. The ring `ℤ` with the distinguished set `{1, 2}` has no categorification:
the set spans but is not linearly independent. -/
theorem not_int_one_two (i : ℤ ≃+* GrothendieckRing C) :
    ¬ IsCategorification k C ({1, 2} : Set ℤ) i := by
  intro h
  have hli := linearIndependent h.isMultifusion.toIsMultitensor h.isSemisimple h.image_eq
  let a : ({1, 2} : Set ℤ) := ⟨1, Set.mem_insert _ _⟩
  let b : ({1, 2} : Set ℤ) := ⟨2, Set.mem_insert_of_mem _ rfl⟩
  have hab : a ≠ b := fun e => by
    have h0 : (1 : ℤ) = 2 := congrArg Subtype.val e
    omega
  have h1 : Finsupp.linearCombination ℤ (fun x : ({1, 2} : Set ℤ) => (x : ℤ))
      (Finsupp.single a 2) =
      Finsupp.linearCombination ℤ (fun x : ({1, 2} : Set ℤ) => (x : ℤ))
        (Finsupp.single b 1) := by
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    rfl
  have h3 := DFunLike.congr_fun (hli h1) a
  rw [Finsupp.single_eq_same, Finsupp.single_apply, if_neg hab.symm] at h3
  omega

/-- Non-example. The ring `ℤ` with the distinguished set `{-1}` has no categorification: the
set is a basis, but the identity is not a sum of its members. -/
theorem not_int_neg_one (i : ℤ ≃+* GrothendieckRing C) :
    ¬ IsCategorification k C ({-1} : Set ℤ) i := by
  intro h
  have h1 := one_mem_closure h.isMultifusion.toIsMultitensor h.image_eq
  have h2 : AddSubmonoid.closure ({-1} : Set ℤ) ≤ AddSubmonoid.comap (AddMonoidHom.id ℤ)
      { carrier := {n : ℤ | n ≤ 0}
        zero_mem' := le_refl (0 : ℤ)
        add_mem' := fun {a b} (ha : a ≤ 0) (hb : b ≤ 0) => (by
          change a + b ≤ 0
          omega) } := by
    rw [AddSubmonoid.closure_le]
    rintro _ rfl
    change (-1 : ℤ) ≤ 0
    omega
  have h3 : (1 : ℤ) ≤ 0 := h2 h1
  omega

/-- Non-example. The ring `ℤ` with the distinguished set `{2}` has no semisimple
categorification: the identity is not a member. -/
theorem semisimple_not_int_two (i : ℤ ≃+* GrothendieckRing C) :
    ¬ IsSemisimpleCategorification k C ({2} : Set ℤ) i := fun h => by
  have h1 : (1 : ℤ) = 2 := semisimple_one_mem h
  omega

/-- Property. A basis of the ring whose members go onto the simple classes of a multitensor
category makes it a `ℤ₊`-ring: the products of basis elements and the identity have
non-negative coordinates. -/
theorem isZPlusRing (hm : IsMultitensor k C) (h : i '' S = GrothendieckRing.simpleClasses C)
    {ι : Type*} (b : Basis ι ℤ R) (hb : Set.range b = S) : IsZPlusRing b := by
  have := hm
  have h3 := h
  refine IsZPlusRing.of_map_ringEquiv i b
    (GrothendieckRing.isZPlusRing_of_range_eq k C _ ?_)
  rw [← h3]
  subst hb
  rw [← Set.range_comp]
  rfl

/-- Property. The based ring of the source. Over an algebraically closed field, a basis of
the ring whose members go onto the simple classes of a semisimple multitensor category is the
basis of a based ring: both notions are stated for any set of elements of any ring, but they
only have instances for based rings. -/
theorem isBasedRing [IsAlgClosed k] (hm : IsMultitensor k C) (hs : IsSemisimple C)
    (h : i '' S = GrothendieckRing.simpleClasses C) {ι : Type*}
    (b : Basis ι ℤ R) (hb : Set.range b = S) : IsBasedRing b := by
  have := hm
  have := hs
  have h3 := h
  refine IsBasedRing.of_map_ringEquiv i b (GrothendieckRing.isBasedRing_of_range_eq k _ ?_)
  rw [← h3]
  subst hb
  rw [← Set.range_comp]
  rfl

/-- Property. Over an algebraically closed field, a basis of the ring whose set of members has
a categorification is finite and is the basis of a multifusion ring. -/
theorem isMultifusionRing [IsAlgClosed k] (h : IsCategorification k C S i)
    {ι : Type*} (b : Basis ι ℤ R) (hb : Set.range b = S) :
    Finite ι ∧ IsMultifusionRing b :=
  have : Finite ι := by
    have : Finite (Set.range b) := (hb ▸ finite h : (Set.range b).Finite).to_subtype
    exact Finite.of_injective (Set.rangeFactorization b)
      (Set.rangeFactorization_injective.2 b.injective)
  ⟨this, ⟨isBasedRing h.isMultifusion.toIsMultitensor h.isSemisimple h.image_eq b hb, this⟩⟩

/-- Property. The source's based ring, with nothing assumed of the pair `(R, S)`: a set with a
categorification is the basis of a multifusion ring, a based ring of finite rank. -/
theorem exists_isMultifusionRing [IsAlgClosed k] (h : IsCategorification k C S i) :
    ∃ b : Basis S ℤ R, (∀ x : S, b x = (x : R)) ∧ IsMultifusionRing b := by
  obtain ⟨b, hb⟩ := exists_basis h.isMultifusion.toIsMultitensor h.isSemisimple h.image_eq
  refine ⟨b, hb, (isMultifusionRing h b ?_).2⟩
  rw [funext hb, Subtype.range_coe]

end Consequences

section Link

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {R : BundledBasedRing.{x}} {i : R.carrier ≃+* GrothendieckRing C}

/-- Link with the categorifications by multifusion categories as data: the same category with
the same isomorphism. -/
def toCategorification (h : IsCategorification k C (Set.range R.basis) i) :
    Categorification.{w, x, v, u} k R where
  carrier := C
  isMultifusion := h.isMultifusion
  iso := i
  map_basis := h.image_eq

/-- Link with the categorifications as data. Each of them, whether its based ring is unital or
not, is a categorification in the present sense. -/
theorem of_categorification (𝒞 : Categorification.{w, x, v, u} k R) :
    IsCategorification k 𝒞.carrier (Set.range R.basis) 𝒞.iso :=
  ⟨𝒞.isMultifusion.toIsMultitensor, 𝒞.isMultifusion.toIsSemisimple, 𝒞.isMultifusion,
    𝒞.map_basis⟩

end Link

section Vec

variable (k : Type u) [Field k]

/-- Example. Finite-dimensional vector spaces over a field `k` are a categorification over
`k` of the ring `ℤ` with basis `{1}`; the isomorphism is inverse to the dimension. -/
theorem vec :
    IsCategorification k (FGModuleCat.{u} k) ({1} : Set ℤ)
      (GrothendieckRing.intEquivFGModuleCat k) :=
  ⟨fgModuleCat_isMultifusion.toIsMultitensor, fgModuleCat_isSemisimple, fgModuleCat_isMultifusion,
    GrothendieckRing.intEquivFGModuleCat_image k⟩

/-- Example. They are a semisimple categorification of it as well. -/
theorem semisimple_vec :
    IsSemisimpleCategorification k (FGModuleCat.{u} k) ({1} : Set ℤ)
      (GrothendieckRing.intEquivFGModuleCat k) :=
  ⟨fgModuleCat_isTensor, fgModuleCat_isSemisimple, GrothendieckRing.intEquivFGModuleCat_image k⟩

/-- For vector spaces the only set that goes onto the simple classes is `{1}`. -/
theorem image_fgModuleCat_iff (S : Set ℤ) (i : ℤ ≃+* GrothendieckRing (FGModuleCat.{u} k)) :
    i '' S = GrothendieckRing.simpleClasses (FGModuleCat.{u} k) ↔ S = {1} := by
  rw [GrothendieckRing.simpleClasses_fgModuleCat, ← map_one i, ← Set.image_singleton,
    i.injective.image_injective.eq_iff]

/-- Value. For finite-dimensional vector spaces the only distinguished set of integers with
which they form a categorification is `{1}`, whatever the isomorphism. -/
theorem vec_iff (S : Set ℤ) (i : ℤ ≃+* GrothendieckRing (FGModuleCat.{u} k)) :
    IsCategorification k (FGModuleCat.{u} k) S i ↔ S = {1} :=
  ⟨fun h => (image_fgModuleCat_iff k S i).1 h.image_eq,
    fun h => ⟨fgModuleCat_isMultifusion.toIsMultitensor, fgModuleCat_isSemisimple,
      fgModuleCat_isMultifusion, (image_fgModuleCat_iff k S i).2 h⟩⟩

/-- Value. For vector spaces `{1}` is the only distinguished set of a semisimple
categorification too. -/
theorem semisimple_vec_iff (S : Set ℤ) (i : ℤ ≃+* GrothendieckRing (FGModuleCat.{u} k)) :
    IsSemisimpleCategorification k (FGModuleCat.{u} k) S i ↔ S = {1} :=
  ⟨fun h => image_fgModuleCat_iff k S i |>.1 h.2.2,
    fun h => ⟨fgModuleCat_isTensor, fgModuleCat_isSemisimple,
      (image_fgModuleCat_iff k S i).2 h⟩⟩

end Vec

section Pair

variable (k : Type u) [Field k]

/-- Example with a decomposable unit object. The pairs of finite-dimensional vector spaces over
a field `k`, the direct sum of two copies of the category of vector spaces, are a multifusion
category and a categorification of their Grothendieck ring with the classes of the two simple
objects `(k, 0)` and `(0, k)` as its basis. They are not a tensor category, as the unit object
`(k, k)` is the sum of the two, and so no semisimple categorification. -/
theorem pairVec :
    IsMultifusion k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) ∧
      ¬ IsTensor k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) ∧
      IsCategorification k (Discrete WalkingPair ⥤ FGModuleCat.{u} k)
        (GrothendieckRing.simpleClasses (Discrete WalkingPair ⥤ FGModuleCat.{u} k))
        (RingEquiv.refl _) ∧
      ¬ IsSemisimpleCategorification k (Discrete WalkingPair ⥤ FGModuleCat.{u} k)
        (GrothendieckRing.simpleClasses (Discrete WalkingPair ⥤ FGModuleCat.{u} k))
        (RingEquiv.refl _) :=
  ⟨pairFGModuleCat_isMultifusion k, pairFGModuleCat_not_isTensor k,
    ⟨(pairFGModuleCat_isMultifusion k).toIsMultitensor,
      (pairFGModuleCat_isMultifusion k).toIsSemisimple, pairFGModuleCat_isMultifusion k,
      Set.image_id _⟩,
    fun h => pairFGModuleCat_not_isTensor k h.1⟩

end Pair

section VecG

variable (k : Type u) [Field k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- Example. For a group `G`, finite or infinite, and a 3-cocycle `ω` with values in `kˣ`,
the category `Vec_G^ω` of finite-dimensional `G`-graded vector spaces with associativity
twisted by `ω` is a semisimple categorification over `k` of the group ring of `G` over `ℤ` with
the group elements as its basis; the isomorphism sends `g` to the class of the one-dimensional
object of degree `g`. -/
theorem vecG_exists :
    ∃ i : MonoidAlgebra ℤ G ≃+* GrothendieckRing (VecG k ω),
      (∀ g : G, i (MonoidAlgebra.of ℤ G g) = GrothendieckRing.mk (VecG.single k ω g)) ∧
        IsSemisimpleCategorification k (VecG k ω) (Set.range (MonoidAlgebra.of ℤ G)) i := by
  obtain ⟨e, he, himage⟩ := VecG.exists_ringEquiv_grothendieckRing k ω
  exact ⟨e, he, VecG.isTensor (k := k) (ω := ω), VecG.isSemisimple k ω, himage⟩

/-- Example. For a finite group the graded vector spaces are a categorification. -/
theorem vecG_finite [Finite G] :
    ∃ i : MonoidAlgebra ℤ G ≃+* GrothendieckRing (VecG k ω),
      IsCategorification k (VecG k ω) (Set.range (MonoidAlgebra.of ℤ G)) i := by
  obtain ⟨i, -, hi⟩ := vecG_exists k ω
  exact ⟨i, hi.isCategorification (Set.finite_range _)⟩

/-- Example and non-example of infinite rank. For an infinite group `G` the category `Vec_G^ω`
is a semisimple categorification of the group ring of `G` and no categorification of it: the
one-dimensional objects of different degrees are simple and pairwise not isomorphic. -/
theorem vecG_infinite [Infinite G] :
    (∃ i : MonoidAlgebra ℤ G ≃+* GrothendieckRing (VecG k ω),
        IsSemisimpleCategorification k (VecG k ω) (Set.range (MonoidAlgebra.of ℤ G)) i) ∧
      ∀ i : MonoidAlgebra ℤ G ≃+* GrothendieckRing (VecG k ω),
        ¬ IsCategorification k (VecG k ω) (Set.range (MonoidAlgebra.of ℤ G)) i := by
  obtain ⟨i, -, hi⟩ := vecG_exists k ω
  exact ⟨⟨i, hi⟩, fun j h => (finite h).not_infinite
    (Set.infinite_range_of_injective (MonoidAlgebra.of_injective (R := ℤ) (M := G)))⟩

end VecG

section RepSL

open QuantumGroup AlgebraicGroup HeckeAlgebraB

/-- Example of the source. For `q` not a root of unity the finite-dimensional comodules over
`O_q(SL_n)` are a semisimple categorification of the
representation ring of `SL_n` with the classes of
the irreducible representations as its basis. -/
theorem fdComod_oqSL (n : ℕ) [NeZero n] (q : ℂˣ) (hq : ¬ IsOfFinOrder q) :
    ∃ i : SLn.RepresentationRing n ≃+* GrothendieckRing (FDComod ℂ (OqSL ℂ q n).1),
      IsSemisimpleCategorification ℂ (FDComod ℂ (OqSL ℂ q n).1)
        (SLn.irreducibleClasses n) i := by
  have hadm := ContentRep.admissible_sq_of_not_isOfFinOrder q hq
  obtain ⟨i, hi⟩ := OqSL.exists_ringEquiv_grothendieckRing n q hadm
  exact ⟨i, OqSL.isTensor q n, OqSL.isSemisimple_fdComod q n hadm, hi⟩

/-- The based ring of the source. The classes of the irreducible representations of `SL_n` form
the basis of a based ring that contains the identity. -/
theorem irreducibleClasses_isBasedRing (n : ℕ) [NeZero n] :
    ∃ b : Basis (SLn.irreducibleClasses n) ℤ (SLn.RepresentationRing n),
      (∀ x, b x = (x : SLn.RepresentationRing n)) ∧ IsBasedRing b ∧
        (1 : SLn.RepresentationRing n) ∈ SLn.irreducibleClasses n := by
  obtain ⟨q, hq⟩ : ∃ q : ℂˣ, ¬ IsOfFinOrder q := by
    refine ⟨Units.mk0 2 two_ne_zero, fun h => ?_⟩
    obtain ⟨m, hm, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have h1 : ((2 : ℕ) : ℂ) ^ m = 1 := by
      simpa using congrArg Units.val hp
    have h2 : 2 ^ m = 1 := by exact_mod_cast h1
    exact absurd h2 (by simpa using (one_lt_pow₀ (one_lt_two (α := ℕ)) hm.ne').ne')
  obtain ⟨i, hi⟩ := fdComod_oqSL n q hq
  obtain ⟨b, hb⟩ := exists_basis hi.1.toIsMultitensor hi.2.1 hi.2.2
  refine ⟨b, hb, isBasedRing hi.1.toIsMultitensor hi.2.1 hi.2.2 b ?_, semisimple_one_mem hi⟩
  rw [funext hb, Subtype.range_coe]

end RepSL

section CharTwo

variable (k : Type u) [Field k] [CharP k 2]

/-- Non-example. Over a field of characteristic two the finite-dimensional representations
of the group of order two are a tensor category, and their Grothendieck ring is `ℤ` with the
class of the trivial representation, the only simple one, as its basis. They are not a
categorification of the ring `ℤ` with basis `{1}` in either sense, whatever the isomorphism: the regular
representation is not a direct sum of simple representations. -/
theorem fdRep_cyclicTwo_not_categorification :
    IsTensor k (FDRep k (Multiplicative (ZMod 2))) ∧
      (∃ i : ℤ ≃+* GrothendieckRing (FDRep k (Multiplicative (ZMod 2))),
        i '' {1} = GrothendieckRing.simpleClasses (FDRep k (Multiplicative (ZMod 2)))) ∧
      ∀ i : ℤ ≃+* GrothendieckRing (FDRep k (Multiplicative (ZMod 2))),
        ¬ IsCategorification k (FDRep k (Multiplicative (ZMod 2))) ({1} : Set ℤ) i ∧
          ¬ IsSemisimpleCategorification k (FDRep k (Multiplicative (ZMod 2))) ({1} : Set ℤ) i := by
  have hT : IsTensor k (FDRep k (Multiplicative (ZMod 2))) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun _ _ => inferInstance
      hasFiniteLength :=
        fdRep_induction_simple_extension k (Multiplicative (ZMod 2))
          HasFiniteLength.zero HasFiniteLength.step
      rigid := fdRep_nonempty_rigidCategory k (Multiplicative (ZMod 2))
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance
      unit_end := fdRep_unit_end_bijective k (Multiplicative (ZMod 2)) }
  have hsc : GrothendieckRing.simpleClasses (FDRep k (Multiplicative (ZMod 2))) = {1} := by
    ext x
    constructor
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨e⟩ := fdRep_cyclicTwo_simple_iso_unit X
      rw [Set.mem_singleton_iff, GrothendieckRing.mk_eq_of_iso e, GrothendieckRing.mk_unit]
    · rintro rfl
      exact ⟨𝟙_ _, fdRep_simple_unit k _, GrothendieckRing.mk_unit.symm⟩
  refine ⟨hT, ?_, fun i => ⟨fun h =>
    swapPlane_not_exists_bicone_simple k
      (h.isSemisimple.isSemisimpleObject (swapPlane k)).exists_bicone, fun h =>
    swapPlane_not_exists_bicone_simple k
      (h.2.1.isSemisimpleObject (swapPlane k)).exists_bicone⟩⟩
  have := hT.toIsMultitensor
  obtain ⟨b, hb, -⟩ := GrothendieckRing.Sanity.multitensor_exists_basis_simpleClasses k
    (C := FDRep k (Multiplicative (ZMod 2)))
  have h1 : (1 : GrothendieckRing (FDRep k (Multiplicative (ZMod 2)))) ∈
      GrothendieckRing.simpleClasses (FDRep k (Multiplicative (ZMod 2))) := by
    rw [hsc]
    exact rfl
  have hinj : Function.Injective
      (Int.castRingHom (GrothendieckRing (FDRep k (Multiplicative (ZMod 2))))) := by
    rw [injective_iff_map_eq_zero]
    intro n hn
    have h2 : n • b ⟨1, h1⟩ = 0 := by
      rw [hb, zsmul_one]
      exact hn
    have h3 : b.repr (n • b ⟨1, h1⟩) ⟨1, h1⟩ = b.repr 0 ⟨1, h1⟩ := by rw [h2]
    rw [map_zsmul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
      mul_one, map_zero, Finsupp.zero_apply] at h3
    exact h3
  have hsurj : Function.Surjective
      (Int.castRingHom (GrothendieckRing (FDRep k (Multiplicative (ZMod 2))))) := by
    intro y
    have hy : y ∈ Submodule.span ℤ
        ({1} : Set (GrothendieckRing (FDRep k (Multiplicative (ZMod 2))))) := by
      rw [← hsc, ← Subtype.range_coe (s := GrothendieckRing.simpleClasses _),
        ← show (b : _ → GrothendieckRing (FDRep k (Multiplicative (ZMod 2)))) = Subtype.val
          from funext hb, b.span_eq]
      exact Submodule.mem_top
    obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨n, by rw [zsmul_one]; rfl⟩
  refine ⟨RingEquiv.ofBijective _ ⟨hinj, hsurj⟩, ?_⟩
  rw [Set.image_singleton, hsc, map_one]

end CharTwo

end Sanity

end IsCategorification

end TensorCat
