/-
Tests for Grothendieck equivalence.
-/
import Canon.TensorCat.GrothendieckEquivalence
import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Canon.Lemmas.TensorCat.GrothendieckEquivalence
import Canon.Lemmas.TensorCat.RepParity
import Canon.Lemmas.TensorCat.EquivariantTrivial
import Canon.Lemmas.Grothendieck.PerronValues
import Canon.Lemmas.Grothendieck.ModuleCatSwindle
import Canon.Lemmas.Grothendieck.PrincipalIdealDomain
import Canon.Lemmas.Grothendieck.SimpleClasses
import Canon.Lemmas.Grothendieck.SimpleClassBasis
import Canon.Lemmas.Grothendieck.FusionRuleValues
import Canon.Lemmas.FSymbol.GrothendieckRing

/-!
# Tests for `TensorCat.IsGrothendieckEquivalent`

Grothendieck equivalence is an equivalence relation that is implied by tensor equivalence; two
concrete pairs of tensor equivalent categories give examples.  It is strictly weaker: the
rational and the real finite-dimensional vector spaces are Grothendieck equivalent, but they are
not equivalent as categories.  On fusion categories over an algebraically closed field it is
the source's notion: Grothendieck equivalent fusion categories have the same fusion rules, up to
a bijection of the classes of simple objects that matches the classes of the unit objects.

Grothendieck equivalent categories have the same number of classes of simple objects, their
classes of simple objects have the same largest eigenvalues, and commutativity of the
Grothendieck ring passes from one to the other.  The real representations of the group of
fourth roots of unity, which have a simple object of dimension two, are not Grothendieck
equivalent to real vector spaces.  The rational representations of the group with two elements
are not Grothendieck equivalent to rational vector spaces, although the dimension is a ring
homomorphism that carries the classes of simple objects onto the classes of simple objects.  A
Fibonacci category is not Grothendieck equivalent to the representations of the group with two
elements, although both have two classes of simple objects: the fusion rules differ.  An
isomorphism of the Grothendieck rings alone is not enough either: finitely generated abelian
groups and rational vector spaces both have the integers as Grothendieck ring and one class of a
simple object each, but the class is `0` for the first and `1` for the second, and they are not
Grothendieck equivalent.  Finally, two categories whose Grothendieck rings are both zero are not
Grothendieck equivalent when only one of them has a simple object.
-/

namespace TensorCat

section Tests

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w w' v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [HasZeroMorphisms E] [MonoidalCategory E]

/-- The definition spelled out: a ring isomorphism of Grothendieck rings that carries the
classes of simple objects onto the classes of simple objects. -/
theorem isGrothendieckEquivalent_iff :
    IsGrothendieckEquivalent C D ↔
      ∃ e : GrothendieckRing C ≃+* GrothendieckRing D,
        ∀ y, y ∈ GrothendieckRing.simpleClasses D ↔
          ∃ x ∈ GrothendieckRing.simpleClasses C, e x = y := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, fun y => by rw [← he]; rfl⟩
  · rintro ⟨e, he⟩
    exact ⟨e, Set.ext fun y => (he y).symm⟩

/-- Reflexivity. -/
theorem isGrothendieckEquivalent_refl (C : Type u₁) [Category.{v₁} C] [HasZeroMorphisms C]
    [MonoidalCategory C] : IsGrothendieckEquivalent C C :=
  GrothendieckRing.exists_ringEquiv_refl C

/-- Symmetry. -/
theorem isGrothendieckEquivalent_symm (h : IsGrothendieckEquivalent C D) :
    IsGrothendieckEquivalent D C :=
  GrothendieckRing.exists_ringEquiv_symm h

/-- Transitivity. -/
theorem isGrothendieckEquivalent_trans (h₁ : IsGrothendieckEquivalent C D)
    (h₂ : IsGrothendieckEquivalent D E) : IsGrothendieckEquivalent C E :=
  GrothendieckRing.exists_ringEquiv_trans h₁ h₂

/-- A monoidal equivalence of categories that preserves zero morphisms gives a Grothendieck
equivalence. -/
theorem isGrothendieckEquivalent_of_monoidal_equivalence (F : C ⥤ D) [F.Monoidal]
    [F.PreservesZeroMorphisms] [F.IsEquivalence] : IsGrothendieckEquivalent C D :=
  GrothendieckRing.exists_ringEquiv_of_isEquivalence F

/-- Tensor equivalent linear monoidal categories are Grothendieck equivalent. -/
theorem isGrothendieckEquivalent_of_isTensorEquivalent {k : Type w} [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (h : IsTensorEquivalent k C D) : IsGrothendieckEquivalent C D :=
  h.exists_ringEquiv

/-- Example: finite-dimensional vector spaces are Grothendieck equivalent to the even
representations of the group with two elements. -/
theorem isGrothendieckEquivalent_vec_even (k : Type w) [Field k] :
    IsGrothendieckEquivalent (FGModuleCat.{w} k) (RepParity.parity k 1).FullSubcategory :=
  (RepParity.isTensorEquivalent_vec_even k).exists_ringEquiv

/-- Example: the equivariantization of vector spaces for the trivial action of a group is
Grothendieck equivalent to the category of finite-dimensional representations of the group. -/
theorem isGrothendieckEquivalent_equivariant_trivial_fdRep (k G : Type w) [Field k] [Group G] :
    IsGrothendieckEquivalent (Equivariant (GroupAction.trivial G (FGModuleCat k))) (FDRep k G) :=
  (isTensorEquivalent_equivariant_trivial_fdRep k G).exists_ringEquiv

/-- Example: finite-dimensional vector spaces over any two fields are Grothendieck equivalent.
Both Grothendieck rings are the integers, and in both the class of the ground field is the only
class of a simple object. -/
theorem isGrothendieckEquivalent_vec_vec (k : Type w) [Field k] (k' : Type w') [Field k'] :
    IsGrothendieckEquivalent (FGModuleCat.{w} k) (FGModuleCat.{w'} k') := by
  refine ⟨(GrothendieckRing.intEquivFGModuleCat k).symm.trans
    (GrothendieckRing.intEquivFGModuleCat k'), ?_⟩
  rw [← GrothendieckRing.intEquivFGModuleCat_image k,
    ← GrothendieckRing.intEquivFGModuleCat_image k', Set.image_image]
  simp

/-- The categories of finite-dimensional rational and real vector spaces are not equivalent,
even as plain categories: the rational line has countably many endomorphisms and more than one,
while a real vector space has one endomorphism or uncountably many. -/
theorem isEmpty_equivalence_vec_rat_real :
    IsEmpty (FGModuleCat.{0} ℚ ≌ FGModuleCat.{0} ℝ) := by
  refine ⟨fun e => ?_⟩
  let X : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
  let Y : FGModuleCat.{0} ℝ := e.functor.obj X
  have hequiv : (X ⟶ X) ≃ (Y ⟶ Y) := e.fullyFaithfulFunctor.homEquiv
  let φ : (X ⟶ X) → ℚ := fun f => f.hom.hom (1 : ℚ)
  have hφ : Function.Injective φ := by
    intro f g hfg
    apply FGModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact hfg
  have hcount : Countable (X ⟶ X) := hφ.countable
  have hne : (0 : X ⟶ X) ≠ 𝟙 X := by
    intro h
    have h1 : φ 0 = φ (𝟙 X) := congrArg φ h
    simp [φ] at h1
  by_cases hY : 𝟙 Y = 0
  · have hsub : Subsingleton (Y ⟶ Y) :=
      ⟨fun f g => by
        rw [← Category.comp_id f, ← Category.comp_id g, hY, comp_zero, comp_zero]⟩
    have := hequiv.subsingleton
    exact hne (Subsingleton.elim _ _)
  · have hinj : Function.Injective (fun r : ℝ => r • 𝟙 Y) := by
      intro r s hrs
      have h0 : (r - s) • 𝟙 Y = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.2 hrs
      rcases smul_eq_zero.1 h0 with h | h
      · exact sub_eq_zero.1 h
      · exact (hY h).elim
    have : Countable (Y ⟶ Y) := hequiv.symm.injective.countable
    have hR : Countable ℝ := hinj.countable
    exact not_countable (α := ℝ) hR

/-- Example of the notion being strictly weaker than equivalence: the rational and the real
finite-dimensional vector spaces are Grothendieck equivalent, and there is no equivalence of
categories between them. -/
theorem isGrothendieckEquivalent_vec_rat_real_and_isEmpty_equivalence :
    IsGrothendieckEquivalent (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℝ) ∧
      IsEmpty (FGModuleCat.{0} ℚ ≌ FGModuleCat.{0} ℝ) :=
  ⟨isGrothendieckEquivalent_vec_vec ℚ ℝ, isEmpty_equivalence_vec_rat_real⟩

/-- The source's notion on fusion categories: Grothendieck equivalent fusion categories over an
algebraically closed field have the same fusion rules.  There is a bijection between the
isomorphism classes of their simple objects that carries the class of the unit object to the
class of the unit object and preserves all the fusion multiplicities. -/
theorem exists_equiv_fusionCoeff_eq_of_isGrothendieckEquivalent (k : Type w) [Field k]
    [IsAlgClosed k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C] [Fintype (SimpleClass C)]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [IsFusion k D] [Fintype (SimpleClass D)]
    (h : IsGrothendieckEquivalent C D) :
    ∃ σ : SimpleClass C ≃ SimpleClass D,
      σ (SimpleClass.unit k C) = SimpleClass.unit k D ∧
      ∀ a b c : SimpleClass C,
        fusionCoeff k (σ a).out (σ b).out (σ c).out = fusionCoeff k a.out b.out c.out := by
  classical
  obtain ⟨e, he⟩ := h
  obtain ⟨bC, hbC⟩ := GrothendieckRing.exists_basis_simpleClass k (C := C)
  obtain ⟨bD, hbD⟩ := GrothendieckRing.exists_basis_simpleClass k (C := D)
  have hmem : ∀ a : SimpleClass C, ∃ d : SimpleClass D,
      (GrothendieckRing.mk d.out : GrothendieckRing D) = e (GrothendieckRing.mk a.out) := by
    intro a
    have h1 : e (GrothendieckRing.mk a.out) ∈ GrothendieckRing.simpleClasses D := by
      rw [← he]
      exact ⟨_, ⟨a.out, inferInstance, rfl⟩, rfl⟩
    rw [← GrothendieckRing.range_mk_out_eq_simpleClasses] at h1
    exact h1
  choose f hf using hmem
  have hinj : Function.Injective f := by
    intro a a' haa
    have h1 : e (GrothendieckRing.mk a.out) = e (GrothendieckRing.mk a'.out) := by
      rw [← hf, ← hf, haa]
    have h2 := e.injective h1
    rw [← hbC, ← hbC] at h2
    exact bC.injective h2
  have hsurj : Function.Surjective f := by
    intro d
    have h1 : (GrothendieckRing.mk d.out : GrothendieckRing D) ∈
        GrothendieckRing.simpleClasses D := ⟨d.out, inferInstance, rfl⟩
    rw [← he] at h1
    obtain ⟨x, hx, hxd⟩ := h1
    rw [← GrothendieckRing.range_mk_out_eq_simpleClasses] at hx
    obtain ⟨a, rfl⟩ := hx
    refine ⟨a, ?_⟩
    have h2 : (GrothendieckRing.mk (f a).out : GrothendieckRing D) =
        GrothendieckRing.mk d.out := by
      rw [hf]
      exact hxd
    rw [← hbD, ← hbD] at h2
    exact bD.injective h2
  let σ : SimpleClass C ≃ SimpleClass D := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hσ : ∀ a, (GrothendieckRing.mk (σ a).out : GrothendieckRing D) =
      e (GrothendieckRing.mk a.out) := hf
  have hunitC : (GrothendieckRing.mk (SimpleClass.unit k C).out : GrothendieckRing C) = 1 := by
    have : Simple (𝟙_ C) := IsFusion.simple_unit k C
    obtain ⟨i⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
    exact (GrothendieckRing.mk_eq_of_iso i).trans GrothendieckRing.mk_unit
  have hunitD : (GrothendieckRing.mk (SimpleClass.unit k D).out : GrothendieckRing D) = 1 := by
    have : Simple (𝟙_ D) := IsFusion.simple_unit k D
    obtain ⟨i⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ D)
    exact (GrothendieckRing.mk_eq_of_iso i).trans GrothendieckRing.mk_unit
  refine ⟨σ, ?_, fun a b c => ?_⟩
  · have h2 : (GrothendieckRing.mk (σ (SimpleClass.unit k C)).out : GrothendieckRing D) =
        GrothendieckRing.mk (SimpleClass.unit k D).out := by
      rw [hσ, hunitC, hunitD, map_one]
    rw [← hbD, ← hbD] at h2
    exact bD.injective h2
  · have h1 := congrArg e (GrothendieckRing.mk_out_mul_mk_out k a b)
    rw [map_mul, ← hσ, ← hσ, GrothendieckRing.mk_out_mul_mk_out k (σ a) (σ b),
      map_sum] at h1
    have h2 : ∑ d : SimpleClass D,
        ((fusionCoeff k (σ a).out (σ b).out d.out : ℤ) -
          (fusionCoeff k a.out b.out (σ.symm d).out : ℤ)) • bD d = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hbD]
      rw [h1, sub_eq_zero]
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_zsmul, ← hσ, Equiv.symm_apply_apply]
    have h3 := Fintype.linearIndependent_iff.1 bD.linearIndependent _ h2 (σ c)
    rw [Equiv.symm_apply_apply, sub_eq_zero] at h3
    exact_mod_cast h3

/-- Grothendieck equivalent categories have the same number of classes of simple objects. -/
theorem ncard_simpleClasses_eq_of_isGrothendieckEquivalent (h : IsGrothendieckEquivalent C D) :
    (GrothendieckRing.simpleClasses C).ncard = (GrothendieckRing.simpleClasses D).ncard :=
  GrothendieckRing.ncard_simpleClasses_eq_of_exists_ringEquiv h

/-- The class of each simple object has the same largest eigenvalue as the class of a simple
object of any Grothendieck equivalent category. -/
theorem exists_simple_perronEigenvalue_eq_of_isGrothendieckEquivalent
    (h : IsGrothendieckEquivalent C D) (X : C) (hX : Simple X) :
    ∃ Y : D, Simple Y ∧ ZPlusRingB.perronEigenvalue (GrothendieckRing.mk Y) =
      ZPlusRingB.perronEigenvalue (GrothendieckRing.mk X) :=
  GrothendieckRing.exists_simple_perronEigenvalue_eq h X hX

/-- Commutativity of the Grothendieck ring is invariant under Grothendieck equivalence. -/
theorem mul_comm_of_isGrothendieckEquivalent (h : IsGrothendieckEquivalent C D)
    (hC : ∀ x y : GrothendieckRing C, x * y = y * x) (x y : GrothendieckRing D) :
    x * y = y * x :=
  GrothendieckRing.mul_comm_of_exists_ringEquiv h hC x y

/-- Non-example: the real representations of the group of fourth roots of unity are not
Grothendieck equivalent to real vector spaces, because the two-dimensional simple
representation has largest eigenvalue `2` and a simple vector space has largest eigenvalue
`1`. -/
theorem not_isGrothendieckEquivalent_fdRep_muFour_vec :
    ¬ IsGrothendieckEquivalent (FDRep ℝ Witnesses.MuFour) (FGModuleCat.{0} ℝ) := by
  intro h
  obtain ⟨Y, hY, hYe⟩ :=
    GrothendieckRing.exists_simple_perronEigenvalue_eq h Witnesses.complexLine
      Witnesses.simple_complexLine
  rw [Witnesses.perronEigenvalue_mk_complexLine, GrothendieckRing.perronEigenvalue_mk_fgModuleCat,
    fgModuleCat_finrank_eq_one_of_simple] at hYe
  norm_num at hYe

/-- Non-example between fusion categories of different rank: the rational representations of
the group with two elements are not Grothendieck equivalent to rational vector spaces.  The
trivial and the sign representation are simple and not isomorphic, and an isomorphism of the
Grothendieck rings that matches the classes of simple objects would send both of their classes
to the only class of a simple vector space. -/
theorem not_isGrothendieckEquivalent_fdRep_intUnits_vec :
    ¬ IsGrothendieckEquivalent (FDRep ℚ ℤˣ) (FGModuleCat.{0} ℚ) := by
  rintro ⟨e, he⟩
  have h2 : (2 : ℚ) ≠ 0 := two_ne_zero
  have hmem : ∀ u : ℤˣ,
      e (GrothendieckRing.mk (RepParity.scalarRep ℚ (RepParity.charOf ℚ u) ℚ)) = 1 := by
    intro u
    have h1 : e (GrothendieckRing.mk (RepParity.scalarRep ℚ (RepParity.charOf ℚ u) ℚ)) ∈
        GrothendieckRing.simpleClasses (FGModuleCat.{0} ℚ) := by
      rw [← he]
      exact ⟨_, ⟨_, RepParity.simple_scalarRep_self ℚ u, rfl⟩, rfl⟩
    rwa [GrothendieckRing.simpleClasses_fgModuleCat, Set.mem_singleton_iff] at h1
  have h3 := e.injective ((hmem 1).trans (hmem (-1)).symm)
  have : NeZero (Nat.card ℤˣ : ℚ) := ⟨by simp⟩
  have hF : IsFusion ℚ (FDRep ℚ ℤˣ) := fdRep_isFusion ℚ ℤˣ
  have hs1 := RepParity.simple_scalarRep_self ℚ 1
  have hs2 := RepParity.simple_scalarRep_self ℚ (-1)
  obtain ⟨i⟩ := GrothendieckRing.nonempty_iso_of_mk_eq_of_simple (k := ℚ) h3
  exact absurd (RepParity.eq_of_nonempty_iso_scalarRep h2 ⟨i⟩) (by decide)

/-- Non-example between fusion categories of the same rank: over a field in which `2 ≠ 0`, a
Fibonacci category is not Grothendieck equivalent to the representations of the group with two
elements.  Both have two classes of simple objects, but the fusion rules differ: the Fibonacci
object `τ` with `τ ⊗ τ ≅ 𝟙 ⊕ τ` has largest eigenvalue the golden ratio, and the largest
eigenvalue of a representation is its dimension. -/
theorem not_isGrothendieckEquivalent_fib_fdRep_intUnits {k : Type} [Field k] (h2 : (2 : k) ≠ 0)
    (d : FSymbol.Fibonacci.Datum k) :
    ¬ IsGrothendieckEquivalent (FSymbol.Fibonacci.Fib d) (FDRep k ℤˣ) := by
  intro h
  have : NeZero (Nat.card ℤˣ : k) := ⟨by simpa using h2⟩
  have hs : Simple (FSymbol.Fibonacci.Fib.obj d 1) :=
    (FSymbol.Fibonacci.Fib.realization d).simple
      (FSymbol.Fibonacci.Fib.realization_generates d) 1
  obtain ⟨Y, hY, hYe⟩ :=
    GrothendieckRing.exists_simple_perronEigenvalue_eq h (FSymbol.Fibonacci.Fib.obj d 1) hs
  rw [GrothendieckRing.perronEigenvalue_mk_fdRep, GrothendieckRing.perronEigenvalue_mk_fib_one]
    at hYe
  exact Real.goldenRatio_irrational.ne_nat _ hYe.symm

/-- Non-example with isomorphic Grothendieck rings: finitely generated abelian groups against
finite-dimensional rational vector spaces.  Both Grothendieck rings are the ring of integers, by
the rank and by the dimension, and each has exactly one class of a simple object.  That class is
`0` for abelian groups, since a group of prime order is the quotient of the integers by a
subgroup isomorphic to the integers, and it is `1` for vector spaces.  A ring isomorphism fixes
`0`, so none matches the classes of simple objects. -/
theorem nonempty_ringEquiv_and_not_isGrothendieckEquivalent_fgModuleCat_int_rat :
    Nonempty (GrothendieckRing (FGModuleCat.{0} ℤ) ≃+* GrothendieckRing (FGModuleCat.{0} ℚ)) ∧
      GrothendieckRing.simpleClasses (FGModuleCat.{0} ℤ) = {0} ∧
      GrothendieckRing.simpleClasses (FGModuleCat.{0} ℚ) = {1} ∧
      ¬ IsGrothendieckEquivalent (FGModuleCat.{0} ℤ) (FGModuleCat.{0} ℚ) := by
  refine ⟨GrothendieckRing.nonempty_ringEquiv_fgModuleCat_int_rat,
    GrothendieckRing.simpleClasses_fgModuleCat_int, GrothendieckRing.simpleClasses_fgModuleCat ℚ,
    ?_⟩
  rintro ⟨e, he⟩
  rw [GrothendieckRing.simpleClasses_fgModuleCat_int, GrothendieckRing.simpleClasses_fgModuleCat,
    Set.image_singleton, map_zero, Set.singleton_eq_singleton_iff] at he
  have h := congrArg (GrothendieckRing.intEquivFGModuleCat ℚ).symm he
  rw [map_zero, map_one] at h
  exact zero_ne_one h

/-- Non-example: the rational vector spaces of all dimensions against the modules over the
zero ring.  Both Grothendieck rings are the zero ring, but the first category has a simple
object and the second has none, so no isomorphism matches the classes of simple objects. -/
theorem not_isGrothendieckEquivalent_moduleCat_rat_punit :
    ¬ IsGrothendieckEquivalent (ModuleCat.{0} ℚ) (ModuleCat.{0} PUnit.{1}) := by
  rintro ⟨e, he⟩
  have hmem : e (GrothendieckRing.mk (ModuleCat.of ℚ ℚ)) ∈
      GrothendieckRing.simpleClasses (ModuleCat.{0} PUnit.{1}) := by
    rw [← he]
    exact ⟨_, GrothendieckRing.mk_mem_simpleClasses_moduleCat_self ℚ, rfl⟩
  rw [GrothendieckRing.simpleClasses_moduleCat_punit] at hmem
  exact hmem

/-- Non-example: the same two categories in the other order. -/
theorem not_isGrothendieckEquivalent_moduleCat_punit_rat :
    ¬ IsGrothendieckEquivalent (ModuleCat.{0} PUnit.{1}) (ModuleCat.{0} ℚ) := by
  rintro ⟨e, he⟩
  have hmem := GrothendieckRing.mk_mem_simpleClasses_moduleCat_self ℚ
  rw [← he, GrothendieckRing.simpleClasses_moduleCat_punit, Set.image_empty] at hmem
  exact hmem

section Representatives

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [MonoidalCategory D]

variable (C) in
/-- The classes of the simple objects are the classes of their chosen representatives. -/
theorem simpleClasses_eq_range_out : GrothendieckRing.simpleClasses C =
    Set.range fun i : CategoryTheory.SimpleClass C => GrothendieckRing.mk i.1.out := by
  ext x
  constructor
  · rintro ⟨X, hX, rfl⟩
    have e := (Quotient.mk_out (s := isIsomorphicSetoid C) X).some
    exact ⟨⟨Quotient.mk _ X, Simple.of_iso e⟩, GrothendieckRing.mk_eq_of_iso e⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.1.out, i.2, rfl⟩

/-- On preadditive monoidal categories the relation is `CategoryTheory.IsGrothendieckEquivalent`,
which is put on the chosen representatives of the simple objects. -/
theorem isGrothendieckEquivalent_iff_categoryTheory :
    IsGrothendieckEquivalent C D ↔ CategoryTheory.IsGrothendieckEquivalent C D := by
  unfold IsGrothendieckEquivalent
  rw [simpleClasses_eq_range_out, simpleClasses_eq_range_out]
  refine exists_congr fun e => ?_
  constructor
  · exact fun he => ⟨fun i => (he.le (Set.mem_image_of_mem e ⟨i, rfl⟩)).imp fun _ => Eq.symm,
      fun j => by
        obtain ⟨_, ⟨i, rfl⟩, h⟩ := he.ge ⟨j, rfl⟩
        exact ⟨i, e.symm_apply_eq.2 h.symm⟩⟩
  · rintro ⟨h₁, h₂⟩
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact (h₁ i).imp fun _ => Eq.symm
    · rintro _ ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := h₂ j
      exact ⟨_, ⟨i, rfl⟩, (e.symm_apply_eq.1 hi).symm⟩

end Representatives

end Tests

end TensorCat
