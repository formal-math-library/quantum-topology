import Canon.TensorCat.BasedGrothendieckEquivalence
import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Canon.TensorCat.GrothendieckEquivalence.Sanity
import Canon.Lemmas.FusionMat.FibonacciComplex
import Canon.Lemmas.Grothendieck.BasedEquivalence
import Canon.Lemmas.TensorCat.VecG.FrameCocycle

/-!
# Tests for `TensorCat.IsBasedGrothendieckEquivalent`

The based form is the relation `TensorCat.IsGrothendieckEquivalent`. On fusion categories over
an algebraically closed field it is the second form of the source: the existence of a bijection
of the labels that preserves the fusion multiplicities. It is implied by tensor equivalence and
is strictly weaker: rational and real vector spaces are related, but not equivalent as
categories, and over the complex numbers the graded vector spaces of the group with two
elements are related to their twist by the sign cocycle, which is not tensor equivalent to them.
It preserves the number of classes of simple objects. Pointed categories `Vec_G^ω` and
`Vec_H^ω'` are related exactly when the groups `G` and `H` are isomorphic: so the cyclic group
of order four and the Klein group give unrelated categories, although the Grothendieck groups
are isomorphic by a bijection of the simple classes. A Fibonacci category is not related to the
representations of the group with two elements, although both have two classes of simple
objects; finitely generated abelian groups are not related to rational vector spaces, although
the Grothendieck rings are isomorphic; and two categories with zero Grothendieck rings are not
related, in either order, when only one of them has a simple object.
-/

namespace TensorCat.BasedGrothendieckEquivalenceSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w w' v₁ v₂ u₁ u₂ x₁ x₂

section General

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D] [MonoidalCategory D]

/-- The based form is the relation `TensorCat.IsGrothendieckEquivalent`, which asks that the
image of the set of classes of simple objects be the set of classes of simple objects. -/
theorem isBasedGrothendieckEquivalent_iff_isGrothendieckEquivalent :
    IsBasedGrothendieckEquivalent C D ↔ IsGrothendieckEquivalent C D := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, he.image_eq⟩
  · rintro ⟨e, he⟩
    refine ⟨e, ?_⟩
    rw [← he]
    exact e.injective.injOn.bijOn_image

/-- The relation is symmetric. -/
theorem isBasedGrothendieckEquivalent_symm :
    IsBasedGrothendieckEquivalent C D → IsBasedGrothendieckEquivalent D C := by
  rintro ⟨e, he⟩
  exact ⟨e.symm, Set.BijOn.symm
    ⟨fun y _ => e.apply_symm_apply y, fun x _ => e.symm_apply_apply x⟩ he⟩

/-- A monoidal equivalence of categories that preserves zero morphisms gives a Grothendieck
equivalence in the based form. -/
theorem isBasedGrothendieckEquivalent_of_monoidal_equivalence (F : C ⥤ D) [F.Monoidal]
    [F.PreservesZeroMorphisms] [F.IsEquivalence] : IsBasedGrothendieckEquivalent C D :=
  isBasedGrothendieckEquivalent_iff_isGrothendieckEquivalent.2
    (isGrothendieckEquivalent_of_monoidal_equivalence F)

/-- Related categories have the same number of classes of simple objects. -/
theorem ncard_simpleClasses_eq_of_isBasedGrothendieckEquivalent :
    IsBasedGrothendieckEquivalent C D →
      (GrothendieckRing.simpleClasses C).ncard = (GrothendieckRing.simpleClasses D).ncard := by
  rintro ⟨e, he⟩
  rw [← he.image_eq]
  exact (Set.ncard_image_of_injective _ e.injective).symm

end General

/-- On fusion categories over an algebraically closed field the relation gives the same fusion
rules: a bijection between the isomorphism classes of simple objects that carries the class of
the unit object to the class of the unit object and preserves all the fusion multiplicities
`N^c_{ab} = dim Hom(c, a ⊗ b)`. -/
theorem exists_equiv_fusionCoeff_eq_of_isBasedGrothendieckEquivalent (k : Type w) [Field k]
    [IsAlgClosed k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C] [Fintype (SimpleClass C)]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [IsFusion k D] [Fintype (SimpleClass D)] :
    IsBasedGrothendieckEquivalent C D →
    ∃ σ : SimpleClass C ≃ SimpleClass D,
      σ (SimpleClass.unit k C) = SimpleClass.unit k D ∧
      ∀ a b c : SimpleClass C,
        fusionCoeff k (σ a).out (σ b).out (σ c).out = fusionCoeff k a.out b.out c.out :=
  fun h => exists_equiv_fusionCoeff_eq_of_isGrothendieckEquivalent k
    (isBasedGrothendieckEquivalent_iff_isGrothendieckEquivalent.1 h)

/-- The second form of the source: fusion categories over an algebraically closed field are
related if and only if there is a bijection between the isomorphism classes of their simple
objects that preserves all the fusion multiplicities `N^c_{ab} = dim Hom(c, a ⊗ b)`. -/
theorem isBasedGrothendieckEquivalent_iff_exists_equiv_fusionCoeff_eq (k : Type w) [Field k]
    [IsAlgClosed k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C] [Fintype (SimpleClass C)]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [IsFusion k D] [Fintype (SimpleClass D)] :
    IsBasedGrothendieckEquivalent C D ↔
      ∃ σ : SimpleClass C ≃ SimpleClass D, ∀ a b c : SimpleClass C,
        fusionCoeff k (σ a).out (σ b).out (σ c).out = fusionCoeff k a.out b.out c.out := by
  constructor
  · intro h
    obtain ⟨σ, -, hσ⟩ := exists_equiv_fusionCoeff_eq_of_isBasedGrothendieckEquivalent k h
    exact ⟨σ, hσ⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨e, -, he⟩ := GrothendieckRing.exists_ringEquiv_of_fusionCoeff_eq k σ hσ
    exact ⟨e, he ▸ e.injective.injOn.bijOn_image⟩

/-- Pointed categories: for groups `G` and `H`, finite or not, fields `k` and `k'` and
3-cocycles `ω` and `ω'`, the categories `Vec_G^ω` over `k` and `Vec_H^ω'` over `k'` of graded
vector spaces are related if and only if the groups `G` and `H` are isomorphic. -/
theorem isBasedGrothendieckEquivalent_vecG_iff (k : Type w) [Field k] {G : Type x₁} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) (k' : Type w') [Field k'] {H : Type x₂} [Group H]
    (ω' : groupCohomology.mulCocycles₃ H k'ˣ) :
    IsBasedGrothendieckEquivalent (VecG k ω) (VecG k' ω') ↔ Nonempty (G ≃* H) :=
  VecG.exists_ringEquiv_bijOn_simpleClasses_iff k ω k' ω'

/-- Twisting the associativity constraint does not change the relation: for one group `G` and
any two 3-cocycles, the categories of graded vector spaces are related. -/
theorem isBasedGrothendieckEquivalent_vecG_of_cocycles (k : Type w) [Field k] {G : Type x₁}
    [Group G] (ω ω' : groupCohomology.mulCocycles₃ G kˣ) :
    IsBasedGrothendieckEquivalent (VecG k ω) (VecG k ω') :=
  (isBasedGrothendieckEquivalent_vecG_iff k ω k ω').2 ⟨MulEquiv.refl G⟩

/-- Fusion categories of rank two over the complex numbers that are related and not tensor
equivalent: the graded vector spaces of the group with two elements, with the associativity
constraint of the inverse of the sign cocycle and with that of the trivial cocycle. -/
theorem isBasedGrothendieckEquivalent_and_not_isTensorEquivalent_vecG_signCocycle :
    IsBasedGrothendieckEquivalent
        (VecG ℂ (groupCohomology.mulCocycles₃.ofCircle groupCohomology.signCocycle
          groupCohomology.isMulCocycle₃_signCocycle)⁻¹)
        (VecG ℂ (groupCohomology.mulCocycles₃.ofCircle
          (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) →
            Circle) groupCohomology.isMulCocycle₃_one)⁻¹) ∧
      ¬ IsTensorEquivalent ℂ
        (VecG ℂ (groupCohomology.mulCocycles₃.ofCircle groupCohomology.signCocycle
          groupCohomology.isMulCocycle₃_signCocycle)⁻¹)
        (VecG ℂ (groupCohomology.mulCocycles₃.ofCircle
          (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) →
            Circle) groupCohomology.isMulCocycle₃_one)⁻¹) :=
  ⟨isBasedGrothendieckEquivalent_vecG_of_cocycles ℂ _ _,
    VecG.not_isTensorEquivalent_signCocycle_inv⟩

/-- A ring isomorphism, not an additive one: the complex graded vector spaces of the cyclic
group of order four and of the product of two groups of order two are not related. Both
Grothendieck groups are free on four classes of simple objects, but the two groups are not
isomorphic, and the Grothendieck rings are their group rings with the group elements as the
classes of the simple objects. -/
theorem not_isBasedGrothendieckEquivalent_vecG_zmod_four_zmod_two_prod :
    ¬ IsBasedGrothendieckEquivalent
      (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 4)) ℂˣ))
      (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)) := by
  rw [isBasedGrothendieckEquivalent_vecG_iff]
  rintro ⟨t⟩
  have h1 : ∀ y : Multiplicative (ZMod 2 × ZMod 2), y * y = 1 := by decide
  have h2 : (Multiplicative.ofAdd (1 : ZMod 4)) * Multiplicative.ofAdd (1 : ZMod 4) ≠ 1 := by
    decide
  exact h2 (t.injective (by rw [map_mul, h1, map_one]))

/-- Finite-dimensional vector spaces are related to the even representations of the group with
two elements. -/
theorem isBasedGrothendieckEquivalent_vec_even (k : Type w) [Field k] :
    IsBasedGrothendieckEquivalent (FGModuleCat.{w} k) (RepParity.parity k 1).FullSubcategory :=
  isBasedGrothendieckEquivalent_iff_isGrothendieckEquivalent.2 (isGrothendieckEquivalent_vec_even k)

/-- The relation is strictly weaker than equivalence: the rational and the real
finite-dimensional vector spaces are related, and there is no equivalence of categories between
them. -/
theorem isBasedGrothendieckEquivalent_vec_rat_real_and_isEmpty_equivalence :
    IsBasedGrothendieckEquivalent (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℝ) ∧
      IsEmpty (FGModuleCat.{0} ℚ ≌ FGModuleCat.{0} ℝ) :=
  ⟨isBasedGrothendieckEquivalent_iff_isGrothendieckEquivalent.2
    (isGrothendieckEquivalent_vec_vec ℚ ℝ), isEmpty_equivalence_vec_rat_real⟩

/-- Fusion categories of different rank: the rational representations of the group with two
elements are not related to rational vector spaces. -/
theorem not_isBasedGrothendieckEquivalent_fdRep_intUnits_vec :
    ¬ IsBasedGrothendieckEquivalent (FDRep ℚ ℤˣ) (FGModuleCat.{0} ℚ) :=
  fun h => not_isGrothendieckEquivalent_fdRep_intUnits_vec
    (isBasedGrothendieckEquivalent_iff_isGrothendieckEquivalent.1 h)

/-- Fusion categories of the same rank with different fusion rules: a complex Fibonacci
category, with `τ ⊗ τ ≅ 𝟙 ⊕ τ`, is not related to the complex representations of the group with
two elements, in which the square of the sign representation is trivial. -/
theorem not_isBasedGrothendieckEquivalent_fib_fdRep_intUnits :
    ¬ IsBasedGrothendieckEquivalent (FSymbol.Fibonacci.Fib FSymbol.Fibonacci.complexDatum)
      (FDRep ℂ ℤˣ) :=
  fun h => not_isGrothendieckEquivalent_fib_fdRep_intUnits two_ne_zero
    FSymbol.Fibonacci.complexDatum (isBasedGrothendieckEquivalent_iff_isGrothendieckEquivalent.1 h)

/-- An isomorphism of the Grothendieck rings alone is not enough: finitely generated abelian
groups and finite-dimensional rational vector spaces have isomorphic Grothendieck rings, the
ring of integers, but the only class of a simple object is `0` for the first and `1` for the
second, and the two categories are not related. -/
theorem nonempty_ringEquiv_and_not_isBasedGrothendieckEquivalent_fgModuleCat_int_rat :
    Nonempty (GrothendieckRing (FGModuleCat.{0} ℤ) ≃+* GrothendieckRing (FGModuleCat.{0} ℚ)) ∧
      ¬ IsBasedGrothendieckEquivalent (FGModuleCat.{0} ℤ) (FGModuleCat.{0} ℚ) :=
  ⟨nonempty_ringEquiv_and_not_isGrothendieckEquivalent_fgModuleCat_int_rat.1, fun h =>
    nonempty_ringEquiv_and_not_isGrothendieckEquivalent_fgModuleCat_int_rat.2.2.2
      (isBasedGrothendieckEquivalent_iff_isGrothendieckEquivalent.1 h)⟩

/-- The rational vector spaces of all dimensions and the modules over the zero ring both have
the zero ring as Grothendieck ring, but only the first category has a simple object: they are
not related. -/
theorem not_isBasedGrothendieckEquivalent_moduleCat_rat_punit :
    ¬ IsBasedGrothendieckEquivalent (ModuleCat.{0} ℚ) (ModuleCat.{0} PUnit.{1}) :=
  fun h => not_isGrothendieckEquivalent_moduleCat_rat_punit
    (isBasedGrothendieckEquivalent_iff_isGrothendieckEquivalent.1 h)

/-- The same two categories in the other order are not related either. -/
theorem not_isBasedGrothendieckEquivalent_moduleCat_punit_rat :
    ¬ IsBasedGrothendieckEquivalent (ModuleCat.{0} PUnit.{1}) (ModuleCat.{0} ℚ) :=
  fun h => not_isGrothendieckEquivalent_moduleCat_punit_rat
    (isBasedGrothendieckEquivalent_iff_isGrothendieckEquivalent.1 h)

/-! ### The form on `CategoryTheory.GrothendieckRing`

`CategoryTheory.IsGrothendieckEquivalent C D` asks for a ring isomorphism between the rings
`CategoryTheory.GrothendieckRing`, quotients of the monoid rings of the skeletons, that carries
the classes of the chosen simple objects of each category to such classes of the other. -/

section Skeleton

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [MonoidalCategory D]

/-- Let the rings `CategoryTheory.GrothendieckRing` of `C` and of `D` be identified with
`GrothendieckRing C` and `GrothendieckRing D` by ring isomorphisms that carry the classes of the
chosen simple objects onto the sets of classes of simple objects.  Then the relation
`CategoryTheory.IsGrothendieckEquivalent` is the based form. -/
theorem isBasedGrothendieckEquivalent_iff_of_ringEquiv
    (φ : CategoryTheory.GrothendieckRing C ≃+* GrothendieckRing C)
    (ψ : CategoryTheory.GrothendieckRing D ≃+* GrothendieckRing D)
    (hφ : φ '' Set.range (fun i : CategoryTheory.SimpleClass C => CategoryTheory.GrothendieckRing.cls i.1.out) =
      GrothendieckRing.simpleClasses C)
    (hψ : ψ '' Set.range (fun j : CategoryTheory.SimpleClass D => CategoryTheory.GrothendieckRing.cls j.1.out) =
      GrothendieckRing.simpleClasses D) :
    IsBasedGrothendieckEquivalent C D ↔ CategoryTheory.IsGrothendieckEquivalent C D := by
  constructor
  · rintro ⟨e, he⟩
    rw [← hφ, ← hψ] at he
    refine ⟨φ.trans (e.trans ψ.symm), fun i => ?_, fun j => ?_⟩
    · obtain ⟨y, ⟨j, rfl⟩, hy⟩ := he.mapsTo (Set.mem_image_of_mem φ (Set.mem_range_self i))
      exact ⟨j, by simp [← hy]⟩
    · obtain ⟨x, ⟨y, ⟨i, rfl⟩, rfl⟩, hx⟩ :=
        he.surjOn (Set.mem_image_of_mem ψ (Set.mem_range_self j))
      exact ⟨i, by simp [← hx]⟩
  · rintro ⟨e, h₁, h₂⟩
    refine ⟨φ.symm.trans (e.trans ψ), ?_⟩
    rw [← hφ, ← hψ]
    refine ⟨?_, (RingEquiv.injective _).injOn, ?_⟩
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      obtain ⟨j, hj⟩ := h₁ i
      exact ⟨_, Set.mem_range_self j, by simp [hj]⟩
    · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      obtain ⟨i, hi⟩ := h₂ j
      refine ⟨_, Set.mem_image_of_mem φ (Set.mem_range_self i), ?_⟩
      simp [← hi]

end Skeleton

end TensorCat.BasedGrothendieckEquivalenceSanity
