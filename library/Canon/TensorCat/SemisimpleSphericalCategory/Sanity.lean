/-
Tests for semisimple spherical categories.
-/
import Canon.Lemmas.TensorCat.SplittingSet
import Canon.TensorCat.SemisimpleSphericalCategory
import Canon.TensorCat.SemisimpleSpherical.Sanity
import Canon.TensorCat.AdditiveSpherical.Sanity

/-!
# Tests for semisimple spherical categories

* The notion in the words of its source: an additive spherical category that is non-degenerate
  and has a set `J` of objects with non-zero endomorphism rings, no two of them isomorphic,
  such that composition is a bijection from the direct sum over `a ∈ J` of the spaces
  `(X ⟶ a) ⊗ (a ⟶ Y)` onto `X ⟶ Y` (`iff_exists_set`); the map sends `f ⊗ g` to `f ≫ g`
  (`compositionSum_lof_tmul`). It is the notion `CategoryTheory.IsSemisimpleSpherical`
  (`iff_isSemisimpleSpherical`).
* Examples: finite-dimensional vector spaces; the `ℤ/2`-graded vector spaces over `ℚ`, with the
  two objects of dimension `1` as the set `J`, and with the sign character, where the
  dimensions are `1` and `-1`; the representations of a finite group over an algebraically
  closed field in which its order is not zero; the `ℤ`-graded vector spaces, where `J` is
  infinite.
* Non-examples: the linear category of the order of the integers, an additive spherical
  category that is degenerate; the `ℤ`-graded vector spaces with the pivotal structure `2 ^ n`,
  which are not spherical; a discrete category whose unit object has endomorphism ring `ℚ × ℚ`.
* Properties: the unit object is simple; the pairing is non-degenerate and zero is the only
  negligible morphism; the members of `J` are simple objects, one from each isomorphism class,
  so that `J` is fixed up to isomorphism of its members; simple objects have non-zero
  dimension; left and right traces agree; morphism spaces are finite-dimensional.
-/

namespace CategoryTheory

namespace SemisimpleSphericalCategorySanity

open MonoidalCategory TensorCat
open scoped TensorProduct

universe w v u

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

open Classical in
/-- The map of the definition sends `f ⊗ g`, in the summand of the member `S j`, to the
composite `f ≫ g`. -/
theorem compositionSum_lof_tmul {J : Type*} (S : J → C) (j : J) {X Y : C} (f : X ⟶ S j)
    (g : S j ⟶ Y) :
    compositionSum k S X Y
      (DirectSum.lof k J (fun j => (X ⟶ S j) ⊗[k] (S j ⟶ Y)) j (f ⊗ₜ[k] g)) = f ≫ g := by
  rw [compositionSum, DirectSum.toModule_lof, TensorProduct.lift.tmul]
  rfl

/-- Property. The set `J` of the definition is fixed by the category up to isomorphism of its
members: any two sets of non-zero, pairwise non-isomorphic objects that split the category are
in bijection, corresponding members being isomorphic. -/
theorem exists_equiv_of_isSplittingFamily {J J' : Set C}
    (hJ : IsSplittingFamily k fun a : J => (a : C))
    (hJ' : IsSplittingFamily k fun a : J' => (a : C)) :
    ∃ e : J ≃ J', ∀ a : J, Nonempty ((a : C) ≅ (e a : C)) :=
  SemisimpleSphericalSanity.exists_equiv_of_isSplittingFamily k hJ hJ'

end Linear

section General

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The link. The property is that of being a semisimple spherical category in the sense of
`CategoryTheory.IsSemisimpleSpherical`, in which the three conditions on the set `J` are the
property `CategoryTheory.IsSplittingFamily` of the family of its members. -/
theorem iff_isSemisimpleSpherical :
    IsSemisimpleSphericalCategory k C ↔ IsSemisimpleSpherical k C :=
  and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun J =>
    (isSplittingFamily_coe_iff k J).symm))

/-- The notion in the words of its source: an additive spherical category is semisimple when it
is non-degenerate and there is a set `J` of objects with non-zero endomorphism rings, no two
distinct members of which are isomorphic, such that for all objects `X` and `Y` composition is a
bijection from the direct sum over `a ∈ J` of the spaces `(X ⟶ a) ⊗ (a ⟶ Y)` onto `X ⟶ Y`. -/
theorem iff_exists_set :
    IsSemisimpleSphericalCategory k C ↔ IsAdditiveSpherical k C ∧ IsNonDegenerate C ∧
      ∃ J : Set C, (∀ a ∈ J, Nontrivial (End a)) ∧
        (∀ a ∈ J, ∀ b ∈ J, Nonempty (a ≅ b) → a = b) ∧
        ∀ X Y : C, Function.Bijective (compositionSum k (fun a : J => (a : C)) X Y) := by
  rw [iff_isSemisimpleSpherical]
  refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun J => ?_))
  exact and_congr ⟨fun h a ha => h ⟨a, ha⟩, fun h a => h a.1 a.2⟩
    (and_congr ⟨fun h a ha b hb e => congrArg Subtype.val (h ⟨a, ha⟩ ⟨b, hb⟩ e),
      fun h a b e => Subtype.ext (h a.1 a.2 b.1 b.2 e)⟩ Iff.rfl)

variable {C}

/-- Property. The unit object of a semisimple spherical category is simple: its endomorphisms
are the scalars. -/
theorem isSimpleObject_unit (hC : IsSemisimpleSphericalCategory k C) :
    IsSimpleObject k (𝟙_ C) :=
  SemisimpleSphericalSanity.isSimpleObject_unit k ((iff_isSemisimpleSpherical k C).1 hC)

/-- Property. In a semisimple spherical category the left and the right trace of every
endomorphism agree. -/
theorem leftTrace_eq_rightTrace (hC : IsSemisimpleSphericalCategory k C) {X : C} (f : X ⟶ X) :
    PivotalCategoryB.leftTrace f = PivotalCategoryB.rightTrace f :=
  hC.1.toIsSpherical.leftTrace_eq_rightTrace f

/-- Property. The morphism spaces of a semisimple spherical category are finite-dimensional. -/
theorem finite_hom (hC : IsSemisimpleSphericalCategory k C) (X Y : C) :
    Module.Finite k (X ⟶ Y) :=
  hC.1.finite_hom X Y

/-- Property. In a semisimple spherical category a morphism `f` with `tr (f ≫ g) = 0` for every
morphism `g` in the opposite direction is zero. -/
theorem eq_zero_of_forall_leftTrace_comp_eq_zero (hC : IsSemisimpleSphericalCategory k C)
    {X Y : C} (f : X ⟶ Y) (hf : ∀ g : Y ⟶ X, PivotalCategoryB.leftTrace (f ≫ g) = 0) : f = 0 :=
  (hC.2.1 X Y).1 f hf

/-- Property. In a semisimple spherical category zero is the only negligible morphism. -/
theorem eq_zero_of_mem_negligible (hC : IsSemisimpleSphericalCategory k C) {X Y : C}
    {f : X ⟶ Y} (hf : f ∈ (TensorIdeal.negligible k C).hom X Y) : f = 0 :=
  SemisimpleSphericalSanity.eq_zero_of_mem_negligible k ((iff_isSemisimpleSpherical k C).1 hC) hf

/-- Property. In a semisimple spherical category a simple object has non-zero dimension. -/
theorem scalarDim_ne_zero_of_isSimpleObject (hC : IsSemisimpleSphericalCategory k C) {X : C}
    (hX : IsSimpleObject k X) : PivotalCategoryB.scalarDim k X ≠ 0 :=
  SemisimpleSphericalSanity.scalarDim_ne_zero_of_isSimpleObject k
    ((iff_isSemisimpleSpherical k C).1 hC) hX

/-- Property. A semisimple spherical category has a set of simple objects that contains exactly
one isomorphic copy of every simple object (Barrett–Westbury, Lemma 2.11). -/
theorem exists_set_simple (hC : IsSemisimpleSphericalCategory k C) :
    ∃ J : Set C, (∀ a ∈ J, IsSimpleObject k a) ∧
      ∀ X : C, IsSimpleObject k X → ∃! a, a ∈ J ∧ Nonempty (X ≅ a) :=
  SemisimpleSphericalSanity.exists_set_of_isSemisimpleSpherical k
    ((iff_isSemisimpleSpherical k C).1 hC)

/-- Property. In a semisimple spherical category every system of representatives of the
isomorphism classes of simple objects is one of the sets `J` of the definition. -/
theorem isSplittingFamily_of_representatives (hC : IsSemisimpleSphericalCategory k C)
    {J : Set C} (hJ : ∀ a ∈ J, IsSimpleObject k a)
    (hall : ∀ X : C, IsSimpleObject k X → ∃! a, a ∈ J ∧ Nonempty (X ≅ a)) :
    IsSplittingFamily k fun a : J => (a : C) := by
  refine SemisimpleSphericalSanity.isSplittingFamily_of_isSemisimpleSpherical k
    ((iff_isSemisimpleSpherical k C).1 hC)
    (fun a => hJ a.1 a.2) (fun a b ⟨e⟩ => ?_) fun X hX => ?_
  · obtain ⟨c, -, hc⟩ := hall a.1 (hJ a.1 a.2)
    exact Subtype.ext ((hc a.1 ⟨a.2, ⟨Iso.refl _⟩⟩).trans (hc b.1 ⟨b.2, ⟨e⟩⟩).symm)
  · obtain ⟨a, ⟨ha, he⟩, -⟩ := hall X hX
    exact ⟨⟨a, ha⟩, he⟩

end General

/-! ### Examples -/

section Examples

/-- Example. Finite-dimensional vector spaces over a field, with their pivotal structure, form
a semisimple spherical category: the ground field alone is a set `J`. -/
theorem fgModuleCat (K : Type u) [Field K] [PivotalCategoryB (FGModuleCat.{u} K)] :
    IsSemisimpleSphericalCategory K (FGModuleCat.{u} K) :=
  (iff_isSemisimpleSpherical K _).2
    (SemisimpleSphericalSanity.isFiniteSemisimpleSpherical_fgModuleCat K).1

/-- Example. The `ℤ/2`-graded vector spaces over `ℚ` (the pointed category of `ℤ/2`) with the
trivial pivotal structure form a semisimple spherical category, the set `J` consists of the two
objects of degrees `0` and `1`, and every object of `J` has dimension `1`. -/
theorem pointed_zmod_two :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
      (fun _ => (1 : ℚˣ)) (fun _ _ => (one_mul 1).symm)
    IsSemisimpleSphericalCategory ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) ∧
      IsSplittingFamily ℚ
        (fun g : ZMod 2 => (⟨g⟩ : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))) ∧
      ∀ x : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)),
        PivotalCategoryB.scalarDim ℚ x = 1 := by
  intro _
  refine ⟨(iff_isSemisimpleSpherical ℚ _).2
      (SemisimpleSphericalSanity.isSemisimpleSpherical_pointed _ _ _ fun _ => one_mul 1),
    SemisimpleSphericalSanity.isSplittingFamily_pointed _, fun x => ?_⟩
  rw [Pointed.scalarDim_pivotalOfCharacter]
  simp

/-- Example. The `ℤ/2`-graded vector spaces over `ℚ` with the pivotal structure of the sign
character form a semisimple spherical category in which the object of degree `1` has
dimension `-1`. -/
theorem pointed_sign :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
      Pointed.signCharacter Pointed.signCharacter_add
    IsSemisimpleSphericalCategory ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) ∧
      PivotalCategoryB.scalarDim ℚ
        (⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) = -1 := by
  intro _
  exact ⟨(iff_isSemisimpleSpherical ℚ _).2
      SemisimpleSphericalSanity.isFiniteSemisimpleSpherical_sign.1,
    SemisimpleSphericalSanity.scalarDim_sign_one⟩

/-- Example. The finite-dimensional representations of a finite group `G` over an algebraically
closed field in which the order of `G` is not zero form a semisimple spherical category. -/
theorem fdRep_monoidAlgebra (k : Type u) [Field k] [IsAlgClosed k] (G : Type v) [Group G]
    [Finite G] (hG : (Nat.card G : k) ≠ 0) :
    let _ := Hopf.FDRep.pivotalCategory
      (Hopf.isPivotalElem_one_iff.2 (Hopf.isInvolutory_monoidAlgebra k G))
    IsSemisimpleSphericalCategory k (Hopf.FDRep k (MonoidAlgebra k G)) := by
  intro _
  exact (iff_isSemisimpleSpherical k _).2
    (SemisimpleSphericalSanity.isFiniteSemisimpleSpherical_fdRep_monoidAlgebra k G hG).1

/-- Example. The `ℤ`-graded vector spaces over `ℚ` with the trivial pivotal structure form a
semisimple spherical category with infinitely many simple objects up to isomorphism: the set
`J` of the definition need not be finite. -/
theorem pointed_int_and_not_finite :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ ℤ)
      (fun _ => (1 : ℚˣ)) (fun _ _ => (one_mul 1).symm)
    IsSemisimpleSphericalCategory ℚ (Pointed (Pointed.trivialBicharacter ℚ ℤ)) ∧
      ¬ IsFiniteSemisimpleSpherical ℚ (Pointed (Pointed.trivialBicharacter ℚ ℤ)) := by
  intro _
  exact ⟨(iff_isSemisimpleSpherical ℚ _).2
      SemisimpleSphericalSanity.not_isFiniteSemisimpleSpherical_int.1,
    SemisimpleSphericalSanity.not_isFiniteSemisimpleSpherical_int.2⟩

end Examples

/-! ### What fails -/

section NonExamples

/-- Non-example. The rational linear category of the order of the integers, with addition as
tensor product, is an additive spherical category and not a semisimple spherical category: it
is degenerate, the non-zero morphism from `0` to `1` pairing to zero with everything. -/
theorem not_ofLE :
    IsAdditiveSpherical ℚ (HomSystem.ofLE ℚ ℚ ℤ).Cat ∧
      ¬ IsSemisimpleSphericalCategory ℚ (HomSystem.ofLE ℚ ℚ ℤ).Cat :=
  ⟨(AdditiveSphericalSanity.not_isNonDegenerate_ofLE ℚ).1,
    fun h => (AdditiveSphericalSanity.not_isNonDegenerate_ofLE ℚ).2 h.2.1⟩

/-- Non-example. The `ℤ`-graded vector spaces over `ℚ` with the pivotal structure of the
character `n ↦ 2 ^ n` are not a semisimple spherical category: the left and right traces
differ. -/
theorem not_pointed_twoPow :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ ℤ)
      Pointed.twoPowCharacter Pointed.twoPowCharacter_add
    ¬ IsSemisimpleSphericalCategory ℚ (Pointed (Pointed.trivialBicharacter ℚ ℤ)) := by
  intro _ h
  exact SemisimpleSphericalSanity.not_isSemisimpleSpherical_twoPowB
    ((iff_isSemisimpleSpherical ℚ _).1 h)

/-- Non-example. The discrete rational category of the integers whose objects have endomorphism
ring `ℚ × ℚ` is spherical and not a semisimple spherical category over `ℚ`: the endomorphisms
of its unit object are not the scalars. -/
theorem not_discrete_prod :
    IsSpherical (HomSystem.discrete ℚ (ℚ × ℚ) ℤ).Cat ∧
      ¬ IsSemisimpleSphericalCategory ℚ (HomSystem.discrete ℚ (ℚ × ℚ) ℤ).Cat :=
  ⟨inferInstance,
    fun h => (AdditiveSphericalSanity.not_isAdditiveSpherical_discrete_prod ℚ ℤ).2.2 h.1⟩

end NonExamples

end SemisimpleSphericalCategorySanity

end CategoryTheory
