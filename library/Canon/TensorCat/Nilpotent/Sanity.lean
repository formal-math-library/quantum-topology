/-
Tests for nilpotent and cyclically nilpotent tensor categories.
-/
import Canon.TensorCat.Nilpotent
import Canon.TensorCat.Graded.Sanity
import Canon.CategoryTheory.Monoidal.Fusion.CentralSeries.Sanity
import Canon.CategoryTheory.Monoidal.Fusion.NilpotentSeries.Sanity
import Canon.Lemmas.Checks.RepNilpotent.Characterisation
import Canon.Lemmas.Supplements.NilpotentTensor.Semisimple
import Canon.Lemmas.FurtherNotions.NilpotentTensor.BasedRing
import Canon.Lemmas.FurtherNotions.NilpotentTensor.Quotient
import Canon.Lemmas.FurtherNotions.NilpotentTensor.SelfTensorSimple
import Canon.Lemmas.FurtherNotions.NilpotentTensor.UnitSummand
import Canon.Lemmas.TensorCat.CentralSeriesChain
import Canon.Lemmas.TensorCat.GradingTransport
import Canon.Lemmas.TensorCat.NilpotentExtension
import Canon.Lemmas.TensorCat.CyclicallyNilpotentEquivalence
import Canon.Lemmas.TensorCat.PrimeCyclicChain
import Canon.Lemmas.TensorCat.NilpotentSequence
import Canon.Lemmas.TensorCat.NilpotentSubcategory
import Canon.Lemmas.TensorCat.SelfTensorSimple
import Canon.Lemmas.TensorCat.RepParity
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.VecG.Fibre
import Canon.Lemmas.TensorCat.VecG.Nilpotent
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Ring.PUnit
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.Solvable
import Canon.Lemmas.Links2.TensorCat.NonzeroTensor

/-!
# Tests for nilpotent and cyclically nilpotent tensor categories

* The definition: a tensor category is nilpotent exactly when its upper central series reaches the
  category of the direct sums of copies of the unit object, whatever structures of an abelian
  category and of duals are used to form the series (`isNilpotent_iff_isUpperCentralNilpotent`,
  `isNilpotent_iff_exists_unit_sums`).
* Nilpotency is a property of the Grothendieck ring: a fusion category over an algebraically
  closed field is nilpotent exactly when its Grothendieck ring is a nilpotent based ring
  (`isNilpotent_iff_isNilpotent_basedRing`).
* Graded extensions: a semisimple tensor category is nilpotent exactly when it is reached from the
  vector spaces by finitely many steps, each a faithful grading with the previous category as
  component of degree `1` (`isNilpotent_iff_exists_sequence`). For a fusion category over an
  algebraically closed field the chain consists of fusion categories and finite groups
  (`isNilpotent_iff_exists_fusion_sequence`); with cyclic groups these are the cyclically nilpotent
  ones (`isCyclicallyNilpotent_iff_exists_fusion_sequence`).
* The upper central series: for the representations of a finite group `G` its terms are the
  representations of the quotients of `G` by the terms of the upper central series of `G`
  (`isNilpotent_fdRep_iff_upperCentralSeries`).
* Real examples: the vector spaces; the representations of the group with two elements over a
  field in which `2 ≠ 0`; the representations of the dihedral group of order eight, whose adjoint
  subcategory is not yet trivial; for a group `G`, finite or not, and a 3-cocycle `ω`, the
  category `Vec_G^ω` of `G`-graded vector spaces.
* Tensor categories that are not semisimple: over a field in which `2 = 0` the representations of the
  group with two elements are nilpotent (`isNilpotent_rep_two_of_two_eq_zero`), and they are not
  semisimple (`not_isSemisimple_rep_two_of_two_eq_zero`). No chain of faithful gradings leads from
  the vector spaces to the representations of a finite group whose order is zero in the field, so
  they are not cyclically nilpotent, even for a cyclic group (`not_isCyclicallyNilpotent_fdRep`).
* Failures: the representations of the symmetric group on three letters, a group that is not
  nilpotent, over a field in which `2 ≠ 0` and `3 ≠ 0`. The two-dimensional irreducible
  representation `V` is a direct summand of `V ⊗ V*`, so it lies in every term of the series.
  The modules over the zero ring are no tensor category, hence not nilpotent.
* The two notions differ: `Vec_G^ω` is nilpotent for every group, and for finite `G` it is
  cyclically nilpotent exactly when `G` is solvable, so that for the symmetric group on five
  letters it is nilpotent and not cyclically nilpotent.
* The groups need not be finite: the graded vector spaces of the infinite cyclic group are
  nilpotent and cyclically nilpotent (`isNilpotent_vecG_int`,
  `isCyclicallyNilpotent_vecG_int`), and they are not a fusion category
  (`not_isFusion_vecG_int`). A group that grades a fusion category faithfully is finite
  (`finite_of_grading_of_isFusion`).
* Properties: both notions are invariant under tensor equivalence, also across universes;
  cyclically nilpotent tensor categories are nilpotent; a faithful grading by a (cyclic) group
  with (cyclically) nilpotent component of degree `1` gives a (cyclically) nilpotent category;
  subcategories of a nilpotent category are nilpotent (`isNilpotent_of_isSerreTensorSubcategory`,
  `isNilpotent_fullSubcategory`), and so are the quotients of a nilpotent fusion category
  (`isNilpotent_of_isSurjective`).
* The groups of the chain of a cyclically nilpotent fusion category may be taken of prime order
  (`isCyclicallyNilpotent_iff_prime_order`, `exists_prime_extension_of_isCyclicallyNilpotent`).
  For infinite groups this fails: the graded vector spaces of the infinite cyclic group are not
  reached by groups of prime order (`not_isPrimeCyclicallyNilpotent_vecG_int`).
* The conventions on universes lose nothing: a group that grades a category faithfully has a copy
  in the universe of the objects (`exists_mulEquiv_grading`), and an extension step is allowed for
  a group in any universe and a previous category in any universes
  (`isNilpotent_of_extension`, `isCyclicallyNilpotent_of_extension`).
-/

namespace TensorCat.NilpotentSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe x w v₁ v₂ u₁ u₂ u

section UpperCentral

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [IsTensor k C]

/-- The structures of an abelian category and of duals are not seen: a tensor category, with any
choice of these structures, is nilpotent exactly when its upper central series reaches the category
of the direct sums of copies of the unit object. -/
theorem isNilpotent_iff_isUpperCentralNilpotent : IsNilpotent k C ↔ IsUpperCentralNilpotent C :=
  TensorCat.isNilpotent_iff_isUpperCentralNilpotent k C

omit [IsTensor k C] in
/-- Every tensor Serre subcategory of a nilpotent tensor category is nilpotent: the terms of its
upper central series lie in those of the category. -/
theorem isNilpotent_of_isSerreTensorSubcategory (h : IsNilpotent k C) (P : ObjectProperty C)
    [P.IsMonoidal] (hP : P.IsSerreTensorSubcategory) : IsNilpotent k P.FullSubcategory :=
  h.fullSubcategory P hP

open Supplements.NilpotentSeries in
attribute [local instance] Abelian.hasFiniteBiproducts in
/-- A tensor category is nilpotent exactly when, for some `n`, the objects of the term `C⁽ⁿ⁾` of the
upper central series are the direct sums of copies of the unit object. -/
theorem isNilpotent_iff_exists_unit_sums :
    IsNilpotent k C ↔ ∃ n : ℕ, ∀ X : C, upperCentralTerm C n X ↔
      ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ C) :=
  isNilpotent_iff_isUpperCentralNilpotent

end UpperCentral

section Properties

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- A nilpotent category is a tensor category. -/
theorem isTensor_of_isNilpotent (h : IsNilpotent k C) : IsTensor k C :=
  h.1

/-- The vector spaces are nilpotent: their only simple object is the unit object. -/
theorem isNilpotent_fgModuleCat (k : Type w) [Field k] : IsNilpotent k (FGModuleCat.{w} k) :=
  IsNilpotent.vec (IsTensorEquivalent.refl k _)

/-- The vector spaces are cyclically nilpotent. -/
theorem isCyclicallyNilpotent_fgModuleCat (k : Type w) [Field k] :
    IsCyclicallyNilpotent k (FGModuleCat.{w} k) :=
  IsCyclicallyNilpotent.vec _ (IsTensorEquivalent.refl k _)

/-- A cyclically nilpotent tensor category is nilpotent: a category graded by a group, with
nilpotent component of degree `1`, is nilpotent. -/
theorem isNilpotent_of_isCyclicallyNilpotent [IsTensor k C] (h : IsCyclicallyNilpotent k C) :
    IsNilpotent k C :=
  IsCyclicallyNilpotent.isNilpotent k h

/-- Nilpotency is invariant under tensor equivalence, also between categories in different
universes. -/
theorem isNilpotent_of_isTensorEquivalent (h : IsNilpotent k C) :
    ∀ (C' : Type u₂) [Category.{v₂} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C'],
      IsTensorEquivalent k C C' → IsNilpotent k C' :=
  fun _ _ _ _ _ e => IsNilpotent.of_isTensorEquivalent k h e

/-- Cyclic nilpotency is invariant under tensor equivalence, also between categories in
different universes. -/
theorem isCyclicallyNilpotent_of_isTensorEquivalent (h : IsCyclicallyNilpotent k C) :
    ∀ (C' : Type u₂) [Category.{v₂} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C'],
      IsTensorEquivalent k C C' → IsCyclicallyNilpotent k C' :=
  fun _ _ _ _ _ e => IsCyclicallyNilpotent.of_isTensorEquivalent k h e

/-- A tensor category with a grading by a group, finite or not and in any universe, whose component
of degree `1` is nilpotent is nilpotent: `X ⊗ X*` has degree `1` for every simple object `X`, so
the adjoint subcategory lies in the component of degree `1`. -/
theorem isNilpotent_of_grading [IsTensor k C] {G : Type x} [Group G] (γ : Grading G C)
    (h : IsNilpotent k (γ.component 1).FullSubcategory) : IsNilpotent k C :=
  IsNilpotent.of_grading γ (IsTensorEquivalent.refl k _) h

/-- A category with a faithful grading by a cyclic group, finite or not, whose component of
degree `1` is cyclically nilpotent is cyclically nilpotent. -/
theorem isCyclicallyNilpotent_of_grading {G : Type x} [Group G] [IsCyclic G]
    (γ : Grading G C) (hγ : γ.IsFaithful)
    (h : IsCyclicallyNilpotent k (γ.component 1).FullSubcategory) :
    IsCyclicallyNilpotent k C :=
  IsCyclicallyNilpotent.of_grading γ hγ (IsTensorEquivalent.refl k _) h

/-- A tensor category with a grading by a group whose component of degree `1` is tensor equivalent
to the vector spaces is nilpotent: the adjoint subcategory is the trivial tensor subcategory. -/
theorem isNilpotent_of_component_one_vec [IsTensor k C] {G : Type x} [Group G] (γ : Grading G C)
    (h : IsTensorEquivalent k (γ.component 1).FullSubcategory (FGModuleCat.{w} k)) :
    IsNilpotent k C :=
  isNilpotent_of_grading γ (IsNilpotent.vec h)

/-- A semisimple tensor category is nilpotent exactly when it is reached from the vector spaces by
finitely many graded extensions: there are categories `E 0`, …, `E n`, from the vector spaces to `C`
up to tensor equivalence, such that each `E (i + 1)` has a faithful grading by a group whose
component of degree `1` is tensor equivalent to `E i`. -/
theorem isNilpotent_iff_exists_sequence [IsTensor k C] [IsSemisimple C] :
    IsNilpotent k C ↔ ∃ (n : ℕ) (E : ℕ → Type u₁) (_ : ∀ i, Category.{v₁} (E i))
      (_ : ∀ i, Preadditive (E i)) (_ : ∀ i, Linear k (E i)) (_ : ∀ i, MonoidalCategory (E i)),
      IsTensorEquivalent k (E 0) (FGModuleCat.{w} k) ∧ IsTensorEquivalent k (E n) C ∧
      ∀ i < n, ∃ (G : Type u₁) (_ : Group G) (γ : Grading G (E (i + 1))),
        γ.IsFaithful ∧ IsTensorEquivalent k (E i) (γ.component 1).FullSubcategory :=
  TensorCat.isNilpotent_iff_exists_sequence k C

/-- A semisimple nilpotent category has no object `V`, not zero, whose endomorphisms are the
scalars, with no non-zero morphism to the unit object and a non-zero morphism to `V ⊗ V`: such a
simple object is a direct summand of `V ⊗ V*`, so it would lie in every term of the upper central
series. -/
theorem not_hasSelfTensorSimple_of_isNilpotent [IsSemisimple C] (h : IsNilpotent k C) :
    ¬ HasSelfTensorSimple k C :=
  FurtherNotions.not_hasSelfTensorSimple_of_isNilpotent h

/-- A cyclically nilpotent category is semisimple in the following weak sense: every non-zero
morphism from the unit object has a retraction. -/
theorem exists_retraction_of_isCyclicallyNilpotent (h : IsCyclicallyNilpotent k C) :
    ∀ (V : C) (f : 𝟙_ C ⟶ V), f ≠ 0 → ∃ r : V ⟶ 𝟙_ C, f ≫ r = 𝟙 (𝟙_ C) := by
  induction h with
  | vec C h => exact (FurtherNotions.unitSplits_fgModuleCat k).of_isTensorEquivalent h
  | extension C D G γ _ hD _ ih =>
    exact FurtherNotions.UnitSplits.of_grading γ
      (FurtherNotions.UnitSplits.of_isTensorEquivalent ih hD.symm)

/-- A group that grades a category faithfully has a copy in the universe of the objects: a
faithful grading by a group in any universe can be relabelled as a faithful grading by an
isomorphic group in that universe, with the same homogeneous objects. -/
theorem exists_mulEquiv_grading {G : Type x} [Group G] (γ : Grading G C)
    (hγ : γ.IsFaithful) :
    ∃ (Z : Type u₁) (_ : Group Z) (e : G ≃* Z) (γ' : Grading Z C),
      γ'.IsFaithful ∧ ∀ g, γ'.component (e g) = γ.component g := by
  have := γ.small_of_isFaithful hγ
  refine ⟨Shrink.{u₁} G, inferInstance, Shrink.mulEquiv.symm, γ.relabel Shrink.mulEquiv.symm,
    γ.relabel_isFaithful _ hγ, fun g => ?_⟩
  change γ.component (Shrink.mulEquiv.symm.symm (Shrink.mulEquiv.symm g)) = γ.component g
  rw [MulEquiv.symm_apply_apply]

/-- An extension step is allowed for a group `G` in any universe and a previous category `D` in any
universes. -/
theorem isNilpotent_of_extension [IsTensor k C] {G : Type x} [Group G] (γ : Grading G C)
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (hD : IsTensorEquivalent k D (γ.component 1).FullSubcategory) (h : IsNilpotent k D) :
    IsNilpotent k C :=
  isNilpotent_of_grading γ (isNilpotent_of_isTensorEquivalent h _ hD)

/-- The convention on universes loses nothing for cyclic nilpotency: an extension step is
allowed for a cyclic group in any universe and a previous category in any universes. -/
theorem isCyclicallyNilpotent_of_extension {G : Type x} [Group G] [IsCyclic G]
    (γ : Grading G C) (hγ : γ.IsFaithful)
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (hD : IsTensorEquivalent k D (γ.component 1).FullSubcategory)
    (h : IsCyclicallyNilpotent k D) : IsCyclicallyNilpotent k C :=
  isCyclicallyNilpotent_of_grading γ hγ (isCyclicallyNilpotent_of_isTensorEquivalent h _ hD)

end Properties

section Rep

variable {k : Type u} [Field k]

/-- The representations of the group with two elements over a field in which `2 ≠ 0` are
cyclically nilpotent: they are graded by parity, faithfully and by a cyclic group, and the
even representations are the vector spaces. -/
theorem isCyclicallyNilpotent_rep_two (h2 : (2 : k) ≠ 0) :
    IsCyclicallyNilpotent k (FDRep k ℤˣ) :=
  isCyclicallyNilpotent_of_grading (GradedSanity.parityGrading k h2)
    (GradedSanity.parityGrading_isFaithful k h2)
    (IsCyclicallyNilpotent.vec _ (RepParity.isTensorEquivalent_vec_even k).symm)

/-- The representations of the group with two elements over a field in which `2 ≠ 0` are
nilpotent: the representations of degree `1` for the grading by parity are the vector spaces. -/
theorem isNilpotent_rep_two (h2 : (2 : k) ≠ 0) : IsNilpotent k (FDRep k ℤˣ) :=
  isNilpotent_of_component_one_vec (GradedSanity.parityGrading k h2)
    (RepParity.isTensorEquivalent_vec_even k).symm

/-- The representations of the symmetric group on three letters over a field in which
`2 ≠ 0` and `3 ≠ 0` are not nilpotent: the two-dimensional irreducible representation maps
non-trivially to its tensor square and not to the unit. -/
theorem not_isNilpotent_rep_perm (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) :
    ¬ IsNilpotent k (FDRep k (Equiv.Perm (Fin 3))) := by
  let G := ULift.{u} (Equiv.Perm (Fin 3))
  have : NeZero (Nat.card G : k) := ⟨by
    rw [Nat.card_ulift, Nat.card_perm, Nat.card_fin, show Nat.factorial 3 = 2 * 3 from rfl,
      Nat.cast_mul]
    exact mul_ne_zero h2 h3⟩
  have := (fdRep_isFusion k G).toIsSemisimple
  have : IsSemisimple (FDRep k (Equiv.Perm (Fin 3))) := IsSemisimple.of_isEquivalence
    (Action.resEquiv (FGModuleCat k) (MulEquiv.ulift : G ≃* Equiv.Perm (Fin 3))).inverse
  exact fun h => not_hasSelfTensorSimple_of_isNilpotent h
    (RepPermThree.hasSelfTensorSimple_rep_perm h2 h3)

/-- The representations of the symmetric group on three letters over a field in which
`2 ≠ 0` and `3 ≠ 0` are not cyclically nilpotent. -/
theorem not_isCyclicallyNilpotent_rep_perm (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) :
    ¬ IsCyclicallyNilpotent k (FDRep k (Equiv.Perm (Fin 3))) :=
  fun h => not_isNilpotent_rep_perm h2 h3 (isNilpotent_of_isCyclicallyNilpotent h)

/-- The representations of the symmetric group on three letters are not tensor equivalent
to a nilpotent category, whatever the universes of that category. -/
theorem not_isTensorEquivalent_rep_perm_of_isNilpotent (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    (h : IsNilpotent k C) : ¬ IsTensorEquivalent k C (FDRep k (Equiv.Perm (Fin 3))) :=
  fun e => not_isNilpotent_rep_perm h2 h3 (isNilpotent_of_isTensorEquivalent h _ e)

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory in
/-- The representations of the dihedral group of order eight, over an algebraically closed field of
characteristic zero, are nilpotent: the second term of their upper central series is the trivial
tensor subcategory. -/
theorem isNilpotent_fdRep_dihedral (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    IsNilpotent k (FDRep k (DihedralGroup 4)) := by
  let _ : RigidCategory (FDRep k (DihedralGroup 4)) :=
    { toRightRigidCategory := Action.instRightRigidCategory (FGModuleCat k) (DihedralGroup 4)
      toLeftRigidCategory := Action.instLeftRigidCategory (FGModuleCat k) (DihedralGroup 4) }
  have : NeZero (Nat.card (DihedralGroup 4) : k) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  have := fdRep_isFusion k (DihedralGroup 4)
  have := IsMultifusion.toIsSemisimple (k := k) (C := FDRep k (DihedralGroup 4))
  exact isNilpotent_iff_isUpperCentralNilpotent.2 <|
    Supplements.NilpotentSeries.isUpperCentralNilpotent_iff_exists_adjointSeries.2
      ⟨2, fun X => CentralSeriesSanity.adjointSeries_add_two_iff_rep_dihedral k 0 X⟩

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory in
/-- A nilpotent tensor category need not be semisimple: over a field in which `2 = 0` the
representations of the group with two elements are nilpotent. The group acts trivially on `X ⊗ X*`
for every simple object `X`, so the adjoint subcategory consists of the trivial representations. -/
theorem isNilpotent_rep_two_of_two_eq_zero (k : Type) [Field k] (h2 : (2 : k) = 0) :
    IsNilpotent k (FDRep k ℤˣ) :=
  isNilpotent_iff_isUpperCentralNilpotent.2
    (Supplements.NilpotentSeriesSanity.isUpperCentralNilpotent_rep_of_two_eq_zero h2)

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory in
/-- Over a field in which `2 = 0` the representations of the group with two elements are not
semisimple: the tensor Serre subcategories of this category all contain the sheared plane, which is
not a direct sum of copies of the unit object. -/
theorem not_isSemisimple_rep_two_of_two_eq_zero (k : Type) [Field k] (h2 : (2 : k) = 0) :
    ¬ IsSemisimple (FDRep k ℤˣ) := fun _ => by
  obtain ⟨n, hn⟩ :=
    isNilpotent_iff_exists_unit_sums.1 (isNilpotent_rep_two_of_two_eq_zero k h2)
  rw [Supplements.NilpotentSeriesSanity.upperCentralTerm_eq_adjointSeries] at hn
  exact Supplements.NilpotentSeriesSanity.not_forall_adjointSeries_of_two_eq_zero h2 n
    fun X => (hn X).1

/-- The representations of a finite group `G`, over an algebraically closed field in which the order
of `G` is not zero, are nilpotent exactly when the group `G` is nilpotent. -/
theorem isNilpotent_fdRep_iff (k G : Type u) [Field k] [IsAlgClosed k] [Group G] [Finite G]
    [NeZero (Nat.card G : k)] : IsNilpotent k (FDRep k G) ↔ Group.IsNilpotent G :=
  Checks.RepNilpotent.isNilpotent_fdRep_iff k G

open Supplements.NilpotentSeries Supplements.NilpotentSeriesSanity in
attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory in
/-- The upper central series of the representations of a finite group `G`, over an algebraically
closed field of characteristic zero: the term `C⁽ⁿ⁾` is the category of representations of the
quotient of `G` by the term `Zₙ(G)` of its upper central series, that is, of those on which `Zₙ(G)`
acts trivially. So the category is nilpotent exactly when some `Zₙ(G)` is the whole group. -/
theorem isNilpotent_fdRep_iff_upperCentralSeries (k G : Type) [Field k] [IsAlgClosed k] [CharZero k]
    [Group G] [Finite G] :
    (∀ (n : ℕ) (X : FDRep k G),
      upperCentralTerm (FDRep k G) n X ↔ Subgroup.upperCentralSeries G n ≤ X.ρ.ker) ∧
    (IsNilpotent k (FDRep k G) ↔ ∃ n : ℕ, Subgroup.upperCentralSeries G n = ⊤) := by
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  have := fdRep_isFusion k G
  refine ⟨fun n X => ?_, isNilpotent_iff_isUpperCentralNilpotent.trans
    ((isUpperCentralNilpotent_rep_iff k G).trans ⟨fun h => h.nilpotent, fun h => ⟨h⟩⟩)⟩
  rw [upperCentralTerm_rep k G n]
  refine forall₂_congr fun g _ => ?_
  rw [MonoidHom.mem_ker]
  exact ⟨fun h => congrArg (fun f => f.hom.hom) h, fun h => FGModuleCat.hom_ext h⟩

/-- For a finite group whose order is zero in the field, the representations are not cyclically
nilpotent: they are not semisimple. -/
theorem not_isCyclicallyNilpotent_fdRep (k G : Type u) [Field k] [Group G] [Finite G]
    (h : (Nat.card G : k) = 0) : ¬ IsCyclicallyNilpotent k (FDRep k G) :=
  fun hN => FurtherNotions.not_unitSplits_fdRep k G h (exists_retraction_of_isCyclicallyNilpotent hN)

/-- The modules over the zero ring, a linear monoidal category in which every object is zero, are
not nilpotent: they are not a tensor category. -/
theorem not_isNilpotent_moduleCat_punit (k : Type u) [Field k] :
    ¬ IsNilpotent k (ModuleCat.{u} PUnit.{u + 1}) := fun h => by
  have := h.1
  refine id_ne_zero_of_injective_algebraMap
    (IsTensor.unit_end (k := k) (C := ModuleCat.{u} PUnit.{u + 1})).1 ?_
  have : Subsingleton (𝟙_ (ModuleCat.{u} PUnit.{u + 1}) : ModuleCat.{u} PUnit.{u + 1}) :=
    Module.subsingleton PUnit.{u + 1} _
  ext
  exact Subsingleton.elim _ _

end Rep

section FiniteGroup

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]

include k in
/-- For fusion categories the groups of the source are recovered: a group that grades a
fusion category faithfully is finite, since non-zero objects of different degrees contain
simple objects that are not isomorphic, and there are finitely many simple objects up to
isomorphism. -/
theorem finite_of_grading_of_isFusion {G : Type x} [Group G] (γ : Grading G C)
    (hγ : γ.IsFaithful) : Finite G :=
  γ.finite_of_isFusion k hγ

end FiniteGroup

section Fusion

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]

/-- The cyclic groups of the chain of a fusion category can be taken of prime order, one step
at a time: a cyclically nilpotent fusion category is the vector spaces or a faithful
extension, by a group with a prime number of elements, of a cyclically nilpotent category. A
faithful grading by a finite cyclic group `G` with a quotient `Q` of prime order is a faithful
grading by `Q` of the category that the kernel grades faithfully. -/
theorem exists_prime_extension_of_isCyclicallyNilpotent (h : IsCyclicallyNilpotent k C) :
    IsTensorEquivalent k C (FGModuleCat.{w} k) ∨
      ∃ (D : Type u₁) (_ : Category.{v₁} D) (_ : Preadditive D) (_ : Linear k D)
        (_ : MonoidalCategory D) (G : Type) (_ : Group G) (_ : Finite G) (γ : Grading G C),
        (Nat.card G).Prime ∧ IsCyclicallyNilpotent k D ∧ γ.IsFaithful ∧
          IsTensorEquivalent k D (γ.component 1).FullSubcategory := by
  cases h.isPrimeCyclicallyNilpotent with
  | vec _ h => exact Or.inl h
  | extension _ D G hG γ hγ hD hp =>
    exact Or.inr ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, G,
      inferInstance, inferInstance, γ, hG, hp.isCyclicallyNilpotent, hγ, hD⟩

/-- The groups of the chain of a fusion category may be taken of prime order: a fusion
category is cyclically nilpotent exactly when it is reached from the vector spaces by a
chain of faithful extensions by groups of prime order.
The chains are expressed by the smallest class: the category belongs to every class `P` of
categories that contains the categories tensor equivalent to the vector spaces and, with a
category `D`, every category with a faithful grading by a finite group with a prime number
of elements whose component of degree `1` is tensor equivalent to `D`. -/
theorem isCyclicallyNilpotent_iff_prime_order :
    IsCyclicallyNilpotent k C ↔
      ∀ P : ∀ (E : Type u₁) [Category.{v₁} E] [Preadditive E] [Linear k E]
          [MonoidalCategory E], Prop,
        (∀ (E : Type u₁) [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E],
          IsTensorEquivalent k E (FGModuleCat.{w} k) → P E) →
        (∀ (E : Type u₁) [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
          (D : Type u₁) [Category.{v₁} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
          (G : Type) [Group G] [Finite G] (γ : Grading G E),
          (Nat.card G).Prime → γ.IsFaithful →
          IsTensorEquivalent k D (γ.component 1).FullSubcategory → P D → P E) →
        P C := by
  constructor
  · intro h P hvec hext
    have key : ∀ (E : Type u₁) [Category.{v₁} E] [Preadditive E] [Linear k E]
        [MonoidalCategory E], IsPrimeCyclicallyNilpotent k E → P E := by
      intro E _ _ _ _ hp
      induction hp with
      | vec E he => exact hvec E he
      | extension E D G hG γ hγ hD _ ih => exact hext E D G γ hG hγ hD ih
    exact key C h.isPrimeCyclicallyNilpotent
  · intro h
    refine h (fun E _ _ _ _ => IsCyclicallyNilpotent k E)
      (fun E _ _ _ _ he => IsCyclicallyNilpotent.vec E he) ?_
    intro E _ _ _ _ D _ _ _ _ G _ _ γ hG hγ hD hPD
    have : Fact (Nat.card G).Prime := ⟨hG⟩
    have : IsCyclic G := isCyclic_of_prime_card (p := Nat.card G) rfl
    exact IsCyclicallyNilpotent.of_grading γ hγ hD hPD

/-- Subcategories of a cyclically nilpotent fusion category are cyclically nilpotent: each grading
of the chain is by a finite cyclic group and restricts to the subcategory, as a faithful grading by
the subgroup of the degrees of its non-zero homogeneous objects. -/
theorem isCyclicallyNilpotent_fullSubcategory (h : IsCyclicallyNilpotent k C)
    (P : ObjectProperty C) [P.IsMonoidal] [P.IsStableUnderRetracts]
    (hP : ∀ {X Y : C} (b : BinaryBicone X Y), b.IsBilimit → P X → P Y → P b.pt) :
    IsCyclicallyNilpotent k P.FullSubcategory := by
  have : IsThickMonoidal P := { prop_biprod := hP }
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  exact h.fullSubcategory (Simple.not_isZero _)
    (fun _ _ hX hY => not_isZero_tensor_of_isFusion k hX hY)
    (hasFiniteOrthogonalFamilies_of_isFusion k) P

end Fusion

section FusionClosed

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]

/-- In a fusion category over an algebraically closed field, the previous category of an
extension step is a fusion category: the component of degree `1` of a grading is a fusion
subcategory, and a category tensor equivalent to a fusion category is one. -/
theorem isFusion_of_isTensorEquivalent_component_one {G : Type x} [Group G] (γ : Grading G C)
    {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (hD : IsTensorEquivalent k D (γ.component 1).FullSubcategory) : IsFusion k D :=
  γ.isFusion_of_isTensorEquivalent_component_one k hD

/-- The chains of the source, through fusion categories and finite groups only, are
recovered: a nilpotent fusion category over an algebraically closed field is tensor
equivalent to the vector spaces, or it has a faithful grading by a finite group whose
component of degree `1` is tensor equivalent to a nilpotent category `D` that is a fusion
category. -/
theorem exists_fusion_extension_of_isNilpotent (h : IsNilpotent k C) :
    IsTensorEquivalent k C (FGModuleCat.{w} k) ∨
      ∃ (D : Type u₁) (_ : Category.{v₁} D) (_ : Preadditive D) (_ : Linear k D)
        (_ : MonoidalCategory D) (G : Type u₁) (_ : Group G) (_ : Finite G)
        (γ : Grading G C),
        IsFusion k D ∧ IsNilpotent k D ∧ γ.IsFaithful ∧
          IsTensorEquivalent k D (γ.component 1).FullSubcategory := by
  have := IsMultifusion.toIsSemisimple (k := k) (C := C)
  refine IsNilpotent.induction_of_isSemisimple (k := k)
    (motive := fun C _ _ _ _ => IsFusion k C → IsTensorEquivalent k C (FGModuleCat.{w} k) ∨
      ∃ (D : Type u₁) (_ : Category.{v₁} D) (_ : Preadditive D) (_ : Linear k D)
        (_ : MonoidalCategory D) (G : Type u₁) (_ : Group G) (_ : Finite G) (γ : Grading G C),
        IsFusion k D ∧ IsNilpotent k D ∧ γ.IsFaithful ∧
          IsTensorEquivalent k D (γ.component 1).FullSubcategory)
    (fun _ _ _ _ _ h _ => Or.inl h) ?_ h inferInstance
  intro C _ _ _ _ _ _ G _ γ hγ _ hD _ _
  exact Or.inr ⟨(γ.component 1).FullSubcategory, inferInstance, inferInstance, inferInstance,
    inferInstance, G, inferInstance, γ.finite_of_isFusion k hγ, γ,
    isFusion_of_isTensorEquivalent_component_one γ (IsTensorEquivalent.refl k _), hD, hγ,
    IsTensorEquivalent.refl k _⟩

/-- A cyclically nilpotent fusion category over an algebraically closed field is tensor
equivalent to the vector spaces, or it has a faithful grading by a finite cyclic group
whose component of degree `1` is tensor equivalent to a cyclically nilpotent category `D`
that is a fusion category. -/
theorem exists_fusion_extension_of_isCyclicallyNilpotent (h : IsCyclicallyNilpotent k C) :
    IsTensorEquivalent k C (FGModuleCat.{w} k) ∨
      ∃ (D : Type u₁) (_ : Category.{v₁} D) (_ : Preadditive D) (_ : Linear k D)
        (_ : MonoidalCategory D) (G : Type u₁) (_ : Group G) (_ : Finite G) (_ : IsCyclic G)
        (γ : Grading G C),
        IsFusion k D ∧ IsCyclicallyNilpotent k D ∧ γ.IsFaithful ∧
          IsTensorEquivalent k D (γ.component 1).FullSubcategory := by
  cases h with
  | vec _ h => exact Or.inl h
  | extension _ D G γ hγ hD hDn =>
    exact Or.inr ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, G,
      inferInstance, γ.finite_of_isFusion k hγ, inferInstance, γ,
      isFusion_of_isTensorEquivalent_component_one γ hD, hDn, hγ, hD⟩

/-- The sequences of the source are recovered: a fusion category `C` over an algebraically
closed field is nilpotent exactly when there are fusion categories `E 0`, …, `E n` and
finite groups such that `E 0` is tensor equivalent to the vector spaces, `E n` is tensor
equivalent to `C`, and each `E (i + 1)` has a faithful grading by a finite group whose
component of degree `1` is tensor equivalent to `E i`. -/
theorem isNilpotent_iff_exists_fusion_sequence :
    IsNilpotent k C ↔ ∃ (n : ℕ) (E : ℕ → Type u₁) (_ : ∀ i, Category.{v₁} (E i))
      (_ : ∀ i, Preadditive (E i)) (_ : ∀ i, Linear k (E i))
      (_ : ∀ i, MonoidalCategory (E i)),
      (∀ i ≤ n, IsFusion k (E i)) ∧ IsTensorEquivalent k (E 0) (FGModuleCat.{w} k) ∧
      IsTensorEquivalent k (E n) C ∧
      ∀ i < n, ∃ (G : Type u₁) (_ : Group G) (_ : Finite G) (γ : Grading G (E (i + 1))),
        γ.IsFaithful ∧ IsTensorEquivalent k (E i) (γ.component 1).FullSubcategory := by
  constructor
  · intro h
    obtain ⟨n, E, i₁, i₂, i₃, i₄, h0, hn, hstep⟩ := h.exists_sequence
    have hfus : ∀ i ≤ n, IsFusion k (E i) := by
      intro i hi
      induction hi using Nat.decreasingInduction with
      | of_succ j hj ih =>
        obtain ⟨G, _, γ, -, he⟩ := hstep j hj
        have := ih
        exact isFusion_of_isTensorEquivalent_component_one γ he
      | self => exact hn.symm.isFusion
    refine ⟨n, E, i₁, i₂, i₃, i₄, hfus, h0, hn, fun i hi => ?_⟩
    obtain ⟨G, _, γ, hγ, he⟩ := hstep i hi
    have := hfus (i + 1) (by omega)
    exact ⟨G, inferInstance, γ.finite_of_isFusion k hγ, γ, hγ, he⟩
  · rintro ⟨n, E, i₁, i₂, i₃, i₄, hfus, h0, hn, hstep⟩
    have key : ∀ i ≤ n, IsNilpotent k (E i) := by
      intro i
      induction i with
      | zero => exact fun _ => IsNilpotent.vec h0
      | succ i ih =>
        intro hi
        obtain ⟨G, _, _, γ, -, he⟩ := hstep i hi
        have := hfus (i + 1) hi
        exact isNilpotent_of_extension γ he (ih (by omega))
    exact isNilpotent_of_isTensorEquivalent (key n le_rfl) C hn

/-- The sequences of the source through cyclic groups are recovered: a fusion category `C`
over an algebraically closed field is cyclically nilpotent exactly when there are fusion
categories `E 0`, …, `E n` and finite cyclic groups such that `E 0` is tensor equivalent to
the vector spaces, `E n` is tensor equivalent to `C`, and each `E (i + 1)` has a faithful
grading by a finite cyclic group whose component of degree `1` is tensor equivalent to
`E i`. -/
theorem isCyclicallyNilpotent_iff_exists_fusion_sequence :
    IsCyclicallyNilpotent k C ↔ ∃ (n : ℕ) (E : ℕ → Type u₁) (_ : ∀ i, Category.{v₁} (E i))
      (_ : ∀ i, Preadditive (E i)) (_ : ∀ i, Linear k (E i))
      (_ : ∀ i, MonoidalCategory (E i)),
      (∀ i ≤ n, IsFusion k (E i)) ∧ IsTensorEquivalent k (E 0) (FGModuleCat.{w} k) ∧
      IsTensorEquivalent k (E n) C ∧
      ∀ i < n, ∃ (G : Type u₁) (_ : Group G) (_ : Finite G) (_ : IsCyclic G)
        (γ : Grading G (E (i + 1))),
        γ.IsFaithful ∧ IsTensorEquivalent k (E i) (γ.component 1).FullSubcategory := by
  constructor
  · intro h
    obtain ⟨n, E, i₁, i₂, i₃, i₄, h0, hn, hstep⟩ := h.exists_sequence
    have hfus : ∀ i ≤ n, IsFusion k (E i) := by
      intro i hi
      induction hi using Nat.decreasingInduction with
      | of_succ j hj ih =>
        obtain ⟨G, _, _, γ, -, he⟩ := hstep j hj
        have := ih
        exact isFusion_of_isTensorEquivalent_component_one γ he
      | self => exact hn.symm.isFusion
    refine ⟨n, E, i₁, i₂, i₃, i₄, hfus, h0, hn, fun i hi => ?_⟩
    obtain ⟨G, _, _, γ, hγ, he⟩ := hstep i hi
    have := hfus (i + 1) (by omega)
    exact ⟨G, inferInstance, γ.finite_of_isFusion k hγ, inferInstance, γ, hγ, he⟩
  · rintro ⟨n, E, i₁, i₂, i₃, i₄, -, h0, hn, hstep⟩
    have key : ∀ i ≤ n, IsCyclicallyNilpotent k (E i) := by
      intro i
      induction i with
      | zero => exact fun _ => IsCyclicallyNilpotent.vec _ h0
      | succ i ih =>
        intro hi
        obtain ⟨G, _, _, _, γ, hγ, he⟩ := hstep i hi
        exact IsCyclicallyNilpotent.extension _ (E i) G γ hγ he (ih (by omega))
    exact isCyclicallyNilpotent_of_isTensorEquivalent (key n le_rfl) C hn

/-- A fusion category over an algebraically closed field is nilpotent exactly when it has a central
series: fusion subcategories `Q 0, Q 1, …, Q n`, from the whole category to one whose only simple
object is the unit object, such that `Q (i + 1)` contains `X ⊗ X*` for every simple object `X` of
`Q i`. -/
theorem isNilpotent_iff_exists_isCentralSeries :
    IsNilpotent k C ↔ ∃ (Q : ℕ → ObjectProperty C) (n : ℕ), IsCentralSeries Q n :=
  TensorCat.isNilpotent_iff_exists_isCentralSeries k C

/-- Nilpotency is a property of the Grothendieck ring: a fusion category over an algebraically
closed field is nilpotent exactly when its Grothendieck ring, with the basis of the classes of the
simple objects, is a nilpotent based ring. -/
theorem isNilpotent_iff_isNilpotent_basedRing {ι : Type x} (R : BasedRing ι (GrothendieckRing C))
    (hR : Set.range R.basis = GrothendieckRing.simpleClasses C) :
    IsNilpotent k C ↔ R.IsNilpotent := by
  rw [isNilpotent_iff_exists_isCentralSeries]
  exact FurtherNotions.exists_isCentralSeries_iff_isNilpotent_basedRing k R hR

/-- Subcategories of a nilpotent fusion category are nilpotent: every full subcategory that contains
the unit object and is closed under tensor products, direct summands (retracts) and direct sums of
two objects is nilpotent. -/
theorem isNilpotent_fullSubcategory (h : IsNilpotent k C)
    (P : ObjectProperty C) [P.IsMonoidal] [P.IsStableUnderRetracts]
    (hP : ∀ {X Y : C} (b : BinaryBicone X Y), b.IsBilimit → P X → P Y → P b.pt) :
    IsNilpotent k P.FullSubcategory :=
  have : IsThickMonoidal P := { prop_biprod := hP }
  h.fullSubcategory_of_isThickMonoidal P

/-- Quotients of a nilpotent fusion category are nilpotent: the target of a surjective tensor
functor. -/
theorem isNilpotent_of_isSurjective (h : IsNilpotent k C) {D : Type u₂} [Category.{v₂} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D] (F : C ⥤ D) [F.Monoidal]
    [F.Additive] (hF : IsSurjective k F) : IsNilpotent k D := by
  obtain ⟨Q, n, hQ⟩ := isNilpotent_iff_exists_isCentralSeries.1 h
  exact isNilpotent_iff_exists_isCentralSeries.2
    ⟨_, n, FurtherNotions.exists_isCentralSeries_of_isSurjective k F hF hQ⟩

end FusionClosed

section GradedVectorSpaces

open groupCohomology

variable {k : Type u} [Field k]

/-- For a group `G`, finite or not, and a 3-cocycle `ω`, the category `Vec_G^ω` of
`G`-graded vector spaces is nilpotent: it is graded by `G`, faithfully, and the component
of degree `1` is the vector spaces. -/
theorem isNilpotent_vecG {G : Type v₁} [Group G] (ω : mulCocycles₃ G kˣ) :
    IsNilpotent k (VecG k ω) :=
  VecG.isNilpotent ω

/-- For a cyclic group `G`, finite or not, the category `Vec_G^ω` is cyclically nilpotent. -/
theorem isCyclicallyNilpotent_vecG_of_isCyclic {G : Type v₁} [Group G] [IsCyclic G]
    (ω : mulCocycles₃ G kˣ) : IsCyclicallyNilpotent k (VecG k ω) :=
  VecG.isCyclicallyNilpotent_of_isCyclic ω

/-- The groups need not be finite: the vector spaces graded by the infinite cyclic group,
with any 3-cocycle, are nilpotent. -/
theorem isNilpotent_vecG_int (ω : mulCocycles₃ (Multiplicative ℤ) kˣ) :
    IsNilpotent k (VecG k ω) :=
  isNilpotent_vecG ω

/-- The vector spaces graded by the infinite cyclic group are cyclically nilpotent. -/
theorem isCyclicallyNilpotent_vecG_int (ω : mulCocycles₃ (Multiplicative ℤ) kˣ) :
    IsCyclicallyNilpotent k (VecG k ω) :=
  isCyclicallyNilpotent_vecG_of_isCyclic ω

/-- The vector spaces graded by an infinite group are not a fusion category: the group
grades them faithfully, and a group that grades a fusion category faithfully is finite. So
`Vec` of the infinite cyclic group is a nilpotent category outside the fusion categories. -/
theorem not_isFusion_vecG_of_infinite {G : Type v₁} [Group G] [Infinite G]
    (ω : mulCocycles₃ G kˣ) : ¬ IsFusion k (VecG k ω) := by
  intro _
  have : Finite G := finite_of_grading_of_isFusion k
    (VecG.gradingOfHom (k := k) (ω := ω) (MonoidHom.id G))
    ((VecG.gradingOfHom_isFaithful_iff _).2 Function.surjective_id)
  exact not_finite G

/-- The vector spaces graded by the infinite cyclic group are not a fusion category. -/
theorem not_isFusion_vecG_int (ω : mulCocycles₃ (Multiplicative ℤ) kˣ) :
    ¬ IsFusion k (VecG k ω) :=
  not_isFusion_vecG_of_infinite ω

/-- If a category reached from the vector spaces by faithful extensions by groups of prime
order is tensor equivalent to `Vec_G^ω`, then the group `G` is finite: every grading of
`Vec_G^ω` comes from a homomorphism of `G` to the grading group, whose kernel gives the
component of degree `1`, and a group with a finite normal subgroup of finite index is
finite. -/
theorem finite_of_isPrimeCyclicallyNilpotent_of_isTensorEquivalent_vecG
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    (h : IsPrimeCyclicallyNilpotent k C) :
    ∀ (G : Type v₂) [Group G] (ω : mulCocycles₃ G kˣ),
      IsTensorEquivalent k C (VecG k ω) → Finite G := by
  induction h with
  | vec C hC =>
    intro G _ ω e
    have := VecG.subsingleton_of_isTensorEquivalent_fgModuleCat ω (e.symm.trans_vec hC)
    infer_instance
  | extension C D Z hZ γ hγ hD _ ih =>
    intro G _ ω e
    obtain ⟨ψ, -, hψ⟩ := VecG.exists_hom_isTensorEquivalent_comap_ker ω γ e
    have hK : Finite ψ.ker := ih _ _ (hD.trans_left hψ)
    have hQ : Finite (G ⧸ ψ.ker) :=
      Finite.of_injective (QuotientGroup.kerLift ψ) (QuotientGroup.kerLift_injective ψ)
    exact Finite.of_subgroup_quotient ψ.ker

/-- For infinite groups the cyclic groups cannot be taken of prime order: the vector spaces
graded by the infinite cyclic group, which are cyclically nilpotent, are not reached from
the vector spaces by faithful extensions by groups of prime order. -/
theorem not_isPrimeCyclicallyNilpotent_vecG_int (ω : mulCocycles₃ (Multiplicative ℤ) kˣ) :
    ¬ IsPrimeCyclicallyNilpotent k (VecG k ω) := by
  intro h
  have : Finite (Multiplicative ℤ) :=
    finite_of_isPrimeCyclicallyNilpotent_of_isTensorEquivalent_vecG h _ ω
      (IsTensorEquivalent.refl k _)
  exact not_finite (Multiplicative ℤ)

/-- If a cyclically nilpotent category is tensor equivalent to `Vec_G^ω`, then the group `G`
is solvable: every grading of `Vec_G^ω` comes from a homomorphism of `G` to the grading
group, whose kernel gives the component of degree `1`, and an extension of a solvable group
by a cyclic group is solvable. -/
theorem isSolvable_of_isCyclicallyNilpotent_of_isTensorEquivalent_vecG
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    (h : IsCyclicallyNilpotent k C) :
    ∀ (G : Type v₂) [Group G] (ω : mulCocycles₃ G kˣ),
      IsTensorEquivalent k C (VecG k ω) → Group.IsSolvable G :=
  VecG.isSolvable_of_isCyclicallyNilpotent_of_isTensorEquivalent h

/-- If `Vec_G^ω` is cyclically nilpotent, then the group `G` is solvable. -/
theorem isSolvable_of_isCyclicallyNilpotent_vecG {G : Type v₁} [Group G]
    (ω : mulCocycles₃ G kˣ) (h : IsCyclicallyNilpotent k (VecG k ω)) : Group.IsSolvable G :=
  isSolvable_of_isCyclicallyNilpotent_of_isTensorEquivalent_vecG h G ω
    (IsTensorEquivalent.refl k _)

/-- For a finite solvable group `G`, the category `Vec_G^ω` is cyclically nilpotent: a
non-trivial finite solvable group maps onto a non-trivial cyclic group, which grades
`Vec_G^ω` faithfully with `Vec` of the kernel as component of degree `1`, and the kernel
is a smaller solvable group. -/
theorem isCyclicallyNilpotent_vecG_of_isSolvable {G : Type v₁} [Group G] [Finite G]
    (ω : mulCocycles₃ G kˣ) (hG : Group.IsSolvable G) :
    IsCyclicallyNilpotent k (VecG k ω) :=
  VecG.isCyclicallyNilpotent_of_isSolvable ω hG

/-- For a finite group `G`, the category `Vec_G^ω` is cyclically nilpotent exactly when `G`
is solvable, while it is always nilpotent. -/
theorem isCyclicallyNilpotent_vecG_iff {G : Type v₁} [Group G] [Finite G]
    (ω : mulCocycles₃ G kˣ) : IsCyclicallyNilpotent k (VecG k ω) ↔ Group.IsSolvable G :=
  ⟨isSolvable_of_isCyclicallyNilpotent_vecG ω, isCyclicallyNilpotent_vecG_of_isSolvable ω⟩

/-- The two notions differ: the graded vector spaces of the symmetric group on five letters,
which are nilpotent by `isNilpotent_vecG`, are not cyclically nilpotent, whatever the
3-cocycle. -/
theorem not_isCyclicallyNilpotent_vecG_perm_five
    (ω : mulCocycles₃ (Equiv.Perm (Fin 5)) kˣ) : ¬ IsCyclicallyNilpotent k (VecG k ω) :=
  fun h => Equiv.Perm.not_isSolvable_fin_5 (isSolvable_of_isCyclicallyNilpotent_vecG ω h)

end GradedVectorSpaces

end TensorCat.NilpotentSanity
