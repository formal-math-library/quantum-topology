/-
Tests for the sub-4-category of cp-rigid braided tensor categories of the Morita 4-category
of braided tensor categories.
-/
import Canon.CategoryTheory.Monoidal.Braided.Dualizability
import Canon.Lemmas.PrTensor.CenteredTorsion
import Canon.Lemmas.PrTensor.IdempotentRep
import Canon.Lemmas.PrTensor.ModuleCells
import Canon.Lemmas.PrTensor.RepBrTensCat
import Canon.Lemmas.PrTensor.RepVectCentral
import Canon.Lemmas.PrTensor.RigidBrTensClosure
import Canon.Lemmas.PrTensor.TensorHom
import Canon.PrTensor.CompactProjective.Sanity
import Canon.PrTensor.CpRigidTensorCategory.Sanity
import Canon.PrTensor.Presentation.Sanity
import Canon.PrTensor.RigidBrTens

/-!
# Tests for `RigidBrTens`

The definition-proposition of Brochier, Jordan and Snyder is proved: the three classes of
cells are closed under composition and the Deligne–Kelly product, so exactly one
sub-4-category is `RigidBrTens`.

## The classes of cells

* The category of vector spaces, its identity 1-morphism and the identity 2-morphism of that
  satisfy the three conditions; so do the modules over every commutative algebra, among
  them the dual numbers, which fail every condition of `BrFus`.
* The representations of the monoid `{1, 0}`, a braided tensor category with enough compact
  projectives, fail the condition on objects, and as a central algebra over the vector
  spaces they fail the condition on 1-morphisms: a compact projective object has no dual.
  Their identity centered bimodule category does satisfy the condition on 2-morphisms, which
  asks nothing of duals. The representations of the group with two elements satisfy the
  condition on 1-morphisms.
* The locally nilpotent modules over `k[X]`, a centered bimodule category between the identity
  1-morphisms of a cp-rigid braided tensor category, fail the condition on 2-morphisms.
* Objects and 1-morphisms have enough compact projectives, as the statement of the theorem
  in the introduction of the source repeats, and their compact projective objects have
  both duals; the conditions are compatible with the identity cells; the cells of `BrFus`
  on the first two levels satisfy them.
* The condition on 2-morphisms in the form with a small class of generators, and the
  cp-rigid braided tensor categories of `CategoryTheory.Pr` as objects here.

## A sub-4-category that is `RigidBrTens`

* It exists; its cells are described without reference to it; it is full on 3-morphisms; two
  such sub-4-categories are equal.
* The composites and the products of its cells are cells of it, with no sub-4-category
  assumed: a composite of two cp-rigid central algebras over a cp-rigid braided tensor
  category is cp-rigid, and so is a product; centered bimodule categories with enough compact
  projectives compose to such, along a 1-morphism and along an object.
* The description of the statement in the introduction of the source gives it back.
* It contains the modules over every commutative algebra and tensoring with every vector
  space, and neither the braided tensor category nor the central algebra of the
  representations of the monoid `{1, 0}`; so it is not `BrTens`. It is not `BrFus`, and it
  contains the objects and the 1-morphisms of `BrFus`.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace SubBrTens

variable {k : Type u} [Field k]

/-! ### The classes of cells -/

section Cells

/-- The category of vector spaces, its identity 1-morphism and the identity 2-morphism of
that satisfy the conditions on the objects, the 1-morphisms and the 2-morphisms of
`RigidBrTens`. -/
theorem IsRigidBrTens.isObj_and_isOne_and_isTwo_vect :
    IsRigidBrTens.IsObj (BrTensCat.vect k) ∧
      IsRigidBrTens.IsOne (CentralAlg.regular (BrTensCat.vect k)) ∧
      IsRigidBrTens.IsTwo (CenteredBimod.regular (CentralAlg.regular (BrTensCat.vect k))) :=
  ⟨PrTensorLemmas.isCpRigid_moduleCat k, PrTensorLemmas.isCpRigid_moduleCat k,
    hasEnoughCompactProjectives_moduleCat k⟩

variable (k) in
/-- The modules over a commutative `k`-algebra `R`, their identity 1-morphism and the
identity 2-morphism of that satisfy the three conditions of `RigidBrTens`, whatever `R`
is: the finitely generated projective modules have duals. -/
theorem IsRigidBrTens.isObj_and_isOne_and_isTwo_moduleBrTensCat (R : Type u) [CommRing R]
    [Algebra k R] :
    IsRigidBrTens.IsObj (PrTensorLemmas.moduleBrTensCat k R) ∧
      IsRigidBrTens.IsOne (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k R)) ∧
      IsRigidBrTens.IsTwo (CenteredBimod.regular
        (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k R))) :=
  ⟨PrTensorLemmas.isCpRigid_moduleCat_algebra k R,
    PrTensorLemmas.isCpRigid_moduleCat_algebra k R,
    hasEnoughCompactProjectives_moduleCat_algebra k R⟩

variable (k) in
/-- The modules over the dual numbers `k[ε]` satisfy the conditions of `RigidBrTens` on
objects, 1-morphisms and 2-morphisms and fail those of `BrFus`: cp-rigidity does not ask
for semisimplicity. -/
theorem IsRigidBrTens.isObj_and_not_isBrFus_isObj_moduleBrTensCat_dualNumber :
    (IsRigidBrTens.IsObj (PrTensorLemmas.moduleBrTensCat k (DualNumber k)) ∧
        ¬ IsBrFus.IsObj (PrTensorLemmas.moduleBrTensCat k (DualNumber k))) ∧
      (IsRigidBrTens.IsOne
          (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k (DualNumber k))) ∧
        ¬ IsBrFus.IsOne
          (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k (DualNumber k)))) ∧
      IsRigidBrTens.IsTwo (CenteredBimod.regular
          (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k (DualNumber k)))) ∧
        ¬ IsBrFus.IsTwo (CenteredBimod.regular
          (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k (DualNumber k)))) :=
  have h := IsRigidBrTens.isObj_and_isOne_and_isTwo_moduleBrTensCat k (DualNumber k)
  have h' := IsBrFus.not_isObj_and_not_isOne_and_not_isTwo_moduleBrTensCat_dualNumber (k := k)
  ⟨⟨h.1, h'.1⟩, ⟨h.2.1, h'.2.1⟩, h.2.2, h'.2.2⟩

variable (k) in
/-- The representations of the monoid with the two elements `1` and `0`, a braided tensor
category with enough compact projectives, fail the condition on the objects of
`RigidBrTens`: the line on which `0` acts by zero is compact projective and has no dual. -/
theorem IsRigidBrTens.not_isObj_repBrTensCat_withZero_unit :
    HasEnoughCompactProjectives k (PrTensorLemmas.repBrTensCat k (WithZero Unit)).carrier ∧
      ¬ IsRigidBrTens.IsObj (PrTensorLemmas.repBrTensCat k (WithZero Unit)) :=
  ⟨PrTensorLemmas.hasEnoughCompactProjectives_action_withZero_unit k,
    not_isCpRigid_action_withZero_unit k⟩

variable (k) in
/-- The representations of the monoid with the two elements `1` and `0`, as a central
algebra over the vector spaces on both sides, fail the condition on the 1-morphisms of
`RigidBrTens`, although their source and their target are cp-rigid; their identity centered
bimodule category satisfies the condition on 2-morphisms, which asks nothing of duals. -/
theorem IsRigidBrTens.not_isOne_and_isTwo_repVectCentralAlg_withZero_unit :
    ¬ IsRigidBrTens.IsOne (PrTensorLemmas.repVectCentralAlg k (WithZero Unit)) ∧
      IsRigidBrTens.IsTwo
        (CenteredBimod.regular (PrTensorLemmas.repVectCentralAlg k (WithZero Unit))) :=
  ⟨not_isCpRigid_action_withZero_unit k,
    PrTensorLemmas.hasEnoughCompactProjectives_action_withZero_unit k⟩

variable (k) in
/-- When `2 ≠ 0` in `k`, the representations of the group with two elements, as a central
algebra over the vector spaces on both sides, satisfy the condition on the 1-morphisms of
`RigidBrTens`. -/
theorem IsRigidBrTens.isOne_repVectCentralAlg_units_int [NeZero (2 : k)] :
    IsRigidBrTens.IsOne (PrTensorLemmas.repVectCentralAlg k ℤˣ) :=
  isCpRigid_action_units_int k

variable (k) in
/-- The condition on 2-morphisms is a real one: the locally nilpotent modules over `k[X]` are
a centered bimodule category between the identity 1-morphisms of the braided tensor category
of all modules over `k[X]`, which satisfy the conditions on objects and 1-morphisms, and
they fail the condition on 2-morphisms. -/
theorem IsRigidBrTens.exists_not_isTwo :
    ∃ (A : BrTensCat k) (M : CenteredBimod (CentralAlg.regular A) (CentralAlg.regular A)),
      IsRigidBrTens.IsObj A ∧ IsRigidBrTens.IsOne (CentralAlg.regular A) ∧
        ¬ IsRigidBrTens.IsTwo M :=
  have ⟨M, hM⟩ := PrTensorLemmas.exists_torsionBimod k
  have h := IsRigidBrTens.isObj_and_isOne_and_isTwo_moduleBrTensCat k (Polynomial k)
  ⟨_, M, h.1, h.2.1, hM⟩

/-- A braided tensor category that satisfies the condition on the objects of `RigidBrTens`
has enough compact projectives, and each of its compact projective objects has a right
dual and a left dual. -/
theorem IsRigidBrTens.IsObj.hasEnoughCompactProjectives_and_nonempty_hasDual {X : BrTensCat k}
    (h : IsRigidBrTens.IsObj X) :
    HasEnoughCompactProjectives k X.carrier ∧
      ∀ x : X.carrier, IsCompactProjective k x →
        Nonempty (HasRightDual x) ∧ Nonempty (HasLeftDual x) :=
  ⟨h.hasEnoughCompactProjectives, fun x hx =>
    ⟨h.hasRightDual_of_isCompactProjective x hx, h.hasLeftDual_of_isCompactProjective x hx⟩⟩

/-- A central algebra that satisfies the condition on the 1-morphisms of `RigidBrTens` has
enough compact projectives, and each of its compact projective objects has a right dual and
a left dual. -/
theorem IsRigidBrTens.IsOne.hasEnoughCompactProjectives_and_nonempty_hasDual
    {A B : BrTensCat k} {C : CentralAlg A B} (h : IsRigidBrTens.IsOne C) :
    HasEnoughCompactProjectives k C.carrier ∧
      ∀ x : C.carrier, IsCompactProjective k x →
        Nonempty (HasRightDual x) ∧ Nonempty (HasLeftDual x) :=
  ⟨h.hasEnoughCompactProjectives, fun x hx =>
    ⟨h.hasRightDual_of_isCompactProjective x hx, h.hasLeftDual_of_isCompactProjective x hx⟩⟩

/-- The three conditions are compatible with the laws on identity cells: the identity
1-morphism of a braided tensor category that satisfies the condition on objects satisfies
the condition on 1-morphisms, and the identity centered bimodule category of a central
algebra that satisfies the condition on 1-morphisms satisfies the condition on
2-morphisms. -/
theorem IsRigidBrTens.isOne_regular_and_isTwo_regular {A B : BrTensCat k} (C : CentralAlg A B) :
    (IsRigidBrTens.IsObj A → IsRigidBrTens.IsOne (CentralAlg.regular A)) ∧
      (IsRigidBrTens.IsOne C → IsRigidBrTens.IsTwo (CenteredBimod.regular C)) :=
  ⟨fun h => h, fun h => h.hasEnoughCompactProjectives⟩

/-- The cells of `BrFus` on the first two levels are cells of `RigidBrTens`: a braided
fusion category is cp-rigid, and so is a multifusion central algebra. -/
theorem IsRigidBrTens.isObj_and_isOne_of_isBrFus {A B : BrTensCat k} (C : CentralAlg A B) :
    (IsBrFus.IsObj A → IsRigidBrTens.IsObj A) ∧ (IsBrFus.IsOne C → IsRigidBrTens.IsOne C) :=
  ⟨fun h => h.1.2.1.1, fun h => h.1⟩

/-- The condition on the 2-morphisms of `RigidBrTens` in the form with a class of
generators: the centered bimodule category has all small colimits, and some essentially
small class of compact projective objects generates it under small colimits. -/
theorem IsRigidBrTens.isTwo_iff_exists_objectProperty {A B : BrTensCat k}
    {C D : CentralAlg A B} (M : CenteredBimod C D) :
    IsRigidBrTens.IsTwo M ↔
      HasColimitsOfSize.{u, u} M.carrier ∧
        ∃ P : ObjectProperty M.carrier, ObjectProperty.Small.{u} P ∧
          (∀ m, P m → IsCompactProjective k m) ∧
            P.colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤ := by
  constructor
  · rintro ⟨hc, ι, G, hG, hclosure⟩
    exact ⟨hc, ObjectProperty.ofObj G, inferInstance, fun m hm => by
      obtain ⟨i⟩ := hm
      exact hG i, hclosure⟩
  · rintro ⟨hc, P, hP, hcp, hclosure⟩
    have : Small.{u} (Subtype P) := hP
    refine ⟨hc, Shrink.{u} (Subtype P), fun i => ((equivShrink (Subtype P)).symm i).1,
      fun i => hcp _ ((equivShrink (Subtype P)).symm i).2, ?_⟩
    have hPG : ObjectProperty.ofObj (fun i : Shrink.{u} (Subtype P) =>
        ((equivShrink (Subtype P)).symm i).1) = P := by
      ext m
      rw [ObjectProperty.ofObj_iff]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ ((equivShrink (Subtype P)).symm i).2,
        fun hm => ⟨equivShrink (Subtype P) ⟨m, hm⟩, by simp⟩⟩
    rw [hPG]
    exact hclosure

/-- A braided tensor category of `CategoryTheory.Pr` that is cp-rigid there, read as a
braided tensor category of the presentable setting, satisfies the condition on the objects
of `RigidBrTens`. -/
theorem IsRigidBrTens.isObj_of_pr_isCPRigid
    (A : CategoryTheory.Pr.{u, u, u + 1} k) [MonoidalCategory A] [BraidedCategory A]
    [CategoryTheory.Pr.IsTensorCategory k A] (hA : CategoryTheory.Pr.IsCPRigid A) :
    ∃ h : IsPrTensor k A, IsRigidBrTens.IsObj ({ carrier := A, isPrTensor := h } : BrTensCat k) :=
  have h : IsCpRigid k A :=
    (isCpRigidTensorCategory_iff_isCpRigid k A).1
      ((pr_isCPRigid_iff_isCpRigidTensorCategory k A).1 hA)
  ⟨h.toIsPrTensor, h⟩

end Cells

/-! ### A sub-4-category that is `RigidBrTens` -/

section Sub

variable {S T : SubBrTens k}

/-- In `RigidBrTens` a braided tensor category is an object exactly when it is cp-rigid. -/
theorem IsRigidBrTens.obj_iff (hS : S.IsRigidBrTens) (X : BrTensCat k) :
    S.obj X ↔ IsCpRigid k X.carrier :=
  hS.1 X

/-- In `RigidBrTens` a central algebra is a 1-morphism exactly when its source, its target
and its own tensor category are cp-rigid. -/
theorem IsRigidBrTens.one_iff (hS : S.IsRigidBrTens) {A B : BrTensCat k} (C : CentralAlg A B) :
    S.one C ↔ IsCpRigid k A.carrier ∧ IsCpRigid k B.carrier ∧ IsCpRigid k C.carrier :=
  ⟨fun h => ⟨(hS.1 A).1 (S.obj_source h), (hS.1 B).1 (S.obj_target h),
      (hS.2.1 (X := ⟨A, S.obj_source h⟩) (Y := ⟨B, S.obj_target h⟩) C).1 h⟩,
    fun h => (hS.2.1 (X := ⟨A, (hS.1 A).2 h.1⟩) (Y := ⟨B, (hS.1 B).2 h.2.1⟩) C).2 h.2.2⟩

/-- In `RigidBrTens` a centered bimodule category is a 2-morphism exactly when its source
and its target are 1-morphisms and it has enough compact projectives. -/
theorem IsRigidBrTens.two_iff (hS : S.IsRigidBrTens) {A B : BrTensCat k} {C D : CentralAlg A B}
    (M : CenteredBimod C D) :
    S.two M ↔ S.one C ∧ S.one D ∧ HasEnoughCompactProjectives k M.carrier :=
  ⟨fun h => ⟨S.one_source h, S.one_target h,
      (hS.2.2.1 (X := ⟨A, S.obj_source (S.one_source h)⟩)
        (Y := ⟨B, S.obj_target (S.one_source h)⟩) (C := ⟨C, S.one_source h⟩)
        (D := ⟨D, S.one_target h⟩) M).1 h⟩,
    fun h => (hS.2.2.1 (X := ⟨A, S.obj_source h.1⟩) (Y := ⟨B, S.obj_target h.1⟩)
      (C := ⟨C, h.1⟩) (D := ⟨D, h.2.1⟩) M).2 h.2.2⟩

/-- `RigidBrTens` is full on 3-morphisms: a centered bimodule functor is a 3-morphism
exactly when its source and its target are 2-morphisms. -/
theorem IsRigidBrTens.three_iff (hS : S.IsRigidBrTens) {A B : BrTensCat k}
    {C D : CentralAlg A B} {M N : CenteredBimod C D} (f : M ⟶ N) :
    S.three f ↔ S.two M ∧ S.two N :=
  ⟨fun h => ⟨S.two_source h, S.two_target h⟩,
    fun h => hS.2.2.2 (X := ⟨A, S.obj_source (S.one_source h.1)⟩)
      (Y := ⟨B, S.obj_target (S.one_source h.1)⟩) (C := ⟨C, S.one_source h.1⟩)
      (D := ⟨D, S.one_target h.1⟩) (M := ⟨M, h.1⟩) (N := ⟨N, h.2⟩) f⟩

/-- `RigidBrTens` is determined by its description: two sub-4-categories that both are
`RigidBrTens` are equal. -/
theorem IsRigidBrTens.unique (hS : S.IsRigidBrTens) (hT : T.IsRigidBrTens) : S = T := by
  have h₀ : ∀ X : BrTensCat k, S.obj X ↔ T.obj X := fun X => (hS.1 X).trans (hT.1 X).symm
  have h₁ : ∀ {A B : BrTensCat k} (C : CentralAlg A B), S.one C ↔ T.one C :=
    fun C => (hS.one_iff C).trans (hT.one_iff C).symm
  have h₂ : ∀ {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D),
      S.two M ↔ T.two M := fun M => by
    rw [hS.two_iff, hT.two_iff, h₁, h₁]
  have h₃ : ∀ {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D}
      (f : M ⟶ N), S.three f ↔ T.three f := fun f => by
    rw [hS.three_iff, hT.three_iff, h₂, h₂]
  exact ext h₀ h₁ h₂ h₃

variable (k) in
/-- The modules over every commutative `k`-algebra `R` are an object of `RigidBrTens`, and
their identity 1-morphism and its identity 2-morphism are cells of it. -/
theorem IsRigidBrTens.obj_and_one_and_two_moduleBrTensCat (hS : S.IsRigidBrTens) (R : Type u)
    [CommRing R] [Algebra k R] :
    S.obj (PrTensorLemmas.moduleBrTensCat k R) ∧
      S.one (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k R)) ∧
      S.two (CenteredBimod.regular (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k R))) :=
  have h := (hS.obj_iff _).2 (PrTensorLemmas.isCpRigid_moduleCat_algebra k R)
  ⟨h, S.one_regular h, S.two_regular (S.one_regular h)⟩

/-- The representations of the monoid with the two elements `1` and `0` are an object of
`BrTens` and not of `RigidBrTens`. -/
theorem IsRigidBrTens.not_obj_repBrTensCat_withZero_unit (hS : S.IsRigidBrTens) :
    (⊤ : SubBrTens k).obj (PrTensorLemmas.repBrTensCat k (WithZero Unit)) ∧
      ¬ S.obj (PrTensorLemmas.repBrTensCat k (WithZero Unit)) :=
  ⟨trivial, fun h => not_isCpRigid_action_withZero_unit k ((hS.obj_iff _).1 h)⟩

/-- The representations of the monoid with the two elements `1` and `0`, as a central
algebra over the vector spaces on both sides, are a 1-morphism of `BrTens` between objects
of `RigidBrTens` that is not a 1-morphism of `RigidBrTens`; so their identity centered
bimodule category, which has enough compact projectives, is not a 2-morphism of it. -/
theorem IsRigidBrTens.not_one_and_not_two_repVectCentralAlg_withZero_unit
    (hS : S.IsRigidBrTens) :
    (⊤ : SubBrTens k).one (PrTensorLemmas.repVectCentralAlg k (WithZero Unit)) ∧
      ¬ S.one (PrTensorLemmas.repVectCentralAlg k (WithZero Unit)) ∧
      ¬ S.two (CenteredBimod.regular (PrTensorLemmas.repVectCentralAlg k (WithZero Unit))) :=
  have h : ¬ S.one (PrTensorLemmas.repVectCentralAlg k (WithZero Unit)) := fun h =>
    not_isCpRigid_action_withZero_unit k ((hS.one_iff _).1 h).2.2
  ⟨trivial, h, fun h2 => h (S.one_source h2)⟩

/-- When `2 ≠ 0` in `k`, the representations of the group with two elements, as a central
algebra over the vector spaces on both sides, are a 1-morphism of `RigidBrTens`. -/
theorem IsRigidBrTens.one_repVectCentralAlg_units_int [NeZero (2 : k)] (hS : S.IsRigidBrTens) :
    S.one (PrTensorLemmas.repVectCentralAlg k ℤˣ) :=
  (hS.one_iff _).2 ⟨PrTensorLemmas.isCpRigid_moduleCat k, PrTensorLemmas.isCpRigid_moduleCat k,
    isCpRigid_action_units_int k⟩

/-- Tensoring with any vector space `V`, finite-dimensional or not, is a 3-morphism of
`RigidBrTens`, from the identity 2-morphism of the identity 1-morphism of the category of
vector spaces to itself. -/
theorem IsRigidBrTens.three_tensorCenteredHom (hS : S.IsRigidBrTens) (V : ModuleCat.{u} k) :
    S.three (PrTensorLemmas.tensorCenteredHom V) :=
  (hS.three_iff _).2 ⟨(regular_vect S).2.2.1, (regular_vect S).2.2.1⟩

/-- `BrTens` itself is not `RigidBrTens`: the representations of the monoid with the two
elements `1` and `0` are a braided tensor category that is not cp-rigid. -/
theorem not_isRigidBrTens_top : ¬ (⊤ : SubBrTens k).IsRigidBrTens := fun h =>
  h.not_obj_repBrTensCat_withZero_unit.2 trivial

/-- `RigidBrTens` is a proper sub-4-category of `BrTens`. -/
theorem IsRigidBrTens.ne_top (hS : S.IsRigidBrTens) : S ≠ ⊤ := fun h =>
  not_isRigidBrTens_top (h ▸ hS)

/-- `RigidBrTens` is not `BrFus`: the modules over `k × k` are an object of the first and
not of the second. -/
theorem IsRigidBrTens.not_isBrFus (hS : S.IsRigidBrTens) : ¬ S.IsBrFus := fun h =>
  PrTensorLemmas.not_bijective_algebraMap_prod k
    ((h.obj_moduleBrTensCat_iff k (k × k)).1 (hS.obj_and_one_and_two_moduleBrTensCat k (k × k)).1)

/-- The objects and the 1-morphisms of `BrFus` are objects and 1-morphisms of
`RigidBrTens`. -/
theorem IsRigidBrTens.obj_and_one_of_isBrFus (hS : S.IsRigidBrTens) (hT : T.IsBrFus)
    {A B : BrTensCat k} (C : CentralAlg A B) :
    (T.obj A → S.obj A) ∧ (T.one C → S.one C) :=
  ⟨fun h => (hS.obj_iff A).2 ((hT.obj_iff A).1 h).1.2.1.1, fun h =>
    have h' := (hT.one_iff C).1 h
    (hS.one_iff C).2 ⟨h'.1.1.2.1.1, h'.2.1.1.2.1.1, h'.2.2.1⟩⟩

/-- Brochier, Jordan and Snyder, Definition-Proposition 4.7 and Theorem 1.9: over every
field exactly one sub-4-category of `BrTens` is `RigidBrTens`. -/
theorem IsRigidBrTens.existsUnique : ∃! S : SubBrTens k, S.IsRigidBrTens :=
  ⟨PrTensorLemmas.rigidBrTens k, PrTensorLemmas.isRigidBrTens_rigidBrTens k,
    fun _ hT => hT.unique (PrTensorLemmas.isRigidBrTens_rigidBrTens k)⟩

variable (k) in
/-- `RigidBrTens` has content with nothing assumed: there is such a sub-4-category, it
contains the modules over the dual numbers with their identity 1- and 2-morphisms, and not the
representations of the monoid `{1, 0}`, so it is neither `BrTens` nor `BrFus`. -/
theorem IsRigidBrTens.exists_obj_and_not_obj :
    ∃ S : SubBrTens k, S.IsRigidBrTens ∧
      S.obj (PrTensorLemmas.moduleBrTensCat k (DualNumber k)) ∧
      S.one (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k (DualNumber k))) ∧
      S.two (CenteredBimod.regular
        (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k (DualNumber k)))) ∧
      ¬ S.obj (PrTensorLemmas.repBrTensCat k (WithZero Unit)) ∧
      ¬ S.one (PrTensorLemmas.repVectCentralAlg k (WithZero Unit)) ∧
      S ≠ ⊤ ∧ ¬ S.IsBrFus :=
  have h := PrTensorLemmas.isRigidBrTens_rigidBrTens k
  have h' := h.obj_and_one_and_two_moduleBrTensCat k (DualNumber k)
  ⟨_, h, h'.1, h'.2.1, h'.2.2, h.not_obj_repBrTensCat_withZero_unit.2,
    h.not_one_and_not_two_repVectCentralAlg_withZero_unit.2.1, h.ne_top, h.not_isBrFus⟩

variable (k) in
/-- With nothing assumed, `RigidBrTens` is not full on 2-morphisms: the locally nilpotent
modules over `k[X]` are a 2-morphism of `BrTens` between two of its 1-morphisms and not one
of its 2-morphisms. -/
theorem IsRigidBrTens.exists_one_and_not_two :
    ∃ S : SubBrTens k, S.IsRigidBrTens ∧
      ∃ (A : BrTensCat k) (M : CenteredBimod (CentralAlg.regular A) (CentralAlg.regular A)),
        S.one (CentralAlg.regular A) ∧ ¬ S.two M :=
  have h := PrTensorLemmas.isRigidBrTens_rigidBrTens k
  have ⟨A, M, hA, _, hM⟩ := IsRigidBrTens.exists_not_isTwo k
  ⟨_, h, A, M, SubBrTens.one_regular _ ((h.obj_iff A).2 hA),
    fun hS => hM ((h.two_iff M).1 hS).2.2⟩

variable (k) in
/-- With nothing assumed, `RigidBrTens` is full on 3-morphisms: tensoring with the vector
space of finitely supported sequences, which does not preserve compact objects, is one of
its 3-morphisms. -/
theorem IsRigidBrTens.exists_three_tensorCenteredHom :
    ∃ S : SubBrTens k, S.IsRigidBrTens ∧
      S.three (PrTensorLemmas.tensorCenteredHom (ModuleCat.of k (ULift.{u} ℕ →₀ k))) :=
  have h := PrTensorLemmas.isRigidBrTens_rigidBrTens k
  ⟨_, h, h.three_tensorCenteredHom _⟩

/-- Closure of the objects under the monoidal product, with no sub-4-category assumed: a
Deligne–Kelly product of two cp-rigid braided tensor categories is cp-rigid. -/
theorem IsRigidBrTens.isObj_product {X Y P : BrTensCat k} (T : BrTensCat.Product X Y P)
    (hX : IsRigidBrTens.IsObj X) (hY : IsRigidBrTens.IsObj Y) : IsRigidBrTens.IsObj P :=
  have h := PrTensorLemmas.isRigidBrTens_rigidBrTens k
  (h.obj_iff P).1 ((PrTensorLemmas.rigidBrTens k).obj_product T ((h.obj_iff X).2 hX)
    ((h.obj_iff Y).2 hY))

/-- Closure of the 1-morphisms under composition, with no sub-4-category assumed: a composite
of two cp-rigid central algebras between cp-rigid braided tensor categories is cp-rigid. -/
theorem IsRigidBrTens.isOne_composite {X Y Z : BrTensCat k} {C : CentralAlg X Y}
    {D : CentralAlg Y Z} {E : CentralAlg X Z} (c : CentralAlg.Composite C D E)
    (hX : IsRigidBrTens.IsObj X) (hY : IsRigidBrTens.IsObj Y) (hZ : IsRigidBrTens.IsObj Z)
    (hC : IsRigidBrTens.IsOne C) (hD : IsRigidBrTens.IsOne D) : IsRigidBrTens.IsOne E :=
  have h := PrTensorLemmas.isRigidBrTens_rigidBrTens k
  ((h.one_iff E).1 ((PrTensorLemmas.rigidBrTens k).one_composite c
    ((h.one_iff C).2 ⟨hX, hY, hC⟩) ((h.one_iff D).2 ⟨hY, hZ, hD⟩))).2.2

/-- Closure of the 2-morphisms under composition along a 1-morphism, with no sub-4-category
assumed: over a cp-rigid central algebra the composite of two centered bimodule categories
with enough compact projectives has enough compact projectives. -/
theorem IsRigidBrTens.isTwo_composite {X Y : BrTensCat k} {C D E : CentralAlg X Y}
    {M : CenteredBimod C D} {N : CenteredBimod D E} {Q : CenteredBimod C E}
    (c : CenteredBimod.Composite M N Q) (hX : IsRigidBrTens.IsObj X)
    (hY : IsRigidBrTens.IsObj Y) (hC : IsRigidBrTens.IsOne C) (hD : IsRigidBrTens.IsOne D)
    (hE : IsRigidBrTens.IsOne E) (hM : IsRigidBrTens.IsTwo M) (hN : IsRigidBrTens.IsTwo N) :
    IsRigidBrTens.IsTwo Q :=
  have h := PrTensorLemmas.isRigidBrTens_rigidBrTens k
  have h₁ {F : CentralAlg X Y} (hF : IsRigidBrTens.IsOne F) := (h.one_iff F).2 ⟨hX, hY, hF⟩
  ((h.two_iff Q).1 ((PrTensorLemmas.rigidBrTens k).two_composite c
    ((h.two_iff M).2 ⟨h₁ hC, h₁ hD, hM⟩) ((h.two_iff N).2 ⟨h₁ hD, h₁ hE, hN⟩))).2.2

/-- The statement of the theorem in the introduction of the source, which repeats that objects
and 1-morphisms have enough compact projectives, describes the same sub-4-category. -/
theorem IsRigidBrTens.iff_enoughCompactProjectives :
    S.IsRigidBrTens ↔
      (∀ X : BrTensCat k, S.obj X ↔
        IsCpRigid k X.carrier ∧ HasEnoughCompactProjectives k X.carrier) ∧
      (∀ {A B : BrTensCat k} (C : CentralAlg A B), S.one C ↔
        S.obj A ∧ S.obj B ∧ IsCpRigid k C.carrier ∧ HasEnoughCompactProjectives k C.carrier) ∧
      (∀ {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D), S.two M ↔
        S.one C ∧ S.one D ∧ HasEnoughCompactProjectives k M.carrier) ∧
      ∀ {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D} (f : M ⟶ N),
        S.three f ↔ S.two M ∧ S.two N := by
  constructor
  · intro h
    refine ⟨fun X => (h.obj_iff X).trans ⟨fun hX => ⟨hX, hX.hasEnoughCompactProjectives⟩,
      fun hX => hX.1⟩, fun {A B} C => ?_, fun M => h.two_iff M, fun f => h.three_iff f⟩
    rw [h.one_iff, h.obj_iff, h.obj_iff]
    exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃, h₃.hasEnoughCompactProjectives⟩,
      fun ⟨h₁, h₂, h₃, _⟩ => ⟨h₁, h₂, h₃⟩⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    exact ⟨fun X => (h₀ X).trans ⟨fun hX => hX.1,
        fun hX => ⟨hX, hX.hasEnoughCompactProjectives⟩⟩,
      fun {X Y} C => (h₁ C).trans ⟨fun h => h.2.2.1,
        fun h => ⟨X.2, Y.2, h, h.hasEnoughCompactProjectives⟩⟩,
      fun {_ _ C D} M => (h₂ M).trans ⟨fun h => h.2.2, fun h => ⟨C.2, D.2, h⟩⟩,
      fun {_ _ _ _ M N} f => (h₃ f).2 ⟨M.2, N.2⟩⟩

end Sub

end SubBrTens

end PrTensor
