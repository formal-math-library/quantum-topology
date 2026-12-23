import Canon.RingTheory.Coalgebra.GrouplikeElement
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for grouplike elements

* A grouplike element has counit `1`, and the notion agrees with Mathlib's `IsGroupLikeElem`.
* In a bialgebra the unit is grouplike and products of grouplike elements are grouplike; in a
  Hopf algebra the antipode of a grouplike element is its inverse; distinct grouplike elements
  are linearly independent.
* In the group algebra `F[G]` the grouplike elements are exactly the elements of `G`; a sum of
  two group elements, a multiple of a group element by a scalar other than `1`, and `0` are not
  grouplike.  In `F` itself the only grouplike element is `1`.
-/

namespace IsGrouplikeSanity

open Coalgebra TensorProduct

section Coalgebras

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A] [Coalgebra F A]

/-- Property. The counit of a grouplike element is `1`. -/
theorem counit_eq_one {w : A} (hw : IsGrouplike F w) : counit (R := F) w = 1 := by
  have h := congrArg (TensorProduct.lid F A) (Coalgebra.rTensor_counit_comul (R := F) w)
  rw [hw.2, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
    one_smul] at h
  have h' : (counit (R := F) w - 1) • w = 0 := by rw [sub_smul, h, one_smul, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right hw.1)

/-- Property. An element is grouplike exactly when it is group-like in Mathlib's sense, that is,
when its counit is `1` and its comultiplication is its tensor square. -/
theorem iff_isGroupLikeElem (w : A) : IsGrouplike F w ↔ IsGroupLikeElem F w :=
  ⟨fun hw => ⟨counit_eq_one hw, hw.2⟩, fun hw => ⟨hw.ne_zero, hw.comul_eq_tmul_self⟩⟩

/-- Non-example. The zero element is not grouplike. -/
theorem not_zero : ¬ IsGrouplike F (0 : A) :=
  fun h => h.1 rfl

/-- Property. Distinct grouplike elements are linearly independent. -/
theorem linearIndepOn : LinearIndepOn F id {w : A | IsGrouplike F w} := by
  have h : {w : A | IsGrouplike F w} = {w : A | IsGroupLikeElem F w} :=
    Set.ext fun w => iff_isGroupLikeElem w
  rw [h]
  exact linearIndepOn_isGroupLikeElem

/-- Non-example. A multiple `c • w` of a grouplike element `w` by a scalar `c ≠ 1` is not
grouplike. -/
theorem not_smul {w : A} (hw : IsGrouplike F w) {c : F} (hc : c ≠ 1) :
    ¬ IsGrouplike F (c • w) := by
  intro h
  have h1 := counit_eq_one h
  rw [map_smul, counit_eq_one hw, smul_eq_mul, mul_one] at h1
  exact hc h1

/-- Value. In the field `F`, as a coalgebra over itself, the only grouplike element is `1`. -/
theorem self_iff (r : F) : IsGrouplike F r ↔ r = 1 := by
  rw [iff_isGroupLikeElem, isGroupLikeElem_self]

end Coalgebras

section Bialgebras

variable {F A : Type*} [Field F] [Ring A] [Bialgebra F A]

/-- Example. The unit of a bialgebra is grouplike. -/
theorem one [Nontrivial A] : IsGrouplike F (1 : A) :=
  ⟨one_ne_zero, Bialgebra.comul_one⟩

/-- Property. The product of two grouplike elements of a bialgebra is grouplike. -/
theorem mul {v w : A} (hv : IsGrouplike F v) (hw : IsGrouplike F w) : IsGrouplike F (v * w) :=
  (iff_isGroupLikeElem _).2 (((iff_isGroupLikeElem v).1 hv).mul ((iff_isGroupLikeElem w).1 hw))

end Bialgebras

section HopfAlgebras

variable {F A : Type*} [Field F] [Ring A] [HopfAlgebra F A]

/-- Property. In a Hopf algebra over a field, the setting of the sources, an element `w` is
grouplike exactly when it is nonzero and `Δ w = w ⊗ w`. -/
theorem iff_of_hopfAlgebra (w : A) :
    IsGrouplike F w ↔ w ≠ 0 ∧ comul (R := F) w = w ⊗ₜ[F] w :=
  Iff.rfl

/-- Property. In a Hopf algebra the antipode of a grouplike element is its inverse. -/
theorem antipode_mul_cancel {w : A} (hw : IsGrouplike F w) :
    HopfAlgebra.antipode F w * w = 1 ∧ w * HopfAlgebra.antipode F w = 1 :=
  ⟨((iff_isGroupLikeElem w).1 hw).antipode_mul_cancel,
    ((iff_isGroupLikeElem w).1 hw).mul_antipode_cancel⟩

/-- Property. In a Hopf algebra the antipode of a grouplike element is grouplike. -/
theorem antipode {w : A} (hw : IsGrouplike F w) : IsGrouplike F (HopfAlgebra.antipode F w) :=
  (iff_isGroupLikeElem _).2 ((iff_isGroupLikeElem w).1 hw).antipode

end HopfAlgebras

section GroupAlgebras

variable {F G : Type*} [Field F] [Group G]

/-- Example. In the group algebra `F[G]`, a Hopf algebra over `F`, every element of the group is
grouplike. -/
theorem of (g : G) : IsGrouplike F (MonoidAlgebra.of F G g) :=
  (iff_isGroupLikeElem _).2 (MonoidAlgebra.isGroupLikeElem_of g)

/-- Value. The grouplike elements of the group algebra `F[G]` are exactly the elements of
the group. -/
theorem monoidAlgebra_iff (x : MonoidAlgebra F G) :
    IsGrouplike F x ↔ x ∈ Set.range (MonoidAlgebra.of F G) := by
  rw [iff_isGroupLikeElem, MonoidAlgebra.isGroupLikeElem_iff_mem_range_of]

/-- Non-example. The sum of two elements of the group is not grouplike in the group algebra:
its counit is `1 + 1`. -/
theorem not_of_add_of (g h : G) :
    ¬ IsGrouplike F (MonoidAlgebra.of F G g + MonoidAlgebra.of F G h) := by
  intro hgh
  have h1 := counit_eq_one hgh
  rw [map_add, counit_eq_one (of g), counit_eq_one (of h)] at h1
  exact one_ne_zero (add_eq_left.1 h1)

end GroupAlgebras

section Rational

/-- Example. In the rational group algebra of the cyclic group of order three, the generator is
grouplike. -/
theorem of_zmod_three :
    IsGrouplike ℚ (MonoidAlgebra.of ℚ (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1)) :=
  of _

/-- Non-example. Twice the generator is not grouplike in the rational group algebra of the
cyclic group of order three. -/
theorem not_two_smul_of_zmod_three :
    ¬ IsGrouplike ℚ
      ((2 : ℚ) • MonoidAlgebra.of ℚ (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1)) :=
  not_smul (of _) (by norm_num)

/-- Non-example. The zero element of the rational group algebra of the cyclic group of order
three is not grouplike. -/
theorem not_zero_zmod_three :
    ¬ IsGrouplike ℚ (0 : MonoidAlgebra ℚ (Multiplicative (ZMod 3))) :=
  not_zero

end Rational

end IsGrouplikeSanity
