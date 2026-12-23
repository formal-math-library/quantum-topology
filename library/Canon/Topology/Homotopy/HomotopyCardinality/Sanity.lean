import Canon.Topology.Homotopy.HomotopyCardinality
import Canon.Topology.Homotopy.FiniteGroupoid.Sanity
import Canon.Lemmas.HomotopyGroup.BasepointChange
import Canon.Lemmas.SSet.CocycleSpaceHomotopy
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Tests for the homotopy cardinality

* The weight does not depend on the point in its path component, so the choice made by the
  cardinality is harmless; only finitely many factors differ from `1` on π-finite spaces.
* A finite discrete space has as cardinality its number of points, the empty space `0`.
* A space with one non-trivial homotopy group, of order `q` in degree `d ≥ 1`, has weight
  `q ^ (-1) ^ d`: odd degrees divide and even degrees multiply.
* `B(ℤ/2)` is π-finite of cardinality `1/2`; `B G` has weight `1/|G|`.
* `K(ℤ/3, 2)`, the realisation of the simplicial set of 2-cocycles, is π-finite of cardinality `3`
  without being a finite 1-groupoid.
* The circle, the natural numbers, `B ℤ` and `B S¹` are not π-finite.
-/

namespace Topology.HomotopyCardinalitySanity

open scoped Topology

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The weight does not change along a path. -/
theorem homotopyWeight_eq_of_joined {x y : X} (h : Joined x y) :
    homotopyWeight X x = homotopyWeight X y :=
  finprod_congr fun i => by
    rw [Nat.card_congr (DeltaGeneratedQuillen.transportMulEquiv h.somePath i).toEquiv]

/-- On a connected space the cardinality is the weight at any point. -/
theorem homotopyCardinality_eq_weight [PathConnectedSpace X] (x : X) :
    homotopyCardinality X = homotopyWeight X x := by
  rw [homotopyCardinality, finsum_eq_single _ (ZerothHomotopy.mk x)]
  · exact homotopyWeight_eq_of_joined (PathConnectedSpace.joined _ _)
  · intro c hc
    exact absurd (Subsingleton.elim c _) hc

/-- On a π-finite space only finitely many groups at a point are non-trivial. -/
theorem finite_setOf_card_ne_one (h : HasFiniteTotalHomotopy X) (x : X) :
    {i : ℕ | Nat.card (π_ (i + 1) X x) ≠ 1}.Finite := by
  obtain ⟨n, hn⟩ := h
  refine (Set.finite_lt_nat n).subset fun i hi => ?_
  by_contra hlt
  have := hn.subsingleton_homotopyGroup (i + 1) x (by simp at hlt; omega)
  exact hi (Nat.card_eq_one_iff_unique.2 ⟨this, ⟨1⟩⟩)

/-- The weight of a π-finite space is positive: no group counts as infinite. -/
theorem homotopyWeight_pos (h : HasFiniteTotalHomotopy X) (x : X) : 0 < homotopyWeight X x := by
  obtain ⟨n, hn⟩ := h
  refine finprod_induction (fun r : ℚ => 0 < r) one_pos (fun _ _ => mul_pos) fun i => ?_
  have := hn.finite_homotopyGroup (i + 1) x i.succ_pos
  exact zpow_pos (by exact_mod_cast Nat.card_pos) _

/-- If the only non-trivial homotopy group at `x` is in degree `d + 1`, the weight is the order
of that group to the power `(-1)^(d + 1)`. -/
theorem homotopyWeight_of_single (x : X) (d q : ℕ) (hd : Nat.card (π_ (d + 1) X x) = q)
    (h : ∀ i ≠ d, Subsingleton (π_ (i + 1) X x)) :
    homotopyWeight X x = (q : ℚ) ^ ((-1 : ℤ) ^ (d + 1)) := by
  rw [homotopyWeight, finprod_eq_single _ d, hd]
  intro i hi
  have := h i hi
  rw [Nat.card_eq_one_iff_unique.2 ⟨this, ⟨1⟩⟩, Nat.cast_one, one_zpow]

/-- A space of type `K(A, 2)` weighs the order of `A`: even degrees multiply. -/
theorem homotopyWeight_eilenbergMacLane_two (x : X) (q : ℕ) (h₁ : Subsingleton (π_ 1 X x))
    (h₂ : Nat.card (π_ 2 X x) = q) (h : ∀ i ≥ 3, Subsingleton (π_ i X x)) :
    homotopyWeight X x = q := by
  rw [homotopyWeight_of_single x 1 q h₂ fun i hi => ?_]
  · simp
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact h₁
    · exact h (i + 1) (by omega)

section Discrete

variable [DiscreteTopology X]

/-- The weight at a point of a discrete space is `1`. -/
theorem homotopyWeight_of_discrete (x : X) : homotopyWeight X x = 1 :=
  finprod_eq_one_of_forall_eq_one fun i => by
    have := FiniteGroupoidSanity.subsingleton_homotopyGroup_of_discrete i.succ_pos x
    rw [Nat.card_eq_one_iff_unique.2 ⟨this, ⟨1⟩⟩, Nat.cast_one, one_zpow]

/-- The cardinality of a finite discrete space is its number of points. -/
theorem homotopyCardinality_of_discrete [Finite X] : homotopyCardinality X = Nat.card X := by
  have := Fintype.ofFinite (ZerothHomotopy X)
  rw [homotopyCardinality, finsum_eq_sum_of_fintype,
    Nat.card_eq_of_bijective _ FiniteGroupoidSanity.bijective_zerothHomotopy_mk_of_discrete,
    Nat.card_eq_fintype_card]
  simp [homotopyWeight_of_discrete]

/-- A discrete space is π-finite exactly when it is finite. -/
theorem hasFiniteTotalHomotopy_iff_finite_of_discrete : HasFiniteTotalHomotopy X ↔ Finite X :=
  ⟨fun ⟨n, hn⟩ => (FiniteGroupoidSanity.isFiniteGroupoid_iff_finite_of_discrete n).1 hn,
    fun h => ⟨0, (FiniteGroupoidSanity.isFiniteGroupoid_iff_finite_of_discrete 0).2 h⟩⟩

end Discrete

/-- Three points have cardinality `3`. -/
theorem homotopyCardinality_fin_three : homotopyCardinality (Fin 3) = 3 := by
  rw [homotopyCardinality_of_discrete, Nat.card_fin]; norm_num

/-- The empty space has cardinality `0` and is π-finite. -/
theorem homotopyCardinality_empty :
    homotopyCardinality Empty = 0 ∧ HasFiniteTotalHomotopy Empty :=
  ⟨by rw [homotopyCardinality_of_discrete, Nat.card_of_isEmpty, Nat.cast_zero],
    hasFiniteTotalHomotopy_iff_finite_of_discrete.2 inferInstance⟩

/-- The classifying space of a discrete group `G` has weight `1/|G|`. -/
theorem homotopyWeight_base (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (b : MilnorJoin.Base G) : homotopyWeight (MilnorJoin.Base G) b = (Nat.card G : ℚ)⁻¹ := by
  obtain ⟨φ⟩ := MilnorJoin.nonempty_mulEquiv_pi_one_base G b
  rw [homotopyWeight_of_single b 0 (Nat.card G) (Nat.card_congr φ.toEquiv) fun i hi => ?_]
  · simp
  · have : Nontrivial (Fin (i + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    exact MilnorJoin.subsingleton_homotopyGroup_base G (Fin (i + 1)) b

/-- `B(ℤ/2)` is π-finite and has cardinality one half. -/
theorem homotopyCardinality_base_zmod_two :
    HasFiniteTotalHomotopy (MilnorJoin.Base (Multiplicative (ZMod 2))) ∧
      homotopyCardinality (MilnorJoin.Base (Multiplicative (ZMod 2))) = 1 / 2 := by
  refine ⟨⟨1, FiniteGroupoidSanity.isFiniteGroupoid_one_base_zmod_two⟩, ?_⟩
  obtain ⟨b⟩ : Nonempty (MilnorJoin.Base (Multiplicative (ZMod 2))) := PathConnectedSpace.nonempty
  rw [homotopyCardinality_eq_weight b, homotopyWeight_base]
  norm_num [Nat.card_congr Multiplicative.toAdd]

/-- The Eilenberg–MacLane space `K(ℤ/3, 2)` is π-finite, not a finite 1-groupoid, and has
cardinality `3`: the second homotopy group multiplies. -/
theorem homotopyCardinality_cocycleSpace_zmod_three :
    HasFiniteTotalHomotopy (SSet.toTop.obj (SSet.cocycleSpace (ZMod 3) 2)) ∧
      ¬ IsFiniteGroupoid 1 (SSet.toTop.obj (SSet.cocycleSpace (ZMod 3) 2)) ∧
      homotopyCardinality (SSet.toTop.obj (SSet.cocycleSpace (ZMod 3) 2)) = 3 := by
  have := SSet.cocycleSpace.pathConnectedSpace_two (A := ZMod 3)
  obtain ⟨x⟩ : Nonempty (SSet.toTop.obj (SSet.cocycleSpace (ZMod 3) 2)) :=
    PathConnectedSpace.nonempty
  have h2 : ∀ y : SSet.toTop.obj (SSet.cocycleSpace (ZMod 3) 2), Nat.card (π_ 2 _ y) = 3 := by
    intro y
    obtain ⟨e⟩ := SSet.cocycleSpace.nonempty_pi_two_mulEquiv y
    rw [Nat.card_congr (e.toEquiv.trans Multiplicative.toAdd), Nat.card_zmod]
  refine ⟨⟨2, fun k y hk => ?_, inferInstance, fun k y hk => ?_⟩, fun h => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact SSet.cocycleSpace.subsingleton_pi_of_ne_two y j (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rcases eq_or_ne j 1 with rfl | hj
    · exact Nat.finite_of_card_ne_zero (by rw [h2]; norm_num)
    · have := SSet.cocycleSpace.subsingleton_pi_of_ne_two y j hj
      exact Finite.of_subsingleton
  · have := h.subsingleton_homotopyGroup 2 x one_lt_two
    have := h2 x
    rw [Nat.card_eq_one_iff_unique.2 ⟨‹_›, ⟨1⟩⟩] at this
    norm_num at this
  · rw [homotopyCardinality_eq_weight x,
      homotopyWeight_of_single x 1 3 (h2 x) fun i hi =>
        SSet.cocycleSpace.subsingleton_pi_of_ne_two x i hi]
    norm_num

/-- The circle, `ℕ`, `B ℤ` and `B S¹` are not π-finite: infinitely many components and an
infinite group of degree `1` or `2` are all excluded. -/
theorem not_hasFiniteTotalHomotopy :
    ¬ HasFiniteTotalHomotopy Circle ∧ ¬ HasFiniteTotalHomotopy ℕ ∧
      ¬ HasFiniteTotalHomotopy (MilnorJoin.Base (Multiplicative ℤ)) ∧
      ¬ HasFiniteTotalHomotopy (MilnorJoin.Base Circle) :=
  ⟨fun ⟨n, h⟩ => FiniteGroupoidSanity.circle_truncated_and_not_isFiniteGroupoid.2 n h,
    fun ⟨n, h⟩ => FiniteGroupoidSanity.not_isFiniteGroupoid_nat n h,
    fun ⟨n, h⟩ => FiniteGroupoidSanity.not_isFiniteGroupoid_base_int n h,
    fun ⟨n, h⟩ => FiniteGroupoidSanity.base_circle_truncated_and_not_isFiniteGroupoid.2 n h⟩

end Topology.HomotopyCardinalitySanity
