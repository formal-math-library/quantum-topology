import Canon.Topology.Homotopy.FiniteGroupoid
import Canon.RepresentationTheory.Groupoid.TwoRepresentation
import Canon.AlgebraicTopology.TQFT.FiniteGauge
import Canon.Models.CircleOneType
import Canon.Lemmas.FoundationalLemmas.EilenbergMacLaneSpectrum.ZModTwo
import Canon.Lemmas.MilnorJoin.HigherHomotopy
import Canon.Lemmas.MilnorJoin.HomotopyGroup
import Canon.Lemmas.SingularHomology.PairTools
import Canon.Topology.Category.DeltaGenerated.Quillen.Basepoint
import Mathlib.Topology.Instances.ZMod

/-!
# Tests for finite `n`-groupoids

* The notion is `IsNTruncated` with the two finiteness conditions, and agrees with
  `IsFiniteHomotopyType`.
* A discrete space is a finite `n`-groupoid exactly when it is a finite set: the space of three
  points is one, with three path components and trivial groups; the natural numbers are not.
* For a discrete group `G` the classifying space `B G` (the base of Milnor's universal bundle)
  has one path component, `π_1 = G` and no higher homotopy groups: it is a finite `n`-groupoid
  with `n ≥ 1` exactly when `G` is finite, and a finite `0`-groupoid only when `G` is trivial.
  For `G = ℤ/2` this is the finite `1`-groupoid `(∗, ℤ/2)` in the notation of the source.
* A connected space with trivial `π_1` and `π_2 = ℤ/2`, the finite `2`-groupoid `(∗, ∗, ℤ/2)`,
  exists and is no finite `1`-groupoid.
* The circle is a `1`-groupoid that is not finite.
* The classifying space of the circle group, a simply connected `2`-groupoid with infinite
  `π_2`, is not finite: finiteness of the fundamental group is not enough.
-/

namespace Topology.FiniteGroupoidSanity

open scoped Topology

universe u

section General

variable {X : Type u} [TopologicalSpace X]

/-- A finite `n`-groupoid is an `n`-groupoid in the sense of `IsNTruncated` that is finite: the
same three conditions with the truncation as that separate predicate and the degrees of the
groups written `i + 1`. -/
theorem isFiniteGroupoid_iff_isNTruncated_and_finite (n : ℕ) (X : Type u) [TopologicalSpace X] :
    IsFiniteGroupoid n X ↔
      IsNTruncated n X ∧ Finite (ZerothHomotopy X) ∧ ∀ (i : ℕ) (x : X), Finite (π_ (i + 1) X x) :=
  ⟨fun h => ⟨fun i hi x => h.subsingleton_homotopyGroup i x hi, h.finite_zerothHomotopy,
      fun i x => h.finite_homotopyGroup (i + 1) x i.succ_pos⟩,
    fun h => ⟨fun k x hk => h.1 k hk x, h.2.1, fun k x hk => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact h.2.2 i x⟩⟩

/-- The notion agrees with `IsFiniteHomotopyType`: finitely many path components, and each
group `π_{i + 1}` finite, and trivial once `n ≤ i`. -/
theorem isFiniteGroupoid_iff_isFiniteHomotopyType (n : ℕ) (X : Type u) [TopologicalSpace X] :
    IsFiniteGroupoid n X ↔ IsFiniteHomotopyType X n :=
  ⟨fun h => ⟨h.finite_zerothHomotopy, fun i x => ⟨h.finite_homotopyGroup (i + 1) x i.succ_pos,
      fun hi => h.subsingleton_homotopyGroup (i + 1) x (Nat.lt_succ_of_le hi)⟩⟩,
    fun h => ⟨fun k x hk => by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hk))
        exact (h.2 i x).2 (Nat.le_of_lt_succ hk), h.1, fun k x hk => by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        exact (h.2 i x).1⟩⟩

/-- A finite `m`-groupoid is a finite `n`-groupoid for every `n ≥ m`. -/
theorem isFiniteGroupoid_of_le {m n : ℕ} (hmn : m ≤ n) (h : IsFiniteGroupoid m X) :
    IsFiniteGroupoid n X :=
  ⟨fun k x hk => h.subsingleton_homotopyGroup k x (hmn.trans_lt hk), h.finite_zerothHomotopy,
    h.finite_homotopyGroup⟩

/-- Finiteness has to be checked in the degrees `0, 1, …, n` only, the groups above being
trivial: a space is a finite `n`-groupoid if and only if it has finitely many path components
and, at every base point, the groups `π_1, …, π_n` are finite and the groups above `π_n` are
trivial. -/
theorem isFiniteGroupoid_iff_finite_le (n : ℕ) :
    IsFiniteGroupoid n X ↔ Finite (ZerothHomotopy X) ∧ ∀ x : X,
      (∀ k, 1 ≤ k → k ≤ n → Finite (π_ k X x)) ∧ ∀ k, n < k → Subsingleton (π_ k X x) :=
  ⟨fun h => ⟨h.finite_zerothHomotopy, fun x => ⟨fun k hk _ => h.finite_homotopyGroup k x hk,
      fun k hk => h.subsingleton_homotopyGroup k x hk⟩⟩,
    fun h => ⟨fun k x hk => (h.2 x).2 k hk, h.1, fun k x hk => by
      rcases le_or_gt k n with hkn | hkn
      · exact (h.2 x).1 k hk hkn
      · have := (h.2 x).2 k hkn
        exact Finite.of_subsingleton⟩⟩

/-- The homotopy groups of positive degree of a discrete space are trivial. -/
theorem subsingleton_homotopyGroup_of_discrete [DiscreteTopology X] {k : ℕ} (hk : 0 < k)
    (x : X) : Subsingleton (π_ k X x) :=
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  HomotopyGroup.subsingleton_of_totallyDisconnected x

/-- The path components of a discrete space are its points. -/
theorem bijective_zerothHomotopy_mk_of_discrete [DiscreteTopology X] :
    Function.Bijective (ZerothHomotopy.mk (X := X)) :=
  ⟨ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace, Quotient.mk_surjective⟩

/-- A discrete space is a finite `n`-groupoid, for any `n`, exactly when it is a finite set. -/
theorem isFiniteGroupoid_iff_finite_of_discrete (n : ℕ) [DiscreteTopology X] :
    IsFiniteGroupoid n X ↔ Finite X :=
  ⟨fun h => have := h.finite_zerothHomotopy
      Finite.of_injective _ bijective_zerothHomotopy_mk_of_discrete.1,
    fun _ => ⟨fun _ x hk => subsingleton_homotopyGroup_of_discrete (Nat.zero_lt_of_lt hk) x,
      Finite.of_surjective _ bijective_zerothHomotopy_mk_of_discrete.2, fun _ x hk =>
        have := subsingleton_homotopyGroup_of_discrete hk x
        Finite.of_subsingleton⟩⟩

end General

/-! ### Discrete spaces -/

/-- The discrete space of three points is a finite `n`-groupoid for every `n`; as a finite
`1`-groupoid it is `(π_0, ∗)` with `π_0` of three elements in the notation of the source. -/
theorem isFiniteGroupoid_fin_three (n : ℕ) : IsFiniteGroupoid n (Fin 3) :=
  (isFiniteGroupoid_iff_finite_of_discrete n).2 inferInstance

/-- The discrete space of three points has three path components. -/
theorem card_zerothHomotopy_fin_three : Nat.card (ZerothHomotopy (Fin 3)) = 3 :=
  (Nat.card_eq_of_bijective _ bijective_zerothHomotopy_mk_of_discrete).symm.trans (by simp)

/-- The empty space is a finite `n`-groupoid: it has no path component and no base point. -/
theorem isFiniteGroupoid_empty (n : ℕ) : IsFiniteGroupoid n Empty :=
  (isFiniteGroupoid_iff_finite_of_discrete n).2 inferInstance

/-- The natural numbers, a discrete space with infinitely many path components, are not a finite
`n`-groupoid for any `n`, although all their homotopy groups of positive degree are trivial. -/
theorem not_isFiniteGroupoid_nat (n : ℕ) : ¬ IsFiniteGroupoid n ℕ := fun h =>
  have := (isFiniteGroupoid_iff_finite_of_discrete n).1 h
  not_finite ℕ

/-! ### Classifying spaces of discrete groups -/

section Classifying

variable (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- If the classifying space of a discrete group `G` is a finite `n`-groupoid for some `n`, then
`G`, its fundamental group, is finite. -/
theorem finite_of_isFiniteGroupoid_base {n : ℕ} (h : IsFiniteGroupoid n (MilnorJoin.Base G)) :
    Finite G := by
  obtain ⟨b⟩ : Nonempty (MilnorJoin.Base G) := PathConnectedSpace.nonempty
  obtain ⟨φ⟩ := MilnorJoin.nonempty_mulEquiv_pi_one_base G b
  have := h.finite_homotopyGroup 1 b one_pos
  exact Finite.of_equiv _ φ.toEquiv

/-- The classifying space of a discrete group `G` is a finite `n`-groupoid with `n ≥ 1` exactly
when `G` is finite. -/
theorem isFiniteGroupoid_base_iff_finite {n : ℕ} (hn : 1 ≤ n) :
    IsFiniteGroupoid n (MilnorJoin.Base G) ↔ Finite G := by
  refine ⟨finite_of_isFiniteGroupoid_base G, fun _ => ⟨fun k x hk => ?_, inferInstance,
    fun k x hk => ?_⟩⟩
  · have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 (hn.trans_lt hk)
    exact MilnorJoin.subsingleton_homotopyGroup_base G (Fin k) x
  · rcases Nat.lt_or_ge 1 k with h1 | h1
    · have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 h1
      have := MilnorJoin.subsingleton_homotopyGroup_base G (Fin k) x
      exact Finite.of_subsingleton
    · obtain rfl : k = 1 := le_antisymm h1 hk
      obtain ⟨φ⟩ := MilnorJoin.nonempty_mulEquiv_pi_one_base G x
      exact Finite.of_equiv _ φ.symm.toEquiv

/-- The classifying space of a discrete group `G` is a finite `0`-groupoid only when `G` is
trivial: otherwise its fundamental group is not trivial. -/
theorem isFiniteGroupoid_zero_base_iff_subsingleton :
    IsFiniteGroupoid 0 (MilnorJoin.Base G) ↔ Subsingleton G := by
  constructor
  · intro h
    obtain ⟨b⟩ : Nonempty (MilnorJoin.Base G) := PathConnectedSpace.nonempty
    obtain ⟨φ⟩ := MilnorJoin.nonempty_mulEquiv_pi_one_base G b
    have := h.subsingleton_homotopyGroup 1 b one_pos
    exact φ.symm.injective.subsingleton
  · intro _
    have key : ∀ (k : ℕ) (x : MilnorJoin.Base G), 0 < k →
        Subsingleton (π_ k (MilnorJoin.Base G) x) := by
      intro k x hk
      rcases Nat.lt_or_ge 1 k with h1 | h1
      · have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 h1
        exact MilnorJoin.subsingleton_homotopyGroup_base G (Fin k) x
      · obtain rfl : k = 1 := le_antisymm h1 hk
        obtain ⟨φ⟩ := MilnorJoin.nonempty_mulEquiv_pi_one_base G x
        exact φ.injective.subsingleton
    exact ⟨key, inferInstance, fun k x hk => have := key k x hk; Finite.of_subsingleton⟩

end Classifying

/-- The classifying space of the group with two elements is a finite `1`-groupoid: the
connected `1`-groupoid `(∗, ℤ/2)` in the notation of the source. -/
theorem isFiniteGroupoid_one_base_zmod_two :
    IsFiniteGroupoid 1 (MilnorJoin.Base (Multiplicative (ZMod 2))) :=
  (isFiniteGroupoid_base_iff_finite _ le_rfl).2 inferInstance

/-- The classifying space of the group with two elements has one path component. -/
theorem card_zerothHomotopy_base_zmod_two :
    Nat.card (ZerothHomotopy (MilnorJoin.Base (Multiplicative (ZMod 2)))) = 1 :=
  Nat.card_unique

/-- The fundamental group of the classifying space of the group with two elements has two
elements, at every base point. -/
theorem card_pi_one_base_zmod_two (b : MilnorJoin.Base (Multiplicative (ZMod 2))) :
    Nat.card (π_ 1 (MilnorJoin.Base (Multiplicative (ZMod 2))) b) = 2 := by
  obtain ⟨φ⟩ := MilnorJoin.nonempty_mulEquiv_pi_one_base (Multiplicative (ZMod 2)) b
  rw [Nat.card_congr φ.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The classifying space of the group with two elements is not a finite `0`-groupoid: its
fundamental group is not trivial, so the bound on the degrees matters. -/
theorem not_isFiniteGroupoid_zero_base_zmod_two :
    ¬ IsFiniteGroupoid 0 (MilnorJoin.Base (Multiplicative (ZMod 2))) := fun h =>
  have := (isFiniteGroupoid_zero_base_iff_subsingleton _).1 h
  absurd (Subsingleton.elim (Multiplicative.ofAdd (0 : ZMod 2)) (Multiplicative.ofAdd 1))
    (by decide)

/-- The classifying space of the infinite cyclic group is not a finite `n`-groupoid for any
`n`, although it has one path component and no homotopy groups above the first: its fundamental
group is infinite. -/
theorem not_isFiniteGroupoid_base_int (n : ℕ) :
    ¬ IsFiniteGroupoid n (MilnorJoin.Base (Multiplicative ℤ)) := fun h =>
  have := finite_of_isFiniteGroupoid_base _ h
  not_finite (Multiplicative ℤ)

/-! ### A second homotopy group of order two -/

open FoundationalLemmas.EilenbergMacLaneSpectrum DeltaGeneratedQuillen in
/-- The finite `2`-groupoid `(∗, ∗, ℤ/2)`: a path connected space with trivial fundamental group
and a second homotopy group of order two is a finite `2`-groupoid and no finite `1`-groupoid. -/
theorem exists_isFiniteGroupoid_pi_two :
    ∃ (X : Type) (_ : TopologicalSpace X), PathConnectedSpace X ∧
      (∀ x : X, Subsingleton (π_ 1 X x) ∧ Nat.card (π_ 2 X x) = 2) ∧
      IsFiniteGroupoid 2 X ∧ ¬ IsFiniteGroupoid 1 X := by
  have hc := pathConnectedSpace_succ (ZMod 2) 1
  let b := (spectrumOf (ZMod 2)).base 2
  have htriv : ∀ k, 0 < k → k ≠ 2 → ∀ x, Subsingleton (π_ k ((spectrumOf (ZMod 2)).space 2) x) :=
    fun k hk hk2 x =>
      have := subsingleton_level (ZMod 2) hk hk2
      (transportEquiv (PathConnectedSpace.joined b x).somePath k).subsingleton
  have htwo : ∀ x, Nat.card (π_ 2 ((spectrumOf (ZMod 2)).space 2) x) = 2 := fun x =>
    (Nat.card_congr (transportEquiv (PathConnectedSpace.joined b x).somePath 2)).trans
      ((natCard_level (ZMod 2) 2).trans (Nat.card_zmod 2))
  refine ⟨(spectrumOf (ZMod 2)).space 2, inferInstance, hc,
    fun x => ⟨htriv 1 one_pos (by decide) x, htwo x⟩,
    ⟨fun k x hk => htriv k (by omega) (by omega) x, ?_, fun k x hk => ?_⟩, fun h => ?_⟩
  · exact Finite.of_subsingleton
  · rcases eq_or_ne k 2 with rfl | hk2
    · exact Nat.finite_of_card_ne_zero (by rw [htwo]; decide)
    · have := htriv k hk hk2 x
      exact Finite.of_subsingleton
  · have := h.subsingleton_homotopyGroup 2 b one_lt_two
    have h2 := htwo b
    rw [Nat.card_unique] at h2
    omega

/-! ### The circle -/

/-- The circle is a `1`-groupoid, its homotopy groups above the first being trivial, but not a
finite `n`-groupoid for any `n`: its fundamental group is infinite. -/
theorem circle_truncated_and_not_isFiniteGroupoid :
    (∀ (k : ℕ) (x : Circle), 1 < k → Subsingleton (π_ k Circle x)) ∧
      ∀ n : ℕ, ¬ IsFiniteGroupoid n Circle :=
  ⟨fun k x hk => CircleOneType.subsingleton_homotopyGroup_circle k hk x, fun _ h =>
    have := CircleOneType.infinite_pi_one_circle
    have := h.finite_homotopyGroup 1 1 one_pos
    not_finite (π_ 1 Circle 1)⟩

/-! ### The classifying space of the circle group -/

/-- The classifying space of the circle group has one path component, trivial fundamental group
and trivial homotopy groups above the second. -/
theorem subsingleton_homotopyGroup_base_circle (k : ℕ) (hk : k ≠ 2) (hk0 : 0 < k)
    (x : MilnorJoin.Base Circle) : Subsingleton (π_ k (MilnorJoin.Base Circle) x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  refine MilnorJoin.subsingleton_homotopyGroup_succ_base m (fun γ => ?_) x
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    obtain ⟨p⟩ := PathConnectedSpace.joined (γ.1 0) (1 : Circle)
    refine ⟨{ toFun := fun z => p z.1
              continuous_toFun := by fun_prop
              map_zero_left := fun y => by simp [Subsingleton.elim y 0]
              map_one_left := fun y => by simp [GenLoop.const]
              prop' := fun _ y hy => hy.elim fun i _ => i.elim0 }⟩
  · exact HomotopyGroup.subsingleton_iff.1
      (CircleOneType.subsingleton_homotopyGroup_circle m (by omega) 1) γ

/-- The second homotopy group of the classifying space of the circle group is infinite. -/
theorem infinite_pi_two_base_circle (x : MilnorJoin.Base Circle) :
    Infinite (π_ 2 (MilnorJoin.Base Circle) x) :=
  have := CircleOneType.infinite_pi_one_circle
  MilnorJoin.infinite_homotopyGroup_succ_base 1 x

/-- The classifying space of the circle group is a connected `2`-groupoid with trivial, hence
finite, fundamental group, but it is not a finite `n`-groupoid for any `n`: its second homotopy
group is infinite. So finiteness is asked of every homotopy group, not of `π_1` alone. -/
theorem base_circle_truncated_and_not_isFiniteGroupoid :
    (∀ x : MilnorJoin.Base Circle, Subsingleton (π_ 1 (MilnorJoin.Base Circle) x) ∧
        ∀ k, 2 < k → Subsingleton (π_ k (MilnorJoin.Base Circle) x)) ∧
      ∀ n : ℕ, ¬ IsFiniteGroupoid n (MilnorJoin.Base Circle) :=
  ⟨fun x => ⟨subsingleton_homotopyGroup_base_circle 1 (by omega) one_pos x, fun k hk =>
      subsingleton_homotopyGroup_base_circle k (by omega) (by omega) x⟩,
    fun _ h => by
      obtain ⟨x⟩ : Nonempty (MilnorJoin.Base Circle) := PathConnectedSpace.nonempty
      have := infinite_pi_two_base_circle x
      have := h.finite_homotopyGroup 2 x two_pos
      exact not_finite (π_ 2 (MilnorJoin.Base Circle) x)⟩

end Topology.FiniteGroupoidSanity
