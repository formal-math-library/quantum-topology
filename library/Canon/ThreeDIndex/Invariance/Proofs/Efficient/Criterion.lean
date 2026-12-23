/-
Angle structures with zero angles that still force 1-efficiency.
-/
import Canon.Lemmas.SpineCalculus.StrictAngle
import Canon.Lemmas.ThreeDIndex.EdgeLift

/-!
# A criterion for 1-efficiency with zero angles

A generalised angle structure with non-negative angles leaves an obstruction to an index structure
only quadrilateral types of zero angle. A tetrahedron with three positive angles then has equal
values at its three types. So has a tetrahedron with a positive angle at an edge around which all
the other tetrahedra have equal values. If the rule reaches every tetrahedron, as it does for
tetrahedra that are layered on solid ones, the triangulation is 1-efficient.

## Main results

* `SpineCalculus.Forced`: the tetrahedra that the rule reaches.
* `SpineCalculus.isOneEfficient_of_forced`: if it reaches all, the triangulation is 1-efficient.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The tetrahedra in which the angles force equal values at the three types: those with three
positive angles, and those with a positive angle at an edge around which all others are forced. -/
inductive Forced (h : T.IsOrientedIdeal) (α : T.Tet → Fin 3 → ℝ) : T.Tet → Prop
  /-- Three positive angles force. -/
  | pos {t : T.Tet} : (∀ j, 0 < α t j) → Forced h α t
  /-- A positive angle at an edge forces, if everything else around the edge is forced. -/
  | step (w : T.Wedge) : 0 < α w.1 (leadingEdge w.2.1).parameterIndex →
      (∀ w', (nextWedgePerm h).SameCycle w w' → w' ≠ w → Forced h α w'.1) → Forced h α w.1

/-- The difference of the weights at the ends of the edge, on the side that a wedge enters. -/
def enterDiff (k : T.Edge → ℤ) (w : T.Wedge) : ℤ :=
  k (T.joinEdge w.1 (w.2.1 0) (w.2.1 2)) - k (T.joinEdge w.1 (w.2.1 1) (w.2.1 2))

/-- The difference of the weights at the ends of the edge, on the side that a wedge leaves. -/
def exitDiff (k : T.Edge → ℤ) (w : T.Wedge) : ℤ :=
  k (T.joinEdge w.1 (w.2.1 0) (w.2.1 3)) - k (T.joinEdge w.1 (w.2.1 1) (w.2.1 3))

/-- The values of the weights `k` are the same at the three types of the tetrahedron. -/
def IsBalanced (k : T.Edge → ℤ) (t : T.Tet) : Prop :=
  ∀ i j, ThreeDIndex.edgeSum T.incidence k t i = ThreeDIndex.edgeSum T.incidence k t j

/-- The value at the type of two opposite edges is the sum of their weights. -/
theorem edgeSum_joinEdge (k : T.Edge → ℤ) (t : T.Tet) (π : Equiv.Perm (Fin 4)) :
    ThreeDIndex.edgeSum T.incidence k t (pairIndex (π 0) (π 1)) =
      k (T.joinEdge t (π 0) (π 1)) + k (T.joinEdge t (π 2) (π 3)) := by
  have hs : ({s | s.parameterIndex = pairIndex (π 0) (π 1)} : Finset TetEdge) =
      {TetEdge.join (π 0) (π 1), TetEdge.join (π 2) (π 3)} ∧
      TetEdge.join (π 0) (π 1) ≠ TetEdge.join (π 2) (π 3) := by
    revert π
    decide +kernel
  refine (sum_mul_edgeCount_eq_sum_tetEdge k t _).trans ?_
  rw [hs.1, sum_pair hs.2]
  rfl

/-- The two sums that differ in the differences on the two sides of a wedge. -/
theorem exitDiff_sub_enterDiff (k : T.Edge → ℤ) (w : T.Wedge) :
    exitDiff k w - enterDiff k w =
      ThreeDIndex.edgeSum T.incidence k w.1 (pairIndex (w.2.1 0) (w.2.1 3)) -
        ThreeDIndex.edgeSum T.incidence k w.1 (pairIndex (w.2.1 0) (w.2.1 2)) := by
  have h3 := edgeSum_joinEdge k w.1 (w.2.1 * Equiv.swap 1 3)
  have h2 := edgeSum_joinEdge k w.1 (w.2.1 * Equiv.swap 1 2)
  have hjoin : ∀ a b : Fin 4, T.joinEdge w.1 a b = T.joinEdge w.1 b a := fun a b => by
    simp only [GluedTetrahedra.joinEdge, show TetEdge.join a b = TetEdge.join b a by
      revert a b; decide +kernel]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    show Equiv.swap (1 : Fin 4) 3 0 = 0 by decide, show Equiv.swap (1 : Fin 4) 3 2 = 2 by decide,
    show Equiv.swap (1 : Fin 4) 2 0 = 0 by decide,
    show Equiv.swap (1 : Fin 4) 2 3 = 3 by decide] at h3 h2
  rw [h3, h2, exitDiff, enterDiff, hjoin (w.2.1 1) (w.2.1 2)]
  ring

/-- A balanced tetrahedron has the same difference on both sides of each wedge. -/
theorem IsBalanced.exitDiff_eq {k : T.Edge → ℤ} {w : T.Wedge} (hw : IsBalanced k w.1) :
    exitDiff k w = enterDiff k w := by
  have := exitDiff_sub_enterDiff k w
  rw [hw _ (pairIndex (w.2.1 0) (w.2.1 2))] at this
  omega

variable (h : T.IsOrientedIdeal)

/-- The difference is the same on the two sides of a face. -/
theorem enterDiff_nextWedge (k : T.Edge → ℤ) (w : T.Wedge) :
    enterDiff k (nextWedge h w) = exitDiff k w := by
  have hw : ∀ i j : Fin 4, i ≠ j → w.2.1 i ≠ w.2.1 j := fun i j hij => w.2.1.injective.ne hij
  simp only [enterDiff, exitDiff, nextWedge, Equiv.Perm.mul_apply,
    show Equiv.swap (2 : Fin 4) 3 0 = 0 by decide, show Equiv.swap (2 : Fin 4) 3 1 = 1 by decide,
    show Equiv.swap (2 : Fin 4) 3 2 = 3 by decide]
  rw [← T.joinEdge_neighbourSide (hw 0 3 (by decide)) (hw 0 2 (by decide)) (hw 3 2 (by decide)),
    ← T.joinEdge_neighbourSide (hw 1 3 (by decide)) (hw 1 2 (by decide)) (hw 3 2 (by decide))]

/-- With non-negative angles, every forced tetrahedron is balanced at an obstruction: at an
obstruction a type whose value exceeds the common one has angle zero. -/
theorem Forced.isBalanced {α : T.Tet → Fin 3 → ℝ} {k : T.Edge → ℤ} {Q : T.Tet → Fin 3}
    {ω : T.Tet → ℤ} (hω : ∀ t j, j ≠ Q t → ThreeDIndex.edgeSum T.incidence k t j = ω t)
    (hzero : ∀ t, ω t < ThreeDIndex.edgeSum T.incidence k t (Q t) → α t (Q t) = 0)
    (hQ : ∀ t, ω t ≤ ThreeDIndex.edgeSum T.incidence k t (Q t))
    {t : T.Tet} (ht : Forced h α t) : IsBalanced k t := by
  have hbal : ∀ t, ThreeDIndex.edgeSum T.incidence k t (Q t) = ω t → IsBalanced k t := by
    intro t he i j
    have : ∀ i, ThreeDIndex.edgeSum T.incidence k t i = ω t := fun i => by
      rcases eq_or_ne i (Q t) with rfl | hi
      exacts [he, hω t i hi]
    rw [this i, this j]
  induction ht with
  | @pos t hp =>
    refine hbal t (le_antisymm (not_lt.1 fun hlt => (hp (Q t)).ne' (hzero t hlt)) (hQ t))
  | step w hw _ ih =>
    refine hbal _ (le_antisymm (not_lt.1 fun hlt => ?_) (hQ _))
    set σ := nextWedgePerm h
    -- the difference is constant along the rest of the cycle
    have hrun : ∀ n : ℕ, (∀ m, m < n → (σ ^ (m + 1)) w ≠ w) →
        exitDiff k ((σ ^ n) w) = exitDiff k w := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        intro hn
        have hsucc : (σ ^ (n + 1)) w = nextWedge h ((σ ^ n) w) := by
          rw [pow_succ', Equiv.Perm.mul_apply]; rfl
        have hb := (ih _ ⟨((n + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩ (hn n
          n.lt_succ_self)).exitDiff_eq
        have := enterDiff_nextWedge h k ((σ ^ n) w)
        rw [← hsucc] at this
        rw [← ihn fun m hm => hn m (hm.trans n.lt_succ_self)]
        omega
    have hex : ∃ m : ℕ, (σ ^ (m + 1)) w = w :=
      ⟨orderOf σ - 1, by
        rw [Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one]; rfl⟩
    classical
    have hlast := hrun (Nat.find hex) fun m hm => Nat.find_min hex hm
    have hsucc : nextWedge h ((σ ^ Nat.find hex) w) = w := by
      have := Nat.find_spec hex
      rwa [pow_succ', Equiv.Perm.mul_apply] at this
    have hd := enterDiff_nextWedge h k ((σ ^ Nat.find hex) w)
    rw [hsucc, hlast] at hd
    have heq := exitDiff_sub_enterDiff k w
    have h01 : (leadingEdge w.2.1).parameterIndex = pairIndex (w.2.1 0) (w.2.1 1) :=
      parameterIndex_eq_pairIndex rfl
    have hne : ∀ π : Equiv.Perm (Fin 4), pairIndex (π 0) (π 3) ≠ pairIndex (π 0) (π 1) ∧
        pairIndex (π 0) (π 2) ≠ pairIndex (π 0) (π 1) ∧
        pairIndex (π 0) (π 2) ≠ pairIndex (π 0) (π 3) ∧
        ∀ j, j = pairIndex (π 0) (π 1) ∨ j = pairIndex (π 0) (π 2) ∨
          j = pairIndex (π 0) (π 3) := by
      decide +kernel
    obtain ⟨h31, h21, h23, hall⟩ := hne w.2.1
    rcases hall (Q w.1) with e | e | e
    · exact hw.ne' (h01 ▸ e ▸ hzero _ hlt)
    · rw [hω _ _ (e ▸ h23.symm)] at heq
      rw [e] at hlt
      omega
    · rw [hω _ (pairIndex (w.2.1 0) (w.2.1 2)) (e ▸ h23)] at heq
      rw [e] at hlt
      omega

omit h in
/-- With non-negative angles, sum `1` in every tetrahedron and `2` around every edge, a type whose
value at weights as of an obstruction exceeds the common one has angle zero. -/
theorem angle_eq_zero_of_lt {α : T.Tet → Fin 3 → ℝ} (h0 : ∀ t j, 0 ≤ α t j)
    (htet : ∀ t, ∑ j, α t j = 1)
    (hedge : ∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * α t j = 2) {k : T.Edge → ℤ}
    {Q : T.Tet → Fin 3} {ω : T.Tet → ℤ}
    (hω : ∀ t j, j ≠ Q t → ThreeDIndex.edgeSum T.incidence k t j = ω t)
    (hQ : ∀ t, ω t ≤ ThreeDIndex.edgeSum T.incidence k t (Q t))
    (hsum : 2 * ∑ e, k e ≤ ∑ t, ω t) {t : T.Tet}
    (hlt : ω t < ThreeDIndex.edgeSum T.incidence k t (Q t)) : α t (Q t) = 0 := by
  set D : T.Tet → ℤ := fun t => ThreeDIndex.edgeSum T.incidence k t (Q t) - ω t with hD
  -- pairing the weights with the angles
  have hpair : ∑ t, ∑ j, (ThreeDIndex.edgeSum T.incidence k t j : ℝ) * α t j =
      2 * ∑ e, (k e : ℝ) := by
    simp only [ThreeDIndex.edgeSum, Int.cast_sum, Int.cast_mul, sum_mul, mul_assoc,
      GluedTetrahedra.incidence, Int.cast_natCast]
    rw [sum_congr rfl fun t _ => sum_comm, sum_comm, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    simp only [← mul_sum, hedge e]
    ring
  have hsplit (t : T.Tet) : ∑ j, (ThreeDIndex.edgeSum T.incidence k t j : ℝ) * α t j =
      (ω t : ℝ) + (D t : ℝ) * α t (Q t) := by
    calc ∑ j, (ThreeDIndex.edgeSum T.incidence k t j : ℝ) * α t j
        = ∑ j, ((ω t : ℝ) * α t j + if j = Q t then (D t : ℝ) * α t j else 0) := by
          refine sum_congr rfl fun j _ => ?_
          split_ifs with hj
          · simp only [hD, hj, Int.cast_sub]; ring
          · rw [hω t j hj, add_zero]
      _ = _ := by rw [sum_add_distrib, ← mul_sum, htet, sum_ite_eq', if_pos (mem_univ _), mul_one]
  have hterm : ∀ t, 0 ≤ (D t : ℝ) * α t (Q t) := fun t =>
    mul_nonneg (Int.cast_nonneg (sub_nonneg.2 (hQ t))) (h0 _ _)
  have hle : ∑ t, (D t : ℝ) * α t (Q t) ≤ 0 := by
    have h' : 2 * ∑ e, (k e : ℝ) ≤ ∑ t, (ω t : ℝ) := by exact_mod_cast hsum
    rw [sum_congr rfl fun t _ => hsplit t, sum_add_distrib] at hpair
    linarith
  have := (sum_eq_zero_iff_of_nonneg fun s _ => hterm s).1
    (le_antisymm hle (sum_nonneg fun s _ => hterm s)) t (mem_univ t)
  refine (mul_eq_zero.1 this).resolve_left ?_
  exact Int.cast_ne_zero.2 (sub_pos.2 hlt).ne'

/-- Non-negative angles with sum `1` in every tetrahedron and `2` around every edge, by which
every tetrahedron is forced, leave no obstruction to an index structure. -/
theorem not_hasObstruction_of_forced {α : T.Tet → Fin 3 → ℝ} (h0 : ∀ t j, 0 ≤ α t j)
    (htet : ∀ t, ∑ j, α t j = 1)
    (hedge : ∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * α t j = 2)
    (hF : ∀ t, Forced h α t) : ¬ThreeDIndex.HasObstruction T.incidence := by
  rintro ⟨k, Q, ω, hω, hQ, ⟨t₀, ht₀⟩, hsum⟩
  have hzero : ∀ t, ω t < ThreeDIndex.edgeSum T.incidence k t (Q t) → α t (Q t) = 0 :=
    fun t => angle_eq_zero_of_lt h0 htet hedge hω hQ hsum
  obtain ⟨j, hj⟩ := exists_ne (Q t₀)
  exact ht₀.ne ((hω t₀ j hj).symm.trans ((hF t₀).isBalanced h hω hzero hQ j (Q t₀)))

/-- A triangulation with torus cusps and non-negative angles, with sum `1` in every tetrahedron
and `2` around every edge, by which every tetrahedron is forced, is 1-efficient. -/
theorem isOneEfficient_of_forced (hT : T.IsTorusCusped) {α : T.Tet → Fin 3 → ℝ}
    (h0 : ∀ t j, 0 ≤ α t j) (htet : ∀ t, ∑ j, α t j = 1)
    (hedge : ∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * α t j = 2)
    (hF : ∀ t, Forced hT.1 α t) : T.IsOneEfficient :=
  hT.isOneEfficient_iff.2 (not_hasObstruction_of_forced hT.1 h0 htet hedge hF)

end SpineCalculus

end
