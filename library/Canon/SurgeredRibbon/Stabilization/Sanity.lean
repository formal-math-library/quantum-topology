/-
Tests for `Canon.SurgeredRibbon.Stabilization`.
-/
import Canon.SurgeredRibbon.Stabilization
import Canon.Lemmas.SurgeredRibbon.Round
import Canon.Lemmas.SurgeredRibbon.Connected
import Canon.Lemmas.SurgeredRibbon.Invariants
import Canon.Lemmas.SurgeredRibbon.Room
import Canon.Hopf.FDRep.Dual

/-!
# Tests for the balanced stabilization of extended surgered ribbon graphs

* The round ribbons: the round ribbon with framing number `0` is the stripped annulus of the
  library; the framing with framing number `k` turns about the circle in the positive sense for
  `k > 0` and in the negative sense for `k < 0`; values of the framings at the top of the
  circle; the framings with framing numbers `1` and `-1` are normal to the plane of the circle
  at two points only.
* Real examples: a ribbon diagram with surgery ribbons that lies in the middle slab of the cube
  has a balanced stabilization, with the two new ribbons in standard position; the empty
  extended surgered ribbon graph and the annulus are built with their balanced stabilizations.
* Every extended surgered ribbon graph has a balanced stabilization: beside any ribbon diagram
  with surgery ribbons there is room for the two new ribbons.
* What a balanced stabilization keeps and inserts: the graph and the old surgery ribbons are
  kept; one new ribbon is right-handed and one left-handed, and the framing of each makes one
  full turn and no more; the new ribbons are split from the rest.
* Failing examples: an extended surgered ribbon graph without surgery ribbons is a balanced
  stabilization of nothing, and a balanced stabilization does not put a ribbon into an empty
  graph.
* Failing examples that rest on invariants of isotopy: a balanced stabilization keeps the
  colours of the graph; it inserts two surgery ribbons, so that an extended surgered ribbon
  graph with one surgery ribbon is a balanced stabilization of nothing; it keeps the old
  surgery ribbons, so that one with only two round surgery ribbons is not a balanced
  stabilization of one that has a surgery ribbon.
* The setting of the source: representations of a Hopf algebra.
-/

namespace RibbonGraphB

namespace StabilizationSanity

open CategoryTheory MonoidalCategory Set

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {P : Set C}

/-- Link with the library. The round ribbon with framing number `0` on the circle of radius
`1 / 4` around the centre of the cube is the annulus `RibbonGraphB.Diagram.loop`, which is framed
towards the viewer, stripped of its colour and direction. -/
theorem roundBand_zero_eq_loop (hA : A.pts = ∅) (hB : B.pts = ∅) (X : C) (ε : Bool) :
    roundBand ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) (1 / 4) 0 =
      (Diagram.loop hA hB X ε : Diagram A B).figure.bands :=
  Diagram.roundBand_zero_eq_loop hA hB X ε

/-- The sense of the framings. The tangent vector of the circle, the framing vector with framing
number `k` and the velocity of the framing vector have determinant `2πk`: the framing turns
about the direction of the circle in the positive sense for `k > 0`, in the negative sense for
`k < 0`, and it does not turn for `k = 0`. -/
theorem det3_roundFraming (k : ℤ) (s : ℝ) :
    det3 (roundTangent s) (roundFraming k s) (deriv (roundFraming k) s) = 2 * Real.pi * k :=
  RibbonGraphB.det3_roundFraming k s

/-- Values. Every framing starts with the normal `(1, 0, 0)` of the plane of the circle. At the
top of the circle, a quarter of the way, the framing with framing number `1` points upwards,
out of the circle, and the framing with framing number `-1` points downwards, into it. -/
theorem roundFraming_values (k : ℤ) :
    roundFraming k 0 = (1, 0, 0) ∧ roundFraming 1 (1 / 4) = (0, 0, 1) ∧
      roundFraming (-1) (1 / 4) = (0, 0, -1) := by
  have h1 : 2 * Real.pi * ((1 : ℤ) : ℝ) * (1 / 4) = Real.pi / 2 := by push_cast; ring
  have h2 : 2 * Real.pi * ((-1 : ℤ) : ℝ) * (1 / 4) = -(Real.pi / 2) := by push_cast; ring
  have h3 : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  refine ⟨by simp [roundFraming], ?_, ?_⟩
  · simp only [roundFraming, h1, h3, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one]
  · simp only [roundFraming, h2, h3, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
      Real.sin_pi_div_two, mul_zero, mul_one]

/-- The points of a round ribbon lie in the closed cube around its centre whose half side is
its radius. -/
theorem fst_mem_closedBall_of_mem_roundBand {q : ℝ × ℝ × ℝ} {ρ : ℝ} {k : ℤ} (hρ : 0 ≤ ρ)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hz : z ∈ roundBand q ρ k) :
    z.1 ∈ Metric.closedBall q ρ :=
  RibbonGraphB.fst_mem_closedBall_of_mem_roundBand hρ hz

/-- The framings with framing numbers `1` and `-1` make one full turn and no more. Where a
framing vector of such a round ribbon is a multiple of the normal `(1, 0, 0)` of the plane of
the circle, the point of the ribbon is the starting point of the circle if the multiple is
positive, and the opposite point of the circle if it is negative. -/
theorem fst_eq_of_mem_roundBand_of_normal {q : ℝ × ℝ × ℝ} {ρ : ℝ} {k : ℤ} (hk : k = 1 ∨ k = -1)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hz : z ∈ roundBand q ρ k)
    (h2 : z.2.2.2.1 = 0) (h3 : z.2.2.2.2 = 0) :
    (0 < z.2.2.1 → z.1 = (q.1, q.2.1 + ρ, q.2.2)) ∧
      (z.2.2.1 < 0 → z.1 = (q.1, q.2.1 - ρ, q.2.2)) :=
  RibbonGraphB.fst_eq_of_mem_roundBand hk hz h2 h3

/-- Real example. A ribbon diagram with surgery ribbons whose graph and surgery ribbons lie in
the slab of the points with first coordinate strictly between `1 / 4` and `3 / 4` has a
balanced stabilization: the round ribbons of radius `1 / 16` around `(1 / 8, 1 / 2, 1 / 2)`,
with framing number `1`, and around `(7 / 8, 1 / 2, 1 / 2)`, with framing number `-1`, are
inserted. -/
theorem exists_isBalancedStabilization_of_slab (R : ESRG.Rep P A B)
    (h : ∀ p ∈ R.graph.support ∪
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons,
      1 / 4 < p.1 ∧ p.1 < 3 / 4) :
    ∃ R' : ESRG.Rep P A B, ESRG.IsBalancedStabilization.OfRep R R' ∧
      R'.ribbons = R.ribbons ∪
        roundBand (((1 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) 1 ∪
        roundBand (((7 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) (-1) := by
  obtain ⟨R', hg, hr⟩ := R.exists_adjoin_round_of_slab h 1 (-1)
  exact ⟨R', ⟨hg, _, _, _, _, by norm_num, by norm_num, ESRG.Rep.closedBall_left_subset,
    ESRG.Rep.closedBall_right_subset, ESRG.Rep.disjoint_closedBall_left_right,
    ESRG.Rep.disjoint_closedBall_of_slab h, hr⟩, hr⟩

/-- A balanced stabilization keeps the graph and the old surgery ribbons. -/
theorem graph_eq_and_ribbons_subset {R R' : ESRG.Rep P A B}
    (h : ESRG.IsBalancedStabilization.OfRep R R') :
    R'.graph = R.graph ∧ R.ribbons ⊆ R'.ribbons := by
  obtain ⟨hg, q, q', ρ, ρ', -, -, -, -, -, -, hr⟩ := h
  refine ⟨hg, fun z hz => ?_⟩
  rw [hr]
  exact Or.inl (Or.inl hz)

/-- One of the two new surgery ribbons is right-handed and the other is left-handed: among the
new ribbons there is a framing vector in the plane of its circle that points upwards, as on the
round ribbon with framing number `1`, and one that points downwards, as on the round ribbon with
framing number `-1`. -/
theorem exists_up_and_down {R R' : ESRG.Rep P A B} (h : ESRG.IsBalancedStabilization.OfRep R R') :
    (∃ z ∈ R'.ribbons, z ∉ R.ribbons ∧ z.2.2.1 = 0 ∧ 0 < z.2.2.2.2) ∧
      ∃ z ∈ R'.ribbons, z ∉ R.ribbons ∧ z.2.2.1 = 0 ∧ z.2.2.2.2 < 0 := by
  obtain ⟨-, q, q', ρ, ρ', hρ, hρ', -, -, -, hR, hr⟩ := h
  have h1 : 2 * Real.pi * ((1 : ℤ) : ℝ) * (1 / 4) = Real.pi / 2 := by push_cast; ring
  have h2 : 2 * Real.pi * ((-1 : ℤ) : ℝ) * (1 / 4) = -(Real.pi / 2) := by push_cast; ring
  have hm : (roundCircle q ρ (1 / 4), (1 : ℝ) • roundTangent (1 / 4),
      (1 : ℝ) • roundFraming 1 (1 / 4) + (0 : ℝ) • roundTangent (1 / 4)) ∈ roundBand q ρ 1 :=
    ⟨1 / 4, 1, 1, 0, one_ne_zero, one_pos, rfl⟩
  have hm' : (roundCircle q' ρ' (1 / 4), (1 : ℝ) • roundTangent (1 / 4),
      (1 : ℝ) • roundFraming (-1) (1 / 4) + (0 : ℝ) • roundTangent (1 / 4)) ∈
      roundBand q' ρ' (-1) :=
    ⟨1 / 4, 1, 1, 0, one_ne_zero, one_pos, rfl⟩
  have h0 : ((1 : ℝ) • roundFraming 1 (1 / 4) + (0 : ℝ) • roundTangent (1 / 4)).1 = 0 := by
    simp only [roundFraming, roundTangent, h1, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
      Real.cos_pi_div_two, mul_zero, add_zero]
  have h0' : ((1 : ℝ) • roundFraming (-1) (1 / 4) + (0 : ℝ) • roundTangent (1 / 4)).1 = 0 := by
    simp only [roundFraming, roundTangent, h2, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
      Real.cos_neg, Real.cos_pi_div_two, mul_zero, add_zero]
  refine ⟨⟨_, hr ▸ Or.inl (Or.inr hm), fun hz => ?_, h0, pos_of_mem_roundBand_one hm h0⟩,
    ⟨_, hr ▸ Or.inr hm', fun hz => ?_, h0', neg_of_mem_roundBand_neg_one hm' h0'⟩⟩
  · exact disjoint_left.1 hR (Or.inl (roundCircle_mem_closedBall q hρ.le _))
      (Or.inr ⟨_, hz, rfl⟩)
  · exact disjoint_left.1 hR (Or.inr (roundCircle_mem_closedBall q' hρ'.le _))
      (Or.inr ⟨_, hz, rfl⟩)

/-- The two new ribbons and the sense of their framings. The surgery ribbons of `R'` are those
of `R` and two round ribbons, with framing numbers `1` and `-1`. The framing of the first turns
about the direction of its circle in the positive sense: the tangent vector, the framing vector
and the velocity of the framing vector have determinant `2π`; at the top of the circle it points
upwards, out of the circle. The framing of the second turns in the negative sense, with
determinant `-2π`, and points downwards there. -/
theorem exists_round_and_sense {R R' : ESRG.Rep P A B}
    (h : ESRG.IsBalancedStabilization.OfRep R R') :
    ∃ (q q' : ℝ × ℝ × ℝ) (ρ ρ' : ℝ), 0 < ρ ∧ 0 < ρ' ∧
      R'.ribbons = R.ribbons ∪ roundBand q ρ 1 ∪ roundBand q' ρ' (-1) ∧
      (∀ s, det3 (roundTangent s) (roundFraming 1 s) (deriv (roundFraming 1) s) =
        2 * Real.pi) ∧
      (∀ s, det3 (roundTangent s) (roundFraming (-1) s) (deriv (roundFraming (-1)) s) =
        -(2 * Real.pi)) ∧
      roundFraming 1 (1 / 4) = (0, 0, 1) ∧ roundFraming (-1) (1 / 4) = (0, 0, -1) := by
  obtain ⟨-, q, q', ρ, ρ', hρ, hρ', -, -, -, -, hr⟩ := h
  refine ⟨q, q', ρ, ρ', hρ, hρ', hr, fun s => ?_, fun s => ?_, (roundFraming_values 0).2.1,
    (roundFraming_values 0).2.2⟩
  · rw [RibbonGraphB.det3_roundFraming]
    push_cast
    ring
  · rw [RibbonGraphB.det3_roundFraming]
    push_cast
    ring

/-- The new surgery ribbons are split from the rest: the box spanned by two points of a
connected piece of the new ribbons contains no point of the graph and no point of an old surgery
ribbon. Here a connected piece is the set of the points of a continuous curve of points of new
ribbons. -/
theorem notMem_uIcc {R R' : ESRG.Rep P A B} (h : ESRG.IsBalancedStabilization.OfRep R R')
    (γ : ℝ → ℝ × ℝ × ℝ) (hγ : Continuous γ)
    (hγ' : ∀ s, ∃ z ∈ R'.ribbons, z ∉ R.ribbons ∧ z.1 = γ s) (s s' : ℝ) (p : ℝ × ℝ × ℝ)
    (hp : p ∈ R.graph.support ∪
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons) :
    p ∉ uIcc (γ s) (γ s') := by
  obtain ⟨-, q, q', ρ, ρ', hρ, hρ', -, -, hd, hR, hr⟩ := h
  have hsub : range γ ⊆ Metric.closedBall q ρ ∪ Metric.closedBall q' ρ' := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨z, hz, hzR, hzu⟩ := hγ' u
    rw [hr] at hz
    rcases hz with (hz | hz) | hz
    · exact absurd hz hzR
    · exact Or.inl (hzu ▸ RibbonGraphB.fst_mem_closedBall_of_mem_roundBand hρ.le hz)
    · exact Or.inr (hzu ▸ RibbonGraphB.fst_mem_closedBall_of_mem_roundBand hρ'.le hz)
  have hcases : range γ ⊆ Metric.closedBall q ρ ∨ range γ ⊆ Metric.closedBall q' ρ' :=
    isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range hγ) _ _
      Metric.isClosed_closedBall Metric.isClosed_closedBall hsub
      (by rw [hd.inter_eq, inter_empty])
  intro hpu
  have key : ∀ (c : ℝ × ℝ × ℝ) (r : ℝ), γ s ∈ Metric.closedBall c r →
      γ s' ∈ Metric.closedBall c r → p ∈ Metric.closedBall c r := by
    intro c r ha hb
    rw [mem_closedBall_space] at ha hb ⊢
    obtain ⟨⟨l1, l2, l3⟩, u1, u2, u3⟩ := hpu
    simp only [Prod.fst_inf, Prod.snd_inf, Prod.fst_sup, Prod.snd_sup] at l1 l2 l3 u1 u2 u3
    simp only [abs_le] at ha hb ⊢
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · rcases inf_le_iff.1 l1 with h | h <;> linarith [ha.1.1, hb.1.1]
    · rcases le_sup_iff.1 u1 with h | h <;> linarith [ha.1.2, hb.1.2]
    · rcases inf_le_iff.1 l2 with h | h <;> linarith [ha.2.1.1, hb.2.1.1]
    · rcases le_sup_iff.1 u2 with h | h <;> linarith [ha.2.1.2, hb.2.1.2]
    · rcases inf_le_iff.1 l3 with h | h <;> linarith [ha.2.2.1, hb.2.2.1]
    · rcases le_sup_iff.1 u3 with h | h <;> linarith [ha.2.2.2, hb.2.2.2]
  rcases hcases with hc | hc
  · exact disjoint_left.1 hR
      (Or.inl (key q ρ (hc (mem_range_self s)) (hc (mem_range_self s')))) hp
  · exact disjoint_left.1 hR
      (Or.inr (key q' ρ' (hc (mem_range_self s)) (hc (mem_range_self s')))) hp

/-- Real example. An extended surgered ribbon graph that has a representative in the middle
slab of the cube has a balanced stabilization. -/
theorem exists_esrg_isBalancedStabilization (R : ESRG.Rep P A B)
    (h : ∀ p ∈ R.graph.support ∪
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons,
      1 / 4 < p.1 ∧ p.1 < 3 / 4) :
    ∃ t' : ESRG P A B, ESRG.IsBalancedStabilization (Quot.mk _ R) t' := by
  obtain ⟨R', hR', -⟩ := exists_isBalancedStabilization_of_slab R h
  exact ⟨Quot.mk _ R', R, R', hR', rfl, rfl⟩

/-- Every ribbon diagram with surgery ribbons can be stabilized. The points of its graph and of
its surgery ribbons form a closed set of volume zero, so that there is room beside them in the
open cube for two disjoint closed cubes, and the round ribbons with framing numbers `1` and
`-1` are inserted there. -/
theorem exists_ofRep (R : ESRG.Rep P A B) :
    ∃ R' : ESRG.Rep P A B, ESRG.IsBalancedStabilization.OfRep R R' := by
  obtain ⟨R', q, q', ρ, hρ, hq, hq', hd, hT, hg, hr⟩ := R.exists_adjoin_round_pair 1 (-1)
  exact ⟨R', hg, q, q', ρ, ρ, hρ, hρ, hq, hq', hd, hT, hr⟩

/-- Every extended surgered ribbon graph has a balanced stabilization, whatever its graph and
its surgery ribbons are. -/
theorem exists_isBalancedStabilization (t : ESRG P A B) :
    ∃ t' : ESRG P A B, ESRG.IsBalancedStabilization t t' := by
  obtain ⟨R, rfl⟩ := Quot.exists_rep t
  obtain ⟨R', hR'⟩ := exists_ofRep R
  exact ⟨Quot.mk _ R', R, R', hR', rfl, rfl⟩

/-- Real example, built with nothing assumed. The empty extended surgered ribbon graph, with no
ribbon, no coupon and no surgery ribbon, has a balanced stabilization: the pair of unlinked
round surgery ribbons with framing numbers `1` and `-1` beside the empty graph. -/
theorem exists_isBalancedStabilization_void (hA : A.pts = ∅) (hB : B.pts = ∅) (P : Set C) :
    ∃ R R' : ESRG.Rep P A B, R.graph = Diagram.void hA hB ∧ R.ribbons = ∅ ∧
      R'.graph = Diagram.void hA hB ∧
      R'.ribbons =
        roundBand (((1 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) 1 ∪
        roundBand (((7 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) (-1) ∧
      ESRG.IsBalancedStabilization (Quot.mk _ R) (Quot.mk _ R') := by
  let R : ESRG.Rep P A B :=
    ⟨(Diagram.void hA hB, ∅), fun r => r.elim0, _, (Diagram.void hA hB).isSurgeryLink_void⟩
  obtain ⟨R', hR', hr⟩ := exists_isBalancedStabilization_of_slab R fun p hp => by
    have hp' : p ∈ (Diagram.void hA hB : Diagram A B).support ∪
        (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' ∅ := hp
    rw [Diagram.void_support, image_empty, union_empty] at hp'
    exact absurd hp' (notMem_empty p)
  refine ⟨R, R', rfl, rfl, hR'.1, ?_, R, R', hR', rfl, rfl⟩
  rw [hr]
  show (∅ ∪ _) ∪ _ = _
  rw [empty_union]

/-- Real example, built with nothing assumed. The surgery unknot, whose surgery ribbon is the
annulus of the library, which is the round ribbon of radius `1 / 4` around the centre of the
cube with framing number `0`, has a balanced stabilization: the pair of unlinked round surgery
ribbons with framing numbers `1` and `-1` is added to it. -/
theorem exists_isBalancedStabilization_unknot (hA : A.pts = ∅) (hB : B.pts = ∅) (P : Set C) :
    ∃ R R' : ESRG.Rep P A B, R.graph = Diagram.void hA hB ∧
      R.ribbons = (Diagram.loop Boundary.empty_pts Boundary.empty_pts (𝟙_ C) true :
        Diagram (Boundary.empty : Boundary C) Boundary.empty).figure.bands ∧
      R.ribbons = roundBand ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) (1 / 4) 0 ∧
      R'.ribbons = R.ribbons ∪
        roundBand (((1 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) 1 ∪
        roundBand (((7 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) (-1) ∧
      ESRG.IsBalancedStabilization (Quot.mk _ R) (Quot.mk _ R') := by
  have hd : Disjoint (Diagram.void hA hB : Diagram A B).support
      (Diagram.loop Boundary.empty_pts Boundary.empty_pts (𝟙_ C) true :
        Diagram (Boundary.empty : Boundary C) Boundary.empty).support := by
    rw [Diagram.void_support]
    exact empty_disjoint _
  let R : ESRG.Rep P A B := ⟨(Diagram.void hA hB, _), fun r => r.elim0,
    Diagram.loop Boundary.empty_pts Boundary.empty_pts (𝟙_ C) true, rfl, hd, rfl⟩
  have hr0 : R.ribbons = roundBand ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) (1 / 4) 0 :=
    (Diagram.roundBand_zero_eq_loop Boundary.empty_pts Boundary.empty_pts (𝟙_ C) true).symm
  obtain ⟨R', hR', hr⟩ := exists_isBalancedStabilization_of_slab R fun p hp => by
    have hp' : p ∈ (Diagram.void hA hB : Diagram A B).support ∪
        (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons := hp
    rw [Diagram.void_support, hr0, image_fst_roundBand, empty_union] at hp'
    obtain ⟨s, rfl⟩ := hp'
    show (1 / 4 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 3 / 4
    constructor <;> norm_num
  exact ⟨R, R', rfl, rfl, hr0, hr, R, R', hR', rfl, rfl⟩

/-- Real example, built with nothing assumed. The annulus of a colour `X` of `P` as graph,
without surgery ribbons, has a balanced stabilization: the same annulus with the pair of
unlinked round surgery ribbons with framing numbers `1` and `-1` beside it. -/
theorem exists_isBalancedStabilization_loop (hA : A.pts = ∅) (hB : B.pts = ∅) (X : C)
    (hX : X ∈ P) (ε : Bool) :
    ∃ R R' : ESRG.Rep P A B, R.graph = Diagram.loop hA hB X ε ∧ R.ribbons = ∅ ∧
      R'.graph = Diagram.loop hA hB X ε ∧
      R'.ribbons =
        roundBand (((1 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) 1 ∪
        roundBand (((7 / 8 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) : ℝ × ℝ × ℝ) (1 / 16) (-1) ∧
      ESRG.IsBalancedStabilization (Quot.mk _ R) (Quot.mk _ R') := by
  let R : ESRG.Rep P A B :=
    ⟨(Diagram.loop hA hB X ε, ∅), fun _ => hX, _, (Diagram.loop hA hB X ε).isSurgeryLink_void⟩
  obtain ⟨R', hR', hr⟩ := exists_isBalancedStabilization_of_slab R fun p hp => by
    have hp' : p ∈ (Diagram.loop hA hB X ε : Diagram A B).support ∪
        (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' ∅ := hp
    rw [image_empty, union_empty] at hp'
    rcases hp' with hp' | hp'
    · obtain ⟨r, hp'⟩ := mem_iUnion.1 hp'
      obtain ⟨s, -, rfl⟩ := hp'
      show (1 / 4 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 3 / 4
      constructor <;> norm_num
    · obtain ⟨c, -⟩ := mem_iUnion.1 hp'
      exact c.elim0
  refine ⟨R, R', rfl, rfl, hR'.1, ?_, R, R', hR', rfl, rfl⟩
  rw [hr]
  show (∅ ∪ _) ∪ _ = _
  rw [empty_union]

/-- Failing example. An extended surgered ribbon graph without surgery ribbons is not a
balanced stabilization of any extended surgered ribbon graph: a balanced stabilization has
surgery ribbons. -/
theorem not_isBalancedStabilization_of_ribbons_empty (t : ESRG P A B)
    (R' : ESRG.Rep P A B) (h : R'.ribbons = ∅) :
    ¬ t.IsBalancedStabilization (Quot.mk _ R') := by
  rintro ⟨R₀, R₀', h₀, -, e⟩
  have h0 : R₀'.ribbons = ∅ := (ESRG.Rep.esrg_eq_iff.1 e).ribbons_eq_empty_iff.2 h
  obtain ⟨-, q, q', ρ, ρ', -, -, -, -, -, -, hr⟩ := h₀
  have hm : (roundCircle q ρ 0, (1 : ℝ) • roundTangent 0,
      (1 : ℝ) • roundFraming 1 0 + (0 : ℝ) • roundTangent 0) ∈ R₀'.ribbons := by
    rw [hr]
    exact Or.inl (Or.inr ⟨0, 1, 1, 0, one_ne_zero, one_pos, rfl⟩)
  rw [h0] at hm
  exact hm

/-- A balanced stabilization does not change the graph: the graph of a balanced stabilization
has a ribbon exactly when the graph of the extended surgered ribbon graph has one. -/
theorem graph_ribbons_eq_zero_iff (R R' : ESRG.Rep P A B)
    (h : ESRG.IsBalancedStabilization (Quot.mk _ R) (Quot.mk _ R')) :
    R.graph.graph.ribbons = 0 ↔ R'.graph.graph.ribbons = 0 := by
  obtain ⟨R₀, R₀', h₀, e, e'⟩ := h
  rw [← (ESRG.Rep.esrg_eq_iff.1 e).ribbons_graph_eq_zero_iff,
    ← (ESRG.Rep.esrg_eq_iff.1 e').ribbons_graph_eq_zero_iff, h₀.1]

/-- Failing example. An extended surgered ribbon graph whose graph is an annulus is not a
balanced stabilization of one whose graph is empty: the new ribbons are surgery ribbons. -/
theorem not_isBalancedStabilization_loop (hA : A.pts = ∅) (hB : B.pts = ∅) (X : C) (ε : Bool)
    (R R' : ESRG.Rep P A B) (hg : R.graph = Diagram.void hA hB)
    (hg' : R'.graph = Diagram.loop hA hB X ε) :
    ¬ ESRG.IsBalancedStabilization (Quot.mk _ R) (Quot.mk _ R') := by
  intro h
  have h0 : R'.graph.graph.ribbons = 0 := (graph_ribbons_eq_zero_iff R R' h).1 (by rw [hg]; rfl)
  rw [hg'] at h0
  exact one_ne_zero h0

/-- A balanced stabilization keeps the colours of the graph: if the class of `R'` is a balanced
stabilization of the class of `R`, the ribbons of the graphs of `R` and of `R'` have the same
set of colours. -/
theorem range_colouring_ribbon_eq (R R' : ESRG.Rep P A B)
    (h : ESRG.IsBalancedStabilization (Quot.mk _ R) (Quot.mk _ R')) :
    range R'.graph.colouring.ribbon = range R.graph.colouring.ribbon := by
  obtain ⟨R₀, R₀', h₀, e, e'⟩ := h
  rw [(ESRG.Rep.esrg_eq_iff.1 e').range_colouring_ribbon_eq,
    (ESRG.Rep.esrg_eq_iff.1 e).range_colouring_ribbon_eq, h₀.1]

/-- Failing example. A balanced stabilization does not change the colours of the graph: an
extended surgered ribbon graph whose graph is the annulus of colour `Y` is not a balanced
stabilization of one whose graph is the annulus of another colour `X`, whatever the surgery
ribbons are. -/
theorem not_isBalancedStabilization_loop_of_ne (hA : A.pts = ∅) (hB : B.pts = ∅) (X Y : C)
    (hXY : X ≠ Y) (ε ε' : Bool) (R R' : ESRG.Rep P A B) (hg : R.graph = Diagram.loop hA hB X ε)
    (hg' : R'.graph = Diagram.loop hA hB Y ε') :
    ¬ ESRG.IsBalancedStabilization (Quot.mk _ R) (Quot.mk _ R') := by
  intro h
  have hY : Y ∈ range R'.graph.colouring.ribbon := by
    rw [hg']
    exact ⟨(0 : Fin 1), rfl⟩
  rw [range_colouring_ribbon_eq R R' h, hg] at hY
  obtain ⟨r, hr⟩ := hY
  exact hXY hr

/-- A balanced stabilization adds two surgery ribbons: the set of the points of the surgery
ribbons after the insertion is not connected. -/
theorem not_isPreconnected_image_ribbons {R R' : ESRG.Rep P A B}
    (h : ESRG.IsBalancedStabilization.OfRep R R') :
    ¬ _root_.IsPreconnected
      ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R'.ribbons) := by
  obtain ⟨-, q, q', ρ, ρ', hρ, hρ', -, -, hd, hR, hr⟩ := h
  obtain ⟨Λ, hΛ⟩ := R.exists_link
  have hcl : IsClosed
      ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons) := by
    rw [← hΛ.support_eq]
    exact Λ.isCompact_support.isClosed
  have h1 : roundCircle q ρ 0 ∈
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R'.ribbons := by
    rw [hr]
    exact ⟨_, Or.inl (Or.inr ⟨0, 1, 1, 0, one_ne_zero, one_pos, rfl⟩), rfl⟩
  have h2 : roundCircle q' ρ' 0 ∈
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R'.ribbons := by
    rw [hr]
    exact ⟨_, Or.inr ⟨0, 1, 1, 0, one_ne_zero, one_pos, rfl⟩, rfl⟩
  have hb1 := roundCircle_mem_closedBall q hρ.le 0
  have hb2 := roundCircle_mem_closedBall q' hρ'.le 0
  have hcov : (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R'.ribbons ⊆
      Metric.closedBall q ρ ∪
        ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons ∪
          Metric.closedBall q' ρ') := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hr] at hz
    rcases hz with (hz | hz) | hz
    · exact Or.inr (Or.inl ⟨z, hz, rfl⟩)
    · exact Or.inl (RibbonGraphB.fst_mem_closedBall_of_mem_roundBand hρ.le hz)
    · exact Or.inr (Or.inr (RibbonGraphB.fst_mem_closedBall_of_mem_roundBand hρ'.le hz))
  have hdj : (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R'.ribbons ∩
      (Metric.closedBall q ρ ∩
        ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons ∪
          Metric.closedBall q' ρ')) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro p ⟨-, hp1, hp2 | hp2⟩
    · exact disjoint_left.1 hR (Or.inl hp1) (Or.inr hp2)
    · exact disjoint_left.1 hd hp1 hp2
  intro hpre
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre _ _ Metric.isClosed_closedBall
    (hcl.union Metric.isClosed_closedBall) hcov hdj with h' | h'
  · exact disjoint_left.1 hd (h' h2) hb2
  · rcases h' h1 with h'' | h''
    · exact disjoint_left.1 hR (Or.inl hb1) (Or.inr h'')
    · exact disjoint_left.1 hd hb1 h''

/-- Failing example. One surgery ribbon is not a balanced stabilization: an extended surgered
ribbon graph whose surgery ribbons form a connected set of points is not a balanced
stabilization of any extended surgered ribbon graph. -/
theorem not_isBalancedStabilization_of_isPreconnected (t : ESRG P A B) (R' : ESRG.Rep P A B)
    (h : _root_.IsPreconnected
      ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R'.ribbons)) :
    ¬ t.IsBalancedStabilization (Quot.mk _ R') := by
  rintro ⟨R₀, R₀', h₀, -, e⟩
  exact not_isPreconnected_image_ribbons h₀ ((ESRG.Rep.esrg_eq_iff.1 e).isPreconnected_iff.2 h)

/-- Failing example. A single round surgery ribbon, whatever its framing number is, beside any
graph, is not a balanced stabilization of any extended surgered ribbon graph: a balanced
stabilization inserts two surgery ribbons. -/
theorem not_isBalancedStabilization_round (t : ESRG P A B) (R' : ESRG.Rep P A B)
    (q : ℝ × ℝ × ℝ) (ρ : ℝ) (k : ℤ) (hr : R'.ribbons = roundBand q ρ k) :
    ¬ t.IsBalancedStabilization (Quot.mk _ R') := by
  refine not_isBalancedStabilization_of_isPreconnected t R' ?_
  rw [hr]
  exact isPreconnected_image_fst_roundBand q ρ k

/-- Failing example. A balanced stabilization keeps the old surgery ribbons: an extended
surgered ribbon graph that has only two round surgery ribbons is not a balanced stabilization
of one that has a surgery ribbon. -/
theorem not_isBalancedStabilization_of_two_round (R R' : ESRG.Rep P A B) (h : R.ribbons ≠ ∅)
    (q q' : ℝ × ℝ × ℝ) (ρ ρ' : ℝ) (k k' : ℤ)
    (hr' : R'.ribbons = roundBand q ρ k ∪ roundBand q' ρ' k') :
    ¬ ESRG.IsBalancedStabilization (Quot.mk _ R) (Quot.mk _ R') := by
  rintro ⟨R₀, R₀', ⟨-, q₁, q₂, ρ₁, ρ₂, hρ₁, hρ₂, -, -, hd, hR, hr⟩, e, e'⟩
  have h0 : R₀.ribbons ≠ ∅ := fun h0 =>
    h ((ESRG.Rep.esrg_eq_iff.1 e).ribbons_eq_empty_iff.1 h0)
  have h3 : R'.HasThreePieces := (ESRG.Rep.esrg_eq_iff.1 e').hasThreePieces_iff.1
    (ESRG.Rep.hasThreePieces_of_round hρ₁.le hρ₂.le hd hR hr h0)
  refine ESRG.Rep.not_hasThreePieces_of_isPreconnected
    (isPreconnected_range (contDiff_roundCircle q ρ).continuous)
    (isPreconnected_range (contDiff_roundCircle q' ρ').continuous) ?_ h3
  rw [hr', image_union, image_fst_roundBand, image_fst_roundBand]

/-- One full turn and no more. On each of the two new surgery ribbons the framing vector is a
positive multiple of the normal `(1, 0, 0)` of the plane of the circle at one point only: of
three points of new surgery ribbons with such a framing vector, two coincide. -/
theorem eq_of_normal {R R' : ESRG.Rep P A B} (h : ESRG.IsBalancedStabilization.OfRep R R')
    (z₁ z₂ z₃ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))
    (h₁ : z₁ ∈ R'.ribbons ∧ z₁ ∉ R.ribbons ∧ 0 < z₁.2.2.1 ∧ z₁.2.2.2.1 = 0 ∧ z₁.2.2.2.2 = 0)
    (h₂ : z₂ ∈ R'.ribbons ∧ z₂ ∉ R.ribbons ∧ 0 < z₂.2.2.1 ∧ z₂.2.2.2.1 = 0 ∧ z₂.2.2.2.2 = 0)
    (h₃ : z₃ ∈ R'.ribbons ∧ z₃ ∉ R.ribbons ∧ 0 < z₃.2.2.1 ∧ z₃.2.2.2.1 = 0 ∧ z₃.2.2.2.2 = 0) :
    z₁.1 = z₂.1 ∨ z₁.1 = z₃.1 ∨ z₂.1 = z₃.1 := by
  obtain ⟨-, q, q', ρ, ρ', -, -, -, -, -, -, hr⟩ := h
  have key : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      z ∈ R'.ribbons ∧ z ∉ R.ribbons ∧ 0 < z.2.2.1 ∧ z.2.2.2.1 = 0 ∧ z.2.2.2.2 = 0 →
      z.1 = (q.1, q.2.1 + ρ, q.2.2) ∨ z.1 = (q'.1, q'.2.1 + ρ', q'.2.2) := by
    rintro z ⟨hz, hzR, hpos, h2, h3⟩
    rw [hr] at hz
    rcases hz with (hz | hz) | hz
    · exact absurd hz hzR
    · exact Or.inl ((RibbonGraphB.fst_eq_of_mem_roundBand (Or.inl rfl) hz h2 h3).1 hpos)
    · exact Or.inr ((RibbonGraphB.fst_eq_of_mem_roundBand (Or.inr rfl) hz h2 h3).1 hpos)
  rcases key z₁ h₁ with a | a <;> rcases key z₂ h₂ with b | b <;>
    rcases key z₃ h₃ with c | c <;> simp [a, b, c]

/-- The setting of the source. Over the finite-dimensional representations of a Hopf algebra
`U` over a field, with any set `P` of them as the colours allowed on the graph, the empty
extended surgered ribbon graph has a balanced stabilization, and so has the annulus labelled by
a member of `P`. -/
theorem exists_isBalancedStabilization_rep {k : Type u} {U : Type v} [Field k] [Ring U]
    [HopfAlgebra k U] (P : Set (Hopf.FDRep k U)) {A B : Boundary (Hopf.FDRep k U)}
    (hA : A.pts = ∅) (hB : B.pts = ∅) :
    (∃ R R' : ESRG.Rep P A B, R.graph = Diagram.void hA hB ∧ R.ribbons = ∅ ∧
      ESRG.IsBalancedStabilization (Quot.mk _ R) (Quot.mk _ R')) ∧
      ∀ X ∈ P, ∀ ε : Bool, ∃ R R' : ESRG.Rep P A B, R.graph = Diagram.loop hA hB X ε ∧
        R.ribbons = ∅ ∧ ESRG.IsBalancedStabilization (Quot.mk _ R) (Quot.mk _ R') := by
  refine ⟨?_, fun X hX ε => ?_⟩
  · obtain ⟨R, R', hg, hr, -, -, h⟩ := exists_isBalancedStabilization_void hA hB P
    exact ⟨R, R', hg, hr, h⟩
  · obtain ⟨R, R', hg, hr, -, -, h⟩ := exists_isBalancedStabilization_loop hA hB X hX ε
    exact ⟨R, R', hg, hr, h⟩

end StabilizationSanity

end RibbonGraphB
