/-
Tests for the parts of the Reidemeister moves on plane diagrams.
-/
import Canon.Published3.Diagram.PlaneMoveParts
import Canon.Diagram.PlaneMoves.Sanity
import Canon.Diagram.UnorientedMoves.Sanity
import Canon.Lemmas.Links3.Diagram.FramedReorient

/-!
# Tests for the parts of the Reidemeister moves on plane diagrams

* The crossings of two arcs are crossings of the diagram, and every crossing is one of two full
  circles; on an arc shorter than the circle the self-crossings are the double points of the arc.
  They are computed for the circle with a kink and for two circles with a finger pushed over.
* A local change is an equivalence relation for a fixed disc, keeps everything outside the disc,
  and each of the moves is one.
* The second move and the framed first move in the direction that adds crossings raise the number
  of crossings by two and keep the writhe; they give back the moves of `Canon.Diagram.PlaneMoves`.
* The third moves with three crossings of one sign: an example of either sign, and a third move
  with mixed signs.
* Framed Reidemeister equivalence without directions is the relation for directed diagrams after
  the reversal of some curves; for knots it is Reidemeister equivalence with equal writhes.
-/

namespace Published3

namespace PlaneDiagram

open Diagram Diagram.PlaneDiagram Diagram.Witness

variable {n : ℕ}

/-! ### Crossings of arcs -/

section Crossings

variable {D : Diagram.PlaneDiagram n} {i j : Fin n} {a b a' b' : ℝ}

/-- The image of a crossing of two arcs is a crossing of the diagram. -/
theorem apply_mem_crossings_of_mem_mutualCrossings {p : ℝ × ℝ}
    (hp : p ∈ mutualCrossings D i a b j a' b') : D i p.1 ∈ D.crossings ∧ D i p.1 = D j p.2 :=
  ⟨⟨i, j, p.1, p.2, rfl, hp.1.2.2.symm, hp.2⟩, hp.1.2.2⟩

/-- **Every crossing of the diagram is a crossing of two full circles.** -/
theorem mem_crossings_iff_exists_mutualCrossings {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ D.crossings ↔
      ∃ i j, ∃ p ∈ mutualCrossings D i 0 (2 * Real.pi) j 0 (2 * Real.pi), D i p.1 = x := by
  constructor
  · rintro ⟨i, j, s, t, hs, ht, hne⟩
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos s 0
    obtain ⟨l, hl, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t 0
    rw [zero_add] at hk hl
    have es : D i (s + k • (2 * Real.pi)) = D i s := (D.periodic i).zsmul k s
    have et : D j (t + l • (2 * Real.pi)) = D j t := (D.periodic j).zsmul l t
    refine ⟨i, j, (s + k • (2 * Real.pi), t + l • (2 * Real.pi)),
      ⟨⟨Set.Ico_subset_Icc_self hk, Set.Ico_subset_Icc_self hl, ?_⟩, ?_⟩, ?_⟩
    · rw [es, et, hs, ht]
    · rintro ⟨h1, m, hm⟩
      refine hne ⟨h1, m - k + l, ?_⟩
      simp only [zsmul_eq_mul] at hm
      push_cast
      linarith
    · rw [es, hs]
  · rintro ⟨i, j, p, hp, rfl⟩
    exact (apply_mem_crossings_of_mem_mutualCrossings hp).1

/-- Exchanging the two arcs exchanges the two parameters of each crossing. -/
theorem mem_mutualCrossings_swap {p : ℝ × ℝ} :
    p.swap ∈ mutualCrossings D j a' b' i a b ↔ p ∈ mutualCrossings D i a b j a' b' := by
  refine and_congr (mem_arcMeet_swap D i j a b a' b' p.swap) (not_congr ?_)
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- **On an arc shorter than the circle the self-crossings are the double points of the arc.** -/
theorem selfCrossings_eq_arcSelfMeet (hab : b < a + 2 * Real.pi) :
    selfCrossings D i a b = D.arcSelfMeet i a b := by
  ext p
  constructor
  · rintro ⟨⟨⟨h1, h2, h3⟩, -⟩, h4⟩
    exact ⟨h1, h2, h4, h3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2, h4⟩, fun h => h3.ne (eq_of_sameParam_of_mem_Icc hab h1 h2 h)⟩, h3⟩

/-- Closing up is no crossing: the end points of a full circle have the same image, but they are the
same point of the circle. -/
theorem notMem_selfCrossings_add_two_pi (D : Diagram.PlaneDiagram n) (i : Fin n) (a b s : ℝ) :
    (s, s + 2 * Real.pi) ∉ selfCrossings D i a b ∧ (s, s) ∉ mutualCrossings D i a b i a b :=
  ⟨fun h => h.1.2 ⟨rfl, -1, by push_cast; ring⟩, fun h => h.2 ⟨rfl, 0, by push_cast; ring⟩⟩

/-- **The self-crossings of the circle with kinks**: the arc of the round circle has none, with a
kink at the top it crosses itself once, at the parameters `π/6 < 5π/6`, and with a second kink at
the bottom twice. -/
theorem selfCrossings_kinkDiagram (r₁ r₂ : Bool) :
    selfCrossings (kinkDiagram false false r₁ r₂) 0 (-kinkArc) kinkArc = ∅ ∧
      selfCrossings (kinkDiagram true false r₁ r₂) 0 (-kinkArc) kinkArc =
        {(Real.pi / 6, 5 * Real.pi / 6)} ∧
      selfCrossings (kinkDiagram true true r₁ r₂) 0 (-kinkArc) kinkArc =
        {(-(5 * Real.pi / 6), -(Real.pi / 6)), (Real.pi / 6, 5 * Real.pi / 6)} := by
  have hab : kinkArc < -kinkArc + 2 * Real.pi := by linarith [kinkArc_sub_lt]
  rw [selfCrossings_eq_arcSelfMeet hab, selfCrossings_eq_arcSelfMeet hab,
    selfCrossings_eq_arcSelfMeet hab]
  exact ⟨kinkDiagram_doublePoints_false_false r₁ r₂, kinkDiagram_doublePoints_true_false r₁ r₂,
    kinkDiagram_doublePoints_true_true r₁ r₂⟩

/-- **The crossings of two arcs of two circles**: the left half of the second curve and the right
half of the first circle do not meet when the circles are disjoint; when a finger of the second
curve reaches over the first circle they cross twice. -/
theorem mutualCrossings_bigonDiagram (o₁ o₂ : Bool) :
    mutualCrossings (bigonDiagram false o₁ o₂) 1 (Real.pi / 2) (3 * Real.pi / 2) 0
        (-(Real.pi / 2)) (Real.pi / 2) = ∅ ∧
      mutualCrossings (bigonDiagram true o₁ o₂) 1 (Real.pi / 2) (3 * Real.pi / 2) 0
          (-(Real.pi / 2)) (Real.pi / 2) =
        {(2 * Real.pi / 3, Real.pi / 3), (4 * Real.pi / 3, -(Real.pi / 3))} := by
  have key : ∀ e, mutualCrossings (bigonDiagram e o₁ o₂) 1 (Real.pi / 2) (3 * Real.pi / 2) 0
      (-(Real.pi / 2)) (Real.pi / 2) =
        (bigonDiagram e o₁ o₂).arcMeet 1 (Real.pi / 2) (3 * Real.pi / 2) 0 (-(Real.pi / 2))
          (Real.pi / 2) := fun e => by
    ext p
    exact ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h'.1 (by decide)⟩⟩
  rw [key, key, arcMeet_bigonDiagram, arcMeet_bigonDiagram]
  refine ⟨?_, ?_⟩
  · ext p
    simp
  · ext p
    simp

end Crossings

/-! ### Changes inside a disc -/

section LocalChange

variable {D D' D'' : Diagram.PlaneDiagram n} {c c' : EuclideanSpace ℝ (Fin 2)} {r r' : ℝ}

/-- **A local change keeps everything outside the open disc**: the same points of the parameter
circles are mapped into it, and the other points have the same image and the same upper
branches. -/
theorem isLocalChange_iff :
    IsLocalChange D D' c r ↔ 0 < r ∧ ∀ j u, (D j u ∈ Metric.ball c r ↔ D' j u ∈ Metric.ball c r) ∧
      (D j u ∉ Metric.ball c r → D' j u = D j u ∧ (D'.IsOver j u ↔ D.IsOver j u)) := by
  constructor
  · rintro ⟨hr, C, O, h1, h2, h3⟩
    exact ⟨hr, fun j u => ⟨(h2.2 j u).trans (h3.2 j u).symm,
      fun hu => h1 j u fun hO => hu ((h2.2 j u).2 hO)⟩⟩
  · rintro ⟨hr, h⟩
    refine ⟨hr, fun j u => D j u ∈ Metric.closedBall c r, fun j u => D j u ∈ Metric.ball c r,
      fun j u hu => (h j u).2 hu, ⟨fun j u => Iff.rfl, fun j u => Iff.rfl⟩, fun j u => ?_,
      fun j u => (h j u).1.symm⟩
    by_cases hu : D j u ∈ Metric.ball c r
    · exact ⟨fun _ => Metric.ball_subset_closedBall hu,
        fun _ => Metric.ball_subset_closedBall ((h j u).1.1 hu)⟩
    · rw [((h j u).2 hu).1]

/-- A diagram differs from itself by a local change in every disc, and a disc has a positive
radius. -/
theorem isLocalChange_self_iff : IsLocalChange D D c r ↔ 0 < r :=
  isLocalChange_iff.trans ⟨fun h => h.1, fun h =>
    ⟨h, fun _ _ => ⟨Iff.rfl, fun _ => ⟨rfl, Iff.rfl⟩⟩⟩⟩

/-- Local changes in a disc can be undone. -/
theorem IsLocalChange.symm (h : IsLocalChange D D' c r) : IsLocalChange D' D c r := by
  rw [isLocalChange_iff] at h ⊢
  refine ⟨h.1, fun j u => ⟨(h.2 j u).1.symm, fun hu => ?_⟩⟩
  have h1 := (h.2 j u).2 fun hD => hu ((h.2 j u).1.1 hD)
  exact ⟨h1.1.symm, h1.2.symm⟩

/-- Local changes in one disc can be made one after the other. -/
theorem IsLocalChange.trans (h : IsLocalChange D D' c r) (h' : IsLocalChange D' D'' c r) :
    IsLocalChange D D'' c r := by
  rw [isLocalChange_iff] at h h' ⊢
  refine ⟨h.1, fun j u => ⟨(h.2 j u).1.trans (h'.2 j u).1, fun hu => ?_⟩⟩
  have h1 := (h.2 j u).2 hu
  have h2 := (h'.2 j u).2 fun hD => hu ((h.2 j u).1.2 hD)
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- A local change in a disc is one in every larger disc. -/
theorem IsLocalChange.mono (h : IsLocalChange D D' c r)
    (hsub : Metric.ball c r ⊆ Metric.ball c' r') (hr : 0 < r') : IsLocalChange D D' c' r' := by
  rw [isLocalChange_iff] at h ⊢
  refine ⟨hr, fun j u => ⟨?_, fun hu => (h.2 j u).2 fun hD => hu (hsub hD)⟩⟩
  by_cases hD : D j u ∈ Metric.ball c r
  · exact ⟨fun _ => hsub ((h.2 j u).1.1 hD), fun _ => hsub hD⟩
  · rw [((h.2 j u).2 hD).1]

/-- **Outside the disc the two diagrams have the same crossings, with the same signs.** -/
theorem IsLocalChange.crossings (h : IsLocalChange D D' c r) (x : EuclideanSpace ℝ (Fin 2)) :
    (x ∉ Metric.ball c r → (x ∈ D'.crossings ↔ x ∈ D.crossings)) ∧
      (x ∉ Metric.closedBall c r → D'.localWrithe x = D.localWrithe x) := by
  obtain ⟨-, C, O, h⟩ := h
  exact changedInDisc_crossings h x

/-- **A kink is added by a local change**: the round circle and the circle with a kink differ only
inside the disc of the kink. -/
theorem isLocalChange_kinkDiagram (r₁ r₂ : Bool) :
    IsLocalChange (kinkDiagram false false r₁ r₂) (kinkDiagram true false r₁ r₂) kinkCentre
      (197 / 100) :=
  ⟨by norm_num, _, _, changedInDisc_kinkDiagram true false r₁ r₂⟩

/-- A disc that does not meet the diagram changes nothing. -/
theorem IsLocalChange.eq_of_forall_notMem (h : IsLocalChange D D' c r)
    (hD : ∀ j u, D j u ∉ Metric.ball c r) : D = D' := by
  rw [isLocalChange_iff] at h
  exact Diagram.PlaneDiagram.ext (fun j u => ((h.2 j u).2 (hD j u)).1.symm)
    fun j u => ((h.2 j u).2 (hD j u)).2.symm

/-- Non-example: the round circle and the circle with a kink do not differ by a local change in the
disc of radius `1/2` about the origin, which the round circle does not meet. -/
theorem not_isLocalChange_kinkDiagram (r₁ r₂ : Bool) :
    ¬ IsLocalChange (kinkDiagram false false r₁ r₂) (kinkDiagram true false r₁ r₂) !₂[0, 0]
      (1 / 2) := by
  intro h
  have e := congrArg crossingNumber (h.eq_of_forall_notMem fun j u hu => by
    rw [kinkDiagram_false_false_apply, mk_mem_ball_iff (by norm_num)] at hu
    have := Real.sin_sq_add_cos_sq u
    nlinarith)
  rw [crossingNumber_kinkDiagram_false_false, crossingNumber_kinkDiagram_true_false] at e
  exact absurd e (by decide)

end LocalChange

/-! ### The moves that add two crossings -/

section Adding

variable {D D' : Diagram.PlaneDiagram n}

/-- **The second Reidemeister move adds two crossings in one of its directions.** -/
theorem isOmega2_iff_addsBigon : D.IsOmega2 D' ↔ AddsBigon D D' ∨ AddsBigon D' D :=
  Iff.rfl

/-- **The framed first move adds two curls in one of its directions.** -/
theorem isFOmega1_iff_addsCurlPair : D.IsFOmega1 D' ↔ AddsCurlPair D D' ∨ AddsCurlPair D' D :=
  Iff.rfl

/-- A second move that adds two crossings is a local change, raises the number of crossings by two,
keeps the writhe, and is not a move of this kind when it is read backwards. -/
theorem AddsBigon.crossingNumber_eq (h : AddsBigon D D') :
    (∃ c r, IsLocalChange D D' c r) ∧ D'.crossingNumber = D.crossingNumber + 2 ∧
      D'.writhe = D.writhe ∧ ¬ AddsBigon D' D := by
  have hw := IsOmega2.writhe_eq (Or.inl h)
  obtain ⟨c, r, i, j, a, b, a', b', p, q, h⟩ := h
  have e := h.crossingNumber_eq
  refine ⟨⟨c, r, h.radius_pos, _, _, h.1⟩, e, hw, ?_⟩
  rintro ⟨c, r, i, j, a, b, a', b', p, q, h'⟩
  have e' := h'.crossingNumber_eq
  omega

/-- A framed first move that adds two curls is a local change, raises the number of crossings by
two, keeps the writhe, and is not a move of this kind when it is read backwards. -/
theorem AddsCurlPair.crossingNumber_eq (h : AddsCurlPair D D') :
    (∃ c r, IsLocalChange D D' c r) ∧ D'.crossingNumber = D.crossingNumber + 2 ∧
      D'.writhe = D.writhe ∧ ¬ AddsCurlPair D' D := by
  obtain ⟨c, r, i, a, b, p, q, h⟩ := h
  have e := h.crossingNumber_eq
  refine ⟨⟨c, r, ?_, _, _, h.1⟩, e, h.writhe_eq, ?_⟩
  · exact Metric.pos_of_mem_ball h.apply_mem_ball.1
  · rintro ⟨c, r, i, a, b, p, q, h'⟩
    have e' := h'.crossingNumber_eq
    omega

/-- **A finger pushed over a circle**: two disjoint circles become two circles that cross twice, the
finger over the circle or under it.  In the clasp, where the finger passes over at one crossing and
under at the other, nothing was pushed across. -/
theorem addsBigon_bigonDiagram_cases (o₁ o₂ : Bool) :
    AddsBigon (bigonDiagram false o₁ o₂) (bigonDiagram true true true) ∧
      AddsBigon (bigonDiagram false o₁ o₂) (bigonDiagram true false false) ∧
      ¬ AddsBigon (bigonDiagram false o₁ o₂) (bigonDiagram true true false) :=
  ⟨⟨_, _, _, _, _, _, _, _, _, _, addsBigon_bigonDiagram o₁ o₂⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, addsBigon_bigonDiagram_under o₁ o₂⟩,
    fun h => not_isOmega2_clasp o₁ o₂ (Or.inl h)⟩

/-- **Two curls on the round circle**: the circle with two kinks arises by a framed first move from
the round circle exactly if the two kinks have opposite signs; one kink alone does not. -/
theorem addsCurlPair_kinkDiagram_iff (r₁ r₂ : Bool) :
    (AddsCurlPair (kinkDiagram false false r₁ r₂) (kinkDiagram true true r₁ r₂) ↔ r₁ = r₂) ∧
      ¬ AddsCurlPair (kinkDiagram false false r₁ r₂) (kinkDiagram true false r₁ r₂) := by
  refine ⟨⟨fun h => (isFOmega1_kinkDiagram_iff r₁ r₂).1 (Or.inl h), ?_⟩,
    fun h => not_isFOmega1_kinkDiagram r₁ r₂ (Or.inl h)⟩
  rintro rfl
  exact ⟨_, _, _, _, _, _, _, addsTwoCurls_kinkDiagram r₁⟩

/-- Two kinks on opposite sides of the strand, whose loops turn opposite ways, do not arise by a
framed first move, whatever the signs of their crossings. -/
theorem not_addsCurlPair_mixDiagram (r₁ r₂ r₁' r₂' : Bool) :
    ¬ AddsCurlPair (kinkDiagram false false r₁' r₂') (mixDiagram r₁ r₂) :=
  fun h => not_isFOmega1_mixDiagram r₁ r₂ r₁' r₂' (Or.inl h)

end Adding

/-! ### Third moves with three crossings of one sign -/

section EqualSign

variable {D D' : Diagram.PlaneDiagram n}

/-- A third move with three crossings of one sign is a third move, and so is its inverse. -/
theorem IsEqualSignOmega3.isOmega3 (h : IsEqualSignOmega3 D D') :
    D.IsOmega3 D' ∧ IsEqualSignOmega3 D' D := by
  obtain ⟨s, h⟩ := h
  exact ⟨isOmega3_iff_exists_isOrientedMove.2 ⟨_, h⟩, s, h.symm⟩

/-- **The three crossings in the disc of the move have the same sign.** -/
theorem isEqualSignOmega3_iff :
    IsEqualSignOmega3 D D' ↔ ∃ (ε : ℤ), ∃ c r i j k a b a' b' a'' b'' x y z x' y' z',
      SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z' ∧
        ∀ p ∈ D.crossings ∩ Metric.closedBall c r, D.localWrithe p = ε := by
  have key : ∀ {c r i j k a b a' b' a'' b'' x y z x' y' z'},
      SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z' →
      D.localWrithe (D i x.1) = (if 0 < planeDet (deriv (D i) x.1)
        (deriv (D j) x.2) then 1 else -1) ∧
      D.localWrithe (D i y.1) = (if 0 < planeDet (deriv (D i) y.1)
        (deriv (D k) y.2) then 1 else -1) ∧
      D.localWrithe (D j z.1) = (if 0 < planeDet (deriv (D j) z.1)
        (deriv (D k) z.2) then 1 else -1) := by
    intro c r i j k a b a' b' a'' b'' x y z x' y' z' h
    obtain ⟨-, -, -, -, -, -, -, ox, oy, oz⟩ := h.2.1
    exact ⟨D.localWrithe_of_over h.2.1.mem_top_middle.2.2 h.not_sameParam_top_middle ox,
      D.localWrithe_of_over h.2.1.mem_top_bottom.2.2 h.not_sameParam_top_bottom oy,
      D.localWrithe_of_over h.2.1.mem_middle_bottom.2.2 h.not_sameParam_middle_bottom oz⟩
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h, h1, h2, h3⟩ :=
      isOrientedMove_inr_inr_iff.1 hs
    obtain ⟨e1, e2, e3⟩ := key h
    refine ⟨if s = true then 1 else -1, c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z',
      h, fun p hp => ?_⟩
    rw [h.crossings_inter_closedBall] at hp
    rcases hp with rfl | rfl | rfl
    · rw [e1]; simp only [h1]
    · rw [e2]; simp only [h2]
    · rw [e3]; simp only [h3]
  · rintro ⟨ε, c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h, hε⟩
    obtain ⟨e1, e2, e3⟩ := key h
    rw [h.crossings_inter_closedBall] at hε
    have d1 := hε _ (Or.inl rfl)
    have d2 := hε _ (Or.inr (Or.inl rfl))
    have d3 := hε _ (Or.inr (Or.inr rfl))
    rw [e1] at d1
    rw [e2] at d2
    rw [e3] at d3
    by_cases hx : 0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2)
    · rw [if_pos hx] at d1
      refine ⟨true, isOrientedMove_inr_inr_iff.2 ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z,
        x', y', z', h, ⟨fun _ => hx, fun _ => rfl⟩, ⟨fun _ => ?_, fun _ => rfl⟩,
        ⟨fun _ => ?_, fun _ => rfl⟩⟩⟩
      · by_contra hn
        rw [if_neg hn] at d2
        omega
      · by_contra hn
        rw [if_neg hn] at d3
        omega
    · rw [if_neg hx] at d1
      refine ⟨false, isOrientedMove_inr_inr_iff.2 ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z,
        x', y', z', h, ⟨fun e => absurd e (by decide), fun e => absurd e hx⟩,
        ⟨fun e => absurd e (by decide), fun e => ?_⟩,
        ⟨fun e => absurd e (by decide), fun e => ?_⟩⟩⟩
      · rw [if_pos e] at d2
        omega
      · rw [if_pos e] at d3
        omega

/-- **Examples of both signs, and one of mixed signs**: the two crossing circles and a strand that
is moved across their crossing, with the second circle reversed, have three positive crossings;
their mirror images have three negative ones; with the directions as they are the crossings on the
top strand have different signs. -/
theorem isEqualSignOmega3_triDiagram :
    IsEqualSignOmega3 ((triDiagram false (Equiv.refl _)).reorient fun l => decide (l = 1))
        ((triDiagram true (Equiv.refl _)).reorient fun l => decide (l = 1)) ∧
      IsEqualSignOmega3 ((triDiagram false (Equiv.refl _)).mirror.reorient fun l => decide (l = 1))
        ((triDiagram true (Equiv.refl _)).mirror.reorient fun l => decide (l = 1)) ∧
      ¬ IsEqualSignOmega3 (triDiagram false (Equiv.refl _)) (triDiagram true (Equiv.refl _)) :=
  ⟨⟨true, isOrientedMove_triDiagram_positive⟩, ⟨false, isOrientedMove_triDiagram_negative⟩,
    fun ⟨s, h⟩ => not_isOrientedMove_triDiagram s s h⟩

end EqualSign

/-! ### Framed Reidemeister equivalence without directions -/

section Unoriented

variable {D D' : Diagram.PlaneDiagram n}

/-- **Framed Reidemeister equivalence of diagrams without directions is an equivalence
relation.** -/
theorem unorientedFramedReidemeisterEquivalent_equivalence :
    Equivalence (UnorientedFramedReidemeisterEquivalent (n := n)) :=
  ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩

/-- Diagrams that are framed Reidemeister equivalent with their directions are so without them. -/
theorem unorientedFramedReidemeisterEquivalent_of_framed
    (h : D.FramedReidemeisterEquivalent D') : UnorientedFramedReidemeisterEquivalent D D' := by
  induction h with
  | rel E E' h => exact Relation.EqvGen.rel _ _ (h.imp_left fun h => h.unorientedPlaneIsotopic)
  | refl E => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- **The directions do not matter**: a diagram is framed Reidemeister equivalent, as a diagram
without directions, to the same diagram with some of its curves reversed. -/
theorem unorientedFramedReidemeisterEquivalent_reorient (D : Diagram.PlaneDiagram n)
    (ε : Fin n → Bool) : UnorientedFramedReidemeisterEquivalent D (D.reorient ε) :=
  Relation.EqvGen.rel _ _ (Or.inl (unorientedPlaneIsotopic_reorient D ε))

/-- **The relation in terms of the relation for directed diagrams**: two diagrams are framed
Reidemeister equivalent as diagrams without directions exactly if the first, with some of its
curves reversed, is framed Reidemeister equivalent to the second as a directed diagram. -/
theorem unorientedFramedReidemeisterEquivalent_iff_exists_reorient :
    UnorientedFramedReidemeisterEquivalent D D' ↔
      ∃ ε : Fin n → Bool, (D.reorient ε).FramedReidemeisterEquivalent D' := by
  constructor
  · intro h
    induction h with
    | rel E E' h =>
      rcases h with ⟨ε, h⟩ | h
      · exact ⟨ε, Relation.EqvGen.rel _ _ (Or.inl h)⟩
      · exact ⟨fun _ => false, by
          rw [reorient_false]
          exact Relation.EqvGen.rel _ _ (Or.inr h)⟩
    | refl E => exact ⟨fun _ => false, by rw [reorient_false]; exact Relation.EqvGen.refl _⟩
    | symm E E' _ ih =>
      obtain ⟨ε, h⟩ := ih
      obtain ⟨ε', h'⟩ := (PlaneDiagram.FramedReidemeisterEquivalent.exists_reorient h).2 ε
      rw [reorient_reorient] at h'
      exact ⟨ε', Relation.EqvGen.symm _ _ h'⟩
    | trans E E' E'' _ _ ih ih' =>
      obtain ⟨ε, h⟩ := ih
      obtain ⟨ε', h'⟩ := ih'
      obtain ⟨δ, h''⟩ := (PlaneDiagram.FramedReidemeisterEquivalent.exists_reorient h).1 ε'
      rw [reorient_reorient_xor] at h''
      exact ⟨_, Relation.EqvGen.trans _ _ _ h'' h'⟩
  · rintro ⟨ε, h⟩
    exact Relation.EqvGen.trans _ _ _ (unorientedFramedReidemeisterEquivalent_reorient D ε)
      (unorientedFramedReidemeisterEquivalent_of_framed h)

/-- The relation is contained in Reidemeister equivalence of diagrams without directions. -/
theorem UnorientedFramedReidemeisterEquivalent.unorientedReidemeisterEquivalent
    (h : UnorientedFramedReidemeisterEquivalent D D') : D.UnorientedReidemeisterEquivalent D' := by
  obtain ⟨ε, h⟩ := unorientedFramedReidemeisterEquivalent_iff_exists_reorient.1 h
  exact unorientedReidemeisterEquivalent_iff_exists_reorient.2 ⟨ε, h.reidemeisterEquivalent⟩

/-- **For knots the relation is Reidemeister equivalence with equal writhes**: the writhe of a knot
diagram does not depend on the direction. -/
theorem unorientedFramedReidemeisterEquivalent_iff_of_knot {K K' : Diagram.PlaneDiagram 1} :
    UnorientedFramedReidemeisterEquivalent K K' ↔
      K.UnorientedReidemeisterEquivalent K' ∧ K.writhe = K'.writhe := by
  rw [unorientedFramedReidemeisterEquivalent_iff_exists_reorient,
    unorientedReidemeisterEquivalent_iff_exists_reorient, ← exists_and_right]
  refine exists_congr fun ε => ?_
  rw [framedReidemeisterEquivalent_iff_of_knot, writhe_reorient_of_knot]

/-- **Kinks**: one kink on the round circle cannot be removed, and two kinks can be removed exactly
if they have opposite signs. -/
theorem unorientedFramedReidemeisterEquivalent_kinkDiagram (r₁ r₂ : Bool) :
    ¬ UnorientedFramedReidemeisterEquivalent (kinkDiagram false false r₁ r₂)
        (kinkDiagram true false r₁ r₂) ∧
      (UnorientedFramedReidemeisterEquivalent (kinkDiagram false false r₁ r₂)
        (kinkDiagram true true r₁ r₂) ↔ r₁ = r₂) := by
  constructor
  · intro h
    have e := (unorientedFramedReidemeisterEquivalent_iff_of_knot.1 h).2
    exact (unorientedReidemeisterEquivalent_kinkDiagram_writhe r₁ r₂).2.1 e
  · constructor
    · intro h
      have e := (unorientedFramedReidemeisterEquivalent_iff_of_knot.1 h).2
      rw [writhe_kinkDiagram_true_true, writhe_kinkDiagram_false_false] at e
      cases r₁ <;> cases r₂ <;> simp at e ⊢
    · rintro rfl
      exact unorientedFramedReidemeisterEquivalent_of_framed
        (framedReidemeisterEquivalent_kinkDiagram r₁)

/-- **Reversing one circle of the Hopf link**: the diagram of the Hopf link with two crossings is
framed Reidemeister equivalent, as a diagram without directions, to the same diagram with its first
circle reversed, and it is not so as a directed diagram. -/
theorem unorientedFramedReidemeisterEquivalent_hopfFlatPlane_reorient :
    UnorientedFramedReidemeisterEquivalent hopfFlatPlane (hopfFlatPlane.reorient ![true, false]) ∧
      ¬ hopfFlatPlane.FramedReidemeisterEquivalent (hopfFlatPlane.reorient ![true, false]) :=
  ⟨unorientedFramedReidemeisterEquivalent_reorient _ _, fun h =>
    unorientedReidemeisterEquivalent_hopfFlatPlane_reorient.2 h.reidemeisterEquivalent⟩

end Unoriented

end PlaneDiagram

end Published3
