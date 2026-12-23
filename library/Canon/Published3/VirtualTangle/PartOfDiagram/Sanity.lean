import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Links3.VirtualTangle.OfPD
import Canon.Published3.VirtualTangle.Crossing
import Canon.Published3.VirtualTangle.PartOfDiagram
import Canon.Published3.VirtualTangle.Strand

/-!
# Tests for the part of a link diagram in a disc

The crossings, their signs and the ends of the part are those of the link diagram in the disc and on
its boundary.  In a disc that contains the whole diagram the part is the code of the diagram, and in
a disc away from the diagram it is empty.  Around the double point of the figure-eight diagram the
part is a positive crossing, and a disc that cuts a round circle contains a single strand.
-/

namespace Published3.OrientedVirtualTangleDiagram.PartOfSanity

open BarNatan Diagram

variable {k n : ℕ} {T : OrientedVirtualTangleDiagram k} {D : PlaneDiagram n}
  {x : EuclideanSpace ℝ (Fin 2)} {r b : ℝ}
  {comp : ArcEnd (Fin T.numCrossings) (fun _ => 4) k → Fin n}
  {par : ArcEnd (Fin T.numCrossings) (fun _ => 4) k → ℝ}

/-! ### Properties -/

/-- Property. The sign of a crossing of the tangle diagram is the local writhe of the link diagram
at this crossing. -/
theorem localWrithe_eq (h : T.IsPlacement D x r b comp par) (c : Fin T.numCrossings) :
    D.localWrithe (D (comp (Sum.inr ⟨c, 0⟩)) (par (Sum.inr ⟨c, 0⟩))) = T.sign c := by
  have heq := (h.double c).1
  have hne := (h.double c).2
  have hdet := D.planeDet_deriv_ne_zero heq hne
  have hout := h.turn c
  unfold sign
  by_cases hodd : T.oddOver c = true
  · have ho := (h.over c).1 hodd
    rw [heq, D.localWrithe_of_over heq.symm (fun h' => hne h'.symm) ho, planeDet_swap, hodd]
    by_cases hpos : 0 < planeDet (deriv (D (comp (Sum.inr ⟨c, 0⟩))) (par (Sum.inr ⟨c, 0⟩)))
        (deriv (D (comp (Sum.inr ⟨c, 1⟩))) (par (Sum.inr ⟨c, 1⟩)))
    · rw [if_neg (by linarith), hout.2 hpos]
      simp
    · have hb : T.start (Sum.inr ⟨c, 0⟩) ≠ T.start (Sum.inr ⟨c, 1⟩) := fun h' => hpos (hout.1 h')
      rw [if_pos (by linarith [lt_of_le_of_ne (not_lt.1 hpos) hdet])]
      simp [hb]
  · have hodd' : T.oddOver c = false := by simpa using hodd
    have ho := (D.isOver_xor heq hne).2 fun h' => hodd ((h.over c).2 h')
    rw [D.localWrithe_of_over heq hne ho, hodd']
    by_cases hpos : 0 < planeDet (deriv (D (comp (Sum.inr ⟨c, 0⟩))) (par (Sum.inr ⟨c, 0⟩)))
        (deriv (D (comp (Sum.inr ⟨c, 1⟩))) (par (Sum.inr ⟨c, 1⟩)))
    · rw [if_pos hpos, hout.2 hpos]
      simp
    · have hb : T.start (Sum.inr ⟨c, 0⟩) ≠ T.start (Sum.inr ⟨c, 1⟩) := fun h' => hpos (hout.1 h')
      rw [if_neg hpos]
      simp [hb]

/-- Property. The tangle diagram has as many crossings as the link diagram has in the disc. -/
theorem numCrossings_eq (h : T.IsPartOf D x r b) :
    T.numCrossings = (D.crossings ∩ Metric.ball x r).ncard := by
  obtain ⟨-, comp, par, h⟩ := h
  rw [← h.crossings.image_eq, h.crossings.injOn.ncard_image, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Points of a circle at two angles of an open interval of length `2π` are different. -/
theorem eq_of_circle_eq (hr : 0 < r) {s t : ℝ} (hs : s ∈ Set.Ioo b (b + 2 * Real.pi))
    (ht : t ∈ Set.Ioo b (b + 2 * Real.pi))
    (h : x + r • !₂[Real.cos s, Real.sin s] = x + r • !₂[Real.cos t, Real.sin t]) : s = t := by
  have h1 := smul_right_injective _ hr.ne' (add_left_cancel h)
  have hc : Real.cos s = Real.cos t := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
  have hs' : Real.sin s = Real.sin t := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
  obtain ⟨m, hm⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs'
  have hpi := Real.pi_pos
  have h2 : (m : ℝ) < 1 := by
    by_contra h2
    nlinarith [hs.2, ht.1, not_lt.1 h2]
  have h3 : (-1 : ℝ) < m := by
    by_contra h3
    nlinarith [ht.2, hs.1, not_lt.1 h3]
  obtain rfl : m = 0 := by
    have h2' : m < 1 := by exact_mod_cast h2
    have h3' : -1 < m := by exact_mod_cast h3
    omega
  simpa [sub_eq_zero] using hm

/-- Different ends sit at different points of the boundary of the disc. -/
theorem ends_injective (hr : 0 < r) (h : T.IsPlacement D x r b comp par) :
    Function.Injective fun q => D (comp (Sum.inl q)) (par (Sum.inl q)) := by
  obtain ⟨θ, hθ, hD⟩ := h.ends
  intro p q hpq
  have e : x + r • !₂[Real.cos (θ p), Real.sin (θ p)] =
      x + r • !₂[Real.cos (θ q), Real.sin (θ q)] := by
    rw [← (hD p).2, ← (hD q).2]
    exact hpq
  exact hθ.injective (eq_of_circle_eq hr (hD p).1 (hD q).1 e)

/-- Property. The tangle diagram has as many ends as the link diagram has points on the boundary of
the disc. -/
theorem ends_eq (h : T.IsPartOf D x r b) : k = {p | dist p x = r ∧ ∃ i t, D i t = p}.ncard := by
  obtain ⟨hr, comp, par, h⟩ := h
  have e : {p | dist p x = r ∧ ∃ i t, D i t = p} =
      Set.range fun q => D (comp (Sum.inl q)) (par (Sum.inl q)) := by
    ext p
    constructor
    · rintro ⟨hp, i, t, rfl⟩
      obtain ⟨q, hq⟩ := h.boundary i t hp
      exact ⟨q, D.apply_eq_of_sameParam hq⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨θ, -, hD⟩ := h.ends
      refine ⟨?_, _, _, rfl⟩
      dsimp only
      rw [(hD q).2, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
        EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp
  rw [e, ← Set.image_univ, (ends_injective hr h).injOn.ncard_image, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Non-example. A tangle diagram without ends is no part of a link diagram in a disc whose boundary
meets the link diagram. -/
theorem not_isPartOf_of_dist_eq (T : OrientedVirtualTangleDiagram 0) (i : Fin n) (t : ℝ)
    (h : dist (D i t) x = r) : ¬ T.IsPartOf D x r b := fun ⟨_, _, _, hT⟩ =>
  (hT.boundary i t h).choose.elim0

/-- Property. No crossing of the link diagram lies on the boundary of the disc. -/
theorem dist_ne (h : T.IsPartOf D x r b) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ D.crossings) :
    dist p x ≠ r := by
  obtain ⟨hr, comp, par, h⟩ := h
  obtain ⟨i, j, s, t, rfl, ht, hne⟩ := hp
  intro hd
  obtain ⟨q, hq⟩ := h.boundary i s hd
  obtain ⟨q', hq'⟩ := h.boundary j t (by rw [ht, hd])
  obtain rfl : q = q' := ends_injective hr h
    ((D.apply_eq_of_sameParam hq).trans (ht.symm.trans (D.apply_eq_of_sameParam hq').symm))
  exact hne (hq.symm.trans hq')

/-! ### A disc that contains the whole diagram -/

/-- The code of an oriented link diagram as an oriented virtual tangle diagram without ends. -/
def ofCode (P : PD) (o : P.Orientation) : OrientedVirtualTangleDiagram 0 where
  toVirtualTangleDiagram := VirtualTangleDiagram.ofPD P
  start := Sum.elim Fin.elim0 fun y => o.out ((VirtualTangleDiagram.dartOfPD P).symm y)
  start_pair y := by
    rcases y with y | y
    · exact y.elim0
    · refine (congrArg o.out (Equiv.symm_apply_apply _ _)).trans (o.out_edge _)
  start_opp c p := o.out_opp (c, p)

/-- Link. In a disc that contains the whole diagram the part is the code of the diagram. -/
theorem isPartOf_ofCode_iff (P : PD) (o : P.Orientation) (hr : 0 < r)
    (hD : ∀ i t, D i t ∈ Metric.ball x r) :
    (ofCode P o).IsPartOf D x r b ↔ P.Presents o D := by
  have hc : D.crossings ∩ Metric.ball x r = D.crossings :=
    Set.inter_eq_left.2 fun p ⟨i, _, s, _, hp, _⟩ => hp ▸ hD i s
  have hl : ∀ i t, D i t ∈ Metric.ball x r \ D.crossings ↔ D i t ∉ D.crossings := fun i t =>
    and_iff_right (hD i t)
  constructor
  · rintro ⟨-, comp, par, h⟩
    refine ⟨fun d => comp (Sum.inr ⟨d.1, d.2⟩), fun d => par (Sum.inr ⟨d.1, d.2⟩),
      fun d => h.opposite d.1 d.2, h.double, h.over, h.turn, hc ▸ h.crossings, fun d hd => ?_, ?_⟩
    · obtain ⟨δ, hδ, h1, h2⟩ := h.arc (Sum.inr ⟨d.1, d.2⟩) hd
      exact ⟨δ, hδ, h1, fun θ hθ => (h2 θ hθ).2⟩
    · refine h.loops.trans ?_
      simp only [hl]
  · rintro ⟨comp, par, h⟩
    exact ⟨hr, Sum.elim Fin.elim0 fun y => comp (y.1, y.2),
      Sum.elim Fin.elim0 fun y => par (y.1, y.2),
      { ends := ⟨Fin.elim0, fun q => q.elim0, fun q => q.elim0⟩
        boundary := fun i t ht => absurd ht (hD i t).ne
        enter := fun q => q.elim0
        leave := fun q => q.elim0
        opposite := fun c p => h.1 (c, p)
        double := h.2.1
        over := h.2.2.1
        turn := h.2.2.2.1
        crossings := by
          rw [hc]
          exact h.2.2.2.2.1
        arc := by
          rintro (y | y) hy
          · exact y.elim0
          · obtain ⟨δ, hδ, h1, h2⟩ := h.2.2.2.2.2.1 (y.1, y.2) hy
            exact ⟨δ, hδ, h1, fun θ hθ => ⟨hD _ _, h2 θ hθ⟩⟩
        loops := by
          refine h.2.2.2.2.2.2.trans ?_
          simp only [hl] }⟩

/-! ### A disc away from the diagram -/

/-- Property. In a disc away from the link diagram the part is the empty diagram, and nothing else.
-/
theorem isPartOf_iff_of_outside (T : OrientedVirtualTangleDiagram k) (hr : 0 < r)
    (hD : ∀ i t, r < dist (D i t) x) :
    T.IsPartOf D x r b ↔ k = 0 ∧ T.numCrossings = 0 ∧ T.arcs.loops = 0 := by
  have h0 : ∀ i t, D i t ∉ Metric.ball x r := fun i t h =>
    absurd (hD i t) (Metric.mem_ball.1 h).not_gt
  have hc : D.crossings ∩ Metric.ball x r = ∅ :=
    Set.eq_empty_of_forall_notMem fun p ⟨⟨i, _, s, _, hp, _⟩, hb⟩ => h0 i s (hp ▸ hb)
  have hl : IsEmpty {i : Fin n // ∀ t, D i t ∈ Metric.ball x r \ D.crossings} :=
    ⟨fun i => h0 i.1 0 (i.2 0).1⟩
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rw [ends_eq h, ← Set.ncard_empty]
      congr 1
      exact Set.eq_empty_of_forall_notMem fun p ⟨hp, i, t, ht⟩ => (hD i t).ne' (ht ▸ hp)
    · rw [numCrossings_eq h, hc, Set.ncard_empty]
    · obtain ⟨-, comp, par, h⟩ := h
      exact h.loops.trans Nat.card_of_isEmpty
  · rintro ⟨rfl, hT, hT'⟩
    have : IsEmpty (Fin T.numCrossings) := by rw [hT]; infer_instance
    exact ⟨hr, isEmptyElim, isEmptyElim,
      { ends := ⟨isEmptyElim, fun q => q.elim0, fun q => q.elim0⟩
        boundary := fun i t ht => absurd ht (hD i t).ne'
        enter := fun q => q.elim0
        leave := fun q => q.elim0
        opposite := isEmptyElim
        double := isEmptyElim
        over := isEmptyElim
        turn := isEmptyElim
        crossings := by
          rw [hc, Set.univ_eq_empty_iff.2 this]
          exact Set.bijOn_empty _
        arc := isEmptyElim
        loops := hT'.trans Nat.card_of_isEmpty.symm }⟩

/-! ### A disc around a crossing -/

/-- The distance of a point of the figure-eight curve from the double point. -/
theorem dist_kinkCurve (t : ℝ) : dist (kinkCurve t) 0 = √(1 - Real.cos t ^ 4) := by
  rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two, kinkCurve_apply_zero,
    kinkCurve_apply_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  congr 1
  rw [mul_pow, Real.sin_sq]
  ring

/-- Near the double point the figure-eight curve is inside the disc. -/
theorem dist_kinkCurve_lt {t : ℝ} (h : 1 / 2 < Real.cos t ^ 2) : dist (kinkCurve t) 0 < √3 / 2 := by
  rw [dist_kinkCurve, Real.sqrt_lt' (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
  nlinarith

/-- The figure-eight curve meets the boundary of the disc where `cos t ^ 2 = 1 / 2`. -/
theorem dist_kinkCurve_eq_iff (t : ℝ) :
    dist (kinkCurve t) 0 = √3 / 2 ↔ Real.cos t ^ 2 = 1 / 2 := by
  have h1 : Real.cos t ^ 2 ≤ 1 := Real.cos_sq_le_one t
  have h0 := sq_nonneg (Real.cos t)
  rw [dist_kinkCurve, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), ← pow_two, div_pow,
    Real.sq_sqrt (by norm_num)]
  constructor
  · intro h
    nlinarith
  · intro h
    rw [show Real.cos t ^ 4 = (Real.cos t ^ 2) ^ 2 by ring, h]
    norm_num

/-- Less than an eighth of the period away from the double point, the figure-eight curve runs inside
the disc without a crossing. -/
theorem kinkPlane_mem (m : ℤ) {s : ℝ} (hs : |s| < Real.pi / 4) (h0 : s ≠ 0) :
    Example.kinkPlane 0 (s + m * Real.pi) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (√3 / 2) \ Example.kinkPlane.crossings := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  have hpi := Real.pi_pos
  have hc : Real.cos (s + m * Real.pi) ^ 2 = Real.cos s ^ 2 := by
    have hm : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul]
      norm_num
    rw [Real.cos_add_int_mul_pi, mul_pow, hm, one_mul]
  refine ⟨dist_kinkCurve_lt ?_, ?_⟩
  · rw [hc, Real.cos_sq]
    linarith [Real.cos_pos_of_mem_Ioo (x := 2 * s) ⟨by linarith, by linarith⟩]
  · rw [Example.kinkPlane_mem_crossings_iff, ← sq_eq_zero_iff, Real.sin_sq, hc, ← Real.sin_sq,
      sq_eq_zero_iff, Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)]
    exact h0

/-- The angle at which the branch through `π / 4` leaves the disc. -/
noncomputable def ang : ℝ := Real.arcsin (1 / √3)

theorem sin_ang : √3 / 2 * Real.sin ang = 1 / 2 := by
  have h : (0 : ℝ) < √3 := by positivity
  have h1 : 1 / √3 ≤ 1 := (div_le_one h).2 (Real.one_le_sqrt.2 (by norm_num))
  rw [ang, Real.sin_arcsin (by linarith [div_pos one_pos h]) h1]
  field_simp

theorem cos_ang : √3 / 2 * Real.cos ang = √2 / 2 := by
  rw [ang, Real.cos_arcsin, div_pow, Real.sq_sqrt (by norm_num)]
  rw [show (1 : ℝ) - 1 ^ 2 / 3 = 2 / 3 by norm_num, Real.sqrt_div (by norm_num)]
  have h : (√3 : ℝ) ≠ 0 := by positivity
  field_simp

theorem ang_pos : 0 < ang := Real.arcsin_pos.2 (by positivity)

theorem ang_lt : ang < Real.pi / 2 :=
  Real.arcsin_lt_pi_div_two.2
    ((div_lt_one (by positivity)).2 ((Real.lt_sqrt zero_le_one).2 (by norm_num)))


/-- The parameters at which the figure-eight curve meets the boundary of the disc, counterclockwise.
-/
noncomputable def endPar : Fin 4 → ℝ :=
  ![Real.pi / 4, Real.pi / 4 + Real.pi, -(Real.pi / 4), -(Real.pi / 4) + Real.pi]

/-- The parameters of the two branches through the double point. -/
noncomputable def dartPar (p : Fin 4) : ℝ := if p = 0 ∨ p = 2 then 0 else Real.pi

theorem sin_endPar (q : Fin 4) :
    Real.sin (endPar q) = ![√2 / 2, -(√2 / 2), -(√2 / 2), √2 / 2] q := by
  fin_cases q <;> simp [endPar]

theorem cos_endPar (q : Fin 4) :
    Real.cos (endPar q) = ![√2 / 2, -(√2 / 2), √2 / 2, -(√2 / 2)] q := by
  fin_cases q <;> simp [endPar]

theorem dartPar_add_two : ∀ p : Fin 4, dartPar (p + 2) = dartPar p := by
  have h : ∀ p : Fin 4, (p + 2 = 0 ∨ p + 2 = 2) ↔ (p = 0 ∨ p = 2) := by decide
  intro p
  simp only [dartPar, h p]

/-- The angles of the points on the boundary of the disc. -/
noncomputable def endAngle : Fin 4 → ℝ := ![ang, Real.pi - ang, ang + Real.pi, 2 * Real.pi - ang]

theorem endAngle_strictMono : StrictMono endAngle := by
  have hpi := Real.pi_pos
  have h0 := ang_pos
  have h1 := ang_lt
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i <;> simp [endAngle] <;> linarith

theorem endAngle_mem (q : Fin 4) : endAngle q ∈ Set.Ioo (0 : ℝ) (0 + 2 * Real.pi) := by
  have hpi := Real.pi_pos
  have h0 := ang_pos
  have h1 := ang_lt
  fin_cases q <;> simp [endAngle] <;> constructor <;> linarith

theorem kinkPlane_endPar (q : Fin 4) : Example.kinkPlane 0 (endPar q) =
    0 + (√3 / 2) • !₂[Real.cos (endAngle q), Real.sin (endAngle q)] := by
  have h2 : √2 / 2 * (√2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hs := sin_ang
  have hc := cos_ang
  have e0 : Real.sin (endPar q) = √3 / 2 * Real.cos (endAngle q) := by
    rw [sin_endPar]
    fin_cases q <;>
      simp [endAngle, Real.cos_two_pi_sub, Real.cos_pi_sub, Real.cos_add_pi] <;> linarith
  have e1 : Real.sin (endPar q) * Real.cos (endPar q) = √3 / 2 * Real.sin (endAngle q) := by
    rw [sin_endPar, cos_endPar]
    fin_cases q <;>
      simp [endAngle, Real.sin_two_pi_sub, Real.sin_pi_sub, Real.sin_add_pi] <;> linarith
  rw [zero_add]
  refine PiLp.ext fun i => ?_
  fin_cases i
  · exact e0
  · exact e1

/-- The scalar product of velocity and position. -/
theorem inner_kinkPlane (t : ℝ) :
    inner ℝ (deriv (Example.kinkPlane 0) t) (Example.kinkPlane 0 t - 0) =
      2 * Real.sin t * Real.cos t ^ 3 := by
  have h : deriv (Example.kinkPlane 0) t = kinkVelocity t := deriv_kinkCurve t
  rw [h, sub_zero, Example.kinkPlane_apply, PiLp.inner_apply, Fin.sum_univ_two,
    kinkCurve_apply_zero, kinkCurve_apply_one, kinkVelocity_apply_zero, kinkVelocity_apply_one]
  simp only [RCLike.inner_apply, conj_trivial]
  linear_combination (-(Real.sin t * Real.cos t)) * Real.sin_sq_add_cos_sq t

/-- The two branches through the boundary of the disc: out at the ends `0` and `1`, in at the ends
`2` and `3`. -/
theorem inner_endPar (q : Fin 4) :
    inner ℝ (deriv (Example.kinkPlane 0) (endPar q)) (Example.kinkPlane 0 (endPar q) - 0) =
      ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)] q := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [inner_kinkPlane, sin_endPar, cos_endPar]
  have h4 : √2 ^ 4 = 4 := by
    rw [show √2 ^ 4 = (√2 * √2) * (√2 * √2) by ring, h2]
    norm_num
  fin_cases q <;> simp <;> ring_nf <;> rw [h4] <;> norm_num

/-- The points on the boundary of the disc are those with the parameters `endPar q`. -/
theorem exists_endPar {t : ℝ} (h : dist (Example.kinkPlane 0 t) 0 = √3 / 2) :
    ∃ q, SameParam (0 : Fin 1) 0 (endPar q) t := by
  have hc : Real.cos t ^ 2 = (√2 / 2) ^ 2 := by
    rw [(dist_kinkCurve_eq_iff t).1 h, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs : Real.sin t ^ 2 = (√2 / 2) ^ 2 := by
    have := Real.sin_sq_add_cos_sq t
    rw [(dist_kinkCurve_eq_iff t).1 h] at this
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have key : ∀ q, Real.sin t = Real.sin (endPar q) → Real.cos t = Real.cos (endPar q) →
      SameParam (0 : Fin 1) 0 (endPar q) t := fun q h1 h2 =>
    ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h2.symm h1.symm⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hc with hc | hc <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with hs | hs
  · exact ⟨0, key 0 (by rw [hs, sin_endPar]; rfl) (by rw [hc, cos_endPar]; rfl)⟩
  · exact ⟨2, key 2 (by rw [hs, sin_endPar]; rfl) (by rw [hc, cos_endPar]; rfl)⟩
  · exact ⟨3, key 3 (by rw [hs, sin_endPar]; rfl) (by rw [hc, cos_endPar]; rfl)⟩
  · exact ⟨1, key 1 (by rw [hs, sin_endPar]; rfl) (by rw [hc, cos_endPar]; rfl)⟩

/-- From an end where the curve comes in, and from a dart where it leaves the crossing, the curve
runs to the other end of the arc during an eighth of the period. -/
theorem kinkPlane_arc (t : ℝ) (m : ℤ) (ht : t = m * Real.pi ∨ t = -(Real.pi / 4) + m * Real.pi) :
    ∀ s ∈ Set.Ioo 0 (Real.pi / 4), Example.kinkPlane 0 (t + s) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (√3 / 2) \ Example.kinkPlane.crossings := by
  have hpi := Real.pi_pos
  rintro s ⟨h0, h1⟩
  rcases ht with rfl | rfl
  · rw [add_comm]
    exact kinkPlane_mem m (by rwa [abs_of_pos h0]) h0.ne'
  · rw [show -(Real.pi / 4) + m * Real.pi + s = (s - Real.pi / 4) + m * Real.pi by ring]
    exact kinkPlane_mem m (by rw [abs_of_neg (by linarith)]; linarith) (by linarith)

/-- The condition on the arcs, at a parameter `t` where a strand starts. -/
theorem arc_of {t u : ℝ} (m : ℤ) (ht : t = m * Real.pi ∨ t = -(Real.pi / 4) + m * Real.pi)
    (hu : u = t + Real.pi / 4) : ∃ δ > 0, SameParam (0 : Fin 1) 0 u (t + δ) ∧
      ∀ s ∈ Set.Ioo 0 δ, Example.kinkPlane 0 (t + s) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (√3 / 2) \ Example.kinkPlane.crossings :=
  ⟨Real.pi / 4, by positivity, hu ▸ SameParam.refl _ _, kinkPlane_arc t m ht⟩

/-- Value. In a small disc around the double point of the figure-eight diagram the part is a
positive crossing. -/
theorem crossing_isPartOf : (crossing true 3).IsPartOf Example.kinkPlane 0 (√3 / 2) 0 :=
  ⟨by positivity, fun _ => 0, Sum.elim endPar fun y => dartPar y.2,
    { ends := ⟨endAngle, endAngle_strictMono, fun q => ⟨endAngle_mem q, kinkPlane_endPar q⟩⟩
      boundary := fun i t ht => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact exists_endPar ht
      enter := fun q hq => by
        refine (inner_endPar q).trans_lt ?_
        have h : q = 2 ∨ q = 3 := by
          revert q
          decide
        rcases h with rfl | rfl <;> exact neg_lt_zero.2 one_half_pos
      leave := fun q hq => by
        refine lt_of_lt_of_eq ?_ (inner_endPar q).symm
        have h : q = 0 ∨ q = 1 := by
          revert q
          decide
        rcases h with rfl | rfl <;> exact one_half_pos
      opposite := fun c p => ⟨rfl, dartPar_add_two p⟩
      double := fun c => ⟨Example.kinkPlane_zero_eq_pi 0 0, Example.not_sameParam_zero_pi 0 0⟩
      over := fun c => ⟨fun h => absurd h (by revert c; decide),
        fun h => absurd h (Example.kinkPlane_not_isOver_pi 0)⟩
      turn := fun c => ⟨fun _ => lt_of_lt_of_eq two_pos
        (Example.planeDet_deriv_kinkPlane_zero_pi 0 0).symm, fun _ => (by decide : ∀ c : Fin 1,
          (crossing true 3).start (Sum.inr ⟨c, 0⟩) = (crossing true 3).start (Sum.inr ⟨c, 1⟩)) c⟩
      crossings := by
        have h : Example.kinkPlane.crossings ∩ Metric.ball 0 (√3 / 2) =
            Example.kinkPlane.crossings := by
          rw [Example.kinkPlane_crossings]
          exact Set.inter_eq_left.2
            (Set.singleton_subset_iff.2 (Metric.mem_ball_self (by positivity)))
        rw [h]
        exact Example.bijOn_kinkPlane 0 Real.sin_zero
      arc := by
        have hpi := Real.pi_pos
        rintro (q | ⟨c, p⟩) hy
        · have h : q = 2 ∨ q = 3 := by
            revert q
            decide
          rcases h with rfl | rfl
          · exact arc_of 0 (Or.inr (by simp [endPar])) (show dartPar 2 = endPar 2 + Real.pi / 4 by
              simp [endPar, dartPar])
          · exact arc_of 1 (Or.inr (by simp [endPar])) (show dartPar 3 = endPar 3 + Real.pi / 4 by
              simp [endPar, dartPar])
        · obtain rfl : c = (0 : Fin 1) := Fin.fin_one_eq_zero c
          have h : p = (0 : Fin 4) ∨ p = (1 : Fin 4) := by
            revert p
            decide
          rcases h with rfl | rfl
          · exact arc_of 0 (Or.inl (by simp [dartPar])) (show endPar 0 = dartPar 0 + Real.pi / 4 by
              simp [endPar, dartPar])
          · exact arc_of 1 (Or.inl (by simp [dartPar])) (show endPar 1 = dartPar 1 + Real.pi / 4 by
              simp [endPar, dartPar, add_comm])
      loops := by
        have : IsEmpty {i : Fin 1 // ∀ t, Example.kinkPlane i t ∈
            Metric.ball 0 (√3 / 2) \ Example.kinkPlane.crossings} :=
          ⟨fun ⟨i, hi⟩ => (hi 0).2 ((Example.kinkPlane_mem_crossings_iff i 0).2 Real.sin_zero)⟩
        exact (Nat.card_of_isEmpty).symm }⟩

/-- Non-example. No part of the figure-eight diagram is a negative crossing. -/
theorem crossing_false_not_isPartOf (q : Fin 4) :
    ¬ (crossing false q).IsPartOf Example.kinkPlane x r b := by
  rintro ⟨-, comp, par, h⟩
  have h1 := localWrithe_eq h (0 : Fin 1)
  have h2 := (h.crossings.mapsTo (Set.mem_univ (0 : Fin 1))).1
  have h3 := Example.kinkPlane_writhe
  rw [PlaneDiagram.writhe, Example.kinkPlane_crossings, finsum_mem_singleton] at h3
  rw [Example.kinkPlane_crossings, Set.mem_singleton_iff] at h2
  rw [h2, h3] at h1
  exact (by decide : ∀ q : Fin 4, (1 : ℤ) ≠ (crossing false q).sign (0 : Fin 1)) q h1

/-! ### A disc that cuts a round circle -/

/-- The distance of the points of the unit circle from the point `(1, 0)`. -/
theorem dist_roundCurve (t : ℝ) : dist (roundCurve t) !₂[1, 0] = √(2 - 2 * Real.cos t) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [roundCurve_apply_zero, roundCurve_apply_one, Real.dist_eq, sq_abs]
  simp
  linear_combination Real.sin_sq_add_cos_sq t

/-- The scalar product of the velocity of the unit circle and the direction from the point `(1, 0)`.
-/
theorem inner_roundCurve (t : ℝ) :
    inner ℝ (deriv (Example.roundPlane 0) t) (Example.roundPlane 0 t - !₂[1, 0]) = Real.sin t := by
  have h : deriv (Example.roundPlane 0) t = !₂[-Real.sin t, Real.cos t] :=
    (hasDerivAt_roundCurve t).deriv
  rw [h, Example.roundPlane_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp [roundCurve]
  ring

/-- The unit circle is inside the disc where the angle is less than a sixth of a full turn. -/
theorem dist_roundCurve_lt {t : ℝ} (ht : |t| < Real.pi / 3) : dist (roundCurve t) !₂[1, 0] < 1 := by
  have h : Real.cos (Real.pi / 3) < Real.cos |t| :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith [Real.pi_pos]) ht
  rw [Real.cos_abs, Real.cos_pi_div_three] at h
  rw [dist_roundCurve, Real.sqrt_lt' one_pos]
  linarith

/-- The points where the unit circle meets the boundary of the disc. -/
theorem exists_of_dist_roundCurve {t : ℝ} (ht : dist (roundCurve t) !₂[1, 0] = 1) :
    ∃ q, SameParam (0 : Fin 1) 0 ((![-(Real.pi / 3), Real.pi / 3] : Fin 2 → ℝ) q) t := by
  rw [dist_roundCurve, Real.sqrt_eq_one] at ht
  have hc : Real.cos t = Real.cos (Real.pi / 3) := by
    rw [Real.cos_pi_div_three]
    linarith
  have hs : Real.sin t ^ 2 = Real.sin (Real.pi / 3) ^ 2 := by
    rw [Real.sin_sq, Real.sin_sq, hc]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with h | h
  · exact ⟨1, rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hc.symm h.symm⟩
  · refine ⟨0, rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq ?_ ?_⟩
    · exact (Real.cos_neg _).trans hc.symm
    · exact (Real.sin_neg _).trans h.symm

/-- Value. The disc of radius `1` around `(1, 0)` cuts a strand without crossings out of the unit
circle, which comes in at the lower end. -/
theorem strand_isPartOf : (strand true).IsPartOf Example.roundPlane !₂[1, 0] 1 (-Real.pi) := by
  have hpi := Real.pi_pos
  have hs3 : 0 < Real.sin (Real.pi / 3) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨one_pos, fun _ => 0, Sum.elim ![-(Real.pi / 3), Real.pi / 3] fun y => 0,
    { ends := ⟨![-(2 * Real.pi / 3), 2 * Real.pi / 3], ?_, fun q => ⟨?_, ?_⟩⟩
      boundary := fun i t ht => ?_
      enter := fun q hq => ?_
      leave := fun q hq => ?_
      opposite := fun c => c.elim0
      double := fun c => c.elim0
      over := fun c => c.elim0
      turn := fun c => c.elim0
      crossings := ?_
      arc := ?_
      loops := ?_ }⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    show -(2 * Real.pi / 3) < 2 * Real.pi / 3
    linarith
  · fin_cases q <;> simp <;> constructor <;> linarith
  · have h1 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    have h2 : Real.sin (2 * Real.pi / 3) = Real.sin (Real.pi / 3) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]
    have key : ∀ q : Fin 2,
        Real.cos ((![-(Real.pi / 3), Real.pi / 3] : Fin 2 → ℝ) q) =
            1 + 1 * Real.cos ((![-(2 * Real.pi / 3), 2 * Real.pi / 3] : Fin 2 → ℝ) q) ∧
          Real.sin ((![-(Real.pi / 3), Real.pi / 3] : Fin 2 → ℝ) q) =
            0 + 1 * Real.sin ((![-(2 * Real.pi / 3), 2 * Real.pi / 3] : Fin 2 → ℝ) q) := by
      intro q
      fin_cases q <;> simp [h1, h2] <;> norm_num
    refine PiLp.ext fun i => ?_
    fin_cases i
    · exact (key q).1
    · exact (key q).2
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact exists_of_dist_roundCurve ht
  · have h : q = 0 := by
      revert q
      decide
    obtain rfl := h
    exact (inner_roundCurve _).trans_lt (by simp)
  · have h : q = 1 := by
      revert q
      decide
    obtain rfl := h
    exact lt_of_lt_of_eq hs3 (inner_roundCurve _).symm
  · rw [Example.roundPlane_crossings, Set.empty_inter]
    exact ⟨fun c => c.elim0, fun c => c.elim0, fun p hp => hp.elim⟩
  · rintro (q | ⟨c, -⟩) hy
    · have h : q = 0 := by
        revert q
        decide
      obtain rfl := h
      refine ⟨2 * Real.pi / 3, by positivity, ⟨rfl, 0, ?_⟩, fun s hs => ⟨?_, ?_⟩⟩
      · show Real.pi / 3 - (-(Real.pi / 3) + 2 * Real.pi / 3) = _
        push_cast
        ring
      · exact dist_roundCurve_lt (abs_lt.2 ⟨by show _ < -(Real.pi / 3) + s; linarith [hs.1],
          by show -(Real.pi / 3) + s < _; linarith [hs.2]⟩)
      · rw [Example.roundPlane_crossings]
        exact Set.notMem_empty _
    · exact c.elim0
  · have : IsEmpty {i : Fin 1 // ∀ t, Example.roundPlane i t ∈
        Metric.ball !₂[1, 0] 1 \ Example.roundPlane.crossings} := by
      refine ⟨fun ⟨i, hi⟩ => ?_⟩
      have h := Metric.mem_ball.1 (hi Real.pi).1
      rw [Example.roundPlane_apply, dist_roundCurve, Real.cos_pi, Real.sqrt_lt' one_pos] at h
      norm_num at h
    exact Nat.card_of_isEmpty.symm

end Published3.OrientedVirtualTangleDiagram.PartOfSanity
