import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Minimum.Labels
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ConfigurationValues
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.FaceEnds
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.LowerReading
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.OuterCompatibility

/-!
# A face of a configuration of the halves is a labelled slice with times

With strands alone, or with all the time on one side of zero, the curves of a configuration of the
halves are vertical: an extremum has left the middle of its bend, so it is the two lines half its
scale from its centre when it is on that side and misses the intervals otherwise, its marks vanish
there and its planes are those of the labels of the ends.

## Main results

* `TangleGeneral.DimensionOne.exists_end_of_path`: a point of a piece off zero is on an end.
* `TangleGeneral.DimensionOne.halfMember_eq_markedSlices`: a face is the product of its ends.
-/

open CategoryTheory Simplicial Opposite Set Function HigherBord HigherTangle
  TangleGeneral.Generation
open TangleGeneral.DimensionZero
open TangleGeneral.Labels (LabelledSimplex points)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ} {K : Fin (k + 1) → SimplexCategory} {l : SimplexCategory}
  {σ : LabelledSimplex (withRadius (halfPlanes k))
    (fun i : Fin (k + 0) ↦ (K i.castSucc).len) l.len}
  {ψ : K (Fin.last k) ⟶ ⦋1⦌}

/-- When all the time is at one end the heights are beyond one on its side. -/
theorem one_lt_mul_of_constant (h : ∀ j, ψ.toOrderHom j = ψ.toOrderHom 0) {s : ExtSimplex l.len}
    {x : ℝ} (ha : (halfInterval l.len ψ).a 0 s < x)
    (hb : x < (halfInterval l.len ψ).b (Fin.last (K (Fin.last k)).len) s) :
    1 < signOf (decide (ψ.toOrderHom 0 = 1)) * x := by
  change 4 * (((ψ.toOrderHom 0 : Fin 2) : ℕ) : ℝ) - 3 < x at ha
  change x < 4 * (((ψ.toOrderHom (Fin.last _) : Fin 2) : ℕ) : ℝ) - 1 at hb
  rw [h (Fin.last _)] at hb
  rcases Fin.exists_fin_two.1 ⟨ψ.toOrderHom 0, rfl⟩ with e | e <;>
    rw [e] at ha hb ⊢ <;> norm_num [signOf] at ha hb ⊢ <;> linarith

/-- Then an extremum leaves its ends exactly when it is on that side. -/
theorem endKeep_inr_iff (h : ∀ j, ψ.toOrderHom j = ψ.toOrderHom 0) (up e : Bool) :
    EndKeep ψ (.inr up) e ↔ decide (ψ.toOrderHom 0 = 1) = up := by
  cases up
  · change ψ.toOrderHom 0 = 0 ↔ _
    rcases Fin.exists_fin_two.1 ⟨ψ.toOrderHom 0, rfl⟩ with e | e <;> simp [e]
  · change ψ.toOrderHom (Fin.last _) = 1 ↔ _
    simp [h (Fin.last _)]

variable (hm : HasMargins (K := fun i ↦ K i.castSucc) σ.I (toColouredSpread σ))
  (B : C(ExtSimplex l.len, Turn 0 k))
  (hB : ExtSimplex.IsSmooth fun s ↦ Generation.startVector (B s))
  (u : Directions k l.len) (hu : ∀ s, ∑ i, u.curve.toFun s i ^ 2 = 1)
  (hdir : ∀ s : ExtSimplex l.len, u.curve.toFun s = (turnMember B hB).dir s.1)
  (sgn : C(ExtSimplex l.len, Bool))

include hdir in
/-- **A point of a piece off zero is on an end**, with zero mark and the plane of the label. -/
theorem exists_end_of_path (p : HalfPoint σ)
    (hside : ∀ up, pointColour p = .inr up → ∀ j, ψ.toOrderHom j = ψ.toOrderHom 0)
    (τ : ℝ) (s : ExtSimplex l.len)
    (ha : (halfInterval l.len ψ).a 0 s < (pointPiece hm B hB p).path (τ, s.1) (Fin.last k))
    (hb : (pointPiece hm B hB p).path (τ, s.1) (Fin.last k) <
      (halfInterval l.len ψ).b (Fin.last (K (Fin.last k)).len) s) :
    ∃ c, EndKeep ψ (pointColour p) c ∧
      (fun i : Fin k ↦ (pointPiece hm B hB p).path (τ, s.1) i.castSucc) =
        (endPoint hm u (p, c)).toFun s ∧
      pieceMark B hB (pointColour p) sgn (pointCentre p) (pointRadius hm p)
          ((pointPiece hm B hB p).path (τ, s.1), s) = 0 ∧
      ∀ t, ∃ a : ℝ, a ≠ 0 ∧ boxVector ((pointPiece hm B hB p).line (τ, s, t)) =
        a • endLine ((B s, endsColour (pointColour p) c), t) := by
  have e : ∀ c, (endPoint hm u (p, c)).toFun s = fun i ↦ pointCentre p s.1 i +
      endFactor (pointColour p) c * pointRadius hm p s.1 * (turnMember B hB).dir s.1 i :=
    fun c ↦ funext fun i ↦ by simp only [endPoint, pointCentre_apply, hdir]
  simp only [e]
  unfold pointPiece at ha hb ⊢
  revert ha hb hside
  rcases pointColour p with b | up <;> intro hside ha hb
  · exact ⟨true, rfl, funext fun i ↦ by simp [halfPiece, strandCurve, endFactor], rfl,
      fun t ↦ ⟨1, one_ne_zero, (boxVector_strandLine B b (τ, s, t)).trans (one_smul ℝ _).symm⟩⟩
  · have hψ := hside up rfl
    have h1 := one_lt_mul_of_constant hψ ha hb
    obtain ⟨b, hb'⟩ : ∃ b, decide (ψ.toOrderHom 0 = 1) = b := ⟨_, rfl⟩
    rw [hb'] at h1
    simp only [halfPiece, extremumAt_path_last] at h1
    have hr₀ := pointRadius_pos hm p s
    have hr : pointRadius hm p s.1 ≤ 1 / 2 :=
      (pointRadius_apply hm p s).trans_le (hm.le_half _ (mk_mem_toColouredSpread p) s)
    obtain rfl : b = up := by
      by_contra hne
      cases b <;> cases up <;> simp [signOf] at hne h1 <;>
        nlinarith [mul_nonneg hr₀.le (sq_nonneg τ)]
    have hτ : 1 / 2 ≤ |τ| := by
      rw [show signOf b * (2 * pointRadius hm p s.1 * (signOf b * (4 * τ ^ 2))) =
        signOf b * signOf b * (8 * pointRadius hm p s.1 * τ ^ 2) by ring, signOf_mul_self,
        one_mul, ← sq_abs] at h1
      nlinarith [abs_nonneg τ, mul_le_mul_of_nonneg_right hr (sq_nonneg |τ|)]
    refine ⟨decide (0 < τ), (endKeep_inr_iff hψ _ _).2 hb', funext fun i ↦ ?_, ?_, fun t ↦ ?_⟩
    · simp only [halfPiece, extremumAt_path_castSucc, bend_end hτ, endFactor, Sum.elim_inr]
      ring
    · refine smul_eq_zero_of_left (mul_eq_zero_of_left (endCutoff_eq_zero _
        (c := signOf (decide (0 < τ)) / 2) (by rw [div_pow, sq, signOf_mul_self]; norm_num)
        fun i ↦ ?_) _) _
      simp only [halfPiece, Pi.smul_apply, Pi.sub_apply, Fin.snoc_castSucc,
        extremumAt_path_castSucc, bend_end hτ, smul_eq_mul]
      field_simp
      ring
    · refine ⟨((1 - (t : ℝ)) * (2 * pointRadius hm p s.1) + t) *
        ((1 - (t : ℝ)) * speed τ + t), mul_ne_zero ?_ (bentScale_pos τ t).ne', ?_⟩
      · nlinarith [t.2.1, t.2.2, mul_nonneg (sub_nonneg.2 t.2.2) hr₀.le]
      · show boxVector (((1 - (t : ℝ)) * (2 * pointRadius hm p s.1) + t) •
          bentLine (turnMember B hB) b (τ, s, t)) = _
        rw [bentLine_end _ b hτ, smul_smul, ← boxVectorL_apply, map_smul, boxVectorL_apply]
        congr 1
        exact boxVector_endVector (B := B) (hB := start_turnMember B hB) _ s t

include hdir in
/-- **An end is on the piece** at every height of its side. -/
theorem exists_path_of_endKeep {p : HalfPoint σ} {c : Bool} (hc : EndKeep ψ (pointColour p) c)
    (hside : ∀ up, pointColour p = .inr up → ∀ j, ψ.toOrderHom j = ψ.toOrderHom 0)
    {x : Fin (k + 1) → ℝ} {s : ExtSimplex l.len}
    (ha : (halfInterval l.len ψ).a 0 s < x (Fin.last k))
    (hb : x (Fin.last k) < (halfInterval l.len ψ).b (Fin.last (K (Fin.last k)).len) s)
    (hx : (fun i : Fin k ↦ x i.castSucc) = (endPoint hm u (p, c)).toFun s) :
    ∃ τ, x = (pointPiece hm B hB p).path (τ, s.1) := by
  unfold pointPiece
  rw [show (endPoint hm u (p, c)).toFun s = fun i ↦ pointCentre p s.1 i +
      endFactor (pointColour p) c * pointRadius hm p s.1 * (turnMember B hB).dir s.1 i from
    funext fun i ↦ by simp only [endPoint, pointCentre_apply, hdir]] at hx
  revert hc hx hside
  rcases pointColour p with b | up <;> intro hc hside hx
  · refine ⟨signOf b * x (Fin.last k), funext fun i ↦ ?_⟩
    cases i using Fin.lastCases with
    | cast i =>
      refine (congrFun hx i).trans ?_
      simp [halfPiece, strandCurve, endFactor]
    | last => simp [halfPiece, strandCurve, ← mul_assoc, signOf_mul_self]
  · have h1 := one_lt_mul_of_constant (hside up rfl) ha hb
    rw [(endKeep_inr_iff (hside up rfl) up c).1 hc] at h1
    have hr₀ := pointRadius_pos hm p s
    have hr : pointRadius hm p s.1 ≤ 1 / 2 :=
      (pointRadius_apply hm p s).trans_le (hm.le_half _ (mk_mem_toColouredSpread p) s)
    set y := signOf up * x (Fin.last k) / (8 * pointRadius hm p s.1) with hy
    have hy₄ : 1 / 4 ≤ y := by
      rw [hy, le_div_iff₀ (by positivity)]
      linarith
    have hsq : 1 / 2 ≤ √y := Real.le_sqrt_of_sq_le (by linarith)
    refine ⟨signOf c * √y, funext fun i ↦ ?_⟩
    cases i using Fin.lastCases with
    | cast i =>
      refine (congrFun hx i).trans ?_
      simp only [halfPiece, extremumAt_path_castSucc, endFactor, Sum.elim_inr]
      cases c
      · rw [bend_of_le_neg_half (by simp only [signOf, Bool.false_eq_true, if_false]; linarith)]
        simp only [signOf, Bool.false_eq_true, if_false]
        ring
      · rw [bend_of_half_le (by simp only [signOf, if_true]; linarith)]
        simp only [signOf, if_true]
        ring
    | last =>
      simp only [halfPiece, extremumAt_path_last]
      rw [mul_pow, sq (signOf c), signOf_mul_self, one_mul, Real.sq_sqrt (by linarith), hy]
      rw [show 2 * pointRadius hm p s.1 *
          (signOf up * (4 * (signOf up * x (Fin.last k) / (8 * pointRadius hm p s.1)))) =
          signOf up * signOf up * x (Fin.last k) by field_simp; ring, signOf_mul_self, one_mul]

section Face

variable (h : ¬ Function.Surjective ψ.toOrderHom ∨ HasStrandsAlone σ)
include h

/-- The points with extrema have all the time on one side. -/
theorem constant_of_face (p : HalfPoint σ) (up : Bool) (e : pointColour p = .inr up)
    (j : Fin ((K (Fin.last k)).len + 1)) : ψ.toOrderHom j = ψ.toOrderHom 0 := by
  rcases h with h | h
  · rcases (Local.Sub.not_surjective_edge_iff _).1 h with h | h <;> rw [h, h]
  · have hl : (pointColour p).isLeft = true := h _
    simp [e] at hl

include hdir in
/-- The curves of a point at a face lie on its ends. -/
theorem exists_end_of_mem {p : HalfPoint σ} {x : Total 0 (k + 1) l.len}
    (hx : x ∈ (pointTangle hm B hB (halfInterval l.len ψ) (halfInterval_ne_zero ψ) p).M) :
    ∃ c, EndKeep ψ (pointColour p) c ∧
      (fun i : Fin k ↦ x.2.1 i.castSucc) = (endPoint hm u (p, c)).toFun x.2.2 ∧
      pieceMark B hB (pointColour p) sgn (pointCentre p) (pointRadius hm p) x.2 = 0 ∧
      ∀ t, ∃ a : ℝ, a ≠ 0 ∧ boxVector ((pointPiece hm B hB p).line
          ((pointPiece hm B hB p).coord (x.2.1, x.2.2.1), x.2.2, t)) =
        a • endLine ((B x.2.2, endsColour (pointColour p) c), t) := by
  obtain ⟨ha, hb⟩ := ((mem_boxFamily_snocFamily (K := fun i ↦ (K i).len) σ.I _ _).1 hx.1).2
  have hτ : x.2.1 = (pointPiece hm B hB p).path
      ((pointPiece hm B hB p).coord (x.2.1, x.2.2.1), x.2.2.1) := hx.2
  obtain ⟨c, hc, he, hmark, hline⟩ := exists_end_of_path hm B hB u hdir sgn p
    (constant_of_face h p) _ x.2.2 (ha.trans_eq (congrFun hτ _))
    ((congrFun hτ _).symm.trans_lt hb)
  refine ⟨c, hc, (funext fun i : Fin k ↦ congrFun hτ i.castSucc).trans he, ?_, hline⟩
  exact (congrArg (fun y ↦ pieceMark B hB (pointColour p) sgn (pointCentre p) (pointRadius hm p)
    (y, x.2.2)) hτ).trans hmark

include hdir in
/-- **The points of a face are those over the ends.** -/
theorem mem_halfTangle_face (x : Total 0 (k + 1) l.len) :
    x ∈ (halfTangle hm B hB (halfInterval l.len ψ) (halfInterval_ne_zero ψ)).M ↔
      x.initBox ∈ (endsConfiguration hm u hu ψ).M ∧
        x.2 ∈ boxFamily (halfIntervals (σ := σ) (halfInterval l.len ψ)) := by
  refine (mem_halfTangle_iff hm B hB _ _).trans ⟨?_, ?_⟩
  · rintro ⟨p, hp⟩
    obtain ⟨c, hc, he, -⟩ := exists_end_of_mem hm B hB u hdir (ContinuousMap.const _ false) h hp
    exact ⟨(mem_endsConfiguration_M hm u hu ψ _).2 ⟨(p, c), hc, he⟩, hp.1⟩
  · rintro ⟨hx, hb⟩
    obtain ⟨⟨p, c⟩, hc, e⟩ := (mem_endsConfiguration_M hm u hu ψ _).1 hx
    obtain ⟨ha', hb'⟩ := ((mem_boxFamily_snocFamily (K := fun i ↦ (K i).len) σ.I _ _).1 hb).2
    exact ⟨p, (pointPiece hm B hB p).mem_carrier_iff.2
      ⟨hb, exists_path_of_endKeep hm B hB u hdir hc (constant_of_face h p) ha' hb' e⟩⟩

include hdir in
/-- **The planes of a face are those of the labels of the ends.** -/
theorem framing_halfTangle_face (s : ExtSimplex l.len) (t : unitInterval)
    (v : fibre (halfTangle hm B hB (halfInterval l.len ψ) (halfInterval_ne_zero ψ)).M s)
    (hw : ContinuousLinearMap.adjoint (Slices.inclTime 0 (k + 0)).toContinuousLinearMap v.1 ∈
      fibre (endsConfiguration hm u hu ψ).M s) :
    ((halfTangle hm B hB (halfInterval l.len ψ) (halfInterval_ne_zero ψ)).framing s).toFun v t =
      (endLabel (B s, (endsConfiguration hm u hu ψ).label ⟨(_, s), hw⟩)).1.2 t := by
  obtain ⟨p, hv'⟩ := (mem_halfTangle_iff hm B hB (halfInterval l.len ψ)
    (halfInterval_ne_zero ψ)).1 v.2
  obtain ⟨c, hc, he, -, hline⟩ := exists_end_of_mem hm B hB u hdir (ContinuousMap.const _ false) h
    (x := ((fun i ↦ v.1 (Sum.inl i)), (fun j ↦ v.1 (Sum.inr j)), s)) hv'
  obtain ⟨a, ha, hl⟩ := hline t
  refine ((isUnion_halfTangle hm B hB (halfInterval l.len ψ) (halfInterval_ne_zero ψ)).2.2 p
    (Finset.mem_univ p) s v.1 hv' v.2 t).trans ?_
  have hlab := endsConfiguration_label hm u hu ψ (x := (p, c)) hc ⟨(_, s), hw⟩
    ((funext fun i ↦ congrArg (fun w ↦ w (Sum.inr i)) (Slices.adjoint_inclTime v.1)).trans he)
  rw [hlab, endLabel_path]
  show Generation.Curve.normalPlane ((pointPiece hm B hB p).boxVector_line_ne_zero
    ((pointPiece hm B hB p).coord (fun j ↦ v.1 (Sum.inr j), s.1), s, t)) = _
  refine (Generation.Curve.normalPlane_congr
    (hw := smul_ne_zero ha (endLine_ne_zero ((B s, endsColour (pointColour p) c), t))) ?_).trans
      (normalPlane_smul ha _ _)
  exact hl

include hdir in
/-- **A face has no marks.** -/
theorem halfMark_face (q : points (halfTangle hm B hB (halfInterval l.len ψ)
    (halfInterval_ne_zero ψ)).M) :
    halfMark hm B hB (halfInterval l.len ψ) (halfInterval_ne_zero ψ) sgn q = 0 := by
  obtain ⟨p, hp⟩ := exists_owner hm B hB _ (halfInterval_ne_zero ψ) q
  obtain ⟨c, -, -, hmark, -⟩ := exists_end_of_mem hm B hB u hdir sgn h hp
  exact (halfMark_eq hm B hB _ (halfInterval_ne_zero ψ) sgn q hp).trans hmark

include hdir in
/-- **A face of a configuration is the product of its ends** with the intervals of time, labelled
by the ends at the turns, without marks. -/
theorem halfMember_eq_markedSlices :
    halfMember hm B hB (halfInterval l.len ψ) (halfInterval_ne_zero ψ) sgn =
      (((markedSlices k).app (op K)).app (op l)
        (labelEnds B (endsConfiguration hm u hu ψ), halfInterval l.len ψ)).1 :=
  eq_markedSlices (c := ContinuousMap.id _) (hc := fun _ ↦ rfl)
    (eq_suspTimed (isUnion_halfTangle hm B hB _ (halfInterval_ne_zero ψ)).1
      (fun x ↦ (mem_halfTangle_face hm B hB u hu hdir h x).trans (and_congr Iff.rfl
        (Iff.of_eq (congrArg (fun I ↦ x.2 ∈ boxFamily I)
          (isUnion_halfTangle hm B hB _ (halfInterval_ne_zero ψ)).1.symm))))
      fun s v hv hw t ↦ framing_halfTangle_face hm B hB u hu hdir h s t ⟨v, hv⟩ hw)
    (halfMark_face hm B hB u hdir sgn h)

end Face

end TangleGeneral.DimensionOne
