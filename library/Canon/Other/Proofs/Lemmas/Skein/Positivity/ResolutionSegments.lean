import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Smoothing
import Canon.Other.Proofs.Lemmas.Skein.Positivity.CrossingExits

/-!
# Null segments of the resolutions at a crossing

Let a diagram have no null segment and no singular bigon. A segment of one of its resolutions runs
at most twice through the small square of the crossing. A null one cannot avoid the square, which
would make it a null segment of the diagram, nor run once through it, which would give a null
segment or a singular bigon. One which runs twice through it gives an equation at the crossing
between the values of segments of the diagram. So the resolutions at a crossing with none of
these equations have no null segment.

## Main results

* `Canon.MarkedSurface.CurveDiagram.HasNoNullSegment.resolution`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- Different ends of one axis have opposite signs. -/
lemma axisSign_eq_not : ∀ {e f : Fin 4}, e ≠ f → axisIndex e = axisIndex f →
    axisSign f = !axisSign e := by
  decide

/-- Different axis ends have different exits. -/
lemma exitPoint_inj {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} (hφ : Function.Injective φ)
    {e f : Fin 4} (h : exitPoint φ e = exitPoint φ f) : e = f := by
  have h' := hφ h
  rw [smul_axisDirection, smul_axisDirection] at h'
  obtain ⟨hs, hm | hm⟩ := axisPoint_eq_iff.1 h'
  · rw [← axisEnd_axisIndex e, ← axisEnd_axisIndex f, hm]
    congr 1
    cases he : axisSign e <;> cases hf : axisSign f <;> first
      | rfl
      | (rw [he, hf] at hs; norm_num [signOf] at hs)
  · cases he : axisSign e <;> rw [he] at hm <;> norm_num [signOf] at hm

namespace CurveDiagram

variable {D E : CurveDiagram S}

/-- Inner parameters of an arc are no translates of each other. -/
lemma int_eq_zero {i : Fin D.numCurves} {p : ℝ} {z : ℤ} (hp : p ∈ innerDomain (D.isArc i))
    (hpz : p + z ∈ innerDomain (D.isArc i)) (hA : D.isArc i = true) : z = 0 := by
  rw [hA] at hp hpz
  have h1 : (z : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hpz.2, hp.1]
  have h2 : ((-1 : ℤ) : ℝ) < z := by push_cast; linarith [hpz.1, hp.2]
  rw [Int.cast_lt] at h1 h2
  omega

variable {x₀ : S.freePoints}

/-- The values of adjacent inner segments multiply. -/
lemma segmentValue_mul_inner {i : Fin D.numCurves}
    (hrun : RunsIn x₀ (D.curve i) (innerDomain (D.isArc i))) {p q r : ℝ}
    (hp : p ∈ innerDomain (D.isArc i)) (hq : q ∈ innerDomain (D.isArc i))
    (hr : r ∈ innerDomain (D.isArc i)) :
    segmentValue x₀ (D.curve i) p q * segmentValue x₀ (D.curve i) q r =
      segmentValue x₀ (D.curve i) p r := by
  have hco := (isPreconnected_innerDomain (D.isArc i)).ordConnected
  refine segmentValue_mul (l := min p (min q r)) (u := max p (max q r)) ⟨by simp, by simp⟩
    ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ (hrun.mono (hco.out ?_ ?_))
  · rcases min_choice p (min q r) with h | h <;> rw [h]
    · exact hp
    · rcases min_choice q r with h' | h' <;> rw [h'] <;> assumption
  · rcases max_choice p (max q r) with h | h <;> rw [h]
    · exact hp
    · rcases max_choice q r with h' | h' <;> rw [h'] <;> assumption

/-- An inner segment run backwards has the inverse value. -/
lemma segmentValue_swap_inner {i : Fin D.numCurves}
    (hrun : RunsIn x₀ (D.curve i) (innerDomain (D.isArc i))) {p q : ℝ}
    (hp : p ∈ innerDomain (D.isArc i)) (hq : q ∈ innerDomain (D.isArc i)) :
    segmentValue x₀ (D.curve i) q p = (segmentValue x₀ (D.curve i) p q)⁻¹ :=
  segmentValue_swap
    (hrun.mono ((isPreconnected_innerDomain _).ordConnected.uIcc_subset hp hq))

variable {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} {k : Fin 2 → Fin D.numCurves}
  {a : Fin 2 → ℝ} {ρ : ℝ}
  (hF : IsCrossingFrame D.isArc (fun i _ => D.curve i) univ (fun _ => φ) k (fun m _ => a m) ρ)

include hF

/-- The centre of an axis is the crossing. -/
lemma curve_centre (m : Fin 2) :
    a m ∈ innerDomain (D.isArc (k m)) ∧ D.curve (k m) (a m) = φ 0 := by
  refine ⟨hF.mem_innerDomain 0 (mem_univ _) m _ (by simp [hF.radius_pos]), ?_⟩
  rw [show (0 : EuclideanSpace ℝ (Fin 2)) = axisPoint m 0 by ext q; simp [axisPoint],
    hF.axis_eq 0 (mem_univ _)]
  simp

/-- The end of a core is inner. -/
lemma exitParam_mem (e : Fin 4) :
    a (axisIndex e) + signOf (axisSign e) * coreWidth ρ ∈
      innerDomain (D.isArc (k (axisIndex e))) :=
  (core_mem hF _ (by cases axisSign e <;>
    simp [signOf, abs_of_pos (FrameCut.coreWidth_lt hF).1])).1

variable (hj : Joined x₀ ⟨φ 0, (hF.isPlanarWindow 0 (mem_univ _)).mem_freePoints 0⟩)

include hj

/-- All points of the window are in the component of the crossing. -/
lemma joined_window (z : EuclideanSpace ℝ (Fin 2)) :
    Joined x₀ ⟨φ z, (hF.isPlanarWindow 0 (mem_univ _)).mem_freePoints z⟩ :=
  hj.trans ((PathConnectedSpace.joined 0 z).map
    (hF.isPlanarWindow 0 (mem_univ _)).toFreePoints.continuous)

/-- A curve at an exit runs in the component of the crossing. -/
lemma runsIn_of_eq_exitPoint {i : Fin E.numCurves} {p : ℝ} (hp : p ∈ innerDomain (E.isArc i))
    {e : Fin 4} (he : E.curve i p = exitPoint φ e) :
    RunsIn x₀ (E.curve i) (innerDomain (E.isArc i)) := by
  refine E.runsIn_curve (isPreconnected_innerDomain _) subset_rfl hp ?_
  convert joined_window hF hj ((19 / 20 : ℝ) • axisDirection e) using 2
  exact he

/-- The curves of a frame run in the component of the crossing. -/
lemma runsIn_axis (m : Fin 2) :
    RunsIn x₀ (D.curve (k m)) (innerDomain (D.isArc (k m))) := by
  refine D.runsIn_curve (isPreconnected_innerDomain _) subset_rfl (curve_centre hF m).1 ?_
  convert hj using 2
  exact (curve_centre hF m).2

omit hj in
/-- `[lo, hi]` runs in the window from an exit to one on the other axis. -/
structure IsPassage (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) (E : CurveDiagram S)
    (i : Fin E.numCurves) (lo hi : ℝ) (e f : Fin 4) : Prop where
  lt : lo < hi
  start_eq : E.curve i lo = exitPoint φ e
  stop_eq : E.curve i hi = exitPoint φ f
  axis_ne : axisIndex e ≠ axisIndex f
  mapsTo : MapsTo (E.curve i) (Icc lo hi) (range φ)

/-- The value of a passage is that of the two half cores to its exits. -/
lemma IsPassage.segmentValue_eq {i : Fin E.numCurves} {lo hi : ℝ} {e f : Fin 4}
    (hp : IsPassage φ E i lo hi e f) (hin : Icc lo hi ⊆ innerDomain (E.isArc i))
    (hrun : RunsIn x₀ (E.curve i) (innerDomain (E.isArc i))) :
    segmentValue x₀ (E.curve i) lo hi =
      segmentValue x₀ (D.curve (k (axisIndex e)))
          (a (axisIndex e) + signOf (axisSign e) * coreWidth ρ) (a (axisIndex e)) *
        segmentValue x₀ (D.curve (k (axisIndex f))) (a (axisIndex f))
          (a (axisIndex f) + signOf (axisSign f) * coreWidth ρ) := by
  have hh := (FrameCut.coreWidth_lt hF).1
  have hmap : ∀ g : Fin 4, MapsTo (D.curve (k (axisIndex g)))
      (uIcc (a (axisIndex g)) (a (axisIndex g) + signOf (axisSign g) * coreWidth ρ))
      (range φ) := fun g r hr => by
    have hd : |r - a (axisIndex g)| ≤ coreWidth ρ := by
      refine (abs_sub_left_of_mem_uIcc hr).trans ?_
      cases axisSign g <;> simp [signOf, abs_of_pos hh]
    simpa using (core_mem hF (axisIndex g) hd).2.1
  have hsub : ∀ g : Fin 4, uIcc (a (axisIndex g))
      (a (axisIndex g) + signOf (axisSign g) * coreWidth ρ) ⊆
        innerDomain (D.isArc (k (axisIndex g))) := fun g =>
    (isPreconnected_innerDomain _).ordConnected.uIcc_subset (curve_centre hF _).1
      (exitParam_mem hF g)
  refine ((hF.isPlanarWindow 0 (mem_univ _)).segmentValue_mul_segmentValue
    ((runsIn_axis hF hj _).mono (uIcc_comm (a (axisIndex e)) _ ▸ hsub e))
    ((runsIn_axis hF hj _).mono (hsub f)) (hrun.mono (by rwa [uIcc_of_le hp.lt.le]))
    (uIcc_comm (a (axisIndex e)) _ ▸ hmap e) (hmap f) (by rw [uIcc_of_le hp.lt.le]; exact hp.mapsTo)
    ?_ ?_ ?_).symm
  · rw [curve_exit hF, hp.start_eq]
  · rw [(curve_centre hF _).2, (curve_centre hF _).2]
  · rw [curve_exit hF, hp.stop_eq]

omit hj in
/-- The lift of an interval outside the small square from an exit to a point, which stays at each
core on the side of the exit. -/
lemma exists_tail {i : Fin E.numCurves} {p q : ℝ} (hpq : p ≠ q)
    (hin : uIcc p q ⊆ innerDomain (E.isArc i))
    (hmem : ∀ r ∈ uIcc p q, E.curve i r ∈ D.image)
    (hfree : ∀ r ∈ uIcc p q, E.curve i r ∉ smallWindow φ) {e : Fin 4}
    (he : E.curve i p = exitPoint φ e) :
    ∃ w : ℝ → ℝ, ContinuousOn w (uIcc p q) ∧
      (∀ r ∈ uIcc p q, w r ∈ innerDomain (D.isArc (k (axisIndex e))) ∧
        D.curve (k (axisIndex e)) (w r) = E.curve i r) ∧
      (∀ x₀ : S.freePoints, RunsIn x₀ (E.curve i) (uIcc p q) →
        segmentValue x₀ (E.curve i) p q = segmentValue x₀ (D.curve (k (axisIndex e)))
          (a (axisIndex e) + signOf (axisSign e) * coreWidth ρ) (w q)) ∧
      w p = a (axisIndex e) + signOf (axisSign e) * coreWidth ρ ∧
      ∀ m (z : ℤ), k m = k (axisIndex e) → (D.isArc (k m) = true → z = 0) →
        (a m + z + coreWidth ρ ≤ a (axisIndex e) + signOf (axisSign e) * coreWidth ρ →
          a m + z + coreWidth ρ ≤ w q) ∧
        (a (axisIndex e) + signOf (axisSign e) * coreWidth ρ ≤ a m + z - coreWidth ρ →
          w q ≤ a m + z - coreWidth ρ) := by
  obtain ⟨w, hw, -, hl, hval, hwp, hside⟩ := exists_lift_from_exit hF hpq hin hmem hfree he
  refine ⟨w, hw, hl, fun y hy => (hval y hy p left_mem_uIcc q right_mem_uIcc).trans (by rw [hwp]),
    hwp, fun m z hm hz => ?_⟩
  have hh := (FrameCut.coreWidth_lt hF).1
  rcases hside m z hm hz with h | h <;> have h' := h p left_mem_uIcc <;> rw [hwp] at h'
  · exact ⟨fun _ => h q right_mem_uIcc, fun h'' => by linarith⟩
  · exact ⟨fun h'' => by linarith, fun _ => h q right_mem_uIcc⟩

omit hj in
/-- A parameter between a centre and the end of a lift from its exit is in the open core or a
value of the lift. -/
lemma abs_lt_or_mem_image_of_mem {p q : ℝ} {w : ℝ → ℝ} {e : Fin 4}
    (hw : ContinuousOn w (uIcc p q))
    (hwp : w p = a (axisIndex e) + signOf (axisSign e) * coreWidth ρ) {r : ℝ}
    (hr : r ∈ uIcc (a (axisIndex e)) (w q)) :
    |r - a (axisIndex e)| < coreWidth ρ ∨ ∃ r' ∈ uIcc p q, w r' = r := by
  by_cases h : |r - a (axisIndex e)| < coreWidth ρ
  · exact .inl h
  have hh := (FrameCut.coreWidth_lt hF).1
  refine .inr (intermediate_value_uIcc hw ?_)
  rw [hwp, mem_uIcc]
  rw [mem_uIcc] at hr
  rw [not_lt, le_abs] at h
  cases axisSign e <;> simp only [signOf, Bool.cond_true, Bool.cond_false] <;>
    rcases hr with hr | hr <;> rcases h with h | h <;>
    first
      | (left; constructor <;> linarith)
      | (right; constructor <;> linarith)

omit hF hj in
/-- Lifts of two intervals without translates to one curve have no translates. -/
lemma lift_ne_add {i : Fin E.numCurves} {c : Fin D.numCurves} {p q p' q' : ℝ} {w w' : ℝ → ℝ}
    (hpq : p ≠ q) (hpq' : p' ≠ q') (hin : uIcc p q ⊆ innerDomain (E.isArc i))
    (hin' : uIcc p' q' ⊆ innerDomain (E.isArc i)) (hw : ContinuousOn w (uIcc p q))
    (hw' : ContinuousOn w' (uIcc p' q'))
    (hl : ∀ r ∈ uIcc p q, w r ∈ innerDomain (D.isArc c) ∧ D.curve c (w r) = E.curve i r)
    (hl' : ∀ r ∈ uIcc p' q', w' r ∈ innerDomain (D.isArc c) ∧ D.curve c (w' r) = E.curve i r)
    {r r' : ℝ} (hr : r ∈ uIcc p q) (hr' : r' ∈ uIcc p' q') (hne : ∀ y : ℤ, r' ≠ r + y) (z : ℤ) :
    w' r' ≠ w r + z := fun h => by
  obtain ⟨-, y, -, hy⟩ := exists_int_of_lift_eq hpq hpq' hin hin' hw hw' hl hl' hr hr'
    (int_eq_zero (hl r hr).1 (h ▸ (hl' r' hr').1)) h
  exact hne y hy

omit hF hj in
/-- Numbers less than a period apart are no translates of each other. -/
lemma forall_ne_add_int {r r' : ℝ} (h : r < r') (h' : r' < r + 1) (y : ℤ) :
    r' ≠ r + y ∧ r ≠ r' + y := by
  constructor <;> intro e
  · have h1 : ((0 : ℤ) : ℝ) < y := by push_cast; linarith
    have h2 : (y : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    rw [Int.cast_lt] at h1 h2
    omega
  · have h1 : ((-1 : ℤ) : ℝ) < y := by push_cast; linarith
    have h2 : (y : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
    rw [Int.cast_lt] at h1 h2
    omega

variable (hns : D.HasNoNullSegment) {i : Fin E.numCurves} {s t : ℝ} (hst : s < t)
  (hlen : t ≤ s + 1) (hin : Icc s t ⊆ innerDomain (E.isArc i)) (hcl : E.curve i s = E.curve i t)
  (hy : t < s + 1 → E.curve i s ∉ range φ)
  (hmemD : ∀ r ∈ Icc s t, E.curve i r ∉ smallWindow φ → E.curve i r ∈ D.image)

include hns hst hlen hin hcl hy hmemD

/-- A null segment of the modified diagram does not pass the crossing just once. -/
lemma not_null_of_one_passage (hB : ¬D.HasSingularBigon)
    (hnull : segmentValue x₀ (E.curve i) s t = 1) {lo hi : ℝ} {e f : Fin 4}
    (hp : IsPassage φ E i lo hi e f) (hlo : s ≤ lo) (hhi : hi ≤ t)
    (hstart : t = s + 1 → lo = s)
    (hfree : ∀ r ∈ Icc s t, r ∉ Ioo lo hi → E.curve i r ∉ smallWindow φ) : False := by
  have hφ := hF.isPlanarWindow 0 (mem_univ _)
  have hh := (FrameCut.coreWidth_lt hF).1
  have hl₀ : lo ∈ Icc s t := ⟨hlo, hp.lt.le.trans hhi⟩
  have hh₀ : hi ∈ Icc s t := ⟨hlo.trans hp.lt.le, hhi⟩
  have hs₀ : s ∈ Icc s t := left_mem_Icc.2 hst.le
  have ht₀ : t ∈ Icc s t := right_mem_Icc.2 hst.le
  have hrunE := runsIn_of_eq_exitPoint hF hj (hin hl₀) hp.start_eq
  have hP := hp.segmentValue_eq hF hj ((Icc_subset_Icc hlo hhi).trans hin) hrunE
  have hE : segmentValue x₀ (E.curve i) s lo * segmentValue x₀ (E.curve i) lo hi *
      segmentValue x₀ (E.curve i) hi t = 1 := by
    rw [segmentValue_mul_inner hrunE (hin hs₀) (hin hl₀) (hin hh₀),
      segmentValue_mul_inner hrunE (hin hs₀) (hin hh₀) (hin ht₀), hnull]
  have hef : e ≠ f := fun h => hp.axis_ne (by rw [h])
  rcases hlen.eq_or_lt with hfull | hlt
  · -- the rest of the loop joins the two exits
    obtain rfl := hstart hfull
    have hne : hi ≠ t := fun h => hef (exitPoint_inj hφ.2.1 (by
      rw [← hp.start_eq, hcl, ← h, hp.stop_eq]))
    have hsub : uIcc hi t ⊆ Icc lo t := uIcc_subset_Icc hh₀ ht₀
    obtain ⟨hk, hsign, hb⟩ := exists_lift_between_exits hF hne (hsub.trans hin)
      (fun r hr => hmemD r (hsub hr) (hfree r (hsub hr) fun h => by
        rw [uIcc_of_le hhi] at hr; linarith [hr.1, h.2]))
      (fun r hr => hfree r (hsub hr) fun h => by
        rw [uIcc_of_le hhi] at hr; linarith [hr.1, h.2])
      hp.stop_eq (hcl.symm.trans hp.start_eq)
    obtain ⟨z, hz, hval, hpos, -, hlt', -⟩ := hb x₀ (hrunE.mono (hsub.trans hin))
    have hlt' := hlt' hp.axis_ne
    rw [show segmentValue x₀ (E.curve i) lo lo = 1 from mul_right_cancel
      ((segmentValue_mul_inner hrunE (hin hs₀) (hin hs₀) (hin hh₀)).trans (one_mul _).symm),
      one_mul, hP, hval] at hE
    set me := axisIndex e
    set mf := axisIndex f
    have hrun := runsIn_axis hF hj mf
    have ha := curve_centre hF me
    have hb' := curve_centre hF mf
    rw [hk] at ha hE
    have hq : a me + signOf (axisSign e) * coreWidth ρ ∈ innerDomain (D.isArc (k mf)) :=
      hk ▸ exitParam_mem hF e
    have hsh : ∀ {p : ℝ}, p ∈ innerDomain (D.isArc (k mf)) →
        p + z ∈ innerDomain (D.isArc (k mf)) := fun {p} h => by
      cases hA : D.isArc (k mf)
      · trivial
      · rw [hz hA, Int.cast_zero, add_zero]; exact hA ▸ h
    rw [show a me + (z : ℝ) - signOf (axisSign f) * coreWidth ρ =
      a me + signOf (axisSign e) * coreWidth ρ + z by rw [hsign, signOf_not]; ring] at hE
    -- a null segment of the diagram at the crossing
    have hone : segmentValue x₀ (D.curve (k mf)) (a mf) (a me + z) = 1 := by
      rw [← segmentValue_mul_inner hrun hb'.1 (hsh hq) (hsh ha.1),
        segmentValue_add_int hrun hz hq ha.1,
        ← segmentValue_mul_inner hrun hb'.1 (exitParam_mem hF f) (hsh hq)]
      rw [mul_assoc] at hE
      exact mul_eq_one_comm.1 hE
    have hc : D.curve (k mf) (a me + z) = D.curve (k mf) (a mf) := by
      rw [D.isTransverse.apply_add_int hz, ha.2, hb'.2]
    have hn : IsNullSegment S.freePoints (D.curve (k mf)) (a mf) (a me + z) :=
      ⟨x₀, hrun.mono ((isPreconnected_innerDomain _).ordConnected.uIcc_subset hb'.1 (hsh ha.1)),
        hc.symm, hone⟩
    cases hσ : axisSign f <;> simp only [hσ, signOf, Bool.cond_true, Bool.cond_false] at hpos hlt'
    · exact hns _ _ _ (by linarith) (by linarith) (hsh ha.1) hb'.1 hn.swap
    · exact hns _ _ _ (by linarith) (by linarith) hb'.1 (hsh ha.1) hn
  · -- the two sides bound a singular bigon
    have hys := hy hlt
    have hsl : s ≠ lo := fun h => hys (h ▸ hp.start_eq ▸ mem_range_self _)
    have hit : hi ≠ t := fun h => hys (hcl ▸ h ▸ hp.stop_eq ▸ mem_range_self _)
    have hsub : uIcc lo s ⊆ Icc s t := uIcc_subset_Icc hl₀ hs₀
    have hsub' : uIcc hi t ⊆ Icc s t := uIcc_subset_Icc hh₀ ht₀
    have hord : ∀ r ∈ uIcc lo s, ∀ r' ∈ uIcc hi t, r < r' ∧ r' < r + 1 := fun r hr r' hr' => by
      rw [uIcc_of_ge hlo] at hr
      rw [uIcc_of_le hhi] at hr'
      constructor <;> linarith [hr.1, hr.2, hr'.1, hr'.2, hp.lt]
    have hfr : ∀ r ∈ uIcc lo s, E.curve i r ∉ smallWindow φ := fun r hr =>
      hfree r (hsub hr) fun h => by rw [uIcc_of_ge hlo] at hr; linarith [hr.2, h.1]
    have hfr' : ∀ r ∈ uIcc hi t, E.curve i r ∉ smallWindow φ := fun r hr =>
      hfree r (hsub' hr) fun h => by rw [uIcc_of_le hhi] at hr; linarith [hr.1, h.2]
    obtain ⟨w, hw, hl, hval, hwp, hside⟩ := exists_tail hF hsl.symm (hsub.trans hin)
      (fun r hr => hmemD r (hsub hr) (hfr r hr)) hfr hp.start_eq
    obtain ⟨w', hw', hl', hval', hwp', hside'⟩ := exists_tail hF hit (hsub'.trans hin)
      (fun r hr => hmemD r (hsub' hr) (hfr' r hr)) hfr' hp.stop_eq
    obtain ⟨hu, hue⟩ := hl s right_mem_uIcc
    obtain ⟨hv, hve⟩ := hl' t right_mem_uIcc
    have hrun := runsIn_axis hF hj (axisIndex e)
    have hrun' := runsIn_axis hF hj (axisIndex f)
    have ha := curve_centre hF (axisIndex e)
    have ha' := curve_centre hF (axisIndex f)
    have hord' := (isPreconnected_innerDomain (D.isArc (k (axisIndex e)))).ordConnected
    have hord'' := (isPreconnected_innerDomain (D.isArc (k (axisIndex f)))).ordConnected
    have hclose : ∀ {g : Fin 4} {u : ℝ}, u ∈ innerDomain (D.isArc (k (axisIndex g))) →
        (∀ m (z : ℤ), k m = k (axisIndex g) → (D.isArc (k m) = true → z = 0) →
          (a m + z + coreWidth ρ ≤ a (axisIndex g) + signOf (axisSign g) * coreWidth ρ →
            a m + z + coreWidth ρ ≤ u) ∧
          (a (axisIndex g) + signOf (axisSign g) * coreWidth ρ ≤ a m + z - coreWidth ρ →
            u ≤ a m + z - coreWidth ρ)) → |u - a (axisIndex g)| < 1 := by
      intro g u hu hs
      cases hA : D.isArc (k (axisIndex g))
      · have h1 : ∀ z : ℤ, D.isArc (k (axisIndex g)) = true → z = 0 :=
          fun z h => by simp [hA] at h
        have h2 := two_mul_coreWidth_lt_abs hF (m := axisIndex g) rfl (h1 1) (by simp)
        rw [Int.cast_one, add_sub_cancel_left, abs_one] at h2
        cases hσ : axisSign g
        · have e1 := (hs _ 0 rfl (h1 0)).2
          have e2 := (hs _ (-1) rfl (h1 (-1))).1
          simp only [hσ, signOf, Bool.cond_false, Int.cast_zero, Int.cast_neg, Int.cast_one,
            add_zero] at e1 e2
          rw [abs_lt]; constructor <;> linarith [e1 (by linarith), e2 (by linarith)]
        · have e1 := (hs _ 0 rfl (h1 0)).1
          have e2 := (hs _ 1 rfl (h1 1)).2
          simp only [hσ, signOf, Bool.cond_true, Int.cast_zero, Int.cast_one, add_zero] at e1 e2
          rw [abs_lt]; constructor <;> linarith [e1 (by linarith), e2 (by linarith)]
      · have h := (curve_centre hF (axisIndex g)).1
        rw [hA] at hu h
        rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, h.1, h.2]
    refine hB ⟨k (axisIndex e), k (axisIndex f), a (axisIndex e), w s, a (axisIndex f), w' t,
      hclose hu hside, hclose hv hside', hord'.uIcc_subset ha.1 hu,
      hord''.uIcc_subset ha'.1 hv, by rw [ha.2, ha'.2], by rw [hue, hve, hcl],
      fun h => hys ⟨0, by rw [← hue, ← h, ha.2]⟩, fun hk r hr r' hr' z hz => ?_, x₀,
      hrun.mono (hord'.uIcc_subset ha.1 hu), hrun'.mono (hord''.uIcc_subset ha'.1 hv), ?_⟩
    · have hr₀ := hord'.uIcc_subset ha.1 hu hr
      have hr₀' : r' ∈ innerDomain (D.isArc (k (axisIndex e))) :=
        hk ▸ hord''.uIcc_subset ha'.1 hv hr'
      have hzA : D.isArc (k (axisIndex e)) = true → z = 0 := int_eq_zero hr₀ (hz ▸ hr₀')
      rcases abs_lt_or_mem_image_of_mem hF hw hwp hr with h | ⟨q, hq, rfl⟩ <;>
        rcases abs_lt_or_mem_image_of_mem hF hw' hwp' hr' with h' | ⟨q', hq', rfl⟩
      · have h2 := two_mul_coreWidth_lt_abs hF hk hzA fun hc => hp.axis_ne hc.1
        rw [abs_lt] at h h'
        rcases lt_abs.1 h2 with h2 | h2 <;> linarith
      · refine hfr' q' hq' ?_
        rw [← (hl' q' hq').2, hz, ← hk, D.isTransverse.apply_add_int hzA]
        simpa using (core_mem hF (axisIndex e) h.le).2.2 h
      · refine hfr q hq ?_
        rw [← (hl q hq).2, ← D.isTransverse.apply_add_int (z := z) hzA, ← hz, hk]
        simpa using (core_mem hF (axisIndex f) h'.le).2.2 h'
      · exact lift_ne_add hsl.symm hit (hsub.trans hin) (hsub'.trans hin) hw hw' hl
          (hk ▸ hl') hq hq'
          (fun y => (forall_ne_add_int (hord q hq q' hq').1 (hord q hq q' hq').2 y).1) z hz
    · rw [segmentValue_swap_inner hrunE (hin hl₀) (hin hs₀), hP,
        hval x₀ (hrunE.mono (hsub.trans hin)), hval' x₀ (hrunE.mono (hsub'.trans hin))] at hE
      rw [← segmentValue_mul_inner hrun ha.1 (exitParam_mem hF e) hu,
        ← segmentValue_mul_inner hrun' ha'.1 (exitParam_mem hF f) hv,
        segmentValue_swap_inner hrun (exitParam_mem hF e) ha.1]
      simp only [mul_assoc] at hE ⊢
      rw [inv_mul_eq_one.1 hE, inv_mul_cancel_left]


omit hns hlen hcl hy in
/-- The equation of a null segment through two passages: the middle part and the two half cores
at its ends make one segment `G` between two centres. -/
lemma exists_middle (hnull : segmentValue x₀ (E.curve i) s t = 1) {lo hi lo' hi' : ℝ}
    {e f e' f' : Fin 4} (hp : IsPassage φ E i lo hi e f) (hp' : IsPassage φ E i lo' hi' e' f')
    (hlo : s ≤ lo) (hmid : hi ≤ lo') (hhi : hi' ≤ t) (hfe : f ≠ e')
    (hfree : ∀ r ∈ Icc s t, r ∉ Ioo lo hi → r ∉ Ioo lo' hi' → E.curve i r ∉ smallWindow φ) :
    k (axisIndex e') = k (axisIndex f) ∧ axisSign e' = !axisSign f ∧ ∃ z : ℤ,
      (D.isArc (k (axisIndex f)) = true → z = 0) ∧
      0 < signOf (axisSign f) * (a (axisIndex e') + z - a (axisIndex f)) ∧
      (axisIndex e' ≠ axisIndex f →
        signOf (axisSign f) * (a (axisIndex e') + z - a (axisIndex f)) < 1) ∧
      (axisIndex e' = axisIndex f → D.isArc (k (axisIndex f)) = false ∧
        (z : ℝ) = signOf (axisSign f) ∧ ∀ m, k m = k (axisIndex f) → m = axisIndex f) ∧
      segmentValue x₀ (E.curve i) s lo *
        segmentValue x₀ (D.curve (k (axisIndex e)))
          (a (axisIndex e) + signOf (axisSign e) * coreWidth ρ) (a (axisIndex e)) *
        segmentValue x₀ (D.curve (k (axisIndex f))) (a (axisIndex f)) (a (axisIndex e') + z) *
        segmentValue x₀ (D.curve (k (axisIndex f'))) (a (axisIndex f'))
          (a (axisIndex f') + signOf (axisSign f') * coreWidth ρ) *
        segmentValue x₀ (E.curve i) hi' t = 1 := by
  have hlt := hp.lt
  have hlt' := hp'.lt
  have hl₀ : lo ∈ Icc s t := ⟨hlo, by linarith⟩
  have hh₀ : hi ∈ Icc s t := ⟨by linarith, by linarith⟩
  have hl₁ : lo' ∈ Icc s t := ⟨by linarith, by linarith⟩
  have hh₁ : hi' ∈ Icc s t := ⟨by linarith, hhi⟩
  have hs₀ : s ∈ Icc s t := left_mem_Icc.2 hst.le
  have ht₀ : t ∈ Icc s t := right_mem_Icc.2 hst.le
  have hrunE := runsIn_of_eq_exitPoint hF hj (hin hl₀) hp.start_eq
  have hsub : uIcc hi lo' ⊆ Icc s t := uIcc_subset_Icc hh₀ hl₁
  have hfr : ∀ r ∈ uIcc hi lo', E.curve i r ∉ smallWindow φ := fun r hr => by
    rw [uIcc_of_le hmid] at hr
    exact hfree r ⟨by linarith [hr.1], by linarith [hr.2]⟩ (fun h => by linarith [hr.1, h.2])
      (fun h => by linarith [hr.2, h.1])
  have hne : hi ≠ lo' := fun h => hfe (exitPoint_inj (hF.isPlanarWindow 0 (mem_univ _)).2.1 (by
    rw [← hp.stop_eq, h, hp'.start_eq]))
  obtain ⟨hk, hsign, hb⟩ := exists_lift_between_exits hF hne (hsub.trans hin)
    (fun r hr => hmemD r (hsub hr) (hfr r hr)) hfr hp.stop_eq hp'.start_eq
  obtain ⟨z, hz, hval, hpos, -, hlt₁, hsame⟩ := hb x₀ (hrunE.mono (hsub.trans hin))
  refine ⟨hk, hsign, z, hz, hpos, hlt₁, hsame, ?_⟩
  set me := axisIndex e'
  set mf := axisIndex f
  have hrun := runsIn_axis hF hj mf
  have ha := curve_centre hF me
  rw [hk] at ha
  have hq : a me + signOf (axisSign e') * coreWidth ρ ∈ innerDomain (D.isArc (k mf)) :=
    hk ▸ exitParam_mem hF e'
  have hsh : ∀ {p : ℝ}, p ∈ innerDomain (D.isArc (k mf)) →
      p + z ∈ innerDomain (D.isArc (k mf)) := fun {p} h => by
    cases hA : D.isArc (k mf)
    · trivial
    · rw [hz hA, Int.cast_zero, add_zero]; exact hA ▸ h
  have hP' := hp'.segmentValue_eq hF hj ((Icc_subset_Icc hl₁.1 hh₁.2).trans hin) hrunE
  rw [hk] at hP'
  rw [← hnull, ← segmentValue_mul_inner hrunE (hin hs₀) (hin hh₁) (hin ht₀),
    ← segmentValue_mul_inner hrunE (hin hs₀) (hin hl₁) (hin hh₁),
    ← segmentValue_mul_inner hrunE (hin hs₀) (hin hh₀) (hin hl₁),
    ← segmentValue_mul_inner hrunE (hin hs₀) (hin hl₀) (hin hh₀),
    hp.segmentValue_eq hF hj ((Icc_subset_Icc hl₀.1 hh₀.2).trans hin) hrunE, hP', hval,
    ← segmentValue_mul_inner hrun (curve_centre hF mf).1 (hsh hq) (hsh ha.1),
    segmentValue_add_int hrun hz hq ha.1,
    ← segmentValue_mul_inner hrun (curve_centre hF mf).1 (exitParam_mem hF f) (hsh hq),
    show a me + (z : ℝ) - signOf (axisSign f) * coreWidth ρ =
      a me + signOf (axisSign e') * coreWidth ρ + z by rw [hsign, signOf_not]; ring]
  simp only [mul_assoc, me, mf]

omit hF hj hns hst hlen hin hcl hy hmemD in
/-- A lift which starts within a period above an end of another one stays there. -/
lemma lt_add_one_of_lifts {c : Fin D.numCurves} {p q p' q' : ℝ} {w w' : ℝ → ℝ}
    (hpq : p ≠ q) (hpq' : p' ≠ q') (hin₀ : uIcc p q ⊆ innerDomain (E.isArc i))
    (hin₁ : uIcc p' q' ⊆ innerDomain (E.isArc i)) (hw : ContinuousOn w (uIcc p q))
    (hw' : ContinuousOn w' (uIcc p' q'))
    (hl : ∀ r ∈ uIcc p q, w r ∈ innerDomain (D.isArc c) ∧ D.curve c (w r) = E.curve i r)
    (hl' : ∀ r ∈ uIcc p' q', w' r ∈ innerDomain (D.isArc c) ∧ D.curve c (w' r) = E.curve i r)
    (hne : ∀ r ∈ uIcc p' q', ∀ y : ℤ, r ≠ q + y)
    (hstart : D.isArc c = false → w' p' ≤ w q + 1) : w' q' < w q + 1 := by
  cases hA : D.isArc c
  · by_contra h
    obtain ⟨r, hr, hwr⟩ := intermediate_value_uIcc hw'
      (Icc_subset_uIcc ⟨hstart hA, not_lt.1 h⟩)
    exact lift_ne_add hpq hpq' hin₀ hin₁ hw hw' hl hl' right_mem_uIcc hr (hne r hr) 1
      (by push_cast; exact hwr)
  · have h1 := (hl q right_mem_uIcc).1
    have h2 := (hl' q' right_mem_uIcc).1
    rw [hA] at h1 h2
    linarith [h1.1, h2.2]

variable
  (hself : ∀ c p q, p ∈ innerDomain (D.isArc c) → q ∈ innerDomain (D.isArc c) →
    IsLoopCrossing (D.curve c) p q → D.curve c p = φ 0 →
    (D.isArc c = false →
      segmentValue x₀ (D.curve c) p q ≠ segmentValue x₀ (D.curve c) q (p + 1) ∧
      ∀ u v, q < u → u < v → v < p + 1 → D.curve c u = D.curve c v →
        segmentValue x₀ (D.curve c) q u * segmentValue x₀ (D.curve c) v (p + 1) ≠
          segmentValue x₀ (D.curve c) p q) ∧
    (D.isArc c = true → ∀ u v, u ∈ innerDomain (D.isArc c) → v ∈ innerDomain (D.isArc c) →
      u < p → q < v → D.curve c u ≠ D.curve c v))
  (htwo : ∀ c l, c ≠ l → ∀ p ∈ innerDomain (D.isArc c), ∀ q ∈ innerDomain (D.isArc l),
    D.curve c p = φ 0 → D.curve l q = φ 0 → D.isArc l = false →
    ∀ L, L = segmentValue x₀ (D.curve l) q (q + 1) ∨
      L = (segmentValue x₀ (D.curve l) q (q + 1))⁻¹ →
    (D.isArc c = false → segmentValue x₀ (D.curve c) p (p + 1) ≠ L) ∧
    ∀ u v, u ∈ innerDomain (D.isArc c) → v ∈ innerDomain (D.isArc c) → u < p → p < v →
      v < u + 1 → D.curve c u = D.curve c v →
      segmentValue x₀ (D.curve c) u p * L * segmentValue x₀ (D.curve c) p v ≠ 1)

omit hns hst hlen hin hcl hy hmemD in
/-- Once around a loop in either sense. -/
lemma segmentValue_period (m : Fin 2) (hA : D.isArc (k m) = false) {z : ℤ} {σ : Bool}
    (hz : (z : ℝ) = signOf σ) :
    segmentValue x₀ (D.curve (k m)) (a m) (a m + z) =
      bif σ then segmentValue x₀ (D.curve (k m)) (a m) (a m + 1)
      else (segmentValue x₀ (D.curve (k m)) (a m) (a m + 1))⁻¹ := by
  have hu : ∀ r : ℝ, r ∈ innerDomain (D.isArc (k m)) := fun r => by rw [hA]; trivial
  cases σ <;> rw [hz] <;> simp only [signOf, Bool.cond_true, Bool.cond_false]
  have h := segmentValue_add_int (runsIn_axis hF hj m) (z := 1) (fun h => by simp [hA] at h)
    (hu (a m + -1)) (hu (a m))
  push_cast at h
  rw [show a m + -1 + 1 = a m by ring] at h
  rw [segmentValue_swap_inner (runsIn_axis hF hj m) (hu (a m + -1)) (hu (a m)), h]

include hself htwo

omit hns in
/-- A null segment of the modified diagram does not pass the crossing twice. -/
lemma not_null_of_two_passages (hnull : segmentValue x₀ (E.curve i) s t = 1)
    {lo hi lo' hi' : ℝ} {e f e' f' : Fin 4} (hp : IsPassage φ E i lo hi e f)
    (hp' : IsPassage φ E i lo' hi' e' f') (hlo : s ≤ lo) (hmid : hi ≤ lo') (hhi : hi' ≤ t)
    (hstart : t = s + 1 → lo = s) (hee : e ≠ e') (hef : e ≠ f') (hfe : f ≠ e') (hff : f ≠ f')
    (hfree : ∀ r ∈ Icc s t, r ∉ Ioo lo hi → r ∉ Ioo lo' hi' → E.curve i r ∉ smallWindow φ) :
    False := by
  obtain ⟨hk, hsign, z, hz, hpos, hlt₁, hsame, hE⟩ :=
    exists_middle hF hj hst hin hmemD hnull hp hp' hlo hmid hhi hfe hfree
  have hφ := hF.isPlanarWindow 0 (mem_univ _)
  have hh := (FrameCut.coreWidth_lt hF).1
  have hlt := hp.lt
  have hlt' := hp'.lt
  have hl₀ : lo ∈ Icc s t := ⟨hlo, by linarith⟩
  have hh₁ : hi' ∈ Icc s t := ⟨by linarith, hhi⟩
  have hs₀ : s ∈ Icc s t := left_mem_Icc.2 hst.le
  have ht₀ : t ∈ Icc s t := right_mem_Icc.2 hst.le
  have hrunE := runsIn_of_eq_exitPoint hF hj (hin hl₀) hp.start_eq
  -- the exits of the second half of the equation
  have hax : (axisIndex e' = axisIndex f → axisIndex f' = axisIndex e) ∧
      (axisIndex e' ≠ axisIndex f →
        axisIndex e = axisIndex e' ∧ axisIndex f' = axisIndex f) := by
    have h1 := hp.axis_ne
    have h2 := hp'.axis_ne
    constructor <;> intro h <;> omega
  rcases hlen.eq_or_lt with hfull | hlt₀
  · -- the rest of the loop joins the last exit to the first
    obtain rfl := hstart hfull
    have hne : hi' ≠ t := fun h => hef (exitPoint_inj hφ.2.1 (by
      rw [← hp.start_eq, hcl, ← h, hp'.stop_eq]))
    have hsub : uIcc hi' t ⊆ Icc lo t := uIcc_subset_Icc hh₁ ht₀
    have hfr : ∀ r ∈ uIcc hi' t, E.curve i r ∉ smallWindow φ := fun r hr => by
      rw [uIcc_of_le hhi] at hr
      exact hfree r ⟨by linarith [hr.1], hr.2⟩ (fun h => by linarith [hr.1, h.2])
        (fun h => by linarith [hr.1, h.2])
    obtain ⟨hk', hsign', hb⟩ := exists_lift_between_exits hF hne (hsub.trans hin)
      (fun r hr => hmemD r (hsub hr) (hfr r hr)) hfr hp'.stop_eq (hcl.symm.trans hp.start_eq)
    obtain ⟨z', hz', hval', hpos', -, hlt₁', hsame'⟩ := hb x₀ (hrunE.mono (hsub.trans hin))
    rw [show segmentValue x₀ (E.curve i) lo lo = 1 from mul_right_cancel
      ((segmentValue_mul_inner hrunE (hin hs₀) (hin hs₀) (hin ht₀)).trans (one_mul _).symm),
      one_mul, hval'] at hE
    have hrun' := runsIn_axis hF hj (axisIndex f')
    have ha' := curve_centre hF (axisIndex f')
    have ha := curve_centre hF (axisIndex e)
    have hq : a (axisIndex e) + signOf (axisSign e) * coreWidth ρ ∈
        innerDomain (D.isArc (k (axisIndex f'))) := hk' ▸ exitParam_mem hF e
    rw [hk'] at ha hE
    have hsh : ∀ {p : ℝ}, p ∈ innerDomain (D.isArc (k (axisIndex f'))) →
        p + z' ∈ innerDomain (D.isArc (k (axisIndex f'))) := fun {p} h => by
      cases hA : D.isArc (k (axisIndex f'))
      · trivial
      · rw [hz' hA, Int.cast_zero, add_zero]; exact hA ▸ h
    -- the two segments between centres have inverse values
    have hGH : segmentValue x₀ (D.curve (k (axisIndex f))) (a (axisIndex f))
          (a (axisIndex e') + z) *
        segmentValue x₀ (D.curve (k (axisIndex f'))) (a (axisIndex f'))
          (a (axisIndex e) + z') = 1 := by
      rw [← segmentValue_mul_inner hrun' ha'.1 (hsh hq) (hsh ha.1),
        segmentValue_add_int hrun' hz' hq ha.1,
        ← segmentValue_mul_inner hrun' ha'.1 (exitParam_mem hF f') (hsh hq)]
      simp only [mul_assoc] at hE ⊢
      rw [show a (axisIndex e) + (z' : ℝ) - signOf (axisSign f') * coreWidth ρ =
        a (axisIndex e) + signOf (axisSign e) * coreWidth ρ + z' by
          rw [hsign', signOf_not]; ring] at hE
      have hE' := mul_eq_one_comm.1 hE
      simp only [mul_assoc] at hE'
      exact hE'
    by_cases hm : axisIndex e' = axisIndex f
    · -- two loops with values equal or inverse
      obtain ⟨hA, hzσ, honly⟩ := hsame hm
      have hm' := hax.1 hm
      obtain ⟨hA', hzσ', -⟩ := hsame' hm'.symm
      rw [show a (axisIndex e) = a (axisIndex f') by rw [hm'],
        show a (axisIndex e') = a (axisIndex f) by rw [hm],
        segmentValue_period hF hj _ hA hzσ, segmentValue_period hF hj _ hA' hzσ'] at hGH
      have hne' : k (axisIndex f') ≠ k (axisIndex f) := fun h =>
        hp.axis_ne (hm'.symm.trans (honly _ h))
      have key := fun L hL => (htwo _ _ hne' _ ha'.1 _ (curve_centre hF (axisIndex f)).1 ha'.2
        (curve_centre hF (axisIndex f)).2 hA L hL).1 hA'
      cases h₁ : axisSign f <;> cases h₂ : axisSign f' <;>
        simp only [h₁, h₂, Bool.cond_true, Bool.cond_false] at hGH
      all_goals first
        | exact key _ (.inl rfl) (eq_of_inv_mul_eq_one hGH).symm
        | exact key _ (.inl rfl) (eq_of_mul_inv_eq_one hGH).symm
        | exact key _ (.inr rfl) (eq_inv_of_mul_eq_one_right hGH)
        | exact key _ (.inr rfl) (by rw [← mul_inv_rev, inv_eq_one] at hGH
                                     exact eq_inv_of_mul_eq_one_left hGH)
    · -- one loop with equal or inverse chains
      obtain ⟨hm₁, hm₀⟩ := hax.2 hm
      have hsign₁ : axisSign e = axisSign f := by
        have := axisSign_eq_not hee hm₁
        rw [hsign] at this
        simpa using this.symm
      have hsign₀ : axisSign f' = !axisSign f := by rw [← hsign₁, hsign', Bool.not_not]
      have hlt₂ := hlt₁' (by rw [hm₀, hm₁]; exact hm)
      have hB : a (axisIndex e') ∈ innerDomain (D.isArc (k (axisIndex f))) :=
        hk ▸ (curve_centre hF (axisIndex e')).1
      rw [hm₀, hm₁] at hGH hpos' hlt₂
      rw [hm₀] at hz'
      have hlt₁ := hlt₁ hm
      rw [hsign₀, signOf_not] at hpos' hlt₂
      set c := k (axisIndex f) with hc
      set A := a (axisIndex f)
      set B := a (axisIndex e') + (z : ℝ) with hBdef
      have hA : D.isArc c = false := by
        by_contra hA
        rw [Bool.not_eq_false] at hA
        rw [hz' hA] at hpos'
        rw [hBdef, hz hA] at hpos
        linarith
      have hu : ∀ r : ℝ, r ∈ innerDomain (D.isArc c) := fun r => by rw [hA]; trivial
      have hrun := runsIn_axis hF hj (axisIndex f)
      have hxA : D.curve c A = φ 0 := (curve_centre hF (axisIndex f)).2
      have hxB : D.curve c B = φ 0 := by
        have := (curve_centre hF (axisIndex e')).2
        rw [hk] at this
        rw [hBdef, D.isTransverse.apply_add_int (fun h => by simp [hA] at h)]
        exact this
      have hshift : ∀ p q : ℝ, segmentValue x₀ (D.curve c) (p + 1) (q + 1) =
          segmentValue x₀ (D.curve c) p q := fun p q => by
        simpa using segmentValue_add_int hrun (z := 1) (fun h => absurd (hA.symm.trans h) (by simp))
          (hu p) (hu q)
      have hint : ∀ n : ℤ, 0 < n → (n : ℝ) < 2 → (n : ℝ) = 1 := fun n h₁ h₂ => by
        have : n < 2 := by exact_mod_cast h₂
        exact_mod_cast (show n = 1 by omega)
      cases hσ : axisSign f <;>
        simp only [hσ, signOf, Bool.cond_true, Bool.cond_false] at hpos hlt₁ hpos' hlt₂
      · have he : a (axisIndex e') + (z' : ℝ) = B + 1 := by
          have := hint (z' - z) (by exact_mod_cast (show (0 : ℝ) < ((z' - z : ℤ) : ℝ) by
            push_cast; linarith)) (by push_cast; linarith)
          push_cast at this
          linarith
        rw [he] at hGH
        refine ((hself c B A (hu _) (hu _) ⟨by linarith, by linarith, hxB.trans hxA.symm⟩
          hxB).1 hA).1 ?_
        rw [segmentValue_swap_inner hrun (hu A) (hu B)]
        exact inv_eq_of_mul_eq_one_right hGH
      · have he : a (axisIndex e') + (z' : ℝ) = B - 1 := by
          have := hint (z - z') (by exact_mod_cast (show (0 : ℝ) < ((z - z' : ℤ) : ℝ) by
            push_cast; linarith)) (by push_cast; linarith)
          push_cast at this
          linarith
        rw [he] at hGH
        refine ((hself c A B (hu _) (hu _) ⟨by linarith, by linarith, hxA.trans hxB.symm⟩
          hxA).1 hA).1 ?_
        rw [← hshift A (B - 1), sub_add_cancel,
          segmentValue_swap_inner hrun (hu B) (hu (A + 1))] at hGH
        exact eq_of_mul_inv_eq_one hGH
  · -- the first and the last part reach the double point
    have hys := hy hlt₀
    have hsl : lo ≠ s := fun h => hys (h ▸ hp.start_eq ▸ mem_range_self _)
    have hit : hi' ≠ t := fun h => hys (hcl ▸ h ▸ hp'.stop_eq ▸ mem_range_self _)
    have hsub : uIcc lo s ⊆ Icc s t := uIcc_subset_Icc hl₀ hs₀
    have hsub' : uIcc hi' t ⊆ Icc s t := uIcc_subset_Icc hh₁ ht₀
    have hord : ∀ r ∈ uIcc lo s, ∀ r' ∈ uIcc hi' t, r < r' ∧ r' < r + 1 := fun r hr r' hr' => by
      rw [uIcc_of_ge hlo] at hr
      rw [uIcc_of_le hhi] at hr'
      constructor <;> linarith [hr.1, hr.2, hr'.1, hr'.2]
    have hfr : ∀ r ∈ uIcc lo s, E.curve i r ∉ smallWindow φ := fun r hr => by
      rw [uIcc_of_ge hlo] at hr
      exact hfree r ⟨hr.1, by linarith [hr.2]⟩ (fun h => by linarith [hr.2, h.1])
        (fun h => by linarith [hr.2, h.1])
    have hfr' : ∀ r ∈ uIcc hi' t, E.curve i r ∉ smallWindow φ := fun r hr => by
      rw [uIcc_of_le hhi] at hr
      exact hfree r ⟨by linarith [hr.1], hr.2⟩ (fun h => by linarith [hr.1, h.2])
        (fun h => by linarith [hr.1, h.2])
    obtain ⟨w, hw, hl, hval, hwp, hside⟩ := exists_tail hF hsl (hsub.trans hin)
      (fun r hr => hmemD r (hsub hr) (hfr r hr)) hfr hp.start_eq
    obtain ⟨w', hw', hl', hval', hwp', hside'⟩ := exists_tail hF hit (hsub'.trans hin)
      (fun r hr => hmemD r (hsub' hr) (hfr' r hr)) hfr' hp'.stop_eq
    obtain ⟨hu, hue⟩ := hl s right_mem_uIcc
    obtain ⟨hv, hve⟩ := hl' t right_mem_uIcc
    rw [segmentValue_swap_inner hrunE (hin hl₀) (hin hs₀),
      hval x₀ (hrunE.mono (hsub.trans hin)), hval' x₀ (hrunE.mono (hsub'.trans hin)),
      ← segmentValue_swap_inner (runsIn_axis hF hj _) (exitParam_mem hF e) hu,
      segmentValue_mul_inner (runsIn_axis hF hj _) hu (exitParam_mem hF e) (curve_centre hF _).1,
      mul_assoc, segmentValue_mul_inner (runsIn_axis hF hj _) (curve_centre hF _).1
        (exitParam_mem hF f') hv] at hE
    by_cases hm : axisIndex e' = axisIndex f
    · -- a chain around a loop
      obtain ⟨hA, hzσ, honly⟩ := hsame hm
      have hm' := hax.1 hm
      have hσ' : axisSign f' = !axisSign e := axisSign_eq_not hef hm'.symm
      rw [show a (axisIndex e') = a (axisIndex f) by rw [hm],
        segmentValue_period hF hj _ hA hzσ] at hE
      rw [hm'] at hl' hwp' hside' hv hve hE
      rw [hσ', signOf_not] at hwp' hside'
      set m := axisIndex e
      have hne' : k m ≠ k (axisIndex f) := fun h => hp.axis_ne (honly _ h)
      have ha := curve_centre hF m
      have e1 := hside m 0 rfl (fun _ => rfl)
      have e2 := hside' m 0 rfl (fun _ => rfl)
      have e3 := fun hL : D.isArc (k m) = false =>
        hside m (-1) rfl (fun h => absurd (hL.symm.trans h) (by simp))
      have e4 := fun hL : D.isArc (k m) = false =>
        hside' m (-1) rfl (fun h => absurd (hL.symm.trans h) (by simp))
      have h2 : D.isArc (k m) = false → 2 * coreWidth ρ < 1 := fun hL => by
        simpa using two_mul_coreWidth_lt_abs hF (m := m) rfl (z := 1)
          (fun h => absurd (hL.symm.trans h) (by simp)) (by simp)
      have hrun := runsIn_axis hF hj m
      set G := bif axisSign f then segmentValue x₀ (D.curve (k (axisIndex f))) (a (axisIndex f))
          (a (axisIndex f) + 1)
        else (segmentValue x₀ (D.curve (k (axisIndex f))) (a (axisIndex f))
          (a (axisIndex f) + 1))⁻¹ with hG
      have key : ∀ L, L = G ∨ L = G⁻¹ → ∀ u v, u ∈ innerDomain (D.isArc (k m)) →
          v ∈ innerDomain (D.isArc (k m)) → u < a m → a m < v → v < u + 1 →
          D.curve (k m) u = D.curve (k m) v →
          segmentValue x₀ (D.curve (k m)) u (a m) * L *
            segmentValue x₀ (D.curve (k m)) (a m) v ≠ 1 := fun L hL =>
        (htwo _ _ hne' _ ha.1 _ (curve_centre hF _).1 ha.2 (curve_centre hF _).2 hA L (by
          rw [hG] at hL
          cases h : axisSign f <;> simp only [h, Bool.cond_true, Bool.cond_false, inv_inv] at hL
          exacts [hL.symm, hL])).2
      cases hσ : axisSign e <;>
        simp only [hσ, signOf, Bool.cond_true, Bool.cond_false, Int.cast_zero, Int.cast_neg,
          Int.cast_one, add_zero] at e1 e2 e3 e4 hwp hwp'
      · have hu₀ := e1.2 (by linarith)
        have hv₀ := e2.1 (by linarith)
        refine key G (.inl rfl) _ _ hu hv (by linarith) (by linarith) ?_
          (hue.trans (hcl.trans hve.symm)) (by simpa only [mul_assoc] using hE)
        refine lt_add_one_of_lifts hsl hit (hsub.trans hin) (hsub'.trans hin) hw hw' hl hl'
          (fun r hr y => (forall_ne_add_int (hord s right_mem_uIcc r hr).1
            (hord s right_mem_uIcc r hr).2 y).1) fun hL => ?_
        have := (e3 hL).1 (by linarith [h2 hL])
        linarith
      · have hu₀ := e2.2 (by linarith)
        have hv₀ := e1.1 (by linarith)
        refine key G⁻¹ (.inr rfl) _ _ hv hu (by linarith) (by linarith) ?_
          (hve.trans (hcl.symm.trans hue.symm)) ?_
        · refine lt_add_one_of_lifts hit hsl (hsub'.trans hin) (hsub.trans hin) hw' hw hl' hl
            (fun r hr y => (forall_ne_add_int (hord r hr t right_mem_uIcc).1
              (hord r hr t right_mem_uIcc).2 y).2) fun hL => ?_
          have := (e4 hL).1 (by linarith [h2 hL])
          linarith
        · rw [segmentValue_swap_inner hrun ha.1 hv, segmentValue_swap_inner hrun hu ha.1,
            ← mul_inv_rev, ← mul_inv_rev, inv_eq_one, ← mul_assoc]
          exact hE
    · -- a chain inside one of the two segments of one curve
      obtain ⟨hm₁, hm₀⟩ := hax.2 hm
      have hsign₁ : axisSign e = axisSign f := by
        have := axisSign_eq_not hee hm₁
        rw [hsign] at this
        simpa using this.symm
      have hsign₀ : axisSign f' = !axisSign f := axisSign_eq_not hff hm₀.symm
      rw [hm₁, hsign₁] at hwp hside
      rw [hm₁] at hl hu hue hE
      rw [hm₀, hsign₀, signOf_not] at hwp' hside'
      rw [hm₀] at hl' hv hve hE
      rw [hk] at hl hu hue hE
      have hlt₁ := hlt₁ hm
      set c := k (axisIndex f) with hc
      set A := a (axisIndex f)
      set B := a (axisIndex e') + (z : ℝ) with hBdef
      have hrun := runsIn_axis hF hj (axisIndex f)
      have hB₀ : a (axisIndex e') ∈ innerDomain (D.isArc c) := by
        have := (curve_centre hF (axisIndex e')).1
        rw [hk] at this
        exact this
      have hA₀ : A ∈ innerDomain (D.isArc c) := (curve_centre hF (axisIndex f)).1
      have hxA : D.curve c A = φ 0 := (curve_centre hF (axisIndex f)).2
      have hsh : ∀ {p : ℝ}, p ∈ innerDomain (D.isArc c) → p + z ∈ innerDomain (D.isArc c) :=
        fun {p} h => by
          cases hA : D.isArc c
          · trivial
          · rw [hz hA, Int.cast_zero, add_zero]; exact hA ▸ h
      have hxB : D.curve c B = φ 0 := by
        have := (curve_centre hF (axisIndex e')).2
        rw [hk] at this
        rw [hBdef, D.isTransverse.apply_add_int hz]
        exact this
      rw [← segmentValue_add_int hrun hz hu hB₀] at hE
      -- the lift to the translated segment
      set wz : ℝ → ℝ := fun r => w r + z
      have hlz : ∀ r ∈ uIcc lo s, wz r ∈ innerDomain (D.isArc c) ∧
          D.curve c (wz r) = E.curve i r := fun r hr =>
        ⟨hsh (hl r hr).1, (D.isTransverse.apply_add_int hz _).trans (hl r hr).2⟩
      have hwz : ContinuousOn wz (uIcc lo s) := hw.add continuousOn_const
      have he : D.curve c (w' t) = D.curve c (w s + z) :=
        hve.trans (hcl.symm.trans (hlz s right_mem_uIcc).2.symm)
      have hus := (hlz s right_mem_uIcc).1
      have e1 := hside (axisIndex e') 0 rfl (fun _ => rfl)
      have e2 := hside' (axisIndex f) 0 rfl (fun _ => rfl)
      have hloop : D.isArc c = false → ∀ n : ℤ, D.isArc c = true → n = 0 :=
        fun hL n h => absurd (hL.symm.trans h) (by simp)
      have hz1 : ∀ n : ℤ, D.isArc c = false → D.isArc (k (axisIndex e')) = true → n = 0 :=
        fun n hL h => hloop hL n (hk ▸ h)
      have e3 := fun hL => hside' (axisIndex e') (z - 1) hk (hz1 _ hL)
      have e4 := fun hL => hside (axisIndex f) (-z - 1) hk.symm (hloop hL _)
      have h3 := fun hL => two_mul_coreWidth_lt_abs hF hk (hz1 (z - 1) hL) fun h => hm h.1
      have h4 := fun hL => two_mul_coreWidth_lt_abs hF hk.symm (hloop hL (-z - 1))
        fun h => hm h.1.symm
      have hshift : D.isArc c = false → ∀ p q : ℝ,
          segmentValue x₀ (D.curve c) (p + 1) (q + 1) = segmentValue x₀ (D.curve c) p q :=
        fun hL p q => by
          simpa using segmentValue_add_int hrun (z := 1) (hloop hL 1)
            (show p ∈ innerDomain (D.isArc c) by rw [hL]; trivial)
            (show q ∈ innerDomain (D.isArc c) by rw [hL]; trivial)
      have hper : D.isArc c = false → ∀ p : ℝ, D.curve c (p + 1) = D.curve c p :=
        fun hL p => by simpa using D.isTransverse.apply_add_int (hloop hL 1) p
      cases hσ : axisSign f <;>
        simp only [hσ, signOf, Bool.cond_true, Bool.cond_false, Int.cast_zero, add_zero,
          Int.cast_sub, Int.cast_neg, Int.cast_one] at hpos hlt₁ hwp hwp' e1 e2 e3 e4 h3 h4
      · have hu₀ := e1.2 (by linarith)
        have hv₀ := e2.1 (by linarith)
        cases hA : D.isArc c
        · have hv' : w s + (z : ℝ) ≥ A - 1 + coreWidth ρ := by
            have := h4 hA
            rw [abs_of_neg (by linarith)] at this
            linarith [(e4 hA).1 (by linarith)]
          have hlt₂ : w' t < wz s + 1 := lt_add_one_of_lifts hsl hit (hsub.trans hin)
            (hsub'.trans hin) hwz hw' hlz hl'
            (fun r hr y => (forall_ne_add_int (hord s right_mem_uIcc r hr).1
              (hord s right_mem_uIcc r hr).2 y).1) fun _ => by simp only [wz]; linarith
          simp only [wz] at hlt₂
          refine (((hself c B A (hsh hB₀) hA₀ ⟨by linarith, by linarith, hxB.trans hxA.symm⟩
            hxB).1 hA).2 (w' t) (w s + z + 1) (by linarith) hlt₂ (by linarith)
            (by rw [hper hA]; exact he)) ?_
          rw [hshift hA, segmentValue_swap_inner hrun hA₀ (hsh hB₀)]
          refine eq_inv_of_mul_eq_one_right ?_
          rw [← mul_assoc]
          exact mul_eq_one_comm.1 (by rw [← mul_assoc]; exact hE)
        · exact (hself c B A (hsh hB₀) hA₀ ⟨by linarith, by linarith, hxB.trans hxA.symm⟩
            hxB).2 hA _ _ hus hv (by linarith) (by linarith) he.symm
      · have hu₀ := e1.1 (by linarith)
        have hv₀ := e2.2 (by linarith)
        cases hA : D.isArc c
        · have hv' : w' t ≥ B - 1 + coreWidth ρ := by
            have := h3 hA
            rw [abs_of_neg (by linarith)] at this
            linarith [(e3 hA).1 (by linarith)]
          have hlt₂ : wz s < w' t + 1 := lt_add_one_of_lifts hit hsl (hsub'.trans hin)
            (hsub.trans hin) hw' hwz hl' hlz
            (fun r hr y => (forall_ne_add_int (hord r hr t right_mem_uIcc).1
              (hord r hr t right_mem_uIcc).2 y).2) fun _ => by simp only [wz]; linarith
          simp only [wz] at hlt₂
          refine (((hself c A B hA₀ (hsh hB₀) ⟨by linarith, by linarith, hxA.trans hxB.symm⟩
            hxA).1 hA).2 (w s + z) (w' t + 1) (by linarith) hlt₂ (by linarith)
            (by rw [hper hA]; exact he.symm)) ?_
          rw [hshift hA, segmentValue_swap_inner hrun hus (hsh hB₀),
            segmentValue_swap_inner hrun hA₀ hv]
          rw [← mul_inv_rev]
          refine inv_eq_of_mul_eq_one_right ?_
          rw [mul_assoc]
          exact mul_eq_one_comm.1 hE
        · exact (hself c A B hA₀ (hsh hB₀) ⟨by linarith, by linarith, hxA.trans hxB.symm⟩
            hxA).2 hA _ _ hv hus (by linarith) (by linarith) he


omit hself htwo hF hj hcl hy in
/-- A null segment of the modified diagram passes the crossing. -/
lemma exists_mem_smallWindow_of_isNullSegment (hn : IsNullSegment S.freePoints (E.curve i) s t) :
    ∃ r ∈ Icc s t, E.curve i r ∈ smallWindow φ := by
  by_contra hfree
  push Not at hfree
  obtain ⟨x₁, hrun₁, hcl₁, hv⟩ := hn
  rw [uIcc_of_le hst.le] at hrun₁
  obtain ⟨c, w, hw, hmono, hl, hseg⟩ := exists_lift_Icc (D := D) hst hin
    fun r hr => hmemD r hr (hfree r hr)
  have hs₀ : s ∈ Icc s t := left_mem_Icc.2 hst.le
  have ht₀ : t ∈ Icc s t := right_mem_Icc.2 hst.le
  obtain ⟨hu, hue⟩ := hl s hs₀
  obtain ⟨hv₁, hve⟩ := hl t ht₀
  -- a longer lift would pass the place at the start again
  have hlen' : |w t - w s| ≤ 1 := by
    by_contra hgt
    rw [not_le] at hgt
    obtain ⟨z, hz, hzm⟩ : ∃ z : ℤ, z ≠ 0 ∧ w s + z ∈ uIcc (w s) (w t) ∧ w s + z ≠ w t := by
      rcases lt_abs.1 hgt with h | h
      · exact ⟨1, one_ne_zero, Icc_subset_uIcc ⟨by simp, by push_cast; linarith⟩,
          by push_cast; intro e; linarith⟩
      · exact ⟨-1, by omega, Icc_subset_uIcc' ⟨by push_cast; linarith, by simp⟩,
          by push_cast; intro e; linarith⟩
    rw [← uIcc_of_le hst.le] at hw hl
    obtain ⟨r, hr, hrw⟩ := intermediate_value_uIcc hw hzm.1
    have hrs : r ≠ s := fun e => hz (by subst e; exact_mod_cast (by linarith : (z : ℝ) = 0))
    have hrt : r ≠ t := fun e => hzm.2 (e ▸ hrw).symm
    have hr' := hr
    rw [uIcc_of_le hst.le] at hr'
    exact lift_ne_add hst.ne hst.ne (by rwa [uIcc_of_le hst.le]) (by rwa [uIcc_of_le hst.le])
      hw hw hl hl left_mem_uIcc hr (fun y => (forall_ne_add_int (hr'.1.lt_of_ne' hrs)
        (by linarith [hr'.2.lt_of_ne hrt]) y).1) z hrw
  have hrun : RunsIn x₁ (D.curve c) (innerDomain (D.isArc c)) := by
    refine D.runsIn_curve (isPreconnected_innerDomain _) subset_rfl hu ?_
    obtain ⟨h1, h2⟩ := hrun₁.2 s hs₀
    convert h2 using 2
  have hnull : IsNullSegment S.freePoints (D.curve c) (w s) (w t) :=
    ⟨x₁, hrun.mono ((isPreconnected_innerDomain _).ordConnected.uIcc_subset hu hv₁),
      hue.trans (hcl₁.trans hve.symm), (hseg x₁ hrun₁ s hs₀ t ht₀).symm.trans hv⟩
  rw [abs_le] at hlen'
  rcases hmono with hm | hm
  · exact hns c _ _ (hm hs₀ ht₀ hst) (by linarith) hu hv₁ hnull
  · exact hns c _ _ (hm hs₀ ht₀ hst) (by linarith) hv₁ hu hnull.swap

omit hst hlen hin hcl hy hmemD in
/-- A modification by a simple shape that turns at the crossing has no null segment. -/
theorem HasNoNullSegment.of_hasShape (hB : ¬D.HasSingularBigon) {P : PairShape}
    (hP : P.IsSimple) (hPax : ∀ m, axisIndex (P.start m) ≠ axisIndex (P.stop m))
    (hE : HasShape φ P E) (hdiff : E.image \ φ '' modelSquare = D.image \ φ '' modelSquare)
    (hout : ∀ y ∈ E.crossingPoints, y ∉ range φ) : E.HasNoNullSegment := by
  intro i s t hst hlen hs ht hn
  have hφ := hF.isPlanarWindow 0 (mem_univ _)
  have hD : HasShape φ crossingPairShape D :=
    (hF.isCrossingWindow (fun _ => D.isTransverse) (mem_univ (0 : ℝ))).2
  have hmemD : ∀ {i : Fin E.numCurves} {r : ℝ}, r ∈ innerDomain (E.isArc i) →
      E.curve i r ∉ smallWindow φ → E.curve i r ∈ D.image := fun {i r} hr h =>
    mem_image_of_notMem (Φ := fun _ : Unit => φ) (T := fun _ => P)
      (T' := fun _ => crossingPairShape) (fun _ => hE) (fun _ => hD)
      (by rw [iUnion_const]; exact hdiff) (E.apply_mem_image i (innerDomain_subset _ hr))
      fun _ => h
  have hy : ∀ {s t : ℝ}, s < t → t < s + 1 → s ∈ innerDomain (E.isArc i) →
      t ∈ innerDomain (E.isArc i) → E.curve i s = E.curve i t → E.curve i s ∉ range φ := by
    intro s t hst hlt hs ht he
    refine hout _ ⟨i, i, s, hs, t, ht, rfl, he.symm, ?_⟩
    rintro ⟨-, y, hy⟩
    exact (forall_ne_add_int hst hlt y).1 hy
  choose j v hv hmono hvl using exists_lift_piece hφ hE
  set lo : Fin 2 → ℤ → ℝ := fun m z => min (v m 0) (v m 1) + z with hlo_def
  set hi : Fin 2 → ℤ → ℝ := fun m z => max (v m 0) (v m 1) + z with hhi_def
  have hlh : ∀ m (z : ℤ), lo m z < hi m z := fun m z => by
    have : v m 0 ≠ v m 1 := by
      rcases hmono m with h | h
      · exact (h (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one).ne
      · exact (h (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one).ne'
    simp only [lo, hi]
    linarith [min_lt_max.2 this]
  -- each point in the small square is inside a passage
  have hpass : ∀ r ∈ innerDomain (E.isArc i), E.curve i r ∈ smallWindow φ →
      ∃ m b, ∃ z : ℤ, r ∈ Ioo (lo m z) (hi m z) ∧ lo m z ∈ innerDomain (E.isArc i) ∧
        IsPassage φ E i (lo m z) (hi m z) (P.endAxis (m, b)) (P.endAxis (m, !b)) ∧
        ∀ q ∈ Ioo (lo m z) (hi m z), ∃ u ∈ Ioo (0 : ℝ) 1,
          E.curve i q = piecePath φ P m u := by
    intro r hr hrs
    obtain ⟨m, rfl, u, hu, z, hz, rfl⟩ := exists_eq_lift hφ hE hv hvl hr hrs
    have hend : ∀ b, piecePath φ P m (endParam b) = exitPoint φ (P.endAxis (m, b)) := fun b => by
      show φ _ = φ _
      congr 1
      cases b
      · show P.piece m (pieceParam 0) = _
        rw [P.piece_start m _ (by norm_num [pieceParam])]
        norm_num [pieceParam, PairShape.endAxis]
      · show P.piece m (pieceParam 1) = _
        rw [P.piece_stop m _ (by norm_num [pieceParam])]
        norm_num [pieceParam, PairShape.endAxis]
    have hval : ∀ u ∈ Icc (0 : ℝ) 1, E.curve (j m) (v m u + z) = piecePath φ P m u :=
      fun u hu => by rw [E.isTransverse.apply_add_int hz]; exact (hvl m u hu).2
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hsurj : ∀ q ∈ Icc (lo m z) (hi m z), ∃ u ∈ Icc (0 : ℝ) 1, v m u + z = q := fun q hq => by
      obtain ⟨u, hu, hue⟩ := intermediate_value_uIcc
        (show ContinuousOn (v m) (uIcc 0 1) by rw [uIcc_of_le zero_le_one]; exact hv m)
        (show q - z ∈ uIcc (v m 0) (v m 1) from
          ⟨by simp only [lo] at hq; linarith [hq.1], by simp only [hi] at hq; linarith [hq.2]⟩)
      rw [uIcc_of_le zero_le_one] at hu
      exact ⟨u, hu, by linarith⟩
    have hrange : MapsTo (E.curve (j m)) (Icc (lo m z) (hi m z)) (range φ) := fun q hq => by
      obtain ⟨u, hu, rfl⟩ := hsurj q hq
      exact hval u hu ▸ mem_range_self _
    have hinner : ∀ u ∈ Icc (0 : ℝ) 1, v m u + z ∈ innerDomain (E.isArc (j m)) := fun u hu => by
      cases hA : E.isArc (j m)
      · trivial
      · rw [hz hA, Int.cast_zero, add_zero]; exact hA ▸ (hvl m u hu).1
    have hinterior : ∀ q ∈ Ioo (lo m z) (hi m z), ∃ u ∈ Ioo (0 : ℝ) 1,
        E.curve (j m) q = piecePath φ P m u := fun q hq => by
      obtain ⟨u, hu, rfl⟩ := hsurj q (Ioo_subset_Icc_self hq)
      refine ⟨u, ⟨hu.1.lt_of_ne' ?_, hu.2.lt_of_ne ?_⟩, hval u hu⟩ <;> rintro rfl <;>
        rcases le_total (v m 0) (v m 1) with h | h <;> simp only [lo, hi] at hq <;>
        simp [h] at hq
    refine ⟨m, decide (v m 1 < v m 0), z, ?_, ?_, ⟨hlh m z, ?_, ?_, ?_, hrange⟩, hinterior⟩
    · have hu' := Ioo_subset_Icc_self hu
      simp only [lo, hi]
      rcases hmono m with h | h
      · constructor
        · linarith [h h0 hu' hu.1, min_le_left (v m 0) (v m 1)]
        · linarith [h hu' h1 hu.2, le_max_right (v m 0) (v m 1)]
      · constructor
        · linarith [h hu' h1 hu.2, min_le_right (v m 0) (v m 1)]
        · linarith [h h0 hu' hu.1, le_max_left (v m 0) (v m 1)]
    · rcases min_choice (v m 0) (v m 1) with h | h <;> simp only [lo, h]
      exacts [hinner 0 h0, hinner 1 h1]
    · rw [← hend]
      by_cases h : v m 1 < v m 0 <;> simp only [lo, h, decide_true, decide_false]
      · rw [min_eq_right h.le]; exact hval 1 h1
      · rw [min_eq_left (not_lt.1 h)]; exact hval 0 h0
    · rw [← hend]
      by_cases h : v m 1 < v m 0 <;> simp only [hi, h, decide_true, decide_false, Bool.not_true,
        Bool.not_false]
      · rw [max_eq_left h.le]; exact hval 0 h0
      · rw [max_eq_right (not_lt.1 h)]; exact hval 1 h1
    · cases decide (v m 1 < v m 0)
      · exact hPax m
      · exact (hPax m).symm
  -- the ends can be taken outside the small square
  obtain ⟨r, hr, hrs⟩ := exists_mem_smallWindow_of_isNullSegment (φ := φ) hns hst hlen
    ((isPreconnected_innerDomain _).ordConnected.out hs ht)
    (fun r hr => hmemD ((isPreconnected_innerDomain _).ordConnected.out hs ht hr)) hn
  obtain ⟨m, b, z, hrI, hloin, hp, hint⟩ :=
    hpass r ((isPreconnected_innerDomain _).ordConnected.out hs ht hr) hrs
  have hrunE := runsIn_of_eq_exitPoint hF hj hloin hp.start_eq
  have hnull := hn.segmentValue_eq_one
    (hrunE.mono ((isPreconnected_innerDomain _).ordConnected.uIcc_subset hs ht))
  have hsmall : ∀ q ∈ Ioo (lo m z) (hi m z), E.curve i q ∈ smallWindow φ := fun q hq => by
    obtain ⟨u, hu, e⟩ := hint q hq
    exact e ▸ piecePath_mem_smallWindow φ P m hu
  obtain ⟨s, t, hst, hlen, hin, hcl, hnull, hs', ht', hstart, hrst⟩ : ∃ s t, s < t ∧ t ≤ s + 1 ∧
      Icc s t ⊆ innerDomain (E.isArc i) ∧ E.curve i s = E.curve i t ∧
      segmentValue x₀ (E.curve i) s t = 1 ∧ E.curve i s ∉ smallWindow φ ∧
      E.curve i t ∉ smallWindow φ ∧ (t = s + 1 → lo m z = s) ∧ r ∈ Icc s t := by
    rcases hlen.eq_or_lt with hfull | hlt
    · have hA : E.isArc i = false := by
        by_contra hA
        rw [Bool.not_eq_false] at hA
        rw [hA] at hs ht
        linarith [hs.1, ht.2]
      have hu : ∀ q : ℝ, q ∈ innerDomain (E.isArc i) := fun q => by rw [hA]; trivial
      have hper : E.curve i (lo m z + 1) = E.curve i (lo m z) := by
        simpa using E.isTransverse.apply_add_int (i := i) (z := 1) (fun h => by simp [hA] at h)
          (lo m z)
      have hsmall' : E.curve i (lo m z) ∉ smallWindow φ :=
        hp.start_eq ▸ exitPoint_notMem_smallWindow hφ.2.1 _
      refine ⟨lo m z, lo m z + 1, by linarith, le_rfl, fun q _ => hu q, hper.symm, ?_, hsmall',
        hper ▸ hsmall', fun _ => rfl, hrI.1.le, ?_⟩
      · have h := segmentValue_add_int hrunE (z := 1) (fun h => by simp [hA] at h) (hu s)
          (hu (lo m z))
        push_cast at h
        rw [← segmentValue_mul_inner hrunE (hu _) (hu t) (hu _),
          ← segmentValue_mul_inner hrunE (hu _) (hu s) (hu t), hnull, mul_one, hfull, h,
          segmentValue_mul_inner hrunE (hu _) (hu _) (hu _)]
        exact mul_right_cancel (b := segmentValue x₀ (E.curve i) (lo m z) s)
          ((segmentValue_mul_inner hrunE (hu _) (hu _) (hu s)).trans (one_mul _).symm)
      · by_contra hgt
        exact hper ▸ hsmall' <| hsmall (lo m z + 1) ⟨by linarith, by linarith [hrI.2]⟩
    · have h := hy hst hlt hs ht hn.apply_eq
      exact ⟨s, t, hst, hlen, (isPreconnected_innerDomain _).ordConnected.out hs ht, hn.apply_eq,
        hnull, fun h' => h (image_subset_range _ _ h'), fun h' => h (hn.apply_eq ▸
          image_subset_range _ _ h'), fun e => absurd e hlt.ne, hr⟩
  have hyE : t < s + 1 → E.curve i s ∉ range φ := fun hlt =>
    hy hst hlt (hin (left_mem_Icc.2 hst.le)) (hin (right_mem_Icc.2 hst.le)) hcl
  have hmem : ∀ q ∈ Icc s t, E.curve i q ∉ smallWindow φ → E.curve i q ∈ D.image :=
    fun q hq => hmemD (hin hq)
  -- passages are in the segment, and different ones are apart
  have hinside : ∀ {m : Fin 2} {z : ℤ} {q : ℝ}, q ∈ Icc s t → q ∈ Ioo (lo m z) (hi m z) →
      (∀ q' ∈ Ioo (lo m z) (hi m z), ∃ u ∈ Ioo (0 : ℝ) 1,
        E.curve i q' = piecePath φ P m u) → s ≤ lo m z ∧ hi m z ≤ t := by
    intro m z q hq hqI hint
    constructor <;> by_contra h <;> rw [not_le] at h
    · obtain ⟨u, hu, e⟩ := hint s ⟨h, lt_of_le_of_lt hq.1 hqI.2⟩
      exact hs' (e ▸ piecePath_mem_smallWindow φ P m hu)
    · obtain ⟨u, hu, e⟩ := hint t ⟨lt_of_lt_of_le hqI.1 hq.2, h⟩
      exact ht' (e ▸ piecePath_mem_smallWindow φ P m hu)
  have huniq : ∀ {m : Fin 2} {z z' : ℤ}, s ≤ lo m z → hi m z ≤ t → s ≤ lo m z' →
      hi m z' ≤ t → z = z' := fun {m z z'} a₁ a₂ b₁ b₂ =>
    eq_of_translate (p := min (v m 0) (v m 1)) (q := max (v m 0) (v m 1))
      (fun e => (hlh m 0).ne (by simp [lo, hi, e])) hlen (uIcc_subset_Icc
        ⟨a₁, (hlh m z).le.trans a₂⟩ ⟨a₁.trans (hlh m z).le, a₂⟩) (uIcc_subset_Icc
        ⟨b₁, (hlh m z').le.trans b₂⟩ ⟨b₁.trans (hlh m z').le, b₂⟩)
  obtain ⟨hlo₀, hhi₀⟩ := hinside hrst hrI hint
  by_cases hsecond : ∀ q ∈ Icc s t, q ∉ Ioo (lo m z) (hi m z) → E.curve i q ∉ smallWindow φ
  · exact not_null_of_one_passage hF hj hns hst hlen hin hcl hyE hmem hB hnull hp hlo₀ hhi₀
      hstart hsecond
  push Not at hsecond
  obtain ⟨q, hq, hqI, hqs⟩ := hsecond
  obtain ⟨m', b', z', hqI', -, hp', hint'⟩ := hpass q (hin hq) hqs
  obtain ⟨hlo₁, hhi₁⟩ := hinside hq hqI' hint'
  have hne : m ≠ m' := by
    rintro rfl
    exact hqI (huniq hlo₁ hhi₁ hlo₀ hhi₀ ▸ hqI')
  have hfree : ∀ q ∈ Icc s t, q ∉ Ioo (lo m z) (hi m z) → q ∉ Ioo (lo m' z') (hi m' z') →
      E.curve i q ∉ smallWindow φ := fun q hq hq₀ hq₁ hqs => by
    obtain ⟨m'', b'', z'', hqI'', -, -, hint''⟩ := hpass q (hin hq) hqs
    obtain ⟨h₀, h₁⟩ := hinside hq hqI'' hint''
    rcases (show m'' = m ∨ m'' = m' by omega) with rfl | rfl
    · exact hq₀ (huniq h₀ h₁ hlo₀ hhi₀ ▸ hqI'')
    · exact hq₁ (huniq h₀ h₁ hlo₁ hhi₁ ▸ hqI'')
  have hapart : hi m z ≤ lo m' z' ∨ hi m' z' ≤ lo m z := by
    by_contra h
    push Not at h
    obtain ⟨x, hx₁, hx₂⟩ := exists_between (max_lt (lt_min (hlh m z) h.2)
      (lt_min h.1 (hlh m' z')))
    rw [max_lt_iff] at hx₁
    rw [lt_min_iff] at hx₂
    obtain ⟨u, hu, e⟩ := hint x ⟨hx₁.1, hx₂.1⟩
    obtain ⟨u', hu', e'⟩ := hint' x ⟨hx₁.2, hx₂.2⟩
    exact hne (hP m m' _ _ (pieceParam_mem (Ioo_subset_Icc_self hu))
      (pieceParam_mem (Ioo_subset_Icc_self hu')) (hφ.2.1 (e.symm.trans e'))).1
  have hends : ∀ c c', P.endAxis (m, c) ≠ P.endAxis (m', c') := fun c c' h =>
    hne (Prod.ext_iff.1 (P.bijective_endAxis.1 h)).1
  rcases hapart with h | h
  · exact not_null_of_two_passages hF hj hst hlen hin hcl hyE hmem hself htwo hnull hp hp' hlo₀
      h hhi₁ hstart (hends _ _) (hends _ _) (hends _ _) (hends _ _) hfree
  · refine not_null_of_two_passages hF hj hst hlen hin hcl hyE hmem hself htwo hnull hp' hp hlo₁
      h hhi₀ (fun e => absurd (hstart e) ?_) (hends _ _).symm (hends _ _).symm (hends _ _).symm
      (hends _ _).symm fun q hq a b => hfree q hq b a
    linarith [hlh m' z']

omit hst hlen hin hcl hy hmemD in
/-- **The resolutions at a good crossing**: if at a crossing of a diagram without null segments
and singular bigons none of the equations holds that two runs through the crossing would give,
then its resolutions have no null segment. -/
theorem HasNoNullSegment.resolution (hB : ¬D.HasSingularBigon) {DA DB : CurveDiagram S}
    (h : IsResolution φ D DA DB) : DA.HasNoNullSegment ∧ DB.HasNoNullSegment := by
  have hcr := hF.crossingPoints_inter_range (fun _ => D.isTransverse) (mem_univ (0 : ℝ))
  have hout : ∀ y ∈ D.crossingPoints \ {φ 0}, y ∉ range φ := fun y hy hr =>
    hy.2 (hcr.le ⟨hy.1, hr⟩)
  obtain ⟨eA, eB⟩ := h.crossingPoints_eq
  exact ⟨HasNoNullSegment.of_hasShape hF hj hns hself htwo hB (P := smoothingPairShapeA)
      (isSimple_smoothingPairShape _) (fun m => by fin_cases m <;> decide)
      (by unfold HasShape; rw [shape_smoothingPairShapeA]; exact h.2.2.1) h.2.2.2.2.1
      (eA ▸ hout),
    HasNoNullSegment.of_hasShape hF hj hns hself htwo hB (P := smoothingPairShapeB)
      (isSimple_smoothingPairShape _) (fun m => by fin_cases m <;> decide)
      (by unfold HasShape; rw [shape_smoothingPairShapeB]; exact h.2.2.2.1) h.2.2.2.2.2
      (eB ▸ hout)⟩

end CurveDiagram

end Canon.MarkedSurface

end
