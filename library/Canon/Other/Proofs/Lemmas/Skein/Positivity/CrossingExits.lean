import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SmoothingAnchors
import Canon.Other.Proofs.Lemmas.Skein.Positivity.DeformationValues
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Trails

/-!
# Curves that leave the window of a crossing

At a crossing frame of a diagram the two strands cover the open intervals of half length
`coreWidth ρ` about their centres by the small square of the window. An interval of a second
diagram outside the small square that starts at an exit of an axis lifts to an interval of the
diagram that starts there outwards and passes no centre, so one between two exits runs between
neighbouring centres.

## Main results

* `Canon.MarkedSurface.CurveDiagram.exists_lift_from_exit`;
* `Canon.MarkedSurface.CurveDiagram.exists_lift_between_exits`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The exit of an axis from the small square of a window. -/
def exitPoint (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) (e : Fin 4) : S.carrier :=
  φ ((19 / 20 : ℝ) • axisDirection e)

lemma exitPoint_notMem_smallWindow {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}
    (hφ : Function.Injective φ) (e : Fin 4) : exitPoint φ e ∉ smallWindow φ := by
  rintro ⟨z, hz, he⟩
  obtain ⟨i, hi⟩ := exists_abs_axisDirection_eq_one e
  have h := hz i
  rw [hφ he, PiLp.smul_apply, smul_eq_mul, abs_mul, hi] at h
  norm_num at h

/-- Curves that run in one window from one point to a second and from there to a third have the
product of their values as the value of a curve that runs there from the first to the third. -/
theorem IsPlanarWindow.segmentValue_mul_segmentValue {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}
    (hφ : IsPlanarWindow S φ) {x₀ : S.freePoints} {f g q : ℝ → S.carrier} {a b c d l u : ℝ}
    (hf : RunsIn x₀ f (uIcc a b)) (hg : RunsIn x₀ g (uIcc c d)) (hq : RunsIn x₀ q (uIcc l u))
    (hfr : MapsTo f (uIcc a b) (range φ)) (hgr : MapsTo g (uIcc c d) (range φ))
    (hqr : MapsTo q (uIcc l u) (range φ)) (ha : f a = q l) (hb : f b = g c) (hd : g d = q u) :
    segmentValue x₀ f a b * segmentValue x₀ g c d = segmentValue x₀ q l u := by
  obtain ⟨α, hy, hz, hα⟩ := hφ.exists_plane_path hf hfr
  obtain ⟨β, hy', hz', hβ⟩ := hφ.exists_plane_path hg hgr
  obtain ⟨γ, hy'', hz'', hγ⟩ := hφ.exists_plane_path hq hqr
  have ea : Function.invFun φ (f a) = Function.invFun φ (q l) := by rw [ha]
  have eb : Function.invFun φ (f b) = Function.invFun φ (g c) := by rw [hb]
  have ed : Function.invFun φ (g d) = Function.invFun φ (q u) := by rw [hd]
  let α' : Path (Function.invFun φ (g c)) (Function.invFun φ (q l)) := α.cast eb.symm ea.symm
  let β' : Path (Function.invFun φ (q u)) (Function.invFun φ (g c)) := β.cast ed.symm rfl
  let ψ := hφ.toFreePoints
  rw [hα, hβ, hγ, throughLoop_congr (p := α.map ψ.continuous) (hy' := hz') (hz' := hz'')
      (q := α'.map ψ.continuous) fun _ => rfl,
    throughLoop_congr (p := β.map ψ.continuous) (hy' := hy'') (hz' := hz')
      (q := β'.map ψ.continuous) fun _ => rfl,
    throughLoop_mul, ← Path.map_trans]
  exact throughLoop_homotopic _ _ ((SimplyConnectedSpace.paths_homotopic (β'.trans α') γ).map ψ)

namespace CurveDiagram

variable {D E : CurveDiagram S}

/-- A translation by periods keeps the values of a curve. -/
lemma segmentValue_add_int {x₀ : S.freePoints} {i : Fin D.numCurves}
    (hrun : RunsIn x₀ (D.curve i) (innerDomain (D.isArc i))) {z : ℤ}
    (hz : D.isArc i = true → z = 0) {p q : ℝ} (hp : p ∈ innerDomain (D.isArc i))
    (hq : q ∈ innerDomain (D.isArc i)) :
    segmentValue x₀ (D.curve i) (p + z) (q + z) = segmentValue x₀ (D.curve i) p q := by
  have hsub : uIcc p q ⊆ innerDomain (D.isArc i) :=
    (isPreconnected_innerDomain _).ordConnected.uIcc_subset hp hq
  have hsub' : Icc (min (p + z) (q + z)) (max (p + z) (q + z)) ⊆ innerDomain (D.isArc i) := by
    intro r hr
    cases hA : D.isArc i
    · trivial
    · rw [hz hA, Int.cast_zero, add_zero, add_zero] at hr
      exact hA ▸ hsub hr
  rw [← segmentValue_comp (φ := fun r => r + z) (min_le_max (a := p + z) (b := q + z))
    (hrun.mono hsub') (continuous_add_const (z : ℝ)).continuousOn fun r hr =>
    ⟨by rw [min_add_add_right]; linarith [hr.1], by rw [max_add_add_right]; linarith [hr.2]⟩]
  exact segmentValue_congr (hrun.mono hsub) fun r _ => (D.isTransverse.apply_add_int hz r).symm

/-- Lifts of intervals of a diagram to one place come from one place. -/
lemma exists_int_of_lift_eq {i i' : Fin E.numCurves} {k : Fin D.numCurves} {p q p' q' : ℝ}
    {w w' : ℝ → ℝ} (hpq : p ≠ q) (hpq' : p' ≠ q') (hin : uIcc p q ⊆ innerDomain (E.isArc i))
    (hin' : uIcc p' q' ⊆ innerDomain (E.isArc i')) (hw : ContinuousOn w (uIcc p q))
    (hw' : ContinuousOn w' (uIcc p' q'))
    (hl : ∀ r ∈ uIcc p q, w r ∈ innerDomain (D.isArc k) ∧ D.curve k (w r) = E.curve i r)
    (hl' : ∀ r ∈ uIcc p' q', w' r ∈ innerDomain (D.isArc k) ∧ D.curve k (w' r) = E.curve i' r)
    {r r' : ℝ} (hr : r ∈ uIcc p q) (hr' : r' ∈ uIcc p' q') {z : ℤ}
    (hz : D.isArc k = true → z = 0) (e : w' r' = w r + z) :
    i = i' ∧ ∃ y : ℤ, (E.isArc i = true → y = 0) ∧ r' = r + y := by
  obtain ⟨ρ, hρ, hv⟩ := exists_smul_velocity_lift (min_lt_max.2 hpq) hin hw hl hr
  obtain ⟨σ, hσ, hv'⟩ := exists_smul_velocity_lift (min_lt_max.2 hpq') hin' hw' hl' hr'
  have hA := velocity_eq_of_shift (D := D) (hl r hr).1 (e ▸ (hl' r' hr').1) ⟨z, rfl⟩
  rw [e, hA] at hv'
  refine E.samePlace_of_velocity (hin hr) (hin' hr') ?_ (r := ρ * σ⁻¹) (by
    rw [hv, hv', smul_smul, mul_assoc, inv_mul_cancel₀ hσ, mul_one])
  rw [← (hl r hr).2, ← (hl' r' hr').2, e, D.isTransverse.apply_add_int hz]

variable {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} {k : Fin 2 → Fin D.numCurves}
  {a : Fin 2 → ℝ} {ρ : ℝ}
  (hF : IsCrossingFrame D.isArc (fun i _ => D.curve i) univ (fun _ => φ) k (fun m _ => a m) ρ)

include hF

/-- The core of an axis is thinner than half the distance of the centres. -/
lemma two_mul_coreWidth_lt : 2 * coreWidth ρ < Real.pi * ρ := by
  rw [coreWidth, mul_comm Real.pi ρ, mul_left_comm, mul_lt_mul_iff_right₀ hF.radius_pos]
  linarith [Real.arctan_lt_pi_div_two (19 / 20 : ℝ)]

/-- Different centres stay apart by more than twice the core, also after translations. -/
lemma two_mul_coreWidth_lt_abs {m m' : Fin 2} (hk : k m = k m') {z : ℤ}
    (hz : D.isArc (k m) = true → z = 0) (hne : ¬(m = m' ∧ z = 0)) :
    2 * coreWidth ρ < |a m + z - a m'| :=
  (two_mul_coreWidth_lt hF).trans_le
    (hF.pi_mul_le (fun _ => D.isTransverse) (mem_univ (0 : ℝ)) hk hz hne)

/-- The strands of a frame run in the window on the closed cores, and through the small square
on the open ones. -/
lemma core_mem (m : Fin 2) {d : ℝ} (hd : |d| ≤ coreWidth ρ) :
    a m + d ∈ innerDomain (D.isArc (k m)) ∧ D.curve (k m) (a m + d) ∈ range φ ∧
      (|d| < coreWidth ρ → D.curve (k m) (a m + d) ∈ smallWindow φ) := by
  have hρ := hF.radius_pos
  set y := d / ρ with hy
  have hy' : |y| ≤ Real.arctan (19 / 20) := by
    rw [hy, abs_div, abs_of_pos hρ, div_le_iff₀ hρ, mul_comm]; exact hd
  have hlt := Real.arctan_lt_pi_div_two (19 / 20 : ℝ)
  obtain ⟨h1, h2⟩ := abs_le.1 hy'
  have hat : Real.arctan (Real.tan y) = y := Real.arctan_tan (by linarith) (by linarith)
  have heq : D.curve (k m) (a m + d) = φ (axisPoint m (Real.tan y)) := by
    rw [hF.axis_eq 0 (mem_univ _), hat, hy]
    congr 1
    field_simp
  refine ⟨hF.mem_innerDomain 0 (mem_univ _) m _ ?_, ⟨_, heq.symm⟩, fun hs => ?_⟩
  · show |a m + d - a m| < 2 * ρ
    rw [add_sub_cancel_left]
    calc |d| ≤ coreWidth ρ := hd
      _ < 2 * ρ := (FrameCut.coreWidth_lt hF).2
  · refine ⟨_, fun j => ?_, heq.symm⟩
    have hs' : |y| < Real.arctan (19 / 20) := by
      rw [hy, abs_div, abs_of_pos hρ, div_lt_iff₀ hρ, mul_comm]; exact hs
    obtain ⟨h3, h4⟩ := abs_lt.1 hs'
    have hp : |Real.tan y| < 19 / 20 := by
      rw [abs_lt]
      constructor
      · rw [← Real.arctan_strictMono.lt_iff_lt, hat, Real.arctan_neg]; exact h3
      · rw [← Real.arctan_strictMono.lt_iff_lt, hat]; exact h4
    rcases eq_or_ne j m with rfl | hj
    · rwa [axisPoint_apply_self]
    · simp [axisPoint, hj]

/-- At an exit the strand has the parameter at the end of its core. -/
lemma curve_exit (e : Fin 4) :
    D.curve (k (axisIndex e)) (a (axisIndex e) + signOf (axisSign e) * coreWidth ρ) =
      exitPoint φ e := by
  rw [exitPoint, smul_axisDirection, hF.axis_eq 0 (mem_univ _), coreWidth]
  congr 1
  cases axisSign e <;> simp [signOf, Real.arctan_neg]

/-- A parameter with point at an exit is the end of the core there, up to periods. -/
lemma eq_exit {i : Fin D.numCurves} {r : ℝ} (hr : r ∈ paramDomain (D.isArc i)) {e : Fin 4}
    (he : D.curve i r = exitPoint φ e) :
    i = k (axisIndex e) ∧ ∃ z : ℤ, (D.isArc i = true → z = 0) ∧
      r = a (axisIndex e) + z + signOf (axisSign e) * coreWidth ρ := by
  rw [exitPoint, smul_axisDirection] at he
  obtain ⟨m, p, z, rfl, hz, hrz, hv⟩ :=
    FrameCut.eq_axisPoint_of_mem (fun _ => D.isTransverse) hF 0 hr he
  obtain ⟨hp, hm⟩ := axisPoint_eq_iff.1 hv
  have hm' : axisIndex e = m := hm.resolve_right fun h => by
    rcases Bool.eq_false_or_eq_true (axisSign e) with hs | hs <;> norm_num [hs, signOf] at h
  refine ⟨by rw [hm'], -z, fun hA => by simp [hz hA], ?_⟩
  have : ρ * Real.arctan p = signOf (axisSign e) * coreWidth ρ := by
    rw [← hp, coreWidth]
    cases axisSign e <;> simp [signOf, Real.arctan_neg]
  rw [hm', ← this]; push_cast; linarith [show r + (z : ℝ) = a m + ρ * Real.arctan p from hrz]

/-- An interval outside the small square that starts at an exit lifts to an interval of the
strand that starts outwards at the end of its core and stays on one side of every core. -/
theorem exists_lift_from_exit {i : Fin E.numCurves} {p q : ℝ} (hpq : p ≠ q)
    (hin : uIcc p q ⊆ innerDomain (E.isArc i))
    (hmem : ∀ r ∈ uIcc p q, E.curve i r ∈ D.image)
    (hfree : ∀ r ∈ uIcc p q, E.curve i r ∉ smallWindow φ) {e : Fin 4}
    (he : E.curve i p = exitPoint φ e) :
    ∃ w : ℝ → ℝ, ContinuousOn w (uIcc p q) ∧ InjOn w (uIcc p q) ∧
      (∀ r ∈ uIcc p q, w r ∈ innerDomain (D.isArc (k (axisIndex e))) ∧
        D.curve (k (axisIndex e)) (w r) = E.curve i r) ∧
      (∀ x₀ : S.freePoints, RunsIn x₀ (E.curve i) (uIcc p q) → ∀ r ∈ uIcc p q,
        ∀ r' ∈ uIcc p q, segmentValue x₀ (E.curve i) r r' =
          segmentValue x₀ (D.curve (k (axisIndex e))) (w r) (w r')) ∧
      w p = a (axisIndex e) + signOf (axisSign e) * coreWidth ρ ∧
      ∀ m (z : ℤ), k m = k (axisIndex e) → (D.isArc (k m) = true → z = 0) →
        (∀ r ∈ uIcc p q, a m + z + coreWidth ρ ≤ w r) ∨
          ∀ r ∈ uIcc p q, w r ≤ a m + z - coreWidth ρ := by
  obtain ⟨k', w, hw, hmono, hl, hval⟩ :=
    exists_lift_Icc (D := D) (E := E) (min_lt_max.2 hpq) hin hmem
  obtain ⟨hwp, hwe⟩ := hl p left_mem_uIcc
  obtain ⟨rfl, z₀, hz₀, hz₀e⟩ := eq_exit hF (innerDomain_subset _ hwp) (hwe.trans he)
  set kk := k (axisIndex e)
  have hshift : ∀ {t : ℝ}, t ∈ innerDomain (D.isArc kk) →
      t - z₀ ∈ innerDomain (D.isArc kk) ∧ D.curve kk (t - z₀) = D.curve kk t := fun {t} ht => by
    refine ⟨?_, by rw [sub_eq_add_neg, ← Int.cast_neg,
      D.isTransverse.apply_add_int (fun hA => by simp [hz₀ hA])]⟩
    cases hA : D.isArc kk
    · trivial
    · simpa [hz₀ hA, hA] using ht
  set w' := fun r => w r - z₀
  have hwc : ContinuousOn w' (uIcc p q) := hw.sub continuousOn_const
  have hl' : ∀ r ∈ uIcc p q, w' r ∈ innerDomain (D.isArc kk) ∧
      D.curve kk (w' r) = E.curve i r := fun r hr =>
    ⟨(hshift (hl r hr).1).1, (hshift (hl r hr).1).2.trans (hl r hr).2⟩
  refine ⟨w', hwc, fun r hr r' hr' h =>
      (hmono.elim StrictMonoOn.injOn StrictAntiOn.injOn) hr hr'
        (by simpa [w'] using h), hl', fun x₀ hrun r hr r' hr' => ?_, by simp only [w']; linarith,
    fun m z hm hz => ?_⟩
  · have hrunD : RunsIn x₀ (D.curve kk) (innerDomain (D.isArc kk)) := by
      refine D.runsIn_curve (isPreconnected_innerDomain _) subset_rfl (hl' r hr).1 ?_
      obtain ⟨h1, h2⟩ := hrun.2 r hr
      convert h2 using 2
      exact (hl' r hr).2
    rw [hval x₀ hrun r hr r' hr', ← segmentValue_add_int hrunD hz₀ (hl' r hr).1 (hl' r' hr').1]
    simp [w']
  -- the lift avoids the open cores
  have havoid : ∀ r ∈ uIcc p q, coreWidth ρ ≤ |w' r - (a m + z)| := fun r hr => by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨-, -, hs⟩ := core_mem hF m hlt.le
    have hz' : D.isArc (k m) = true → z = 0 := hz
    refine hfree r hr ?_
    rw [← (hl' r hr).2, ← hm, show w' r = a m + (w' r - (a m + z)) + z by ring,
      D.isTransverse.apply_add_int hz']
    exact hs hlt
  have hh := (FrameCut.coreWidth_lt hF).1
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨r₁, hr₁, h₁⟩, r₂, hr₂, h₂⟩ := hcon
  have h1 : w' r₁ ≤ a m + z - coreWidth ρ := by
    rcases le_abs.1 (havoid r₁ hr₁) with h | h <;> linarith
  have h2 : a m + z + coreWidth ρ ≤ w' r₂ := by
    rcases le_abs.1 (havoid r₂ hr₂) with h | h <;> linarith
  obtain ⟨r, hr, hre⟩ := intermediate_value_uIcc (hwc.mono (uIcc_subset_uIcc hr₁ hr₂))
    (show a m + z ∈ uIcc (w' r₁) (w' r₂) from Icc_subset_uIcc ⟨by linarith, by linarith⟩)
  have := havoid r (uIcc_subset_uIcc hr₁ hr₂ hr)
  rw [hre, sub_self, abs_zero] at this
  linarith

/-- An interval outside the small square between two exits lifts to an interval of the strand
between the facing ends of two neighbouring cores. -/
theorem exists_lift_between_exits {i : Fin E.numCurves} {p q : ℝ} (hpq : p ≠ q)
    (hin : uIcc p q ⊆ innerDomain (E.isArc i))
    (hmem : ∀ r ∈ uIcc p q, E.curve i r ∈ D.image)
    (hfree : ∀ r ∈ uIcc p q, E.curve i r ∉ smallWindow φ) {e f : Fin 4}
    (he : E.curve i p = exitPoint φ e) (hf : E.curve i q = exitPoint φ f) :
    k (axisIndex f) = k (axisIndex e) ∧ axisSign f = !axisSign e ∧
      (∀ x₀ : S.freePoints, RunsIn x₀ (E.curve i) (uIcc p q) →
        ∃ z : ℤ, (D.isArc (k (axisIndex e)) = true → z = 0) ∧
          segmentValue x₀ (E.curve i) p q = segmentValue x₀ (D.curve (k (axisIndex e)))
            (a (axisIndex e) + signOf (axisSign e) * coreWidth ρ)
            (a (axisIndex f) + z - signOf (axisSign e) * coreWidth ρ) ∧
          0 < signOf (axisSign e) * (a (axisIndex f) + z - a (axisIndex e)) ∧
          (D.isArc (k (axisIndex e)) = false →
            signOf (axisSign e) * (a (axisIndex f) + z - a (axisIndex e)) ≤ 1) ∧
          (axisIndex f ≠ axisIndex e →
            signOf (axisSign e) * (a (axisIndex f) + z - a (axisIndex e)) < 1) ∧
          (axisIndex f = axisIndex e →
            D.isArc (k (axisIndex e)) = false ∧ (z : ℝ) = signOf (axisSign e) ∧
            ∀ m, k m = k (axisIndex e) → m = axisIndex e)) := by
  obtain ⟨w, hwc, hinj, hl, hval, hwp, hside⟩ := exists_lift_from_exit hF hpq hin hmem hfree he
  obtain ⟨hwq, hwqe⟩ := hl q right_mem_uIcc
  obtain ⟨hk, z, hz, hze⟩ := eq_exit hF (innerDomain_subset _ hwq) (hwqe.trans hf)
  set h := coreWidth ρ
  have hh : 0 < h := (FrameCut.coreWidth_lt hF).1
  set me := axisIndex e
  set mf := axisIndex f
  set d := a mf + z - a me with hd
  have hzk : D.isArc (k mf) = true → z = 0 := hk ▸ hz
  -- both ends are on one side of each of the two cores
  have hs1 := hside me 0 rfl (fun _ => rfl)
  have hs2 := hside mf z hk.symm hzk
  have hp' := left_mem_uIcc (a := p) (b := q)
  have hq' := right_mem_uIcc (a := p) (b := q)
  have hd0 : ¬(mf = me ∧ z = 0) → 2 * h < |d| := fun hne => by
    have := two_mul_coreWidth_lt_abs hF hk.symm hzk hne
    simpa [d] using this
  have hopp : axisSign f = !axisSign e ∧ 0 < signOf (axisSign e) * d := by
    by_cases hsame : mf = me ∧ z = 0
    · have hd' : d = 0 := by simp [d, hsame.1, hsame.2]
      rcases Bool.eq_false_or_eq_true (axisSign e) with h₁ | h₁ <;>
        rcases Bool.eq_false_or_eq_true (axisSign f) with h₂ | h₂ <;>
        simp only [h₁, h₂, signOf, Bool.cond_true, Bool.cond_false] at hwp hze ⊢
      all_goals first
        | exact absurd (hinj hp' hq' (by rw [hwp, hze]; linarith)) hpq
        | (rcases hs1 with hs | hs <;>
            linarith [hs p hp', hs q hq', show ((0 : ℤ) : ℝ) = 0 from Int.cast_zero])
    · have hd2 := hd0 hsame
      rw [lt_abs] at hd2
      rcases Bool.eq_false_or_eq_true (axisSign e) with h₁ | h₁ <;>
        rcases Bool.eq_false_or_eq_true (axisSign f) with h₂ | h₂ <;>
        simp only [h₁, h₂, signOf, Bool.cond_true, Bool.cond_false, Bool.not_true,
          Bool.not_false] at hwp hze ⊢
      all_goals
        rcases hs1 with hs | hs <;> rcases hs2 with hs' | hs' <;>
          have e1 := hs p hp' <;> have e2 := hs q hq' <;> have e3 := hs' p hp' <;>
          have e4 := hs' q hq' <;> simp only [Int.cast_zero, add_zero] at e1 e2 <;>
          rcases hd2 with hd2 | hd2 <;>
          first
            | exact ⟨trivial, by linarith⟩
            | (exfalso; linarith)
  obtain ⟨hopp, hpos⟩ := hopp
  refine ⟨hk.symm, hopp, fun x₀ hrun => ⟨z, hz, ?_, hpos, ?_, ?_, ?_⟩⟩
  · rw [hval x₀ hrun p hp' q hq', hwp, hze, hopp, signOf_not, neg_mul, sub_eq_add_neg]
  all_goals
    -- a loop comes back to the first core after one period
    have hloop : D.isArc (k me) = false → signOf (axisSign e) * d ≤ 1 := fun hA => by
      have hz1 : ∀ y : ℤ, D.isArc (k me) = true → y = 0 := fun _ h => by simp [hA] at h
      rcases Bool.eq_false_or_eq_true (axisSign e) with h₁ | h₁ <;>
        simp only [h₁, hopp, signOf, Bool.cond_true, Bool.cond_false, Bool.not_true,
          Bool.not_false] at hwp hze hpos ⊢
      · by_contra hgt
        rcases hside me 1 rfl (hz1 1) with hs | hs <;>
          have e1 := hs p hp' <;> have e2 := hs q hq' <;> push_cast at e1 e2 <;> linarith
      · by_contra hgt
        rcases hside me (-1) rfl (hz1 (-1)) with hs | hs <;>
          have e1 := hs p hp' <;> have e2 := hs q hq' <;> push_cast at e1 e2 <;> linarith
  · exact hloop
  · intro hne
    cases hA : D.isArc (k me)
    · refine (hloop hA).lt_of_ne fun h1 => ?_
      obtain ⟨y, hy⟩ : ∃ y : ℤ, (y : ℝ) = d := by
        rcases Bool.eq_false_or_eq_true (axisSign e) with h₁ | h₁ <;>
          simp [h₁, signOf] at h1
        · exact ⟨1, by push_cast; linarith⟩
        · exact ⟨-1, by push_cast; linarith⟩
      have := hF.pi_mul_le (fun _ => D.isTransverse) (mem_univ (0 : ℝ)) (m := mf) (m' := me)
        hk.symm (z := z - y) (fun h => by rw [← hk, hA] at h; simp at h) (fun hc => hne hc.1)
      rw [show a mf + ((z - y : ℤ) : ℝ) - a me = 0 by push_cast; rw [hy, hd]; ring, abs_zero]
        at this
      linarith [mul_pos Real.pi_pos hF.radius_pos]
    · have hin₁ := (core_mem hF me (d := 0) (by rw [abs_zero]; exact hh.le)).1
      have hin₂ := (core_mem hF mf (d := 0) (by rw [abs_zero]; exact hh.le)).1
      rw [← hk] at hin₂
      rw [hA] at hin₁ hin₂
      rw [add_zero] at hin₁ hin₂
      rw [hz hA, Int.cast_zero, add_zero]
      rcases Bool.eq_false_or_eq_true (axisSign e) with h₁ | h₁ <;>
        simp only [h₁, signOf, Bool.cond_true, Bool.cond_false] <;>
        linarith [hin₁.1, hin₁.2, hin₂.1, hin₂.2]
  · intro hsame
    have hd' : d = z := by simp [d, hsame]
    have hA : D.isArc (k me) = false := by
      by_contra hA
      rw [Bool.not_eq_false] at hA
      rw [hd', hz hA] at hpos
      simp at hpos
    have hle := hloop hA
    have hzs : (z : ℝ) = signOf (axisSign e) := by
      rcases Bool.eq_false_or_eq_true (axisSign e) with h₁ | h₁ <;>
        simp only [h₁, signOf, Bool.cond_true, Bool.cond_false, hd'] at hpos hle ⊢
      · have h1 : z ≤ 1 := by exact_mod_cast (show (z : ℝ) ≤ 1 by linarith)
        have h2 : 0 < z := by exact_mod_cast (show (0 : ℝ) < z by linarith)
        exact_mod_cast (show z = 1 by omega)
      · have h1 : -1 ≤ z := by exact_mod_cast (show (-1 : ℝ) ≤ z by linarith)
        have h2 : z < 0 := by exact_mod_cast (show (z : ℝ) < 0 by linarith)
        exact_mod_cast (show z = -1 by omega)
    refine ⟨hA, hzs, fun m hm => ?_⟩
    by_contra hne
    have hA' : D.isArc (k m) = false := hm ▸ hA
    rcases Bool.eq_false_or_eq_true (axisSign e) with h₁ | h₁ <;>
      simp only [h₁, hopp, signOf, Bool.cond_true, Bool.cond_false, Bool.not_true,
        Bool.not_false] at hwp hze hzs
    · obtain ⟨y, hy⟩ : ∃ y : ℤ, a me ≤ a m + y ∧ a m + y < a me + 1 :=
        ⟨⌈a me - a m⌉, by linarith [Int.le_ceil (a me - a m)],
          by linarith [Int.ceil_lt_add_one (a me - a m)]⟩
      have h2 := two_mul_coreWidth_lt_abs hF hm (z := y) (fun h => by simp [hA'] at h)
        fun hc => hne hc.1
      have h3 := two_mul_coreWidth_lt_abs hF hm (z := y - 1) (fun h => by simp [hA'] at h)
        fun hc => hne hc.1
      rw [abs_of_nonneg (by linarith [hy.1])] at h2
      rw [abs_of_nonpos (by push_cast; linarith [hy.2])] at h3
      push_cast at h3
      rcases hside m y hm (fun h => by simp [hA'] at h) with hs | hs
      · linarith [hs p hp']
      · have := hs q hq'
        rw [show mf = me from hsame] at hze
        linarith
    · obtain ⟨y, hy⟩ : ∃ y : ℤ, a me - 1 ≤ a m + y ∧ a m + y < a me :=
        ⟨⌈a me - a m⌉ - 1, by push_cast; linarith [Int.le_ceil (a me - a m)],
          by push_cast; linarith [Int.ceil_lt_add_one (a me - a m)]⟩
      have h2 := two_mul_coreWidth_lt_abs hF hm (z := y) (fun h => by simp [hA'] at h)
        fun hc => hne hc.1
      have h3 := two_mul_coreWidth_lt_abs hF hm (z := y + 1) (fun h => by simp [hA'] at h)
        fun hc => hne hc.1
      rw [abs_of_nonpos (by linarith [hy.2])] at h2
      rw [abs_of_nonneg (by push_cast; linarith [hy.1])] at h3
      push_cast at h3
      rcases hside m y hm (fun h => by simp [hA'] at h) with hs | hs
      · have := hs q hq'
        rw [show mf = me from hsame] at hze
        linarith
      · linarith [hs p hp']

end CurveDiagram

end Canon.MarkedSurface

end
