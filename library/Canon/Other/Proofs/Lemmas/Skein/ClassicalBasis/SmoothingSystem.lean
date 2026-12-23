import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FrameCutExists
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SmoothingPieces
import Canon.Other.Proofs.Lemmas.Skein.MarkedIsotopy

/-!
# The places of the pieces of a smoothing

For a crossing frame at all times with a cut, the outer intervals keep out of the core of the
window but for their ends at the axis segments, and they fill the curves outside it. With a shape
whose two paths have no double point, places at one point are the same or are both outer.

## Main results

* `Canon.MarkedSurface.FrameCut.exitEnd_of_mem_window`, `Canon.MarkedSurface.FrameCut.exists_outer`;
* `Canon.MarkedSurface.FrameCut.same_or_outer`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The velocity along a change of parameter of the unit interval into the parameters of a
curve. -/
lemma curveVelocityWithin_comp_domain {c : ℝ → S.carrier} {A : Bool} {g : ℝ → ℝ} {t d : ℝ}
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c (paramDomain A) (g t))
    (hg : HasDerivWithinAt g d (Icc 0 1) t) (ht : t ∈ Icc (0 : ℝ) 1)
    (hmaps : MapsTo g (Icc 0 1) (paramDomain A)) :
    curveVelocityWithin S true (c ∘ g) t = d • curveVelocityWithin S A c (g t) := by
  have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g (Icc 0 1) t
      (ContinuousLinearMap.toSpanSingleton ℝ d) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hg.hasFDerivWithinAt
  have h2 := hc.hasMFDerivWithinAt.comp t hd hmaps
  show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c ∘ g) (Icc 0 1) t (1 : ℝ) =
    d • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (paramDomain A) (g t) (1 : ℝ)
  rw [h2.mfderivWithin (uniqueDiffOn_Icc zero_lt_one _ ht).uniqueMDiffWithinAt]
  show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (paramDomain A) (g t) ((1 : ℝ) • d) = _
  rw [one_smul]
  exact (congrArg (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (paramDomain A) (g t))
    (smul_eq_mul d (1 : ℝ) ▸ (mul_one d).symm)).trans (map_smul _ d (1 : ℝ))

lemma axisPoint_apply_self (m : Fin 2) (p : ℝ) : axisPoint m p m = p := by simp [axisPoint]

lemma axisPoint_eq_iff {m m' : Fin 2} {p p' : ℝ} :
    axisPoint m p = axisPoint m' p' ↔ p = p' ∧ (m = m' ∨ p = 0) := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := congrArg (fun v => v m) h
    have h2 := congrArg (fun v => v m') h
    rcases eq_or_ne m m' with rfl | hm
    · exact ⟨by simpa [axisPoint] using h1, .inl rfl⟩
    · simp [axisPoint, hm, hm.symm] at h1 h2
      exact ⟨h1.trans h2, .inr h1⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · rfl
    · ext i; simp [axisPoint]

/-- The two paths of a shape have no double point over `[-19/20, 19/20]`. -/
def PairShape.IsSimple (P : PairShape) : Prop :=
  ∀ m m' σ σ', |σ| ≤ 19 / 20 → |σ'| ≤ 19 / 20 → P.piece m σ = P.piece m' σ' → m = m' ∧ σ = σ'

/-- The paths of a shape over `[-19/20, 19/20]` stay in that square. -/
lemma PairShape.abs_piece_le (P : PairShape) (m : Fin 2) {σ : ℝ} (hσ : |σ| ≤ 19 / 20) (i : Fin 2) :
    |P.piece m σ i| ≤ 19 / 20 := by
  by_contra h
  have h2 := P.outer m σ i (by linarith [not_le.1 h])
  refine h ?_
  obtain ⟨b, hb⟩ : ∃ b, 1 / 2 ≤ signOf b * σ := by
    rcases lt_abs.1 h2 with h' | h'
    · exact ⟨true, by simp [signOf]; linarith⟩
    · exact ⟨false, by simp [signOf]; linarith⟩
  rw [P.piece_eq_axisPoint (m, b) hb, axisPoint]
  rcases eq_or_ne i (axisIndex (P.endAxis (m, b))) with rfl | hi
  · simpa [abs_mul, abs_of_nonneg, show |signOf b| = 1 by cases b <;> simp [signOf],
      show |signOf (axisSign (P.endAxis (m, b)))| = 1 by
        cases axisSign (P.endAxis (m, b)) <;> simp [signOf]] using hσ
  · simp [hi]; norm_num

lemma abs_signOf_mul (b : Bool) (x : ℝ) : |signOf b * x| = |x| := by
  cases b <;> simp [signOf]

namespace FrameCut

open PieceData (endPlace endParam_mem_Icc)
open CutLayout (curveOf)

variable {n : ℕ} {isArc : Fin n → Bool} {k : Fin 2 → Fin n} {a : Fin 2 → ℝ → ℝ} {ρ : ℝ}
  (C : FrameCut isArc k a ρ) {Φ : Fin n → ℝ → ℝ → S.carrier}
  {φ : ℝ → EuclideanSpace ℝ (Fin 2) → S.carrier} {P : PairShape}

/-- The outer parameters lie between the base of their curve and one more. -/
lemma param_mem_base (s : ℝ) (o : Fin n ⊕ Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    C.param s o t ∈ Icc ((C.layout 0).base (curveOf k o)) ((C.layout 0).base (curveOf k o) + 1) :=
        by
  obtain ⟨h1, h2⟩ := C.param_mem s o ht
  rw [← C.base_eq s]
  exact ⟨((C.layout s).base_le_start o).trans h1, h2.trans ((C.layout s).stop_le o)⟩

lemma param_mem_domain (s : ℝ) (o : Fin n ⊕ Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    C.param s o t ∈ paramDomain (isArc (curveOf k o)) := by
  cases hA : isArc (curveOf k o)
  · trivial
  · have := C.param_mem_base s o ht
    rw [(C.layout 0).base_eq_zero _ hA, zero_add] at this
    exact this

/-- An outer parameter at the base of its curve is the first one of the first outer interval. -/
lemma eq_first_of_param (s : ℝ) {o : Fin n ⊕ Fin 2} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : C.param s o t = (C.layout 0).base (curveOf k o)) :
    o = .inl (curveOf k o) ∧ t = 0 := by
  have h1 := (C.param_mem s o ht).1
  rw [h, ← C.base_eq s] at h1
  rcases o with i | m
  · refine ⟨rfl, (C.strictMono_param s (.inl i)).injective ?_⟩
    rw [h, param_zero]
    simp [CutLayout.start, C.base_eq s, curveOf]
  · exfalso
    simp only [CutLayout.start, curveOf] at h1
    linarith [((C.layout s).centre_mem m).1, (C.layout s).radius_pos]

/-- An outer parameter one more than the base of its curve is the last one of the last outer
interval. -/
lemma eq_last_of_param (s : ℝ) {o : Fin n ⊕ Fin 2} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : C.param s o t = (C.layout 0).base (curveOf k o) + 1) :
    (C.layout 0).mark o = none ∧ o = (C.layout 0).last (curveOf k o) ∧ t = 1 := by
  have h2 := (C.param_mem s o ht).2
  rw [h, ← C.base_eq s] at h2
  rcases hm : (C.layout 0).mark o with _ | m
  · refine ⟨rfl, (C.layout 0).eq_last_of_mark hm, (C.strictMono_param s o).injective ?_⟩
    rw [h, param_one, C.layout_stop, hm, Option.elim_none]
  · exfalso
    rw [C.layout_stop, hm, Option.elim_some] at h2
    have hk := (C.layout 0).curveOf_eq_of_mark hm
    have h3 := ((C.layout s).centre_mem m).2
    have h4 := (C.layout s).radius_pos
    rw [C.centre_eq, ← hk] at h3
    rw [C.radius_eq] at h3 h4
    linarith

variable (hΦ : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun z : ℝ × ℝ => Φ i z.1 z.2) (univ ×ˢ paramDomain (isArc i)))
  (hT : ∀ s, IsTransverseMulticurve S isArc fun i => Φ i s)
  (hF : IsCrossingFrame isArc Φ univ φ k a ρ)

include hT

include hF

omit C in
lemma eq_axisPoint_of_mem (s : ℝ) {i : Fin n} {r : ℝ} (hr : r ∈ paramDomain (isArc i))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : Φ i s r = φ s v) :
    ∃ (m : Fin 2) (p : ℝ) (z : ℤ), i = k m ∧ (isArc i = true → z = 0) ∧
      r + z = a m s + ρ * Real.arctan p ∧ v = axisPoint m p := by
  obtain ⟨m, p, z, rfl, hz, e⟩ := hF.exists_axis s trivial i r hr ⟨v, hv.symm⟩
  refine ⟨m, p, z, rfl, hz, e, (hF.isPlanarWindow s trivial).2.1 ?_⟩
  rw [hF.axis_eq s trivial, ← e, (hT s).apply_add_int hz, hv]

omit C hT in
lemma arctan_mul_eq_coreWidth {p : ℝ} :
    ρ * Real.arctan p = coreWidth ρ ↔ p = 19 / 20 := by
  rw [coreWidth, mul_right_inj' hF.radius_pos.ne', Real.arctan_inj]

omit C hT in
lemma abs_arctan_mul_le {p : ℝ} (hp : |p| ≤ 19 / 20) : |ρ * Real.arctan p| ≤ coreWidth ρ := by
  rw [abs_mul, abs_of_pos hF.radius_pos, coreWidth]
  refine mul_le_mul_of_nonneg_left ?_ hF.radius_pos.le
  obtain ⟨h1, h2⟩ := abs_le.1 hp
  rw [abs_le, ← Real.arctan_neg]
  exact ⟨Real.arctan_mono h1, Real.arctan_mono h2⟩

/-- An outer interval comes into the core of the window only at an end of an axis segment. -/
lemma exitEnd_of_mem_window (s : ℝ) {o : Fin n ⊕ Fin 2} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {m : Fin 2} {p : ℝ} (hv : Φ (curveOf k o) s (C.param s o t) = φ s (axisPoint m p))
    (hp : |p| ≤ 19 / 20) :
    ∃ b, (p = signOf b * (19 / 20)) ∧
      endPlace ((C.layout 0).exitEnd (axisEnd m b)) = ((.inl o, t) : CutPiece n × ℝ) := by
  have hR := (C.layout s).radius_pos
  rw [C.radius_eq] at hR
  obtain ⟨m', p', z, hk, hz, hr, hv'⟩ :=
    eq_axisPoint_of_mem hT hF s (C.param_mem_domain s o ht) hv
  obtain ⟨rfl, hm⟩ := axisPoint_eq_iff.1 hv'
  set x := ρ * Real.arctan p with hx
  have hxh : |x| ≤ coreWidth ρ := abs_arctan_mul_le hF hp
  have hc := (C.layout s).centre_mem m'
  rw [C.centre_eq, C.radius_eq, C.base_eq s, ← hk] at hc
  have hin := C.param_mem_base s o ht
  obtain ⟨hx1, hx2⟩ := abs_le.1 hxh
  have hz0 : z = 0 := by
    have h1 : (z : ℝ) < 1 := by linarith [hc.2, hin.1]
    have h2 : (-1 : ℝ) < z := by linarith [hc.1, hin.2]
    have h1' : z < 1 := by exact_mod_cast h1
    have h2' : -1 < z := by exact_mod_cast h2
    omega
  subst hz0
  simp only [Int.cast_zero, add_zero] at hr
  obtain ⟨hge, hR', hL'⟩ := (C.layout s).radius_le hk (C.param_mem s o ht)
  rw [C.radius_eq, C.centre_eq] at hge hR' hL'
  rw [hr, add_sub_cancel_left] at hge
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp [hx] at hge
    linarith
  obtain rfl := hm.resolve_right hp0
  rcases lt_or_gt_of_ne hp0 with hneg | hpos
  · have hxneg : x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hF.radius_pos.le
      (by rw [← Real.arctan_zero]; exact Real.arctan_mono hneg.le)
    rw [abs_of_nonpos hxneg] at hge
    have hxe : x = -coreWidth ρ := by linarith
    have hpe : -p = 19 / 20 := (arctan_mul_eq_coreWidth hF).1 (by
      rw [Real.arctan_neg]; linarith)
    have hmark := hL' (by linarith)
    rw [C.mark_eq s] at hmark
    refine ⟨false, by simp [signOf]; linarith, ?_⟩
    have ht1 : t = 1 := (C.strictMono_param s o).injective (by
      rw [param_one, C.layout_stop, hmark, Option.elim_some]; linarith)
    simp [endPlace, CutLayout.exitEnd, axisIndex_axisEnd, axisSign_axisEnd,
      ← (C.layout 0).eq_pred_of_mark hmark, ht1, endParam]
  · have hxpos : 0 ≤ x := mul_nonneg hF.radius_pos.le
      (by rw [← Real.arctan_zero]; exact Real.arctan_mono hpos.le)
    rw [abs_of_nonneg hxpos] at hge
    have hxe : x = coreWidth ρ := by linarith
    have hpe : p = 19 / 20 := (arctan_mul_eq_coreWidth hF).1 hxe
    obtain rfl := hR' (by linarith)
    refine ⟨true, by simp [signOf]; linarith, ?_⟩
    have ht0 : t = 0 := (C.strictMono_param s _).injective (by
      rw [param_zero, C.layout_start_inr]; linarith)
    simp [endPlace, CutLayout.exitEnd, axisIndex_axisEnd, axisSign_axisEnd, ht0, endParam]

/-- A point of a curve is a point of an outer interval unless it is one of the open axis
segments. -/
lemma exists_outer (s : ℝ) {i : Fin n} {r : ℝ} (hr : r ∈ paramDomain (isArc i))
    (hout : ∀ m p, |p| < 19 / 20 → Φ i s r ≠ φ s (axisPoint m p)) :
    ∃ (o : Fin n ⊕ Fin 2) (t : ℝ) (z : ℤ), t ∈ Icc (0 : ℝ) 1 ∧ curveOf k o = i ∧
      (isArc i = true → z = 0) ∧ C.param s o t = r + z := by
  obtain ⟨z, hz, hz'⟩ : ∃ z : ℤ, (isArc i = true → z = 0) ∧
      r + z ∈ Icc ((C.layout s).base i) ((C.layout s).base i + 1) := by
    cases hA : isArc i
    · refine ⟨-⌊r - (C.layout s).base i⌋, fun h => (by simp at h), ?_, ?_⟩ <;> push_cast <;>
        linarith [Int.floor_le (r - (C.layout s).base i),
          Int.lt_floor_add_one (r - (C.layout s).base i)]
    · rw [hA] at hr
      refine ⟨0, fun _ => rfl, ?_⟩
      rw [(C.layout s).base_eq_zero i hA]
      simpa [paramDomain] using hr
  rcases (C.layout s).exists_cover hz' with ⟨m, rfl, hm⟩ | ⟨o, rfl, ho⟩
  · exfalso
    rw [C.centre_eq, C.radius_eq, abs_lt] at hm
    have hρ := hF.radius_pos
    set y := (r + z - a m s) / ρ with hy
    have hy1 : |y| < Real.arctan (19 / 20) := by
      rw [abs_lt, lt_div_iff₀ hρ, div_lt_iff₀ hρ]
      rw [coreWidth] at hm
      constructor <;> linarith [hm.1, hm.2]
    obtain ⟨h1, h2⟩ := abs_lt.1 hy1
    have hp4 : Real.arctan (19 / 20) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    refine hout m (Real.tan y) ?_ ?_
    · rw [abs_lt]
      constructor
      · rw [← Real.arctan_strictMono.lt_iff_lt, Real.arctan_tan (by linarith) (by linarith),
          Real.arctan_neg]
        exact h1
      · rw [← Real.arctan_strictMono.lt_iff_lt, Real.arctan_tan (by linarith) (by linarith)]
        exact h2
    · rw [hF.axis_eq s trivial, Real.arctan_tan (by linarith) (by linarith),
        show a m s + ρ * y = r + z by rw [hy]; field_simp; ring,
        (hT s).apply_add_int hz]
  · obtain ⟨t, ht, hte⟩ : r + z ∈ C.param s o '' Icc 0 1 := by rwa [C.param_image]
    exact ⟨o, t, z, ht, rfl, hz, hte⟩

omit hT hF in
/-- Two outer places with one parameter of one curve modulo one are the same. -/
lemma same_of_param (s : ℝ) {o o' : Fin n ⊕ Fin 2} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (hk : curveOf k o = curveOf k o') {z : ℤ}
    (hz : isArc (curveOf k o) = true → z = 0) (e : C.param s o' t' = C.param s o t + z) :
    ((C.pieces Φ φ P).stage s).Same (.inl o, t) (.inl o', t') := by
  have h := C.param_mem_base s o ht
  have h' := C.param_mem_base s o' ht'
  rw [← hk] at h'
  have hzb : -1 ≤ z ∧ z ≤ 1 := by
    constructor
    · have : (-1 : ℝ) ≤ z := by linarith [h.2, h'.1]
      exact_mod_cast this
    · have : (z : ℝ) ≤ 1 := by linarith [h.1, h'.2]
      exact_mod_cast this
  obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = -1 := by omega
  · simp only [Int.cast_zero, add_zero] at e
    have hoo : o = o' := (C.layout s).eq_of_mem hk (C.param_mem s o ht)
      (e ▸ C.param_mem s o' ht')
    subst hoo
    exact .inl (by rw [(C.strictMono_param s o).injective e])
  · simp only [Int.cast_one] at e
    have hA : isArc (curveOf k o) = false := by
      by_contra hA
      exact absurd (hz (by simpa using hA)) one_ne_zero
    obtain ⟨ho, rfl⟩ := C.eq_first_of_param s ht (le_antisymm (by linarith [h'.2]) h.1)
    obtain ⟨-, ho', rfl⟩ := C.eq_last_of_param s ht' (by rw [← hk]; linarith [h.1, h'.2])
    refine .inr ⟨(.inl o, false), (.inl o', true), ?_, rfl, rfl⟩
    rw [ho, ho', ← hk]
    simp [pieces, PieceFamily.stage, CutLayout.cutMate, hA]
  · simp only [Int.cast_neg, Int.cast_one] at e
    have hA : isArc (curveOf k o) = false := by
      by_contra hA
      exact absurd (hz (by simpa using hA)) (by simp)
    obtain ⟨ho', rfl⟩ := C.eq_first_of_param s ht' (by rw [← hk]; linarith [h.2, h'.1])
    obtain ⟨hm, ho, rfl⟩ := C.eq_last_of_param s ht (le_antisymm h.2 (by linarith [h'.1]))
    refine .inr ⟨(.inl o, true), (.inl o', false), ?_, rfl, rfl⟩
    rw [ho', ← hk]
    simp [pieces, PieceFamily.stage, CutLayout.cutMate, hm, hA]

/-- At a meeting of an outer interval and a path of the shape both are at mated ends. -/
lemma same_outer_middle (s : ℝ) {o : Fin n ⊕ Fin 2} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {m : Fin 2} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (e : Φ (curveOf k o) s (C.param s o t) = piecePath (φ s) P m u) :
    ((C.pieces Φ φ P).stage s).Same (.inl o, t) (.inr m, u) := by
  set σ := pieceParam u with hσ
  have hσ1 := pieceParam_mem hu
  obtain ⟨m', p, z, -, -, -, hv⟩ :=
    eq_axisPoint_of_mem hT hF s (C.param_mem_domain s o ht) (v := P.piece m σ) e
  have hp : |p| ≤ 19 / 20 := by
    have := P.abs_piece_le m hσ1 m'
    rwa [hv, axisPoint_apply_self] at this
  obtain ⟨b, hpb, hexit⟩ := C.exitEnd_of_mem_window hT hF s ht
    (show _ = φ s (axisPoint m' p) by rw [← hv]; exact e) hp
  have hp' : |p| = 19 / 20 := by rw [hpb, abs_signOf_mul, abs_of_pos (by norm_num)]
  have hbig : 1 / 2 < |σ| := P.outer m σ m' (by
    rw [hv, axisPoint_apply_self, hp']; norm_num)
  obtain ⟨c, hc⟩ : ∃ c, 1 / 2 ≤ signOf c * σ := by
    rcases lt_abs.1 hbig with h' | h'
    · exact ⟨true, by simp [signOf]; linarith⟩
    · exact ⟨false, by simp [signOf]; linarith⟩
  have hev := (P.piece_eq_axisPoint (m, c) hc).symm.trans hv
  obtain ⟨hpe, hme⟩ := axisPoint_eq_iff.1 hev
  have hm' : axisIndex (P.endAxis (m, c)) = m' := hme.resolve_right fun h => by
    rw [← hpe, h] at hp'; norm_num at hp'
  have hσe : signOf c * σ = 19 / 20 := by
    have := congrArg abs hpe
    rw [abs_signOf_mul, hp', abs_of_pos (by linarith)] at this
    exact this
  have hax : P.endAxis (m, c) = axisEnd m' b := by
    rw [← axisEnd_axisIndex (P.endAxis (m, c)), hm']
    congr 1
    simp only [hσe, hpb] at hpe
    cases hs : axisSign (P.endAxis (m, c)) <;> cases b <;> simp [hs, signOf] at hpe ⊢ <;>
      norm_num at hpe
  have hu' : u = endParam c := by
    simp only [hσ, pieceParam] at hσe
    cases c <;> simp [signOf, endParam] at hσe ⊢ <;> linarith
  refine .inr ⟨(C.layout 0).exitEnd (axisEnd m' b), (.inr m, c), ?_, hexit, ?_⟩
  · show (C.layout 0).cutMate P _ = _
    rw [(C.layout 0).cutMate_exitEnd, ← hax]
    simp [CutLayout.shapeEnd, PairShape.endEquiv, Equiv.ofBijective_symm_apply_apply]
  · simp [endPlace, hu']

variable (hP : P.IsSimple)
include hP

/-- Two places at one point are the same or are outer ones. -/
lemma same_or_outer (s : ℝ) {x y : CutPiece n × ℝ} (hx : x.2 ∈ Icc (0 : ℝ) 1)
    (hy : y.2 ∈ Icc (0 : ℝ) 1)
    (e : ((C.pieces Φ φ P).stage s).point x = ((C.pieces Φ φ P).stage s).point y) :
    ((C.pieces Φ φ P).stage s).Same x y ∨ ∃ o o', x.1 = .inl o ∧ y.1 = .inl o' := by
  obtain ⟨o | m, t⟩ := x <;> obtain ⟨o' | m', t'⟩ := y
  · exact .inr ⟨o, o', rfl, rfl⟩
  · exact .inl (C.same_outer_middle hT hF s hx hy e)
  · exact .inl (C.same_outer_middle hT hF s hy hx e.symm).symm
  · obtain ⟨rfl, hσ⟩ := hP m m' _ _ (pieceParam_mem hx) (pieceParam_mem hy)
      ((hF.isPlanarWindow s trivial).2.1 e)
    simp only [pieceParam] at hσ
    exact .inl (.inl (by rw [show t = t' by linarith]))

end FrameCut

end Canon.MarkedSurface

end
