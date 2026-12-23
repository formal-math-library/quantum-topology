import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Shifting a piece of a curve in a box

In a box a piece of a controlled curve is shifted upwards by a multiple of a weight, which is
positive on the inner parameters of an interval and vanishes at the ends of the arcs and outside
the interval. For small multiples the shifted curves are a smooth family with fixed ends.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

/-- A weight of an interval of parameters, which vanishes at the ends of arcs. -/
def pieceWeight (isArc : Bool) (a b : ℝ) (t : ℝ) : ℝ :=
  expNegInvGlue (t - a) * expNegInvGlue (b - t) * bif isArc then t * (1 - t) else 1

section pieceWeight

variable {isArc : Bool} {a b t : ℝ}

lemma contDiff_pieceWeight : ContDiff ℝ ∞ (pieceWeight isArc a b) := by
  refine ((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))).mul ?_
  cases isArc
  · exact contDiff_const
  · exact contDiff_id.mul (contDiff_const.sub contDiff_id)

lemma pieceWeight_pos (ht : t ∈ Ioo a b) (hi : t ∈ innerDomain isArc) :
    0 < pieceWeight isArc a b t := by
  refine mul_pos (mul_pos (expNegInvGlue.pos_of_pos (sub_pos.2 ht.1))
    (expNegInvGlue.pos_of_pos (sub_pos.2 ht.2))) ?_
  cases isArc
  · exact one_pos
  · exact mul_pos hi.1 (sub_pos.2 hi.2)

lemma pieceWeight_endParam (β : Bool) : pieceWeight true a b (endParam β) = 0 := by
  cases β <;> simp [pieceWeight, endParam]

/-- Outside its interval a weight and its derivative vanish. -/
lemma pieceWeight_eq_zero (ht : t ∉ Ioo a b) :
    pieceWeight isArc a b t = 0 ∧ deriv (pieceWeight isArc a b) t = 0 := by
  set g := fun u => expNegInvGlue (u - a) * expNegInvGlue (b - u)
  have hg0 : g t = 0 := by
    rcases lt_or_ge a t with h | h
    · simp [g, expNegInvGlue.zero_of_nonpos (show b - t ≤ 0 by
        by_contra hh; exact ht ⟨h, by linarith⟩)]
    · simp [g, expNegInvGlue.zero_of_nonpos (show t - a ≤ 0 by linarith)]
  have hg : DifferentiableAt ℝ g t :=
    (((expNegInvGlue.contDiff (n := 1)).differentiable (by simp)).comp
      (differentiable_id.sub_const a)).differentiableAt.mul
      (((expNegInvGlue.contDiff (n := 1)).differentiable (by simp)).comp
        (differentiable_id.const_sub b)).differentiableAt
  have hg1 : deriv g t = 0 := IsLocalMin.deriv_eq_zero <| Filter.Eventually.of_forall fun u =>
    hg0.le.trans (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))
  have hw : DifferentiableAt ℝ (fun u : ℝ => bif isArc then u * (1 - u) else 1) t := by
    cases isArc
    · exact differentiableAt_const _
    · exact differentiableAt_id.mul (differentiableAt_id.const_sub 1)
  refine ⟨by simp [pieceWeight, show expNegInvGlue (t - a) * expNegInvGlue (b - t) = 0 from hg0],
    ?_⟩
  show deriv (fun u => g u * bif isArc then u * (1 - u) else 1) t = 0
  rw [deriv_fun_mul hg hw, hg0, hg1, zero_mul, zero_mul, add_zero]

lemma deriv_pieceWeight_endParam {β : Bool} (h : endParam β ∈ Ioo a b) :
    deriv (pieceWeight true a b) (endParam β) ≠ 0 := by
  set g := fun u => expNegInvGlue (u - a) * expNegInvGlue (b - u)
  have hg : 0 < g (endParam β) := mul_pos (expNegInvGlue.pos_of_pos (sub_pos.2 h.1))
    (expNegInvGlue.pos_of_pos (sub_pos.2 h.2))
  have hd : DifferentiableAt ℝ g (endParam β) :=
    (((expNegInvGlue.contDiff (n := 1)).differentiable (by simp)).comp
      (differentiable_id.sub_const a)).differentiableAt.mul
      (((expNegInvGlue.contDiff (n := 1)).differentiable (by simp)).comp
        (differentiable_id.const_sub b)).differentiableAt
  have hw : HasDerivAt (fun u : ℝ => u * (1 - u)) (1 - 2 * endParam β) (endParam β) :=
    ((hasDerivAt_id' _).mul ((hasDerivAt_id' _).const_sub 1)).congr_deriv (by ring)
  show deriv (fun u => g u * (u * (1 - u))) (endParam β) ≠ 0
  rw [show (fun u => g u * (u * (1 - u))) = g * fun u => u * (1 - u) from rfl,
    (hd.hasDerivAt.mul hw).deriv]
  cases β <;> simp [endParam] at hg ⊢ <;> norm_num [hg.ne']

end pieceWeight

namespace CurveDiagram

variable {S : MarkedSurface} {A B : CurveDiagram S}

/-- A piece of parameters of the curve of a box, which after a shift runs in the box. -/
structure BoxSystem.IsPiece (W : BoxSystem A B) (x : B.ends ⊕ Fin W.numInner) (l : ℤ)
    (a b δ : ℝ) : Prop where
  shift : IsShift (B.isArc (W.box x).curve) l
  pos : 0 < δ
  length : b + δ ≤ a - δ + 1
  mem : ∀ t ∈ Icc (a - δ) (b + δ) ∩ paramDomain (B.isArc (W.box x).curve),
    t + l ∈ Ioo (W.box x).left (W.box x).right

namespace Box

variable (X : Box A B)

open Classical in
/-- The piece shifted upwards by `θ` times the weight. -/
def shiftPiece (c : Fin B.numCurves → ℝ → S.carrier) (l : ℤ) (a b θ t : ℝ) : S.carrier :=
  if θ * pieceWeight (B.isArc X.curve) a b t = 0 then c X.curve t
  else X.region.coords.invFun
    (X.point c (t + l) + (θ * pieceWeight (B.isArc X.curve) a b t) • planePoint 0 1)

lemma shiftPiece_of_eq_zero {c : Fin B.numCurves → ℝ → S.carrier} {l : ℤ} {a b θ t : ℝ}
    (h : θ * pieceWeight (B.isArc X.curve) a b t = 0) :
    X.shiftPiece c l a b θ t = c X.curve t :=
  if_pos h

/-- The curves with a shifted piece. -/
def shiftCurves (c : Fin B.numCurves → ℝ → S.carrier) (l : ℤ) (a b δ θ : ℝ) :
    Fin B.numCurves → ℝ → S.carrier :=
  replaceCurve B.isArc c X.curve (a - δ) (b + δ) (X.shiftPiece c l a b θ)

end Box

namespace BoxSystem.IsPiece

variable {W : BoxSystem A B} {c : Fin B.numCurves → ℝ → S.carrier} {x : B.ends ⊕ Fin W.numInner}
  {l : ℤ} {a b δ θ t : ℝ} (hp : W.IsPiece x l a b δ) (hc : W.IsControlled c)

include hp

lemma mem_domain (ht : t ∈ Icc (a - δ) (b + δ) ∩ paramDomain (B.isArc (W.box x).curve)) :
    t + l ∈ (W.box x).domain :=
  ⟨Ioo_subset_Icc_self (hp.mem t ht), add_mem_paramDomain hp.shift ht.2⟩

include hc

/-- Small multiples keep the inner shifted points in the band and all of them in the target. -/
lemma exists_bound (hcar : ∀ t ∈ Icc a b ∩ innerDomain (B.isArc (W.box x).curve),
      c (W.box x).curve (t + l) ∈ (W.box x).region.carrier) :
    ∃ θ₀ > 0, ∀ θ : ℝ, |θ| ≤ θ₀ → ∀ t ∈ Icc (a - δ) (b + δ) ∩ paramDomain (B.isArc (W.box x).curve),
      ((W.box x).point c (t + l) + (θ * pieceWeight (B.isArc (W.box x).curve) a b t) • planePoint
          0 1
          ∈ (W.box x).region.coords.target) ∧
      (t ∈ Icc a b → t ∈ innerDomain (B.isArc (W.box x).curve) →
        (W.box x).point c (t + l) + (θ * pieceWeight (B.isArc (W.box x).curve) a b t) •
            planePoint 0 1
          ∈ bandRegion (W.box x).region.a (W.box x).region.b (W.box x).region.lo
            (W.box x).region.hi) := by
  set X := W.box x
  set f := pieceWeight (B.isArc X.curve) a b
  suffices key : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b ∩ paramDomain (B.isArc X.curve),
      t ∈ innerDomain (B.isArc X.curve) →
        X.point c (t + l) + (θ * f t) • planePoint 0 1 ∈
          bandRegion X.region.a X.region.b X.region.lo X.region.hi by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 key
    refine ⟨ε / 2, half_pos hε, fun θ hθ t ht => ?_⟩
    have hθ' : dist θ 0 < ε := by simpa [Real.dist_eq] using hθ.trans_lt (half_lt_self hε)
    have hb : t ∈ Icc a b → t ∈ innerDomain (B.isArc X.curve) →
        X.point c (t + l) + (θ * f t) • planePoint 0 1 ∈
          bandRegion X.region.a X.region.b X.region.lo X.region.hi :=
      fun h1 h2 => hball hθ' t ⟨h1, ht.2⟩ h2
    refine ⟨?_, hb⟩
    by_cases h : t ∈ Ioo a b ∧ t ∈ innerDomain (B.isArc X.curve)
    · exact X.region.closedBand_subset_target
        (X.region.bandRegion_subset_closedBand (hb (Ioo_subset_Icc_self h.1) h.2))
    · have hf : f t = 0 := by
        rcases not_and_or.1 h with h | h
        · exact (pieceWeight_eq_zero h).1
        · obtain ⟨he, β, rfl⟩ := (mem_innerDomain_or_eq_endParam ht.2).resolve_left h
          simp only [f, he, pieceWeight_endParam]
      rw [hf, mul_zero, zero_smul, add_zero]
      exact X.region.coords.map_source (hc.source x _ (hp.mem_domain ht))
  have hK : IsCompact (Icc a b ∩ paramDomain (B.isArc X.curve)) :=
    isCompact_Icc.inter_right (by cases B.isArc X.curve <;> simp [paramDomain, isClosed_Icc])
  have hsub : ∀ t ∈ Icc a b ∩ paramDomain (B.isArc X.curve),
      t ∈ Icc (a - δ) (b + δ) ∩ paramDomain (B.isArc X.curve) := fun t ht =>
    ⟨⟨by linarith [ht.1.1, hp.pos], by linarith [ht.1.2, hp.pos]⟩, ht.2⟩
  refine (hK.eventually_forall_of_forall_eventually
    (P := fun (θ t : ℝ) => t ∈ Icc a b ∩ paramDomain (B.isArc X.curve) →
      t ∈ innerDomain (B.isArc X.curve) → X.point c (t + l) + (θ * f t) • planePoint 0 1 ∈
        bandRegion X.region.a X.region.b X.region.lo X.region.hi) fun t₀ ht₀ => ?_).mono
      fun θ h t ht => h t ht ht
  rcases mem_innerDomain_or_eq_endParam ht₀.2 with hi | ⟨he, β, rfl⟩
  · -- an inner parameter
    have hd : t₀ + l ∈ X.domain := hp.mem_domain (hsub _ ht₀)
    have hin : X.point c (t₀ + l) ∈
        bandRegion X.region.a X.region.b X.region.lo X.region.hi := by
      have := hcar t₀ ⟨ht₀.1, hi⟩
      rw [GraphRegion.carrier_eq] at this
      exact this.2
    have hcont : ContinuousWithinAt
        (fun p : ℝ × ℝ => X.point c (p.2 + l) + (p.1 * f p.2) • planePoint 0 1)
        (univ ×ˢ (Icc a b ∩ paramDomain (B.isArc X.curve))) (0, t₀) :=
      ((X.continuousOn_point hc.shaped (hc.source x) _ hd).comp
        (f := fun p : ℝ × ℝ => p.2 + l) (x := ((0 : ℝ), t₀)) (by fun_prop)
        fun p hq => hp.mem_domain (hsub _ hq.2)).add
      (((continuous_fst.mul (contDiff_pieceWeight.continuous.comp continuous_snd)).smul
        continuous_const).continuousWithinAt)
    filter_upwards [eventually_nhdsWithin_iff.1 (hcont.eventually_mem
      (X.region.isOpen_bandRegion.mem_nhds (by simpa using hin)))] with p hq ht _
    exact hq ⟨trivial, ht⟩
  · -- an end
    have hl : l = 0 := hp.shift he
    subst hl
    have hI := hp.mem _ (hsub _ ht₀)
    rw [Int.cast_zero, add_zero] at hI
    have hx := W.eq_endBox he rfl hI
    set e : B.ends := ⟨(X.curve, β), Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
    have hX : X.IsAtEnd (X.curve, β) := by
      have := W.endBox_isAtEnd e
      rw [show W.endBox e = X by rw [show X = W.box x from rfl, hx]; rfl] at this
      exact this
    obtain ⟨hw, hs⟩ := hc.end_slope e
    rw [show W.endBox e = X by rw [show X = W.box x from rfl, hx]; rfl] at hw hs
    have hf' : HasDerivWithinAt f (deriv f (endParam β)) (Icc 0 1) (endParam β) :=
      ((contDiff_pieceWeight.differentiable (by simp)) _).hasDerivAt.hasDerivWithinAt
    have := X.region.eventually_add_mem_bandRegion hX.closes
      (he ▸ hc.shaped.contMDiffOn X.curve)
      ((hc.end_eq _ e.2).trans hX.vertex_eq) hw hs hf' (by simp only [f, he, pieceWeight_endParam])
    filter_upwards [eventually_nhdsWithin_iff.1 this] with p hq ht hi
    rw [Int.cast_zero, add_zero]
    have ht' := ht.2
    rw [he] at ht' hi
    exact (hq ⟨trivial, ht', fun h => by
      rw [mem_singleton_iff.1 h] at hi
      cases β <;> simp [e, innerDomain, endParam] at hi⟩).2

variable {θ₀ : ℝ}
  (hθ₀ : ∀ θ : ℝ, |θ| ≤ θ₀ → ∀ t ∈ Icc (a - δ) (b + δ) ∩ paramDomain (B.isArc (W.box x).curve),
      (W.box x).point c (t + l) + (θ * pieceWeight (B.isArc (W.box x).curve) a b t) • planePoint 0 1
          ∈ (W.box x).region.coords.target)

lemma shiftPiece_eq (ht : t ∈ Icc (a - δ) (b + δ) ∩ paramDomain (B.isArc (W.box x).curve)) :
    (W.box x).shiftPiece c l a b θ t = (W.box x).region.coords.invFun ((W.box x).point c (t + l) +
      (θ * pieceWeight (B.isArc (W.box x).curve) a b t) • planePoint 0 1) := by
  unfold Box.shiftPiece
  split_ifs with h
  · rw [h, zero_smul, add_zero, Box.point,
      show (W.box x).region.coords.invFun _ = _ from
        (W.box x).region.coords.left_inv (hc.source x _ (hp.mem_domain ht)),
      hc.shaped.apply_add hp.shift]
  · rfl

/-- Where nothing is shifted the curves are the old ones. -/
lemma shiftCurves_apply_eq {j : Fin B.numCurves}
    (h : j = (W.box x).curve → ∀ k : ℤ, IsShift (B.isArc j) k → t + k ∈ Ioo a b → θ = 0) :
    (W.box x).shiftCurves c l a b δ θ j t = c j t := by
  by_cases hj : j = (W.box x).curve
  · subst hj
    rw [Box.shiftCurves, replaceCurve, Function.update_self]
    rcases offPiece_or_exists (B.isArc (W.box x).curve) (a - δ) (b + δ) t with ho | ⟨k, hk, hm⟩
    · rw [replacePiece_of_offPiece ho]
    · rw [replacePiece_of_mem hp.length hk hm, Box.shiftPiece_of_eq_zero _, hc.shaped.apply_add hk]
      by_cases hab : t + k ∈ Ioo a b
      · rw [h rfl k hk hab, zero_mul]
      · rw [(pieceWeight_eq_zero hab).1, mul_zero]
  · rw [Box.shiftCurves, replaceCurve, Function.update_of_ne hj]

/-- Inside the piece the shifted curve is the shifted piece. -/
lemma shiftCurves_of_mem (ht' : t ∈ Ioo (a - δ) (b + δ)) :
    (W.box x).shiftCurves c l a b δ θ (W.box x).curve t = (W.box x).shiftPiece c l a b θ t := by
  rw [Box.shiftCurves, replaceCurve, Function.update_self,
    replacePiece_of_mem hp.length (k := 0) (fun _ => rfl) (by simpa using ht')]
  simp

/-- Off the interval the velocities of the shifted curves are the old ones, near its ends. -/
lemma velocity_shiftCurves_of_offPiece (ho : OffPiece (B.isArc (W.box x).curve) (a - δ) (b + δ) t) :
    curveVelocityWithin S (B.isArc (W.box x).curve)
        ((W.box x).shiftCurves c l a b δ θ (W.box x).curve) t =
      curveVelocityWithin S (B.isArc (W.box x).curve) (c (W.box x).curve) t := by
  rw [Box.shiftCurves, replaceCurve, Function.update_self]
  refine velocity_replacePiece_of_offPiece hp.length hp.pos (hc.shaped.periodic _)
    (fun u _ hu => Box.shiftPiece_of_eq_zero _ ?_) ho
  rw [(pieceWeight_eq_zero (fun h => ?_)).1, mul_zero]
  rcases hu with h' | h'
  · linarith [h.1, h'.2]
  · linarith [h.2, h'.1]

lemma shiftCurves_zero : (W.box x).shiftCurves c l a b δ 0 = c :=
  funext fun _ => funext fun _ => hp.shiftCurves_apply_eq hc fun _ _ _ _ => rfl

include hθ₀

/-- The coordinates of the shifted piece. -/
lemma shiftPiece_mem (hθ : |θ| ≤ θ₀)
    (ht : t ∈ Icc (a - δ) (b + δ) ∩ paramDomain (B.isArc (W.box x).curve)) :
    (W.box x).shiftPiece c l a b θ t ∈ (W.box x).region.coords.source ∧
    (W.box x).region.coords ((W.box x).shiftPiece c l a b θ t) = (W.box x).point c (t + l) +
      (θ * pieceWeight (B.isArc (W.box x).curve) a b t) • planePoint 0 1 := by
  rw [hp.shiftPiece_eq hc ht]
  exact ⟨(W.box x).region.coords.map_target (hθ₀ θ hθ t ht),
    (W.box x).region.coords.right_inv (hθ₀ θ hθ t ht)⟩

/-- The shifted curves at the times `θ₀ * sin s` form a smooth family with fixed ends. -/
lemma isShapedFamily (hθ₀0 : 0 ≤ θ₀) :
    B.IsShapedFamily fun s => (W.box x).shiftCurves c l a b δ (θ₀ * Real.sin s) := by
  have hle : ∀ s, |θ₀ * Real.sin s| ≤ θ₀ := fun s => by
    rw [abs_mul, abs_of_nonneg hθ₀0]
    exact mul_le_of_le_one_right hθ₀0 (Real.abs_sin_le_one s)
  refine ⟨fun i => ?_, fun s i hi => ?_, fun s e he => ?_⟩
  · by_cases hi : i = (W.box x).curve
    · subst hi
      simp only [Box.shiftCurves, replaceCurve, Function.update_self]
      refine contMDiffOn_replacePiece (c := fun _ => c (W.box x).curve)
        (q := fun s => (W.box x).shiftPiece c l a b (θ₀ * Real.sin s)) hp.length hp.pos
        (fun h _ => hc.shaped.periodic _ h)
        ((hc.shaped.contMDiffOn _).comp contMDiff_snd.contMDiffOn fun _ h => h.2) ?_ ?_
      · set D := univ ×ˢ (paramDomain (B.isArc (W.box x).curve) ∩ Ioo (a - δ) (b + δ))
        have hP : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (W.box x).point c (p.2 + l) +
            (θ₀ * Real.sin p.1 * pieceWeight (B.isArc (W.box x).curve) a b p.2) •
              planePoint 0 1) D :=
          (((W.box x).contDiffOn_point hc.shaped (hc.source x)).comp
            (f := fun p : ℝ × ℝ => p.2 + l) (contDiff_snd.add contDiff_const).contDiffOn
            fun p hq => hp.mem_domain ⟨Ioo_subset_Icc_self hq.2.2, hq.2.1⟩).add
          (((contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)).mul
            (contDiff_pieceWeight.comp contDiff_snd)).smul contDiff_const).contDiffOn
        exact ((W.box x).region.coords.contMDiffOn_symm_comp₂ hP fun p hq =>
          hθ₀ _ (hle p.1) _ ⟨Ioo_subset_Icc_self hq.2.2, hq.2.1⟩).congr
            fun p hq => hp.shiftPiece_eq hc ⟨Ioo_subset_Icc_self hq.2.2, hq.2.1⟩
      · intro s u hu hu'
        refine Box.shiftPiece_of_eq_zero _ ?_
        rw [(pieceWeight_eq_zero (fun h => ?_)).1, mul_zero]
        rcases hu' with h' | h'
        · linarith [h.1, h'.2]
        · linarith [h.2, h'.1]
    · simp only [Box.shiftCurves, replaceCurve, Function.update_of_ne hi]
      exact (hc.shaped.contMDiffOn i).comp contMDiff_snd.contMDiffOn fun _ h => h.2
  · by_cases h : i = (W.box x).curve
    · subst h
      simp only [Box.shiftCurves, replaceCurve, Function.update_self]
      exact periodic_replacePiece hp.length hi (hc.shaped.periodic _ hi)
    · simp only [Box.shiftCurves, replaceCurve, Function.update_of_ne h]
      exact hc.shaped.periodic i hi
  · refine Eq.trans ?_ (hc.end_eq e he)
    by_cases h : e.1 = (W.box x).curve
    · have hi := (Finset.mem_filter.1 he).2
      simp only [Box.shiftCurves, replaceCurve]
      rw [h, Function.update_self]
      rw [h] at hi
      rcases offPiece_or_exists (B.isArc (W.box x).curve) (a - δ) (b + δ) (endParam e.2) with
        ho | ⟨k, hk, hm⟩
      · rw [replacePiece_of_offPiece ho]
      · rw [replacePiece_of_mem hp.length hk hm, hk hi, Int.cast_zero, add_zero]
        exact Box.shiftPiece_of_eq_zero _ (by simp only [hi, pieceWeight_endParam, mul_zero])
    · simp only [Box.shiftCurves, replaceCurve]
      rw [Function.update_of_ne h]

/-- The coordinates of the velocity of the shifted piece. -/
lemma velocity_shiftCurves (hθ : |θ| ≤ θ₀)
    (ht : t ∈ paramDomain (B.isArc (W.box x).curve)) (ht' : t ∈ Ioo (a - δ) (b + δ))
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ ((W.box x).shiftCurves c l a b δ θ (W.box x).curve)
      (paramDomain (B.isArc (W.box x).curve))) :
    (W.box x).region.coords.differential ((W.box x).shiftCurves c l a b δ θ (W.box x).curve t)
        (curveVelocityWithin S (B.isArc (W.box x).curve)
          ((W.box x).shiftCurves c l a b δ θ (W.box x).curve) t) =
      (W.box x).velocity c (t + l) +
        (θ * deriv (pieceWeight (B.isArc (W.box x).curve) a b) t) • planePoint 0 1 := by
  refine PlaneCoords.differential_velocity_eq hsm ht
    (by
      rw [hp.shiftCurves_of_mem hc ht']
      exact (hp.shiftPiece_mem hc hθ₀ hθ ⟨Ioo_subset_Icc_self ht', ht⟩).1) ?_
  set D := paramDomain (B.isArc (W.box x).curve) ∩ Ioo (a - δ) (b + δ)
  refine (hasDerivWithinAt_inter (isOpen_Ioo.mem_nhds ht')).1 ?_
  have h1 : HasDerivWithinAt (fun u => (W.box x).point c (u + l))
      ((W.box x).velocity c (t + l)) D t := by
    have := ((W.box x).hasDerivWithinAt_point hc.shaped
      (hp.mem_domain ⟨Ioo_subset_Icc_self ht', ht⟩)
      (hc.source x _ (hp.mem_domain ⟨Ioo_subset_Icc_self ht', ht⟩))).scomp t
      ((hasDerivWithinAt_id t D).add_const (l : ℝ))
      fun u hu => hp.mem_domain ⟨Ioo_subset_Icc_self hu.2, hu.1⟩
    simpa [Function.comp_def] using this
  have h2 : HasDerivWithinAt
      (fun u => (θ * pieceWeight (B.isArc (W.box x).curve) a b u) • planePoint (0 : ℝ) 1)
      ((θ * deriv (pieceWeight (B.isArc (W.box x).curve) a b) t) • planePoint 0 1) D t :=
    (((contDiff_pieceWeight.differentiable (by simp)) t).hasDerivAt.hasDerivWithinAt.const_mul
      θ).smul_const _
  refine (h1.add h2).congr (fun u hu => ?_) ?_
  · rw [Function.comp_apply, hp.shiftCurves_of_mem hc hu.2]
    exact (hp.shiftPiece_mem hc hθ₀ hθ ⟨Ioo_subset_Icc_self hu.2, hu.1⟩).2
  · rw [Function.comp_apply, hp.shiftCurves_of_mem hc ht']
    exact (hp.shiftPiece_mem hc hθ₀ hθ ⟨Ioo_subset_Icc_self ht', ht⟩).2

end BoxSystem.IsPiece

end CurveDiagram

end Canon.MarkedSurface

end
