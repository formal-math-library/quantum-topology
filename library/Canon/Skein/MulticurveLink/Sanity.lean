import Canon.Lemmas.Skein.CrossArcs
import Canon.Lemmas.Skein.SwappedEnds
import Canon.Lemmas.Skein.ThreeSegments
import Canon.Models.SquareArc
import Canon.Skein.MulticurveLink
import Canon.Skein.SimpleMulticurveClass.Sanity
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.Ray

/-!
# Tests for `Skein.MulticurveLink`

* Crossing data: a crossing has exactly one strand on top; a simple multicurve as a link has all
  ends at a marked point simultaneous.
* Marked points: being simultaneous at a marked point is an invariant of the class, and two arcs
  with common ends, one above the other, are not homotopic to their simultaneous ordering.
* Crossings: in the plane with everything marked but the open cross, the two links on the
  horizontal and the vertical segment are not homotopic, so the crossing data cannot change;
  reversing one of the segments gives a homotopic link.
* Moving links: two arcs from a boundary-like marked point may be bent as long as they stay
  transverse; they cannot swap their order there, which is what making a crossing would need;
  arcs which leave along one ray form no link.
* The marked surface of the source: in the closed square with the midpoints of its sides marked,
  the two middle segments form a link with one crossing.
-/

namespace Skein.MulticurveLinkSanity

open Set
open scoped Manifold ContDiff

open HomotopicMulticurves MulticurveLink CrossArcs

noncomputable section

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

open Classical in
/-- **One strand on top.** Of two strands at a crossing one is above and not below the other. -/
theorem over_iff_not_over (X : MulticurveLink I M) {p : S} (hp : p ∉ M) {a b : X.curves × ℝ}
    (ha : a ∈ multicurveStrands X.curves p) (hb : b ∈ multicurveStrands X.curves p) (hab : a ≠ b) :
    X.Over a b ↔ ¬X.Over b a :=
  ⟨fun h h' => hab (X.over_antisymm p hp a ha b hb h h'),
    fun h => (X.over_total p a ha b hb).resolve_right h⟩

open Classical in
/-- **Layers.** Being simultaneous is transitive and compatible with being above. -/
theorem over_of_simultaneous (X : MulticurveLink I M) {a b c : X.curves × ℝ}
    (h₁ : X.Over a b) (h₂ : X.Over b a) :
    (X.Over a c ↔ X.Over b c) ∧ (X.Over c a ↔ X.Over c b) :=
  ⟨⟨X.over_trans _ _ _ h₂, X.over_trans _ _ _ h₁⟩,
    ⟨fun h => X.over_trans _ _ _ h h₁, fun h => X.over_trans _ _ _ h h₂⟩⟩

open Classical in
/-- **The simultaneous ordering.** All strands at one point of a simple multicurve are related
both ways in the link it gives. -/
theorem over_ofSimple (X : Multiset (MarkedCurve I S M)) (hX : IsSimpleMulticurve X) {p : S}
    {a b : X × ℝ} (ha : a ∈ multicurveStrands X p) (hb : b ∈ multicurveStrands X p) :
    (ofSimple X hX).Over a b ∧ (ofSimple X hX).Over b a :=
  ⟨⟨p, ha, hb⟩, ⟨p, hb, ha⟩⟩

/-- The empty link. -/
theorem exists_empty_link : ∃ X : MulticurveLink I M, X.curves = 0 :=
  ⟨ofSimple 0 SimpleMulticurveClassSanity.isSimpleMulticurve_zero, rfl⟩

open Classical in
/-- All the strands at the point `p` are simultaneous. -/
def AllSimultaneous (X : MulticurveLink I M) (p : S) : Prop :=
  ∀ a ∈ multicurveStrands X.curves p, ∀ b ∈ multicurveStrands X.curves p, X.Over a b

/-- A marked point lies only at the ends of a curve, which is then an arc. -/
theorem eq_end_of_mem (c : MarkedCurve I S M) {t : ℝ} (ht : t ∈ MarkedCurve.params c.loop)
    (hp : c.toFun t ∈ M) : c.loop = false ∧ (t = 0 ∨ t = 1) := by
  cases hl : c.loop
  · refine ⟨rfl, ?_⟩
    rw [hl] at ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ht
    by_contra h
    rw [not_or] at h
    exact c.2.2.2.2.2.2 t (Or.inr ⟨lt_of_le_of_ne ht'.1 (Ne.symm h.1),
      lt_of_le_of_ne ht'.2 h.2⟩) hp
  · exact absurd hp (c.2.2.2.2.2.2 t (Or.inl hl))

open Classical in
/-- **Invariance at marked points.** Homotopic links have the same marked points at which all
strands are simultaneous. -/
theorem allSimultaneous_iff_of_homotopic {X Y : MulticurveLink I M} (h : X.Homotopic Y) {p : S}
    (hp : p ∈ M) : AllSimultaneous X p ↔ AllSimultaneous Y p := by
  obtain ⟨e, F, rev, hF, -, hdata⟩ := h
  have hloop : ∀ x : X.curves, x.1.loop = (F x 1).loop := fun x => by
    rw [(hF x).1.1 1, (hF x).2.1]
  have hl1 : ∀ x : X.curves, (e x).1.loop = (F x 1).loop := fun x => by
    have heq := (hF x).2.2
    cases hl : (e x).1.loop <;> cases hr : (F x 1).loop <;> try rfl
    · exfalso
      refine (F x 1).2.2.2.2.2.2 (revParam (rev x) 0) (Or.inl hr) ?_
      show (F x 1).toFun _ ∈ M
      have hz : revParam (rev x) (revParam (rev x) (0 : ℝ)) = 0 := by
        unfold revParam
        cases rev x <;> simp
      rw [heq]
      simp only [hz]
      exact ((e x).1.2.2.2.2.2.1 hl).1
    · exfalso
      have h0 := ((F x 1).2.2.2.2.2.1 hr).1
      change (F x 1).toFun 0 ∈ M at h0
      rw [heq] at h0
      exact (e x).1.2.2.2.2.2.2 _ (Or.inl hl) h0
  have hrev : ∀ (r : Bool) (t : ℝ), revParam r (revParam r t) = t := fun r t => by
    unfold revParam
    cases r <;> simp
  have hend : ∀ (r : Bool) (t : ℝ), t = 0 ∨ t = 1 → revParam r t = 0 ∨ revParam r t = 1 := by
    intro r t ht
    unfold revParam
    cases r <;> rcases ht with rfl | rfl <;> simp
  have hfix : ∀ (x : X.curves) (t : ℝ), x.1.loop = false → t = 0 ∨ t = 1 →
      ∀ s, (F x s).toFun t = x.1.toFun t := by
    intro x t hl ht s
    have h0 := (hF x).1.2.2 (by rw [(hF x).2.1]; exact hl) s
    rcases ht with rfl | rfl
    · exact h0.1.trans (by rw [(hF x).2.1])
    · exact h0.2.trans (by rw [(hF x).2.1])
  have hval : ∀ (x : X.curves) (t : ℝ), x.1.loop = false → t = 0 ∨ t = 1 →
      (e x).1.toFun (revParam (rev x) t) = x.1.toFun t := fun x t hl ht => by
    rw [← hfix x t hl ht 1, (hF x).2.2]
  have hstrand : ∀ {Z : Multiset (MarkedCurve I S M)} (z : Z) (t : ℝ), z.1.loop = false →
      strandAt z t = (z, t) := fun z t hl => by
    simp [strandAt, normParam, hl]
  have key : ∀ (x y : X.curves) (t u : ℝ), x.1.loop = false → y.1.loop = false →
      t = 0 ∨ t = 1 → u = 0 ∨ u = 1 → x.1.toFun t = y.1.toFun u →
      (X.Over (x, t) (y, u) ↔
        Y.Over (e x, revParam (rev x) t) (e y, revParam (rev y) u)) := by
    intro x y t u hx hy ht hu he
    have hdom : ∀ t : ℝ, t = 0 ∨ t = 1 → t ∈ MarkedCurve.domain false := by
      intro t ht
      simp only [MarkedCurve.domain, Bool.false_eq_true, if_false, mem_Icc]
      rcases ht with rfl | rfl <;> norm_num
    have := hdata x y (ContinuousMap.const _ t) (ContinuousMap.const _ u) fun s =>
      ⟨hx ▸ hdom t ht, hy ▸ hdom u hu, by
        show (F x s).toFun t = (F y s).toFun u
        rw [hfix x t hx ht s, hfix y u hy hu s, he]⟩
    simp only [ContinuousMap.const_apply] at this
    rwa [hstrand x t hx, hstrand y u hy, hstrand (e x) _ ((hl1 x).trans ((hloop x).symm.trans hx)),
      hstrand (e y) _ ((hl1 y).trans ((hloop y).symm.trans hy))] at this
  have hparams : ∀ {c : MarkedCurve I S M} {t : ℝ}, c.loop = false → t = 0 ∨ t = 1 →
      t ∈ MarkedCurve.params c.loop := by
    intro c t hl ht
    rw [hl]
    show t ∈ Icc (0 : ℝ) 1
    rcases ht with rfl | rfl <;> norm_num
  constructor
  · intro hX a ha b hb
    obtain ⟨x, hx⟩ := e.surjective a.1
    obtain ⟨y, hy⟩ := e.surjective b.1
    obtain ⟨hla, hta⟩ := eq_end_of_mem a.1.1 ha.1 (by rw [ha.2]; exact hp)
    obtain ⟨hlb, htb⟩ := eq_end_of_mem b.1.1 hb.1 (by rw [hb.2]; exact hp)
    have hlx : x.1.loop = false := (hloop x).trans ((hl1 x).symm.trans (by rw [hx]; exact hla))
    have hly : y.1.loop = false := (hloop y).trans ((hl1 y).symm.trans (by rw [hy]; exact hlb))
    have h1 : x.1.toFun (revParam (rev x) a.2) = p := by
      rw [← hval x _ hlx (hend _ _ hta), hrev, hx]
      exact ha.2
    have h2 : y.1.toFun (revParam (rev y) b.2) = p := by
      rw [← hval y _ hly (hend _ _ htb), hrev, hy]
      exact hb.2
    have hk := (key x y _ _ hlx hly (hend _ _ hta) (hend _ _ htb) (h1.trans h2.symm)).1
      (hX _ ⟨hparams hlx (hend _ _ hta), h1⟩ _ ⟨hparams hly (hend _ _ htb), h2⟩)
    rwa [hrev, hrev, hx, hy] at hk
  · intro hY a ha b hb
    obtain ⟨hla, hta⟩ := eq_end_of_mem a.1.1 ha.1 (by rw [ha.2]; exact hp)
    obtain ⟨hlb, htb⟩ := eq_end_of_mem b.1.1 hb.1 (by rw [hb.2]; exact hp)
    have he : a.1.1.toFun a.2 = b.1.1.toFun b.2 := ha.2.trans hb.2.symm
    refine (key a.1 b.1 a.2 b.2 hla hlb hta htb he).2 (hY _ ⟨?_, ?_⟩ _ ⟨?_, ?_⟩)
    · exact hparams ((hl1 a.1).trans ((hloop a.1).symm.trans hla)) (hend _ _ hta)
    · show (e a.1).1.toFun _ = p
      rw [hval a.1 _ hla hta]; exact ha.2
    · exact hparams ((hl1 b.1).trans ((hloop b.1).symm.trans hlb)) (hend _ _ htb)
    · show (e b.1).1.toFun _ = p
      rw [hval b.1 _ hlb htb]; exact hb.2

/-- The marked points at which all strands are simultaneous are an invariant of the class. -/
theorem allSimultaneous_iff_of_mk_eq {X Y : MulticurveLink I M}
    (h : MulticurveLinkClass.mk X = MulticurveLinkClass.mk Y) {p : S} (hp : p ∈ M) :
    AllSimultaneous X p ↔ AllSimultaneous Y p := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact allSimultaneous_iff_of_homotopic h hp
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

open Classical in
/-- A link whose data are given by a rank on the strands, injective at each crossing. -/
def rankLink (X : Multiset (MarkedCurve I S M)) (hX : IsTransverseMulticurve X) (r : X × ℝ → ℕ)
    (hr : ∀ p ∉ M, ∀ a ∈ multicurveStrands X p, ∀ b ∈ multicurveStrands X p, r a = r b → a = b) :
    MulticurveLink I M where
  curves := X
  transverse := hX
  Over a b := (∃ p, a ∈ multicurveStrands X p ∧ b ∈ multicurveStrands X p) ∧ r b ≤ r a
  mem_of_over _ _ h := h.1
  over_total p a ha b hb :=
    (le_total (r b) (r a)).imp (fun h => ⟨⟨p, ha, hb⟩, h⟩) fun h => ⟨⟨p, hb, ha⟩, h⟩
  over_trans a b c := by
    rintro ⟨⟨p, ha, hb⟩, h₁⟩ ⟨⟨q, hb', hc⟩, h₂⟩
    exact ⟨⟨p, ha, (hb.2.symm.trans hb'.2 : p = q) ▸ hc⟩, h₂.trans h₁⟩
  over_antisymm p hp a ha b hb h h' := hr p hp a ha b hb (le_antisymm h'.2 h.2)

section Pair

variable {c d : MarkedCurve I S M}

open Classical in
/-- The link on a pair of arcs with the first on top (`top`) or the second on top. -/
def pairLink (hc : c.loop = false) (hd : d.loop = false) (hcd : c ≠ d)
    (hic : InjOn c.toFun (Icc 0 1)) (hid : InjOn d.toFun (Icc 0 1))
    (htr : IsTransverseMulticurve ({c, d} : Multiset (MarkedCurve I S M))) (top : Bool) :
    MulticurveLink I M :=
  rankLink {c, d} htr (fun a => if (a.1.1 = c) = (top = true) then 1 else 0) fun p _ a ha b hb h =>
    injOn_strands_pair hc hd hcd hic hid p ha hb (by
      rcases eq_or_eq_of_pair a.1 with e | e <;> rcases eq_or_eq_of_pair b.1 with e' | e' <;>
        simp only [e, e'] at h ⊢ <;> exfalso <;> cases top <;> simp [hcd.symm] at h)

end Pair

end General

section Plane

attribute [local instance] Complex.finrank_real_complex_fact

open Classical in
/-- **Height at a marked point.** Two arcs from `0` to `1`, the segment and one above it in the
plane, give two classes of links: one with the ends simultaneous and one with the segment on
top at both ends. -/
theorem exists_mk_ne_mk_at_marked : ∃ X Y : MulticurveLink 𝓘(ℝ, ℂ) ({0, 1} : Set ℂ),
    X.curves = Y.curves ∧ MulticurveLinkClass.mk X ≠ MulticurveLinkClass.mk Y := by
  obtain ⟨c, d, hc, hd, hct, hdt, hsimple⟩ :=
    SimpleMulticurveClassSanity.exists_isSimpleMulticurve_two_arcs
  have hcd : c ≠ d := by
    rintro rfl
    have h := (hct (1 / 2) ⟨by norm_num, by norm_num⟩).symm.trans
      (hdt (1 / 2) ⟨by norm_num, by norm_num⟩)
    have h' := congrArg Complex.im h
    norm_num at h'
  let r : ({c, d} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1})) × ℝ → ℕ := fun a =>
    if a.1.1 = c then 1 else 0
  refine ⟨ofSimple {c, d} hsimple, rankLink {c, d} hsimple.1 r
    (fun p hp a ha b hb _ => hsimple.2.1 p hp ha hb), rfl, fun h => ?_⟩
  have hs := (allSimultaneous_iff_of_mk_eq h (p := (0 : ℂ)) (by simp)).1
    fun a ha b hb => ⟨0, ha, hb⟩
  obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq
    (Multiset.mem_cons_self c ({d} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1})))
  obtain ⟨y, hy⟩ := PlaneMarkedCurve.exists_coe_eq
    (Multiset.mem_cons_of_mem (a := d) (b := c)
      (Multiset.mem_singleton_self d : d ∈ ({d} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1}))))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hyx := hs (y, 0)
    ⟨by rw [hy, hd]; exact h0, by rw [hy, hdt 0 h0]; simp⟩ (x, 0)
    ⟨by rw [hx, hc]; exact h0, by rw [hx, hct 0 h0]; simp⟩
  have hle : r (x, 0) ≤ r (y, 0) := hyx.2
  simp only [r, hx, hy, if_true, if_neg hcd.symm] at hle
  exact absurd hle (by norm_num)

/-- A curve of the cross is horizontal: it joins `-1` and `1`. -/
def IsHor (c : MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ) : Prop :=
  c.loop = false ∧ ((c.toFun 0 = -1 ∧ c.toFun 1 = 1) ∨ (c.toFun 0 = 1 ∧ c.toFun 1 = -1))

/-- A curve of the cross is vertical: it joins `-i` and `i`. -/
def IsVer (c : MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ) : Prop :=
  c.loop = false ∧ ((c.toFun 0 = -Complex.I ∧ c.toFun 1 = Complex.I) ∨
    (c.toFun 0 = Complex.I ∧ c.toFun 1 = -Complex.I))

/-- A function with a zero product with `g` which vanishes at the ends of the interval is zero
there, when the two derivatives never vanish together. -/
theorem eq_zero_of_mul_eq_zero {g h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 1)) (h0 : h 0 = 0) (h1 : h 1 = 0)
    (hz : ∀ t ∈ Ioo (0 : ℝ) 1, g t = 0 ∨ h t = 0)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, deriv g t ≠ 0 ∨ deriv h t ≠ 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, h t = 0 := by
  intro t ht
  by_contra hne
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hh.abs
  have hpos : 0 < |h m| := lt_of_lt_of_le (abs_pos.2 hne) (hmax ht)
  have hm' : m ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hm.1 fun e => ?_, lt_of_le_of_ne hm.2 fun e => ?_⟩
    · rw [← e, h0, abs_zero] at hpos; exact lt_irrefl _ hpos
    · rw [e, h1, abs_zero] at hpos; exact lt_irrefl _ hpos
  have hnb : ∀ᶠ u in nhds m, u ∈ Ioo (0 : ℝ) 1 ∧ h u ≠ 0 :=
    (isOpen_Ioo.eventually_mem hm').and
      ((hh.continuousAt (Icc_mem_nhds hm'.1 hm'.2)).eventually_ne (abs_pos.1 hpos))
  have hgz : g =ᶠ[nhds m] fun _ => 0 := hnb.mono fun u hu => (hz u hu.1).resolve_right hu.2
  have hg' : deriv g m = 0 := by rw [hgz.deriv_eq, deriv_const]
  have hh' : deriv h m = 0 := by
    rcases lt_or_gt_of_ne (abs_pos.1 hpos) with hneg | hp
    · refine IsLocalMin.deriv_eq_zero ?_
      filter_upwards [Icc_mem_nhds hm'.1 hm'.2] with u hu
      have hu' : |h u| ≤ |h m| := hmax hu
      rw [abs_of_neg hneg] at hu'
      linarith [neg_abs_le (h u)]
    · refine IsLocalMax.deriv_eq_zero ?_
      filter_upwards [Icc_mem_nhds hm'.1 hm'.2] with u hu
      have hu' : |h u| ≤ |h m| := hmax hu
      rw [abs_of_pos hp] at hu'
      linarith [le_abs_self (h u)]
  rcases hd m hm' with h2 | h2
  · exact h2 hg'
  · exact h2 hh'

/-- The part of a curve of the plane which is seen by the real derivative. -/
theorem differentiableAt_and_deriv_ne_zero {M : Set ℂ} (c : MarkedCurve 𝓘(ℝ, ℂ) ℂ M)
    (hl : c.loop = false) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ c.toFun t ∧ deriv c.toFun t ≠ 0 := by
  have hn : MarkedCurve.domain c.loop ∈ nhds t := by
    rw [hl, PlaneMarkedCurve.domain_false]; exact Icc_mem_nhds ht.1 ht.2
  have hd : DifferentiableAt ℝ c.toFun t :=
    (((contMDiffOn_iff_contDiffOn.1 c.2.2.2.1) t
      (mem_of_mem_nhds hn)).contDiffAt hn).differentiableAt
      (by simp)
  refine ⟨hd, fun h0 => c.2.2.2.2.1 t (mem_of_mem_nhds hn) ?_⟩
  show mfderivWithin 𝓘(ℝ) 𝓘(ℝ, ℂ) c.toFun (MarkedCurve.domain c.loop) t = 0
  rw [mfderivWithin_eq_fderivWithin, fderivWithin_of_mem_nhds hn]
  refine ContinuousLinearMap.ext_ring ?_
  rw [fderiv_apply_one_eq_deriv, h0]
  rfl

/-- **A curve across the cross.** An arc between the ends of one axis, given by the coordinates
`g` along it and `h` across it, stays on it and passes once, monotonically, through the centre. -/
theorem exists_unique_zero {c : MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ} (hl : c.loop = false)
    (L K : ℂ →L[ℝ] ℝ) (hLK : ∀ z, L z = 0 → K z = 0 → z = 0)
    (hax : ∀ z ∈ cross, L z = 0 ∨ K z = 0) (hK0 : K (c.toFun 0) = 0) (hK1 : K (c.toFun 1) = 0)
    (hL0 : L (c.toFun 0) = -1) (hL1 : L (c.toFun 1) = 1) :
    (∀ t ∈ Icc (0 : ℝ) 1, K (c.toFun t) = 0) ∧
      StrictMonoOn (fun t => L (c.toFun t)) (Icc 0 1) := by
  have hc : ContinuousOn c.toFun (Icc 0 1) := by
    have h := c.2.2.2.1.continuousOn
    change ContinuousOn c.toFun (MarkedCurve.domain c.loop) at h
    rwa [hl, PlaneMarkedCurve.domain_false] at h
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, c.toFun t ∈ cross := fun t ht =>
    not_not.1 (c.2.2.2.2.2.2 t (Or.inr ht))
  have hder : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ T : ℂ →L[ℝ] ℝ,
      deriv (fun u => T (c.toFun u)) t = T (deriv c.toFun t) := fun t ht T =>
    (T.hasFDerivAt.comp_hasDerivAt t
      (differentiableAt_and_deriv_ne_zero c hl ht).1.hasDerivAt).deriv
  have hboth : ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (fun u => L (c.toFun u)) t ≠ 0 ∨ deriv (fun u => K (c.toFun u)) t ≠ 0 := by
    intro t ht
    rw [hder t ht, hder t ht, ← not_and_or]
    exact fun h => (differentiableAt_and_deriv_ne_zero c hl ht).2 (hLK _ h.1 h.2)
  have hgL : ContinuousOn (fun t => L (c.toFun t)) (Icc 0 1) := L.continuous.comp_continuousOn hc
  have hgK : ContinuousOn (fun t => K (c.toFun t)) (Icc 0 1) := K.continuous.comp_continuousOn hc
  have hK : ∀ t ∈ Icc (0 : ℝ) 1, K (c.toFun t) = 0 :=
    eq_zero_of_mul_eq_zero hgK hK0 hK1 (fun t ht => hax _ (hmem t ht)) hboth
  refine ⟨hK, ?_⟩
  have hne : ∀ t ∈ Ioo (0 : ℝ) 1, deriv (fun u => L (c.toFun u)) t ≠ 0 := fun t ht => by
    refine (hboth t ht).resolve_right (not_not.2 ?_)
    have h : (fun u => K (c.toFun u)) =ᶠ[nhds t] fun _ => 0 :=
      Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun u hu => hK u hu
    rw [h.deriv_eq, deriv_const]
  have hinj : InjOn (fun t => L (c.toFun t)) (Icc 0 1) := by
    intro a ha b hb hab
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · obtain ⟨m, hm, hm0⟩ := exists_deriv_eq_zero h (hgL.mono (Icc_subset_Icc ha.1 hb.2)) hab
      exact hne m (Ioo_subset_Ioo ha.1 hb.2 hm) hm0
    · obtain ⟨m, hm, hm0⟩ :=
        exists_deriv_eq_zero h (hgL.mono (Icc_subset_Icc hb.1 ha.2)) hab.symm
      exact hne m (Ioo_subset_Ioo hb.1 ha.2 hm) hm0
  exact hgL.strictMonoOn_of_injOn_Icc zero_le_one (by linarith) hinj

/-- A point of the cross lies on one of the axes. -/
theorem re_or_im_of_mem_cross {z : ℂ} (hz : z ∈ cross) : z.re = 0 ∨ z.im = 0 :=
  hz.elim (fun h => Or.inr h.1) fun h => Or.inl h.1

/-- A coordinate along the axis of a horizontal or vertical arc, growing from `-1` to `1`. -/
theorem exists_coordinate {c : MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ} (hc : IsHor c ∨ IsVer c) :
    ∃ L K : ℂ →L[ℝ] ℝ, (∀ z, L z = 0 → K z = 0 → z = 0) ∧ (∀ z ∈ cross, L z = 0 ∨ K z = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, K (c.toFun t) = 0) ∧
      StrictMonoOn (fun t => L (c.toFun t)) (Icc 0 1) ∧
      L (c.toFun 0) = -1 ∧ L (c.toFun 1) = 1 ∧ c.loop = false ∧
      (∀ z, K z = 0 → (IsHor c → z.im = 0) ∧ (IsVer c → z.re = 0)) := by
  have hnotboth : IsHor c → IsVer c → False := by
    rintro ⟨-, h⟩ ⟨-, h'⟩
    rcases h with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rcases h' with ⟨h0', -⟩ | ⟨h0', -⟩ <;>
      · have := congrArg Complex.re (h0.symm.trans h0')
        simp at this
  rsuffices ⟨L, K, h1, h2, hl, a, b, d, e, f⟩ : ∃ L K : ℂ →L[ℝ] ℝ,
      (∀ z, L z = 0 → K z = 0 → z = 0) ∧ (∀ z ∈ cross, L z = 0 ∨ K z = 0) ∧ c.loop = false ∧
      K (c.toFun 0) = 0 ∧ K (c.toFun 1) = 0 ∧ L (c.toFun 0) = -1 ∧ L (c.toFun 1) = 1 ∧
      (∀ z, K z = 0 → (IsHor c → z.im = 0) ∧ (IsVer c → z.re = 0))
  · exact ⟨L, K, h1, h2, (exists_unique_zero hl L K h1 h2 a b d e).1,
      (exists_unique_zero hl L K h1 h2 a b d e).2, d, e, hl, f⟩
  rcases hc with hh | hh
  · rcases hh.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨Complex.reCLM, Complex.imCLM, fun z a b => Complex.ext a b,
        fun z hz => re_or_im_of_mem_cross hz, hh.1, by simp [h0], by simp [h1], by simp [h0],
        by simp [h1], fun z hz => ⟨fun _ => hz, fun hv => (hnotboth hh hv).elim⟩⟩
    · exact ⟨-Complex.reCLM, Complex.imCLM, fun z a b => Complex.ext (by simpa using a) b,
        fun z hz => (re_or_im_of_mem_cross hz).imp (fun h => by simp [h]) id, hh.1,
        by simp [h0], by simp [h1], by simp [h0], by simp [h1],
        fun z hz => ⟨fun _ => hz, fun hv => (hnotboth hh hv).elim⟩⟩
  · rcases hh.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨Complex.imCLM, Complex.reCLM, fun z a b => Complex.ext b a,
        fun z hz => (re_or_im_of_mem_cross hz).symm, hh.1, by simp [h0], by simp [h1],
        by simp [h0], by simp [h1], fun z hz => ⟨fun hv => (hnotboth hv hh).elim, fun _ => hz⟩⟩
    · exact ⟨-Complex.imCLM, Complex.reCLM, fun z a b => Complex.ext b (by simpa using a),
        fun z hz => (re_or_im_of_mem_cross hz).symm.imp (fun h => by simp [h]) id, hh.1,
        by simp [h0], by simp [h1], by simp [h0], by simp [h1],
        fun z hz => ⟨fun hv => (hnotboth hv hh).elim, fun _ => hz⟩⟩

/-- In a homotopy of curves in the cross starting at a horizontal or vertical arc, the parameter
of the centre moves continuously. -/
theorem exists_centre_path {F : unitInterval → MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ}
    (hF : MarkedCurve.IsRegularHomotopy F) (h0 : IsHor (F 0) ∨ IsVer (F 0)) :
    ∃ t : C(unitInterval, ℝ), ∀ s, t s ∈ Ioo (0 : ℝ) 1 ∧ (F s).toFun (t s) = 0 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, (F s).toFun u = 0 → u = t s := by
  have hl0 : (F 0).loop = false := h0.elim (·.1) (·.1)
  have hall : ∀ s, IsHor (F s) ∨ IsVer (F s) := by
    intro s
    have e := hF.2.2 hl0 s
    refine h0.imp (fun h => ⟨(hF.1 s).trans h.1, ?_⟩) fun h => ⟨(hF.1 s).trans h.1, ?_⟩
    · rw [e.1, e.2]; exact h.2
    · rw [e.1, e.2]; exact h.2
  have hz : ∀ s, ∃ t ∈ Ioo (0 : ℝ) 1, (F s).toFun t = 0 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, (F s).toFun u = 0 → u = t := by
    intro s
    obtain ⟨L, K, hLK, -, hK, hmono, hL0, hL1, hl, -⟩ := exists_coordinate (hall s)
    have hc : ContinuousOn (fun t => L ((F s).toFun t)) (Icc 0 1) := by
      have h := (F s).2.2.2.1.continuousOn
      change ContinuousOn (F s).toFun (MarkedCurve.domain (F s).loop) at h
      rw [hl, PlaneMarkedCurve.domain_false] at h
      exact L.continuous.comp_continuousOn h
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Ioo zero_le_one hc
      (show (0 : ℝ) ∈ Ioo (L ((F s).toFun 0)) (L ((F s).toFun 1)) by
        rw [hL0, hL1]; norm_num)
    refine ⟨t, ht, hLK _ ht0 (hK t (Ioo_subset_Icc_self ht)), fun u hu h => ?_⟩
    exact hmono.injOn hu (Ioo_subset_Icc_self ht) (by simp only [h, map_zero]; exact ht0.symm)
  choose t ht hzero huniq using hz
  refine ⟨⟨t, ?_⟩, fun s => ⟨ht s, hzero s, huniq s⟩⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ => (F (projIcc 0 1 zero_le_one p.1)).toFun p.2)
      (Icc 0 1 ×ˢ Icc 0 1) := by
    have h := hF.2.1.continuousOn
    rwa [hl0, PlaneMarkedCurve.domain_false] at h
  let g : unitInterval → Icc (0 : ℝ) 1 := fun s => ⟨t s, Ioo_subset_Icc_self (ht s)⟩
  have hgraph : IsClosed {p : unitInterval × Icc (0 : ℝ) 1 | g p.1 = p.2} := by
    have hG : Continuous fun p : unitInterval × Icc (0 : ℝ) 1 => (F p.1).toFun p.2 := by
      have h := hcont.comp_continuous
        (f := fun p : unitInterval × Icc (0 : ℝ) 1 => ((p.1 : ℝ), (p.2 : ℝ)))
        (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩
      convert h using 1
      funext p
      simp [Function.comp, projIcc_val]
    have : {p : unitInterval × Icc (0 : ℝ) 1 | g p.1 = p.2} =
        {p | (F p.1).toFun p.2 = 0} := by
      ext p
      constructor
      · intro h
        rw [mem_ofPred_eq] at h ⊢
        rw [← h]
        exact hzero p.1
      · exact fun h => Subtype.ext (huniq p.1 p.2 p.2.2 h).symm
    rw [this]
    exact isClosed_eq hG continuous_const
  have hgc : Continuous g := by
    refine continuous_iff_isClosed.2 fun C hC => ?_
    have heq : g ⁻¹' C =
        Prod.fst '' ({p : unitInterval × Icc (0 : ℝ) 1 | g p.1 = p.2} ∩ Prod.snd ⁻¹' C) := by
      ext s
      constructor
      · exact fun h => ⟨(s, g s), ⟨rfl, h⟩, rfl⟩
      · rintro ⟨⟨s', u⟩, ⟨hu, huC⟩, rfl⟩
        show g s' ∈ C
        rw [show g s' = u from hu]
        exact huC
    rw [heq]
    exact isClosedMap_fst_of_compactSpace _ (hgraph.inter (hC.preimage continuous_snd))
  exact continuous_subtype_val.comp hgc

open Classical in
/-- The horizontal strand is on top at the centre. -/
def HorizontalOnTop (X : MulticurveLink 𝓘(ℝ, ℂ) crossᶜ) : Prop :=
  ∀ a ∈ multicurveStrands X.curves 0, ∀ b ∈ multicurveStrands X.curves 0,
    IsHor a.1.1 → IsVer b.1.1 → X.Over a b

open Classical in
/-- **Invariance of crossing data.** Homotopic links in the cross have the same strand on top. -/
theorem horizontalOnTop_iff_of_homotopic {X Y : MulticurveLink 𝓘(ℝ, ℂ) crossᶜ}
    (h : X.Homotopic Y) : HorizontalOnTop X ↔ HorizontalOnTop Y := by
  obtain ⟨e, F, rev, hF, -, hdata⟩ := h
  have hrev : ∀ (r : Bool) (t : ℝ), revParam r (revParam r t) = t := fun r t => by
    unfold revParam
    cases r <;> simp
  have htype : ∀ x : X.curves,
      (IsHor (e x).1 ↔ IsHor x.1) ∧ (IsVer (e x).1 ↔ IsVer x.1) := by
    intro x
    have hl : (F x 1).loop = x.1.loop := by rw [(hF x).1.1 1, (hF x).2.1]
    have hl' : (e x).1.loop = (F x 1).loop := by
      have heq := (hF x).2.2
      cases hl : (e x).1.loop <;> cases hr : (F x 1).loop <;> try rfl
      · exfalso
        have h0 := (F x 1).2.2.2.2.2.2 (revParam (rev x) 0) (Or.inl hr)
        change (F x 1).toFun _ ∉ crossᶜ at h0
        rw [heq] at h0
        simp only [hrev] at h0
        exact h0 ((e x).1.2.2.2.2.2.1 hl).1
      · exfalso
        have h0 := ((F x 1).2.2.2.2.2.1 hr).1
        change (F x 1).toFun 0 ∈ crossᶜ at h0
        rw [heq] at h0
        exact (e x).1.2.2.2.2.2.2 _ (Or.inl hl) h0
    cases hlx : x.1.loop
    · have he := (hF x).1.2.2 (by rw [(hF x).2.1]; exact hlx) 1
      rw [(hF x).2.1, (hF x).2.2] at he
      simp only [IsHor, IsVer, hl'.trans hl, hlx, ← he.1, ← he.2, true_and]
      unfold revParam
      cases rev x <;> simp [or_comm, and_comm]
    · simp [IsHor, IsVer, hl'.trans hl, hlx]
  have main : ∀ x y : X.curves, IsHor x.1 → IsVer y.1 →
      ∃ t u t' u' : ℝ, ((x, t) : X.curves × ℝ) ∈ multicurveStrands X.curves 0 ∧
        ((y, u) : X.curves × ℝ) ∈ multicurveStrands X.curves 0 ∧
        ((e x, t') : Y.curves × ℝ) ∈ multicurveStrands Y.curves 0 ∧
        ((e y, u') : Y.curves × ℝ) ∈ multicurveStrands Y.curves 0 ∧
        (X.Over (x, t) (y, u) ↔ Y.Over (e x, t') (e y, u')) ∧
        (∀ a ∈ multicurveStrands X.curves 0, (a.1 = x → a = (x, t)) ∧ (a.1 = y → a = (y, u))) ∧
        ∀ a ∈ multicurveStrands Y.curves 0,
          (a.1 = e x → a = (e x, t')) ∧ (a.1 = e y → a = (e y, u')) := by
    intro x y hx hy
    obtain ⟨t, ht⟩ := exists_centre_path (hF x).1 (by rw [(hF x).2.1]; exact Or.inl hx)
    obtain ⟨u, hu⟩ := exists_centre_path (hF y).1 (by rw [(hF y).2.1]; exact Or.inr hy)
    have hmem : ∀ (r : Bool) {v : ℝ}, v ∈ Icc (0 : ℝ) 1 → revParam r v ∈ Icc (0 : ℝ) 1 := by
      intro r v hv
      unfold revParam
      cases r
      · exact hv
      · exact ⟨by simp only [if_true]; linarith [hv.2], by simp only [if_true]; linarith [hv.1]⟩
    have hlx' := ((htype x).1.2 hx).1
    have hly' := ((htype y).2.2 hy).1
    have hend : ∀ (z : X.curves) (w : C(unitInterval, ℝ)),
        (∀ s, w s ∈ Ioo (0 : ℝ) 1 ∧ (F z s).toFun (w s) = 0 ∧
          ∀ v ∈ Icc (0 : ℝ) 1, (F z s).toFun v = 0 → v = w s) →
        z.1.loop = false → (e z).1.loop = false →
        ((z, w 0) : X.curves × ℝ) ∈ multicurveStrands X.curves 0 ∧
        ((e z, revParam (rev z) (w 1)) : Y.curves × ℝ) ∈ multicurveStrands Y.curves 0 ∧
        (∀ a ∈ multicurveStrands X.curves 0, a.1 = z → a = (z, w 0)) ∧
        ∀ a ∈ multicurveStrands Y.curves 0, a.1 = e z → a = (e z, revParam (rev z) (w 1)) := by
      intro z w hw hlz hlz'
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [hlz]; exact Ioo_subset_Icc_self (hw 0).1
      · have h := (hw 0).2.1
        rwa [(hF z).2.1] at h
      · rw [hlz']; exact hmem _ (Ioo_subset_Icc_self (hw 1).1)
      · have h := (hw 1).2.1
        rw [(hF z).2.2] at h
        exact h
      · rintro ⟨a, v⟩ ⟨hv, hv0⟩ rfl
        rw [hlz] at hv
        refine Prod.ext rfl ((hw 0).2.2 v hv ?_)
        rw [(hF a).2.1]
        exact hv0
      · rintro ⟨a, v⟩ ⟨hv, hv0⟩ rfl
        rw [hlz'] at hv
        refine Prod.ext rfl ?_
        rw [← (hw 1).2.2 _ (hmem (rev z) hv) ?_]
        · exact (hrev _ _).symm
        · rw [(hF z).2.2]
          simp only [hrev]
          exact hv0
    obtain ⟨hx0, hx1, hxu, hxu'⟩ := hend x t ht hx.1 hlx'
    obtain ⟨hy0, hy1, hyu, hyu'⟩ := hend y u hu hy.1 hly'
    refine ⟨t 0, u 0, revParam (rev x) (t 1), revParam (rev y) (u 1), hx0, hy0, hx1, hy1, ?_,
      fun a ha => ⟨hxu a ha, hyu a ha⟩, fun a ha => ⟨hxu' a ha, hyu' a ha⟩⟩
    have := hdata x y t u fun s => by
      rw [hx.1, hy.1, PlaneMarkedCurve.domain_false]
      exact ⟨Ioo_subset_Icc_self (ht s).1, Ioo_subset_Icc_self (hu s).1,
        (ht s).2.1.trans (hu s).2.1.symm⟩
    simpa [strandAt, normParam, hx.1, hy.1, hlx', hly'] using this
  constructor
  · intro hX a ha b hb hha hvb
    obtain ⟨x, hx⟩ := e.surjective a.1
    obtain ⟨y, hy⟩ := e.surjective b.1
    obtain ⟨t, u, t', u', h1, h2, -, -, hiff, -, huY⟩ :=
      main x y ((htype x).1.1 (hx ▸ hha)) ((htype y).2.1 (hy ▸ hvb))
    rw [(huY a ha).1 hx.symm, (huY b hb).2 hy.symm]
    exact hiff.1 (hX _ h1 _ h2 ((htype x).1.1 (hx ▸ hha)) ((htype y).2.1 (hy ▸ hvb)))
  · intro hY a ha b hb hha hvb
    obtain ⟨t, u, t', u', -, -, h3, h4, hiff, huX, -⟩ := main a.1 b.1 hha hvb
    rw [(huX a ha).1 rfl, (huX b hb).2 rfl]
    exact hiff.2 (hY _ h3 _ h4 ((htype a.1).1.2 hha) ((htype b.1).2.2 hvb))

/-- The link on the cross with the horizontal segment along `v` on top, or below. -/
def crossLink (v : ℂ) (hv : v = 1 ∨ v = -1 ∨ v = Complex.I ∨ v = -Complex.I) (hv' : v.im = 0)
    (top : Bool) : MulticurveLink 𝓘(ℝ, ℂ) crossᶜ :=
  pairLink rfl rfl (transverse_crossArc (hv := hv) hv').1 injOn_crossArc injOn_crossArc
    (transverse_crossArc (hv := hv) hv').2 top

open Classical in
/-- **Crossing data cannot change.** The two links on the cross, one with the horizontal segment
on top and one with the vertical one on top, have different classes. -/
theorem exists_mk_ne_mk_at_crossing : ∃ X Y : MulticurveLink 𝓘(ℝ, ℂ) crossᶜ,
    X.curves = Y.curves ∧ MulticurveLinkClass.mk X ≠ MulticurveLinkClass.mk Y := by
  refine ⟨crossLink 1 (Or.inl rfl) rfl true, crossLink 1 (Or.inl rfl) rfl false, rfl, fun h => ?_⟩
  have hiff : ∀ {X Y : MulticurveLink 𝓘(ℝ, ℂ) crossᶜ},
      MulticurveLinkClass.mk X = MulticurveLinkClass.mk Y →
      (HorizontalOnTop X ↔ HorizontalOnTop Y) := by
    intro X Y h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel _ _ h => exact horizontalOnTop_iff_of_homotopic h
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hX : HorizontalOnTop (crossLink 1 (Or.inl rfl) rfl true) := by
    intro a ha b hb hha _
    refine ⟨⟨0, ha, hb⟩, ?_⟩
    rcases eq_or_eq_of_pair a.1 with e | e
    · simp only [e]; split_ifs <;> norm_num
    · exfalso
      rcases hha.2 with ⟨e0, -⟩ | ⟨e0, -⟩ <;>
        · rw [e, crossArc_apply (left_mem_Icc.2 zero_le_one)] at e0
          have := congrArg Complex.re e0
          simp at this
  have hne := (transverse_crossArc (v := 1) (hv := Or.inl rfl) rfl).1
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq (Multiset.mem_cons_self
    (crossArc 1 (Or.inl rfl))
    ({crossArc Complex.I (by simp)} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ)))
  obtain ⟨y, hy⟩ := PlaneMarkedCurve.exists_coe_eq (Multiset.mem_cons_of_mem
    (b := crossArc 1 (Or.inl rfl)) (Multiset.mem_singleton_self
      (crossArc Complex.I (by simp) : MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ)))
  have hover := (hiff h).1 hX (x, 1 / 2)
    ⟨by rw [hx]; exact hhalf, by rw [hx, crossArc_apply hhalf]; norm_num⟩ (y, 1 / 2)
    ⟨by rw [hy]; exact hhalf, by rw [hy, crossArc_apply hhalf]; norm_num⟩
    (by
      rw [hx]
      exact ⟨rfl, Or.inl ⟨by rw [crossArc_apply (left_mem_Icc.2 zero_le_one)]; norm_num,
        by rw [crossArc_apply (right_mem_Icc.2 zero_le_one)]; norm_num⟩⟩)
    (by
      rw [hy]
      exact ⟨rfl, Or.inl ⟨by rw [crossArc_apply (left_mem_Icc.2 zero_le_one)]; norm_num,
        by rw [crossArc_apply (right_mem_Icc.2 zero_le_one)]; norm_num⟩⟩)
  have hle := hover.2
  simp [hx, hy, hne.symm] at hle

open Classical in
/-- **Reversing a curve.** A link on the cross is homotopic to one with the horizontal segment run
backwards and the same strand on top. -/
theorem exists_homotopic_reverse : ∃ X Y : MulticurveLink 𝓘(ℝ, ℂ) crossᶜ,
    X.curves = {crossArc 1 (Or.inl rfl), crossArc Complex.I (by simp)} ∧
      Y.curves = {crossArc (-1) (by simp), crossArc Complex.I (by simp)} ∧ X.Homotopic Y := by
  refine ⟨crossLink 1 (Or.inl rfl) rfl true, crossLink (-1) (by simp) (by simp) true, rfl, rfl, ?_⟩
  let hor := crossArc 1 (Or.inl rfl)
  let hor' := crossArc (-1) (by simp)
  let ver := crossArc Complex.I (by simp)
  have hne : hor ≠ ver := (transverse_crossArc (v := 1) (hv := Or.inl rfl) rfl).1
  have hne' : hor' ≠ ver := (transverse_crossArc (v := -1) (hv := by simp) (by simp)).1
  obtain ⟨x', hx'⟩ := PlaneMarkedCurve.exists_coe_eq
    (Multiset.mem_cons_self hor' ({ver} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ)))
  obtain ⟨y', hy'⟩ := PlaneMarkedCurve.exists_coe_eq
    (Multiset.mem_cons_of_mem (b := hor') (Multiset.mem_singleton_self ver))
  have hc' := PlaneMarkedCurve.coe_injective_of_nodup
    (m := ({hor', ver} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ))) (by simp [hne'])
  have hc := PlaneMarkedCurve.coe_injective_of_nodup
    (m := ({hor, ver} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ))) (by simp [hne])
  let g : ({hor, ver} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ)) →
      ({hor', ver} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ)) :=
    fun x => if x.1 = hor then x' else y'
  have hg : ∀ x, (g x).1 = hor' ↔ x.1 = hor := fun x => by
    simp only [g]
    split_ifs with h <;> simp [h, hx', hy', hne'.symm]
  have hgb : Function.Bijective g := by
    refine ⟨fun a b hab => hc ?_, fun z => ?_⟩
    · show a.1 = b.1
      by_cases ha : a.1 = hor
      · rw [ha, (hg b).1 (hab ▸ (hg a).2 ha)]
      · rw [(eq_or_eq_of_pair a).resolve_left ha,
          (eq_or_eq_of_pair b).resolve_left fun hb => ha ((hg a).1 (hab ▸ (hg b).2 hb))]
    · rcases eq_or_eq_of_pair z with h | h
      · obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq
          (Multiset.mem_cons_self hor ({ver} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ)))
        exact ⟨x, hc' (by simp [g, hx, hx', h])⟩
      · obtain ⟨y, hy⟩ := PlaneMarkedCurve.exists_coe_eq
          (Multiset.mem_cons_of_mem (b := hor) (Multiset.mem_singleton_self ver))
        exact ⟨y, hc' (by simp [g, hy, hy', h, hne.symm])⟩
  have hgh : ∀ x, x.1 = hor → (g x).1 = hor' := fun x h => (hg x).2 h
  have hgv : ∀ x, x.1 ≠ hor → (g x).1 = ver := fun x h =>
    (eq_or_eq_of_pair (g x)).resolve_left fun h' => h ((hg x).1 h')
  have hflip : ∀ v : ℝ, hor.toFun v = hor'.toFun (1 - v) := fun v => by
    have hv : ((projIcc (0 : ℝ) 1 zero_le_one (1 - v)) : ℝ) =
        1 - (projIcc (0 : ℝ) 1 zero_le_one v : ℝ) := by
      simp only [coe_projIcc]
      rcases le_total v 0 with h | h <;> rcases le_total v 1 with h' | h' <;>
        simp [max_def, min_def] <;> split_ifs <;> linarith
    simp only [hor, hor', crossArc, PlaneMarkedCurve.arc_toFun, hv,
      Complex.ofRealCLM_apply]
    push_cast
    ring
  have hval : ∀ (z : ({hor, ver} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ))) (v : ℝ),
      (g z).1.toFun (revParam (decide (z.1 = hor)) v) = z.1.toFun v := by
    intro z v
    by_cases e : z.1 = hor
    · rw [hgh z e, e, decide_eq_true rfl]
      exact (hflip v).symm
    · rw [hgv z e, decide_eq_false e, (eq_or_eq_of_pair z).resolve_left e]
      rfl
  refine ⟨Equiv.ofBijective g hgb, fun x _ => x.1, fun x => decide (x.1 = hor),
    fun x => ⟨?_, rfl, ?_⟩, fun s => ?_, fun x y t u h => ?_⟩
  · exact HomotopicMulticurvesSanity.isRegularHomotopy_const x.1
  · funext v
    exact (hval x v).symm
  · have e := Multiset.map_univ_coe (m := (crossLink 1 (Or.inl rfl) rfl true).curves)
    rw [e]
    exact (crossLink 1 (Or.inl rfl) rfl true).transverse
  · have hl : ∀ z : ({hor, ver} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ)),
        z.1.loop = false ∧ (g z).1.loop = false := fun z => by
      constructor
      · rcases eq_or_eq_of_pair z with e | e <;> rw [e] <;> rfl
      · rcases eq_or_eq_of_pair (g z) with e | e <;> rw [e] <;> rfl
    have hp : ∀ (z : ({hor, ver} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ))) {v : ℝ},
        v ∈ MarkedCurve.domain z.1.loop →
        (strandAt z v).2 ∈ MarkedCurve.params (strandAt z v).1.1.loop ∧
          (strandAt z v).1.1.toFun (strandAt z v).2 = z.1.toFun v ∧
          (strandAt (g z) (revParam (decide (z.1 = hor)) v)).2 ∈
            MarkedCurve.params (strandAt (g z) (revParam (decide (z.1 = hor)) v)).1.1.loop ∧
          (strandAt (g z) (revParam (decide (z.1 = hor)) v)).1.1.toFun
            (strandAt (g z) (revParam (decide (z.1 = hor)) v)).2 = z.1.toFun v := by
      intro z v hv
      rw [(hl z).1, PlaneMarkedCurve.domain_false] at hv
      have hmem : revParam (decide (z.1 = hor)) v ∈ Icc (0 : ℝ) 1 := by
        unfold revParam
        split_ifs
        · exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
        · exact hv
      have h1 : strandAt z v = (z, v) := by simp [strandAt, normParam, (hl z).1]
      have h2 : strandAt (g z) (revParam (decide (z.1 = hor)) v) =
          (g z, revParam (decide (z.1 = hor)) v) := by
        simp [strandAt, normParam, (hl z).2]
      rw [h1, h2]
      exact ⟨by rw [(hl z).1]; exact hv, rfl, by rw [(hl z).2]; exact hmem, hval z v⟩
    obtain ⟨ht0, hu0, he0⟩ := h 0
    obtain ⟨ht1, hu1, he1⟩ := h 1
    have hrank : ∀ z : ({hor, ver} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ crossᶜ)),
        (if ((g z).1 = hor') = (true = true) then 1 else 0) =
          (if (z.1 = hor) = (true = true) then 1 else 0) := fun z => by
      simp [hg z]
    constructor
    · rintro ⟨-, hr⟩
      refine ⟨⟨x.1.toFun (t 1), ⟨(hp x ht1).2.2.1, (hp x ht1).2.2.2⟩,
        ⟨(hp y hu1).2.2.1, (hp y hu1).2.2.2.trans he1.symm⟩⟩, ?_⟩
      exact (hrank y).trans_le (le_trans hr (hrank x).symm.le)
    · rintro ⟨-, hr⟩
      refine ⟨⟨x.1.toFun (t 0), ⟨(hp x ht0).1, (hp x ht0).2.1⟩,
        ⟨(hp y hu0).1, (hp y hu0).2.1.trans he0.symm⟩⟩, ?_⟩
      exact (hrank y).symm.trans_le (le_trans hr (hrank x).le)

open Classical in
/-- **A link is homotopic to itself**, here one on the segments from `0` to `1` and to `i`. -/
theorem homotopic_self_corner (X : MulticurveLink 𝓘(ℝ, ℂ) cornerMarked)
    (hX : X.curves = {cornerArc true, cornerArc false}) : X.Homotopic X := by
  have hm : ∀ x : X.curves, x.1 = cornerArc true ∨ x.1 = cornerArc false := fun x => by
    have hiff : ∀ z : MarkedCurve 𝓘(ℝ, ℂ) ℂ cornerMarked, z ∈ X.curves →
        z = cornerArc true ∨ z = cornerArc false := fun z hz => by
      rw [hX] at hz
      simpa using hz
    exact hiff _ Multiset.coe_mem
  have hinj := PlaneMarkedCurve.coe_injective_of_nodup (m := X.curves)
    (by rw [hX]; simp [cornerArc_ne])
  have hl : ∀ x : X.curves, x.1.loop = false := fun x => by
    rcases hm x with h | h <;> rw [h] <;> rfl
  refine ⟨Equiv.refl _, fun x _ => x.1, fun _ => false,
    fun x => ⟨HomotopicMulticurvesSanity.isRegularHomotopy_const x.1, rfl, by simp [revParam]⟩,
    fun s => ?_, fun x y t u h => ?_⟩
  · rw [Multiset.map_univ_coe]
    exact X.transverse
  · suffices (t 0 = t 1 ∧ u 0 = u 1) ∨ (x = y ∧ t 0 = u 0 ∧ t 1 = u 1) by
      rcases this with ⟨e1, e2⟩ | ⟨rfl, e1, e2⟩
      · simp [revParam, e1, e2]
      · have hs : ∀ s, strandAt x (t s) ∈ multicurveStrands X.curves (x.1.toFun (t s)) :=
          fun s => by
            obtain ⟨ht, -, -⟩ := h s
            rw [hl x, PlaneMarkedCurve.domain_false] at ht
            simp only [strandAt, normParam, hl x, Bool.false_eq_true, if_false]
            exact ⟨by rw [hl x]; exact ht, rfl⟩
        simp only [revParam, Bool.false_eq_true, if_false, Equiv.refl_apply, ← e1, ← e2]
        exact ⟨fun _ => (X.over_total _ _ (hs 1) _ (hs 1)).elim id id,
          fun _ => (X.over_total _ _ (hs 0) _ (hs 0)).elim id id⟩
    by_cases hxy : x = y
    · subst hxy
      refine Or.inr ⟨rfl, ?_, ?_⟩ <;>
        · rcases hm x with e | e
          all_goals
            first
            | (obtain ⟨ht, hu, he⟩ := h 0
               rw [hl x, PlaneMarkedCurve.domain_false] at ht hu
               simp only [e] at he
               exact injOn_cornerArc _ ht hu he)
            | (obtain ⟨ht, hu, he⟩ := h 1
               rw [hl x, PlaneMarkedCurve.domain_false] at ht hu
               simp only [e] at he
               exact injOn_cornerArc _ ht hu he)
    · have hzero : ∀ s, t s = 0 ∧ u s = 0 := fun s => by
        obtain ⟨ht, hu, he⟩ := h s
        rw [hl x, PlaneMarkedCurve.domain_false] at ht
        rw [hl y, PlaneMarkedCurve.domain_false] at hu
        rcases hm x with e | e <;> rcases hm y with e' | e'
        · exact absurd (hinj (e.trans e'.symm)) hxy
        · simp only [e, e'] at he
          exact eq_zero_of_cornerArc_eq ht hu he
        · simp only [e, e'] at he
          exact (eq_zero_of_cornerArc_eq hu ht he.symm).symm
        · exact absurd (hinj (e.trans e'.symm)) hxy
      exact Or.inl ⟨by rw [(hzero 0).1, (hzero 1).1], by rw [(hzero 0).2, (hzero 1).2]⟩

end Plane

section SwappedEnds

attribute [local instance] Complex.finrank_real_complex_fact

open SwappedEnds

/-- Where the direction of a vector of the closed right half-plane lies on the semicircle. -/
def endAngle (v : ℂ) : ℝ := v.im / ‖v‖

/-- Of such vectors it determines the ray. -/
theorem sameRay_of_endAngle_eq {v w : ℂ} (hv : 0 ≤ v.re) (hw : 0 ≤ w.re) (hv0 : v ≠ 0)
    (hw0 : w ≠ 0) (h : endAngle v = endAngle w) : SameRay ℝ v w := by
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw0
  refine sameRay_iff_norm_smul_eq.2 ?_
  have him : v.im * ‖w‖ = w.im * ‖v‖ := (div_eq_div_iff hnv.ne' hnw.ne').1 h
  have e1 := Complex.sq_norm v
  have e2 := Complex.sq_norm w
  rw [Complex.normSq_apply] at e1 e2
  have hsq : (v.re * ‖w‖) ^ 2 = (w.re * ‖v‖) ^ 2 := by
    linear_combination (-‖w‖ ^ 2) * e1 + ‖v‖ ^ 2 * e2 - (v.im * ‖w‖ + w.im * ‖v‖) * him
  have hre : v.re * ‖w‖ = w.re * ‖v‖ :=
    (pow_left_inj₀ (mul_nonneg hv hnw.le) (mul_nonneg hw hnv.le) two_ne_zero).1 hsq
  apply Complex.ext <;> simp <;> linarith

/-- The velocity of an arc of the plane at an end is the derivative within the interval. -/
theorem velocity_eq {M : Set ℂ} {c : MarkedCurve 𝓘(ℝ, ℂ) ℂ M} (hl : c.loop = false) {t : ℝ}
    (ht : t = 0 ∨ t = 1) :
    c.outward t = (if t = 1 then -1 else 1 : ℝ) • derivWithin c.toFun (Icc 0 1) t ∧
      derivWithin c.toFun (Icc 0 1) t ≠ 0 := by
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
  have hd : MarkedCurve.domain c.loop = Icc (0 : ℝ) 1 := by
    rw [hl, PlaneMarkedCurve.domain_false]
  have hv : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, ℂ) c.toFun (MarkedCurve.domain c.loop) t (1 : ℝ) =
      derivWithin c.toFun (Icc 0 1) t := by
    rw [hd, mfderivWithin_eq_fderivWithin]
    rfl
  refine ⟨?_, fun h => c.2.2.2.2.1 t
    (show t ∈ MarkedCurve.domain c.loop by rw [hd]; exact htI)
    (ContinuousLinearMap.ext_ring (hv.trans h))⟩
  rcases ht with rfl | rfl
  · rw [if_neg zero_ne_one, one_smul]
    exact (if_neg zero_ne_one).trans hv
  · rw [if_pos rfl, neg_one_smul]
    exact (if_pos rfl).trans (congrArg (fun v : ℂ => -v) hv)

/-- An arc leaves `0` into the closed right half-plane. -/
theorem re_outward_nonneg {c : MarkedCurve 𝓘(ℝ, ℂ) ℂ swapMarked} (hl : c.loop = false) {t : ℝ}
    (ht : t = 0 ∨ t = 1) (h0 : c.toFun t = 0) : c.outward t ≠ 0 ∧ 0 ≤ (c.outward t).re := by
  obtain ⟨hout, hne⟩ := velocity_eq hl ht
  rw [hout]
  refine ⟨smul_ne_zero (by split_ifs <;> norm_num) hne, ?_⟩
  have hc : ContDiffOn ℝ ∞ c.toFun (Icc 0 1) := by
    have h := contMDiffOn_iff_contDiffOn.1 c.2.2.2.1
    change ContDiffOn ℝ ∞ c.toFun (MarkedCurve.domain c.loop) at h
    rwa [hl, PlaneMarkedCurve.domain_false] at h
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
  have hmin : IsLocalMinOn (fun u => (c.toFun u).re) (Icc 0 1) t := by
    have hn : {u : ℝ | u ≠ 1 - t} ∈ nhdsWithin t (Icc 0 1) :=
      mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (by
        rcases ht with rfl | rfl <;> norm_num))
    filter_upwards [hn, self_mem_nhdsWithin] with u hu hI
    rw [h0]
    show (0 : ℝ) ≤ (c.toFun u).re
    rcases eq_or_ne u t with rfl | hut
    · rw [h0]; rfl
    · refine le_of_lt (not_le.1 fun h => c.2.2.2.2.2.2 u (Or.inr ?_) (Or.inl h))
      rcases ht with rfl | rfl
      · exact ⟨lt_of_le_of_ne hI.1 (Ne.symm hut), lt_of_le_of_ne hI.2 (by simpa using hu)⟩
      · exact ⟨lt_of_le_of_ne hI.1 (Ne.symm (by simpa using hu)), lt_of_le_of_ne hI.2 hut⟩
  have hf : HasDerivWithinAt (fun u => (c.toFun u).re)
      (derivWithin c.toFun (Icc 0 1) t).re (Icc 0 1) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
      ((hc t htI).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hseg : segment ℝ t (1 - t) ⊆ Icc (0 : ℝ) 1 :=
    (convex_Icc 0 1).segment_subset htI ⟨by linarith [htI.2], by linarith [htI.1]⟩
  have h := hmin.hasFDerivWithinAt_nonneg hf.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hseg)
  simp at h
  rcases ht with rfl | rfl
  · simpa using h
  · simp only [if_true, Complex.smul_re, smul_eq_mul]
    linarith

open Classical in
/-- The strands at `0` which end at `1 + i` leave it above those which end at `1 - i`. -/
def EndsInOrder (X : MulticurveLink 𝓘(ℝ, ℂ) swapMarked) : Prop :=
  ∀ a ∈ multicurveStrands X.curves (0 : ℂ), ∀ b ∈ multicurveStrands X.curves (0 : ℂ),
    a.1.1.toFun (1 - a.2) = 1 + Complex.I → b.1.1.toFun (1 - b.2) = 1 - Complex.I →
    endAngle (b.1.1.outward b.2) < endAngle (a.1.1.outward a.2)

open Classical in
/-- **The order of the ends at a marked point cannot change**: during a homotopy of links the ends
at `0` keep their order, so a crossing next to `0` is neither created nor removed. -/
theorem endsInOrder_iff_of_homotopic {X Y : MulticurveLink 𝓘(ℝ, ℂ) swapMarked}
    (h : X.Homotopic Y) : EndsInOrder X ↔ EndsInOrder Y := by
  obtain ⟨e, F, rev, hF, htr, -⟩ := h
  have h0M : (0 : ℂ) ∈ swapMarked := Or.inl le_rfl
  have hrev : ∀ (r : Bool) (t : ℝ), revParam r (revParam r t) = t := fun r t => by
    unfold revParam
    cases r <;> simp
  have hend : ∀ (r : Bool) (t : ℝ), t = 0 ∨ t = 1 →
      (revParam r t = 0 ∨ revParam r t = 1) ∧ 1 - revParam r t = revParam r (1 - t) := by
    intro r t ht
    unfold revParam
    cases r <;> rcases ht with rfl | rfl <;> simp
  have hsame : ∀ x : X.curves, x.1.loop = (e x).1.loop := fun x => by
    rw [← (hF x).2.1, (hF x).1.1 1 |>.symm]
    have heq := (hF x).2.2
    cases hl : (e x).1.loop <;> cases hr : (F x 1).loop <;> try rfl
    · exfalso
      refine (F x 1).2.2.2.2.2.2 (revParam (rev x) 0) (Or.inl hr) ?_
      show (F x 1).toFun _ ∈ swapMarked
      rw [heq]
      simp only [hrev]
      exact ((e x).1.2.2.2.2.2.1 hl).1
    · exfalso
      have h0 := ((F x 1).2.2.2.2.2.1 hr).1
      change (F x 1).toFun 0 ∈ swapMarked at h0
      rw [heq] at h0
      exact (e x).1.2.2.2.2.2.2 _ (Or.inl hl) h0
  have hfix : ∀ (x : X.curves) (t : ℝ), x.1.loop = false → t = 0 ∨ t = 1 →
      ∀ s, (F x s).toFun t = x.1.toFun t := by
    intro x t hl ht s
    have h0 := (hF x).1.2.2 (by rw [(hF x).2.1]; exact hl) s
    rcases ht with rfl | rfl
    · exact h0.1.trans (by rw [(hF x).2.1])
    · exact h0.2.trans (by rw [(hF x).2.1])
  have hloopF : ∀ (x : X.curves) s, x.1.loop = false → (F x s).loop = false := fun x s hl =>
    ((hF x).1.1 s).trans (by rw [(hF x).2.1]; exact hl)
  have hval : ∀ (x : X.curves) (t : ℝ), x.1.loop = false → t = 0 ∨ t = 1 →
      (e x).1.toFun (revParam (rev x) t) = x.1.toFun t := fun x t hl ht => by
    rw [← hfix x t hl ht 1, (hF x).2.2]
  have hlast : ∀ (x : X.curves) (t : ℝ), x.1.loop = false → t = 0 ∨ t = 1 →
      (F x 1).outward t = (e x).1.outward (revParam (rev x) t) := by
    intro x t hl ht
    have hl' : (e x).1.loop = false := (hsame x).symm.trans hl
    rw [(velocity_eq (hloopF x 1 hl) ht).1, (velocity_eq hl' (hend _ t ht).1).1, (hF x).2.2]
    cases rev x
    · simp [revParam]
    · simp only [revParam, if_true]
      have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
      have hI : MapsTo (fun u : ℝ => 1 - u) (Icc (0 : ℝ) 1) (Icc 0 1) :=
        fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hd : ContDiffOn ℝ ∞ (e x).1.toFun (Icc 0 1) := by
        have h := contMDiffOn_iff_contDiffOn.1 (e x).1.2.2.2.1
        change ContDiffOn ℝ ∞ (e x).1.toFun (MarkedCurve.domain (e x).1.loop) at h
        rwa [hl', PlaneMarkedCurve.domain_false] at h
      have hcomp : HasDerivWithinAt (fun u => (e x).1.toFun (1 - u))
          ((-1 : ℝ) • derivWithin (e x).1.toFun (Icc 0 1) (1 - t)) (Icc 0 1) t :=
        ((hd _ (hI htI)).differentiableWithinAt (by simp)).hasDerivWithinAt.scomp t
          (((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt) hI
      rw [hcomp.derivWithin (uniqueDiffOn_Icc zero_lt_one t htI)]
      rcases ht with rfl | rfl <;> simp
  have hcont : ∀ (x : X.curves) (t : ℝ), x.1.loop = false → t = 0 ∨ t = 1 →
      Continuous fun s : unitInterval => (F x s).outward t := by
    intro x t hl ht
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
    let G : ℝ × ℝ → ℂ := fun p => (F x (projIcc 0 1 zero_le_one p.1)).toFun p.2
    have hG : ContDiffOn ℝ ∞ G (Icc 0 1 ×ˢ Icc 0 1) := by
      have h := contMDiffOn_iff_contDiffOn.1 (hF x).1.2.1
      rwa [hloopF x 0 hl, PlaneMarkedCurve.domain_false] at h
    have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)
    have hD := hG.continuousOn_fderivWithin hu (by simp)
    have heq : ∀ s : unitInterval, derivWithin (F x s).toFun (Icc 0 1) t =
        fderivWithin ℝ G (Icc 0 1 ×ˢ Icc 0 1) ((s : ℝ), t) (0, 1) := by
      intro s
      have hs : (fun u => G ((s : ℝ), u)) = (F x s).toFun := by
        funext u
        simp only [G, projIcc_val]
      rw [← hs]
      exact (((hG ((s : ℝ), t) ⟨s.2, htI⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
        |>.comp_hasDerivWithinAt t ((hasDerivAt_const t (s : ℝ)).prodMk
          (hasDerivAt_id' t)).hasDerivWithinAt fun u hu => ⟨s.2, hu⟩).derivWithin
        (uniqueDiffOn_Icc zero_lt_one t htI)
    have hder : Continuous fun s : unitInterval =>
        fderivWithin ℝ G (Icc 0 1 ×ˢ Icc 0 1) ((s : ℝ), t) (0, 1) :=
      (hD.comp_continuous (f := fun s : unitInterval => ((s : ℝ), t))
        (continuous_subtype_val.prodMk continuous_const) fun s => ⟨s.2, htI⟩).clm_apply
        continuous_const
    simp only [fun s => (velocity_eq (hloopF x s hl) ht).1, heq]
    exact hder.const_smul (if t = 1 then -1 else 1 : ℝ)
  have core : ∀ (x y : X.curves) (t u : ℝ), x ≠ y → x.1.loop = false → y.1.loop = false →
      t = 0 ∨ t = 1 → u = 0 ∨ u = 1 → x.1.toFun t = 0 → y.1.toFun u = 0 →
      (endAngle (y.1.outward u) < endAngle (x.1.outward t) ↔
        endAngle ((e y).1.outward (revParam (rev y) u)) <
          endAngle ((e x).1.outward (revParam (rev x) t))) := by
    intro x y t u hxy hlx hly ht hu hx0 hy0
    let D : unitInterval → ℝ :=
      fun s => endAngle ((F x s).outward t) - endAngle ((F y s).outward u)
    have hzero : ∀ (z : X.curves) (w : ℝ), z.1.loop = false → w = 0 ∨ w = 1 → z.1.toFun w = 0 →
        ∀ s, (F z s).outward w ≠ 0 ∧ 0 ≤ ((F z s).outward w).re := fun z w hl hw hz s =>
      re_outward_nonneg (hloopF z s hl) hw ((hfix z w hl hw s).trans hz)
    have hD : Continuous D := by
      have hA : ∀ (z : X.curves) (w : ℝ), z.1.loop = false → w = 0 ∨ w = 1 → z.1.toFun w = 0 →
          Continuous fun s => endAngle ((F z s).outward w) := fun z w hl hw hz =>
        (Complex.continuous_im.comp (hcont z w hl hw)).div (hcont z w hl hw).norm
          fun s => norm_ne_zero_iff.2 (hzero z w hl hw hz s).1
      exact (hA x t hlx ht hx0).sub (hA y u hly hu hy0)
    have hne : ∀ s, D s ≠ 0 := by
      intro s hs
      have hray := sameRay_of_endAngle_eq (hzero x t hlx ht hx0 s).2 (hzero y u hly hu hy0 s).2
        (hzero x t hlx ht hx0 s).1 (hzero y u hly hu hy0 s).1 (sub_eq_zero.1 hs)
      set m := Finset.univ.val.map fun z => F z s with hm
      obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : m, a ≠ b ∧ a.1 = F x s ∧ b.1 = F y s := by
        by_cases hF' : F x s = F y s
        · obtain ⟨a, b, hab, ha, hb⟩ := PlaneMarkedCurve.exists_ne_coe_eq (a := F x s) (m := m) (by
            rw [hm, Multiset.count_map]
            refine le_trans (le_of_eq (Finset.card_pair hxy).symm) ?_
            refine Multiset.card_le_card
              (Multiset.le_iff_subset (Finset.nodup _) |>.2 fun z hz => ?_)
            rcases Finset.mem_insert.1 (show z ∈ ({x, y} : Finset _) from hz) with rfl | hz
            · simp
            · rw [Finset.mem_singleton.1 hz]; simp [hF'])
          exact ⟨a, b, hab, ha, hb.trans hF'⟩
        · obtain ⟨a, ha⟩ := PlaneMarkedCurve.exists_coe_eq
            (show F x s ∈ m from Multiset.mem_map.2 ⟨x, Finset.mem_univ x, rfl⟩)
          obtain ⟨b, hb⟩ := PlaneMarkedCurve.exists_coe_eq
            (show F y s ∈ m from Multiset.mem_map.2 ⟨y, Finset.mem_univ y, rfl⟩)
          exact ⟨a, b, fun e => hF' (ha.symm.trans (e ▸ hb)), ha, hb⟩
      have hstr : ∀ (z : X.curves) (c : m) (w : ℝ), c.1 = F z s → z.1.loop = false →
          w = 0 ∨ w = 1 → z.1.toFun w = 0 → (c, w) ∈ multicurveStrands m (0 : ℂ) := by
        intro z c w hc hl hw hz
        refine ⟨?_, ?_⟩
        · rw [hc, hloopF z s hl]
          show w ∈ Icc (0 : ℝ) 1
          rcases hw with rfl | rfl <;> norm_num
        · rw [hc]; exact (hfix z w hl hw s).trans hz
      refine ((htr s 0).1 _ (hstr x a t ha hlx ht hx0) _ (hstr y b u hb hly hu hy0)
        fun e => hab (congrArg Prod.fst e)).1 h0M ?_
      simpa [ha, hb] using hray
    have hsign : 0 < D 0 ↔ 0 < D 1 := by
      have key : ∀ p q, 0 < D p → 0 < D q := fun p q hp => by
        by_contra hq
        obtain ⟨r, hr⟩ := intermediate_value_univ q p hD ⟨not_lt.1 hq, hp.le⟩
        exact hne r hr
      exact ⟨key 0 1, key 1 0⟩
    have hD0 : D 0 = endAngle (x.1.outward t) - endAngle (y.1.outward u) := by
      simp only [D, (hF x).2.1, (hF y).2.1]
    have hD1 : D 1 = endAngle ((e x).1.outward (revParam (rev x) t)) -
        endAngle ((e y).1.outward (revParam (rev y) u)) := by
      simp only [D, hlast x t hlx ht, hlast y u hly hu]
    rw [hD0, hD1, sub_pos, sub_pos] at hsign
    exact hsign
  have hdistinct : ∀ {Z : MulticurveLink 𝓘(ℝ, ℂ) swapMarked} {a b : Z.curves × ℝ},
      a ∈ multicurveStrands Z.curves (0 : ℂ) → b ∈ multicurveStrands Z.curves (0 : ℂ) →
      a.1.1.toFun (1 - a.2) = 1 + Complex.I → b.1.1.toFun (1 - b.2) = 1 - Complex.I →
      a.1 ≠ b.1 := by
    rintro Z ⟨z, t⟩ ⟨z', u⟩ ha hb hae hbe (rfl : z = z')
    obtain ⟨-, ht⟩ := eq_end_of_mem z.1 ha.1 (ha.2 ▸ h0M)
    obtain ⟨-, hu⟩ := eq_end_of_mem z.1 hb.1 (hb.2 ▸ h0M)
    have ha2 : z.1.toFun t = 0 := ha.2
    have hb2 : z.1.toFun u = 0 := hb.2
    rcases ht with rfl | rfl <;> rcases hu with rfl | rfl <;>
      simp [hb2, Complex.ext_iff] at hae hbe <;> simp [hae, Complex.ext_iff] at * <;>
      linarith
  have hparams : ∀ {c : MarkedCurve 𝓘(ℝ, ℂ) ℂ swapMarked} {t : ℝ}, c.loop = false →
      t = 0 ∨ t = 1 → t ∈ MarkedCurve.params c.loop := by
    intro c t hl ht
    rw [hl]
    show t ∈ Icc (0 : ℝ) 1
    rcases ht with rfl | rfl <;> norm_num
  constructor
  · intro hX a ha b hb hae hbe
    obtain ⟨x, hx⟩ := e.surjective a.1
    obtain ⟨y, hy⟩ := e.surjective b.1
    have hxy : x ≠ y := fun h => hdistinct ha hb hae hbe (by rw [← hx, ← hy, h])
    obtain ⟨hla, hta⟩ := eq_end_of_mem a.1.1 ha.1 (ha.2 ▸ h0M)
    obtain ⟨hlb, htb⟩ := eq_end_of_mem b.1.1 hb.1 (hb.2 ▸ h0M)
    have hlx : x.1.loop = false := (hsame x).trans (by rw [hx]; exact hla)
    have hly : y.1.loop = false := (hsame y).trans (by rw [hy]; exact hlb)
    have hta' := (hend (rev x) _ hta).1
    have htb' := (hend (rev y) _ htb).1
    have hx0 : x.1.toFun (revParam (rev x) a.2) = 0 := by
      rw [← hval x _ hlx hta', hrev, hx]; exact ha.2
    have hy0 : y.1.toFun (revParam (rev y) b.2) = 0 := by
      rw [← hval y _ hly htb', hrev, hy]; exact hb.2
    have hxe : x.1.toFun (1 - revParam (rev x) a.2) = 1 + Complex.I := by
      rw [(hend _ _ hta).2, ← hval x _ hlx
        ((hend (rev x) (1 - a.2) (by rcases hta with h | h <;> simp [h])).1), hrev, hx]
      exact hae
    have hye : y.1.toFun (1 - revParam (rev y) b.2) = 1 - Complex.I := by
      rw [(hend _ _ htb).2, ← hval y _ hly
        ((hend (rev y) (1 - b.2) (by rcases htb with h | h <;> simp [h])).1), hrev, hy]
      exact hbe
    have := (core x y _ _ hxy hlx hly hta' htb' hx0 hy0).1
      (hX (x, revParam (rev x) a.2) ⟨hparams hlx hta', hx0⟩ (y, revParam (rev y) b.2)
        ⟨hparams hly htb', hy0⟩ hxe hye)
    rwa [hrev, hrev, hx, hy] at this
  · intro hY a ha b hb hae hbe
    have hxy := hdistinct ha hb hae hbe
    obtain ⟨hla, hta⟩ := eq_end_of_mem a.1.1 ha.1 (ha.2 ▸ h0M)
    obtain ⟨hlb, htb⟩ := eq_end_of_mem b.1.1 hb.1 (hb.2 ▸ h0M)
    refine (core a.1 b.1 a.2 b.2 hxy hla hlb hta htb ha.2 hb.2).2 (hY
      (e a.1, revParam (rev a.1) a.2)
      ⟨hparams ((hsame a.1).symm.trans hla) (hend _ _ hta).1, ?_⟩
      (e b.1, revParam (rev b.1) b.2)
      ⟨hparams ((hsame b.1).symm.trans hlb) (hend _ _ htb).1, ?_⟩ ?_ ?_)
    · show (e a.1).1.toFun _ = 0
      rw [hval a.1 _ hla hta]; exact ha.2
    · show (e b.1).1.toFun _ = 0
      rw [hval b.1 _ hlb htb]; exact hb.2
    · show (e a.1).1.toFun (1 - revParam (rev a.1) a.2) = _
      rw [(hend _ _ hta).2, hval a.1 _ hla (by rcases hta with h | h <;> simp [h])]
      exact hae
    · show (e b.1).1.toFun (1 - revParam (rev b.1) b.2) = _
      rw [(hend _ _ htb).2, hval b.1 _ hlb (by rcases htb with h | h <;> simp [h])]
      exact hbe

/-- The order of the ends is an invariant of the class. -/
theorem endsInOrder_iff_of_mk_eq {X Y : MulticurveLink 𝓘(ℝ, ℂ) swapMarked}
    (h : MulticurveLinkClass.mk X = MulticurveLinkClass.mk Y) :
    EndsInOrder X ↔ EndsInOrder Y := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact endsInOrder_iff_of_homotopic h
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

open Classical in
/-- **Crossings are not created.** Two arcs which meet only at their common end and two which
leave it in the reverse order and cross once have different classes, whatever lies on top. -/
theorem mk_ne_mk_swap (X Y : MulticurveLink 𝓘(ℝ, ℂ) swapMarked)
    (hX : X.curves = {swapArc 0 true, swapArc 0 false})
    (hY : Y.curves = {swapArc 1 true, swapArc 1 false}) :
    MulticurveLinkClass.mk X ≠ MulticurveLinkClass.mk Y := by
  intro h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hin : EndsInOrder X := by
    intro a ha b hb hae hbe
    have key : ∀ {c : X.curves × ℝ}, c ∈ multicurveStrands X.curves (0 : ℂ) →
        ∃ first, c.2 = 0 ∧ c.1.1 = swapArc 0 first := by
      rintro ⟨z, t⟩ ⟨ht, hz⟩
      obtain ⟨first, e⟩ : ∃ first, z.1 = swapArc 0 first := by
        have hall : ∀ c ∈ X.curves, ∃ first, c = swapArc 0 first := fun c hc => by
          rw [hX] at hc
          rcases Multiset.mem_cons.1 hc with h | h
          · exact ⟨true, h⟩
          · exact ⟨false, Multiset.mem_singleton.1 h⟩
        exact hall _ Multiset.coe_mem
      simp only [e] at ht hz
      rw [swapArc_apply _ _ ht] at hz
      refine ⟨first, ?_, e⟩
      have := congrArg Complex.re hz
      rwa [(re_im_swapPath _ _ _).1] at this
    obtain ⟨f, hf0, hf⟩ := key ha
    obtain ⟨g, hg0, hg⟩ := key hb
    rw [hf, hf0, sub_zero, (swapArc_ends _ _).2] at hae
    rw [hg, hg0, sub_zero, (swapArc_ends _ _).2] at hbe
    obtain rfl : f = true := by
      cases f <;> [(simp [endSide, Complex.ext_iff] at hae; norm_num at hae); rfl]
    obtain rfl : g = false := by
      cases g <;> [rfl; (simp [endSide, Complex.ext_iff] at hbe; norm_num at hbe)]
    rw [hf, hg, hf0, hg0, outward_swapArc _ _ h0, outward_swapArc _ _ h0]
    norm_num [endAngle, endSide, Complex.norm_def, Complex.normSq_apply]
    have h2 := inv_pos.2 (Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2))
    rw [neg_div, one_div]
    linarith
  have hmem : ∀ first, ∃ z : Y.curves, z.1 = swapArc 1 first := fun first =>
    PlaneMarkedCurve.exists_coe_eq (by rw [hY]; cases first <;> simp)
  obtain ⟨x, hx⟩ := hmem true
  obtain ⟨y, hy⟩ := hmem false
  have := (endsInOrder_iff_of_mk_eq h).1 hin (x, 0)
    ⟨by rw [hx]; exact h0, by rw [hx]; exact (swapArc_ends _ _).1⟩ (y, 0)
    ⟨by rw [hy]; exact h0, by rw [hy]; exact (swapArc_ends _ _).1⟩
    (by rw [hx, sub_zero, (swapArc_ends _ _).2]; simp [endSide])
    (by rw [hy, sub_zero, (swapArc_ends _ _).2]; simp [endSide, sub_eq_add_neg])
  rw [hx, hy, outward_swapArc _ _ h0, outward_swapArc _ _ h0] at this
  norm_num [endAngle, endSide, Complex.norm_def, Complex.normSq_apply] at this
  have h2 := inv_pos.2 (Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2))
  rw [neg_div, one_div] at this
  linarith

/-- The curves of a simple multicurve of two arcs, in the link which it gives. -/
theorem curves_ofSimple_swap {r : ℝ} (hr : r < 1 / 2) :
    (ofSimple _ (simple_swap hr)).curves = {swapArc r true, swapArc r false} := rfl

open Classical in
/-- **Simultaneous ends all along.** A family of simple multicurves of arcs is a homotopy of the
links which they give. -/
theorem homotopic_ofSimple {M : Set ℂ} {X Y : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ M)}
    (hX : IsSimpleMulticurve X) (hY : IsSimpleMulticurve Y) (e : X ≃ Y)
    (F : X → unitInterval → MarkedCurve 𝓘(ℝ, ℂ) ℂ M)
    (hlX : ∀ x : X, x.1.loop = false) (hlY : ∀ y : Y, y.1.loop = false)
    (hF : ∀ x, MarkedCurve.IsRegularHomotopy (F x) ∧ F x 0 = x.1 ∧ F x 1 = (e x).1)
    (htr : ∀ s, IsTransverseMulticurve (Finset.univ.val.map fun x => F x s)) :
    (ofSimple X hX).Homotopic (ofSimple Y hY) := by
  refine ⟨e, F, fun _ => false, fun x => ⟨(hF x).1, (hF x).2.1, ?_⟩, htr, fun x y t u h => ?_⟩
  · rw [(hF x).2.2]
    funext t
    simp only [revParam, Bool.false_eq_true, if_false]
    rfl
  · have hstr : ∀ {Z : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ M)} (z : Z), z.1.loop = false →
        ∀ w ∈ Icc (0 : ℝ) 1, strandAt z w ∈ multicurveStrands Z (z.1.toFun w) := by
      intro Z z hl w hw
      simp only [strandAt, normParam, hl, Bool.false_eq_true, if_false]
      exact ⟨by rw [hl]; exact hw, rfl⟩
    have hd : ∀ (z : X) (w : ℝ), w ∈ MarkedCurve.domain z.1.loop → w ∈ Icc (0 : ℝ) 1 := by
      intro z w hw
      rwa [hlX z, PlaneMarkedCurve.domain_false] at hw
    obtain ⟨ht0, hu0, he0⟩ := h 0
    obtain ⟨ht1, hu1, he1⟩ := h 1
    rw [(hF x).2.1, (hF y).2.1] at he0
    rw [(hF x).2.2, (hF y).2.2] at he1
    simp only [revParam, Bool.false_eq_true, if_false]
    exact ⟨fun _ => ⟨_, hstr (e x) (hlY _) _ (hd x _ ht1),
        he1 ▸ hstr (e y) (hlY _) _ (hd y _ hu1)⟩,
      fun _ => ⟨_, hstr x (hlX _) _ (hd x _ ht0), he0 ▸ hstr y (hlX _) _ (hd y _ hu0)⟩⟩

open Classical in
/-- **A homotopy which moves.** Two arcs from a common end are bent, staying apart, and give the
same class with their ends simultaneous all the time. -/
theorem exists_homotopic_moving : ∃ X Y : MulticurveLink 𝓘(ℝ, ℂ) swapMarked,
    X.curves = {swapArc 0 true, swapArc 0 false} ∧
      Y.curves = {swapArc (1 / 4) true, swapArc (1 / 4) false} ∧ X.Homotopic Y := by
  refine ⟨ofSimple _ (simple_swap (r := 0) (by norm_num)),
    ofSimple _ (simple_swap (r := 1 / 4) (by norm_num)), rfl, rfl, ?_⟩
  obtain ⟨e, he⟩ := exists_equiv_pair (swapArc_ne 0) (swapArc_ne (1 / 4))
  refine homotopic_ofSimple _ _ e
    (fun x s => swapArc (0 + (s : ℝ) * (1 / 4 - 0)) (decide (x.1 = swapArc 0 true)))
    (fun x => ?_) (fun y => ?_)
    (fun x => ⟨isRegularHomotopy_swap 0 (1 / 4) _, ?_, ?_⟩) fun s => ?_
  · rcases eq_or_eq_of_pair x with h | h <;> rw [h] <;> rfl
  · rcases eq_or_eq_of_pair y with h | h <;> rw [h] <;> rfl
  · rcases eq_or_eq_of_pair x with h | h <;> simp [h, (swapArc_ne 0).symm]
  · rw [he x]
    by_cases h : x.1 = swapArc 0 true <;> simp [h]
  · have hr : (0 : ℝ) + (s : ℝ) * (1 / 4 - 0) < 1 / 2 := by linarith [s.2.2]
    convert transverse_swap (Or.inl hr) using 1
    refine (Multiset.map_univ _ fun c => swapArc (0 + (s : ℝ) * (1 / 4 - 0))
      (decide (c = swapArc 0 true))).trans ?_
    simp [(swapArc_ne 0).symm]

/-- A homotopy which moves identifies two different links in the classes. -/
theorem exists_mk_eq_mk_moving : ∃ X Y : MulticurveLink 𝓘(ℝ, ℂ) swapMarked,
    X.curves ≠ Y.curves ∧ MulticurveLinkClass.mk X = MulticurveLinkClass.mk Y := by
  obtain ⟨X, Y, hX, hY, h⟩ := exists_homotopic_moving
  refine ⟨X, Y, fun e => ?_, Quot.sound h⟩
  rw [hX, hY] at e
  have hm : swapArc 0 true ∈ ({swapArc (1 / 4) true, swapArc (1 / 4) false} :
      Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ swapMarked)) := e ▸ Multiset.mem_cons_self _ _
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases Multiset.mem_cons.1 hm with h | h
  all_goals
    first
    | (have := congrArg (fun c => (MarkedCurve.toFun c (1 / 2)).im) h)
    | (have := congrArg (fun c => (MarkedCurve.toFun c (1 / 2)).im) (Multiset.mem_singleton.1 h))
    simp only [swapArc_apply _ _ hh, (re_im_swapPath _ _ _).2] at this
    norm_num [endSide] at this

open Classical in
/-- **The link of a simple multicurve of two arcs**: their two strands at the common end are
simultaneous, and it is not in the class of the link with the first on top there. -/
theorem exists_ofSimple_pair : ∃ X Y : MulticurveLink 𝓘(ℝ, ℂ) swapMarked,
    X = ofSimple _ (simple_swap (r := 0) (by norm_num)) ∧ Y.curves = X.curves ∧
      (∃ a ∈ multicurveStrands X.curves (0 : ℂ), ∃ b ∈ multicurveStrands X.curves (0 : ℂ),
        a ≠ b ∧ X.Over a b ∧ X.Over b a) ∧
      MulticurveLinkClass.mk X ≠ MulticurveLinkClass.mk Y := by
  have hs := simple_swap (r := 0) (by norm_num)
  let r : ({swapArc 0 true, swapArc 0 false} :
      Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ swapMarked)) × ℝ → ℕ := fun a =>
    if a.1.1 = swapArc 0 true then 1 else 0
  obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq (Multiset.mem_cons_self (swapArc 0 true)
    ({swapArc 0 false} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ swapMarked)))
  obtain ⟨y, hy⟩ := PlaneMarkedCurve.exists_coe_eq (Multiset.mem_cons_of_mem
    (b := swapArc 0 true) (Multiset.mem_singleton_self (swapArc 0 false)))
  have hx0 : (x, (0 : ℝ)) ∈ multicurveStrands
      ({swapArc 0 true, swapArc 0 false} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ swapMarked)) 0 :=
    ⟨by rw [hx]; exact left_mem_Icc.2 zero_le_one, by rw [hx]; exact (swapArc_ends _ _).1⟩
  have hy0 : (y, (0 : ℝ)) ∈ multicurveStrands
      ({swapArc 0 true, swapArc 0 false} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ swapMarked)) 0 :=
    ⟨by rw [hy]; exact left_mem_Icc.2 zero_le_one, by rw [hy]; exact (swapArc_ends _ _).1⟩
  refine ⟨_, rankLink _ hs.1 r (fun p hp a ha b hb _ => hs.2.1 p hp ha hb), rfl, rfl,
    ⟨_, hx0, _, hy0, fun e => swapArc_ne 0 (hx.symm.trans ((congrArg (fun a => a.1.1) e).trans hy)),
      ⟨0, hx0, hy0⟩, ⟨0, hy0, hx0⟩⟩, fun h => ?_⟩
  have hle := ((allSimultaneous_iff_of_mk_eq h (p := (0 : ℂ)) (Or.inl le_rfl)).1
    (fun a ha b hb => ⟨0, ha, hb⟩) _ hy0 _ hx0).2
  simp [r, hx, hy, (swapArc_ne 0).symm] at hle

open Classical in
/-- **Rays at a marked point.** Two arcs which leave a marked point along one ray are not the
curves of a link. -/
theorem curves_ne_tangent (X : MulticurveLink 𝓘(ℝ, ℂ) swapMarked) :
    X.curves ≠ {swapArc (1 / 2) true, swapArc (1 / 2) false} := by
  intro hX
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hmem : ∀ first, ∃ z : X.curves, z.1 = swapArc (1 / 2) first := fun first =>
    PlaneMarkedCurve.exists_coe_eq (by rw [hX]; cases first <;> simp)
  obtain ⟨x, hx⟩ := hmem true
  obtain ⟨y, hy⟩ := hmem false
  refine ((X.transverse 0).1 (x, 0)
    ⟨by rw [hx]; exact h0, by rw [hx]; exact (swapArc_ends _ _).1⟩ (y, 0)
    ⟨by rw [hy]; exact h0, by rw [hy]; exact (swapArc_ends _ _).1⟩
    fun e => swapArc_ne (1 / 2) (hx.symm.trans ((congrArg (fun a => a.1.1) e).trans hy))).1
      (Or.inl le_rfl) ?_
  show SameRay ℝ (x.1.outward 0) (y.1.outward 0)
  rw [hx, hy, outward_swapArc _ _ h0, outward_swapArc _ _ h0]
  norm_num
  exact SameRay.refl _

open Classical in
/-- **Two strands at a crossing, not three.** Three segments through one point which is not
marked are not the curves of a link. -/
theorem curves_ne_star (X : MulticurveLink 𝓘(ℝ, ℂ) ThreeSegments.starMarked) :
    X.curves ≠ {ThreeSegments.starArc 0, ThreeSegments.starArc 1, ThreeSegments.starArc 2} := by
  intro hX
  have hp : (0 : ℂ) ∉ ThreeSegments.starMarked := by
    rintro (⟨k, h⟩ | ⟨k, h⟩) <;> fin_cases k <;>
      simp [ThreeSegments.starTip, Complex.ext_iff] at h
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem : ∀ k : Fin 3, ∃ z : X.curves, z.1 = ThreeSegments.starArc k := fun k =>
    PlaneMarkedCurve.exists_coe_eq (by rw [hX]; fin_cases k <;> simp)
  choose z hz using hmem
  let f : Fin 3 → X.curves × ℝ := fun k => (z k, 1 / 2)
  have hf : Function.Injective f := fun j k h => by
    have hzz : z j = z k := congrArg Prod.fst h
    have hjk : ThreeSegments.starArc j = ThreeSegments.starArc k :=
      (hz j).symm.trans (hzz ▸ hz k)
    have h1 := congrArg (fun c => MarkedCurve.toFun c 1) hjk
    simp only [ThreeSegments.starArc_apply _ (right_mem_Icc.2 zero_le_one)] at h1
    fin_cases j <;> fin_cases k <;> first | rfl | (norm_num [ThreeSegments.starTip,
      Complex.ext_iff] at h1)
  have hsub : range f ⊆ multicurveStrands X.curves (0 : ℂ) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨by rw [hz k]; exact hh, by rw [hz k]; exact ThreeSegments.starArc_half k⟩
  have h := (encard_le_encard hsub).trans ((X.transverse 0).2 hp)
  rw [← image_univ, hf.injOn.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin] at h
  norm_num at h

end SwappedEnds

section Square

open SquareArcModel

attribute [local instance] Complex.finrank_real_complex_fact

/-- The model of the square has dimension two. -/
theorem fact_finrank_square :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) :=
  ⟨by simp [Module.finrank_prod]⟩

attribute [local instance] fact_finrank_square

/-- The middle point of `[-1, 1]`. -/
def mid : Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩

/-- The marked points: the midpoints of the four sides. -/
def sides : Set Square := {(lo, mid), (hi, mid), (mid, lo), (mid, hi)}

/-- The point at the parameter `t` of the middle segment, horizontal or vertical. -/
def middle (hor : Bool) (t : ℝ) : Square :=
  if hor then
    (projIcc (-1 : ℝ) 1 (by norm_num) (2 * (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) - 1), mid)
  else (mid, projIcc (-1 : ℝ) 1 (by norm_num) (2 * (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) - 1))

/-- The inclusion of the square into the plane. -/
def incl (q : Square) : ℝ × ℝ := ((q.1 : ℝ), (q.2 : ℝ))

/-- The direction of a middle segment in the plane. -/
def direction (hor : Bool) : ℝ × ℝ := if hor then (2, 0) else (0, 2)

/-- A middle segment, seen in the plane. -/
theorem incl_middle (hor : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    incl (middle hor t) = (2 * t - 1) • ((1 / 2 : ℝ) • direction hor) := by
  have h : 2 * t - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  cases hor <;>
    simp only [middle, incl, direction, projIcc_of_mem _ ht, projIcc_of_mem _ h, mid,
      Bool.false_eq_true, if_false, if_true] <;>
    simp

/-- A middle segment is smooth. -/
theorem contMDiffOn_middle (hor : Bool) :
    ContMDiffOn 𝓘(ℝ) sqModel ∞ (middle hor) (Icc 0 1) := by
  have h : ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) ∞
      (fun t : ℝ => projIcc (-1 : ℝ) 1 (by norm_num) (2 * t - 1)) (Icc 0 1) :=
    (contMDiffOn_projIcc (x := (-1 : ℝ)) (y := 1)).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.contMDiffOn
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  cases hor
  · exact ((contMDiffOn_const (c := mid)).prodMk h).congr fun t ht => by
      simp [middle, projIcc_of_mem _ ht]
  · exact (h.prodMk (contMDiffOn_const (c := mid))).congr fun t ht => by
      simp [middle, projIcc_of_mem _ ht]

/-- The inclusion of the square is smooth. -/
theorem contMDiff_incl : ContMDiff sqModel 𝓘(ℝ, ℝ × ℝ) ∞ incl :=
  (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space
    (contMDiff_subtypeVal_Icc.comp contMDiff_snd)

/-- The velocity of a middle segment, seen in the plane. -/
theorem mfderiv_incl_middle (hor : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderiv sqModel 𝓘(ℝ, ℝ × ℝ) incl (middle hor t)
      (mfderivWithin 𝓘(ℝ) sqModel (middle hor) (Icc 0 1) t (1 : ℝ)) = direction hor := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht)
  have hc := mfderiv_comp_mfderivWithin t (contMDiff_incl.mdifferentiableAt (by simp))
    ((contMDiffOn_middle hor t ht).mdifferentiableWithinAt (by simp)) hu
  have h : HasDerivWithinAt (incl ∘ middle hor) (direction hor) (Icc 0 1) t := by
    refine HasDerivWithinAt.congr ?_ (fun u hu => incl_middle hor hu) (incl_middle hor ht)
    have h2 : HasDerivAt (fun u : ℝ => (2 * u - 1) • ((1 / 2 : ℝ) • direction hor))
        ((2 * 1 : ℝ) • ((1 / 2 : ℝ) • direction hor)) t :=
      (((hasDerivAt_id t).const_mul 2).sub_const 1).smul_const _
    rw [smul_smul, show (2 * 1 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h2
    exact h2.hasDerivWithinAt
  have he := h.hasFDerivWithinAt.hasMFDerivWithinAt.mfderivWithin hu
  rw [hc] at he
  have := DFunLike.congr_fun he (1 : ℝ)
  exact this.trans (ContinuousLinearMap.toSpanSingleton_apply_one ℝ (direction hor))

/-- The direction is not zero. -/
theorem direction_ne_zero (hor : Bool) : direction hor ≠ 0 := by
  cases hor <;> simp [direction]

/-- An interior point of a middle segment is not marked. -/
theorem middle_notMem_sides (hor : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    middle hor t ∉ sides := by
  intro h
  have e := incl_middle hor (Ioo_subset_Icc_self ht)
  simp only [sides, mem_insert_iff, mem_singleton_iff] at h
  rcases h with h | h | h | h <;> rw [h] at e <;> cases hor <;>
    simp [incl, direction, lo, hi, mid] at e <;> linarith [ht.1, ht.2]

/-- The middle segments as arcs of the marked square. -/
def middleArc (hor : Bool) : MarkedCurve sqModel Square sides :=
  ⟨(false, middle hor), by
    refine ⟨fun h => absurd h Bool.false_ne_true, fun _ t => ?_, ?_, fun t ht h0 => ?_,
      fun _ => ⟨?_, ?_⟩, ?_⟩
    · simp only [middle, projIcc_val]
    · rw [PlaneMarkedCurve.domain_false]
      exact contMDiffOn_middle hor
    · rw [PlaneMarkedCurve.domain_false] at ht h0
      have h := mfderiv_incl_middle hor ht
      rw [h0] at h
      exact direction_ne_zero hor (h.symm.trans (map_zero _))
    · cases hor <;> simp [middle, sides, mid, lo, hi]
    · cases hor <;> norm_num [middle, sides, mid, lo, hi, projIcc_of_mem]
    · rintro t (h | ht)
      · exact absurd h Bool.false_ne_true
      · exact middle_notMem_sides hor ht⟩

/-- A middle segment does not meet itself. -/
theorem injOn_middleArc (hor : Bool) : InjOn (middleArc hor).toFun (Icc 0 1) := by
  intro t ht u hu h
  have e := congrArg incl h
  change incl (middle hor t) = incl (middle hor u) at e
  rw [incl_middle hor ht, incl_middle hor hu] at e
  have := smul_left_injective ℝ
    (smul_ne_zero (by norm_num) (direction_ne_zero hor) : (1 / 2 : ℝ) • direction hor ≠ 0) e
  linarith

open Classical in
/-- **A link of a marked surface with one crossing.** The square is compact, its four marked
points lie on the boundary, and the two middle segments, the horizontal on top, form a link with
two strands at the centre, one above the other and not the reverse. -/
theorem exists_square_link :
    sides.Finite ∧ sides ⊆ sqModel.boundary Square ∧ IsCompact (univ : Set Square) ∧
      ∃ (X : MulticurveLink sqModel sides) (a b : X.curves × ℝ),
        a ∈ multicurveStrands X.curves (mid, mid) ∧ b ∈ multicurveStrands X.curves (mid, mid) ∧
          a.1.1 = middleArc true ∧ b.1.1 = middleArc false ∧ X.Over a b ∧ ¬X.Over b a := by
  have hne : middleArc true ≠ middleArc false := fun e => by
    have h := congrArg (fun c : MarkedCurve sqModel Square sides => incl (c.toFun 0)) e
    change incl (middle true 0) = incl (middle false 0) at h
    rw [incl_middle _ (left_mem_Icc.2 zero_le_one), incl_middle _ (left_mem_Icc.2 zero_le_one)] at h
    simp [direction] at h
  have htr : IsTransverseMulticurve
      ({middleArc true, middleArc false} : Multiset (MarkedCurve sqModel Square sides)) := by
    refine isTransverseMulticurve_pair rfl rfl hne (injOn_middleArc _) (injOn_middleArc _)
      fun t ht u hu he => ?_
    have e := congrArg incl he
    change incl (middle true t) = incl (middle false u) at e
    rw [incl_middle _ ht, incl_middle _ hu] at e
    simp [direction] at e
    obtain rfl : t = 1 / 2 := by linarith [e.1]
    refine ⟨middle_notMem_sides true ⟨by norm_num, by norm_num⟩, fun h => ?_⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
      (h ▸ Submodule.mem_span_singleton_self ((middleArc true).outward (1 / 2 : ℝ)))
    have hu' : u = 1 / 2 := by linarith [e.2]
    subst hu'
    have hh : ¬(1 / 2 : ℝ) = 1 := by norm_num
    have hout : ∀ b, (middleArc b).outward (1 / 2) =
        mfderivWithin 𝓘(ℝ) sqModel (middle b) (MarkedCurve.domain false) (1 / 2) (1 : ℝ) :=
      fun b => if_neg hh
    rw [hout, hout] at ha
    change a • mfderivWithin 𝓘(ℝ) sqModel (middle false) (MarkedCurve.domain false) (1 / 2) (1 : ℝ)
      = mfderivWithin 𝓘(ℝ) sqModel (middle true) (MarkedCurve.domain false) (1 / 2) (1 : ℝ) at ha
    rw [PlaneMarkedCurve.domain_false] at ha
    have hc : middle false (1 / 2) = middle true (1 / 2) := he.symm
    have h1 := mfderiv_incl_middle true (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have h2 := mfderiv_incl_middle false (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [← hc] at h1
    have key : a • direction false = direction true := by
      refine Eq.trans ?_ h1
      rw [← h2]
      exact ((mfderiv sqModel 𝓘(ℝ, ℝ × ℝ) incl (middle false (1 / 2))).map_smul a _).symm.trans
        (congrArg (mfderiv sqModel 𝓘(ℝ, ℝ × ℝ) incl (middle false (1 / 2))) ha)
    simp [direction] at key
  refine ⟨by simp [sides], ?_, isCompact_univ,
    pairLink rfl rfl hne (injOn_middleArc _) (injOn_middleArc _) htr true, ?_⟩
  · intro p hp
    simp only [sides, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rw [mem_boundary_square] <;> simp [lo, hi, mid]
  obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq (Multiset.mem_cons_self (middleArc true)
    ({middleArc false} : Multiset (MarkedCurve sqModel Square sides)))
  obtain ⟨y, hy⟩ := PlaneMarkedCurve.exists_coe_eq (Multiset.mem_cons_of_mem (b := middleArc true)
    (Multiset.mem_singleton_self (middleArc false)))
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm : ∀ b, middle b (1 / 2) = (mid, mid) := fun b => by
    have h := incl_middle b hh
    rw [show (2 * (1 / 2 : ℝ) - 1) = 0 by norm_num, zero_smul] at h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hxs : ((x, (1 / 2 : ℝ)) : _ × ℝ) ∈ multicurveStrands
      ({middleArc true, middleArc false} : Multiset (MarkedCurve sqModel Square sides))
      (mid, mid) := ⟨by rw [hx]; exact hh, by rw [hx]; exact hm true⟩
  have hys : ((y, (1 / 2 : ℝ)) : _ × ℝ) ∈ multicurveStrands
      ({middleArc true, middleArc false} : Multiset (MarkedCurve sqModel Square sides))
      (mid, mid) := ⟨by rw [hy]; exact hh, by rw [hy]; exact hm false⟩
  refine ⟨(x, 1 / 2), (y, 1 / 2), hxs, hys, hx, hy, ⟨⟨_, hxs, hys⟩, ?_⟩, fun h => ?_⟩
  · simp [hx, hy, hne.symm]
  · have h2 := h.2
    simp [hx, hy, hne.symm] at h2

end Square

end

end Skein.MulticurveLinkSanity
