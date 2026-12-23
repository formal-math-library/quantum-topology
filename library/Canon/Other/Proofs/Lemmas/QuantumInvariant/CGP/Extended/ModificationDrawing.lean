import Canon.Other.Proofs.Lemmas.Manifold.DrawnCircleEquation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.RisingPieces
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Modification.Drawing
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRow

/-!
# Both sides of a modification are drawings in the cube

In the flattened box of a modification a graph that covers the two coupons with their legs shows
the diagram of the two coupons, and one that covers the straight segment shows the empty diagram.

## Main results

* `Canon.ModifiedStrand.isDrawing_inserted`
* `Canon.ModifiedStrand.isDrawing_straight`
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.ModifiedStrand

open SlicedTangle Skein Skein.RibbonExamples

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {P V W : κ}
  {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) Space}

/-- The six legs of the two coupons. -/
private def legOf : Fin 6 → ℝ → Space :=
  ![leg 0 1 (1 / 2), leg (2 / 3) (5 / 12) 1, leg (2 / 3) (7 / 12) 2, leg 1 1 (5 / 12),
    leg 1 2 (7 / 12), leg (5 / 3) (1 / 2) 1]

/-- The lowest height of each leg. -/
private def base : Fin 6 → ℝ := ![0, 2 / 3, 2 / 3, 1, 1, 5 / 3]

/-- A leg as a function of its height in the cube. -/
private def legAt (i : Fin 6) (y : ℝ) : Space := flatten 3 2 (legOf i (3 * (y + 1 - base i)))

private lemma swell_mem (u : ℝ) : swell u ∈ Icc (0 : ℝ) 1 := ⟨swell_nonneg u, swell_le_one u⟩

private lemma legOf_two (i : Fin 6) (u : ℝ) : legOf i u 2 = base i + u / 3 := by
  fin_cases i <;> simp [legOf, base, leg]

private lemma legOf_zero (i : Fin 6) (u : ℝ) :
    legOf i u 0 ∈ Icc (5 / 12 : ℝ) 2 := by
  have h := swell_mem u
  fin_cases i <;> simp [legOf, leg] <;> constructor <;> linarith [h.1, h.2]

private lemma legOf_one (i : Fin 6) (u : ℝ) : legOf i u 1 = 0 := by
  fin_cases i <;> simp [legOf, leg]

private lemma isRisingPiece_legOf (i : Fin 6) : IsRisingPiece (legOf i) := by
  have key : ∀ z a b, IsRisingPiece (leg z a b) := fun z a b => by
    refine ⟨RibbonGraphExamples.contDiff_vec
      (contDiff_const.add (contDiff_const.mul RibbonGraphExamples.contDiff_swell)) contDiff_const
      (by fun_prop), fun u => by simp [leg], fun u => ?_⟩
    show 0 < deriv (fun u => (!₂[a + (b - a) * swell u, 0, z + u / 3] : Space)) u 2
    rw [deriv_leg_two]
    norm_num
  fin_cases i <;> exact key _ _ _

private lemma flatten_legOf (i : Fin 6) (u : ℝ) :
    flatten 3 2 (legOf i u) 1 = base i + u / 3 - 1 := by
  rw [flatten_one, legOf_two]
  norm_num

private lemma legAt_one (i : Fin 6) (y : ℝ) : legAt i y 1 = y := by
  rw [legAt, flatten_legOf]
  ring

private lemma legAt_eq (i : Fin 6) (u : ℝ) :
    legAt i (base i + u / 3 - 1) = flatten 3 2 (legOf i u) := by
  rw [legAt]
  congr 2
  ring

private lemma continuous_legAt (i : Fin 6) : Continuous (legAt i) :=
  (continuous_flatten 3 2).comp ((isRisingPiece_legOf i).contDiff.continuous.comp (by fun_prop))

/-- Two legs meet only at their common ends, with one colour and one tangent. -/
private lemma legs_meet (P V W : κ) {i j : Fin 6} {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (e : legOf i u = legOf j v) :
    ![P, V, W, V, W, P] i = ![P, V, W, V, W, P] j ∧
      (i = j ∧ u = v ∨ (u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1)) := by
  have h0 := congrArg (fun p : Space => p 0) e
  have h2 := congrArg (fun p : Space => p 2) e
  simp only [legOf_two] at h2
  obtain ⟨a, a'⟩ := hu
  obtain ⟨b, b'⟩ := hv
  have su := swell_mem u
  have sv := swell_mem v
  fin_cases i <;> fin_cases j <;> simp [legOf, base, leg] at h0 h2 ⊢ <;>
    first
    | (left; linarith)
    | exact Or.inl (by linarith)
    | (exfalso; linarith [su.1, su.2, sv.1, sv.2])
    | (obtain rfl : u = v
       · linarith
       exfalso
       linarith [su.1, su.2])
    | (obtain rfl : u = 1
       · linarith
       obtain rfl : v = 0
       · linarith
       simp [swell] at *)
    | (obtain rfl : u = 0
       · linarith
       obtain rfl : v = 1
       · linarith
       simp [swell] at *)

/-- The pieces that the two coupons draw are the legs. -/
private lemma drawnStrands_inserted_legOf (f : Coupon [(P, true)] [(V, true), (W, true)])
    (g : Coupon [(V, true), (W, true)] [(P, true)]) :
    (inserted f g).drawnStrands = {q | ∃ i, ∃ u ∈ Icc (0 : ℝ) 1,
      q = (![P, V, W, V, W, P] i, legOf i u, directionOf (deriv (legOf i) u))} := by
  rw [drawnStrands_inserted]
  ext q
  simp only [legs, drawn, mem_union, mem_image, mem_ofPred_eq, Fin.exists_fin_succ,
    Fin.succ_zero_eq_one, legOf, zero_add]
  simp [eq_comm]
  grind

private lemma deriv_legOf_end {i : Fin 6} {u : ℝ} (hu : u = 0 ∨ u = 1) :
    deriv (legOf i) u = !₂[0, 0, 1 / 3] := by
  have h0 : deriv swell u = 0 := by
    rw [RibbonGraphExamples.deriv_swell_eq]
    rcases hu with rfl | rfl <;> simp
  have key : ∀ z a b, deriv (leg z a b) u = !₂[0, 0, 1 / 3] := fun z a b => by
    show deriv (fun u => (!₂[a + (b - a) * swell u, 0, z + u / 3] : Space)) u = _
    rw [RibbonGraphExamples.deriv_vec ((hasDerivAt_swell u).const_mul (b - a) |>.const_add a)
      (hasDerivAt_const u (0 : ℝ)) (((hasDerivAt_id' u).div_const 3).const_add z)]
    simp [h0]
  fin_cases i <;> exact key _ _ _

/-- **The two coupons.** In the flattened box a graph that covers the two coupons and their legs
is a drawing of their diagram. -/
theorem isDrawing_inserted (f : Coupon [(P, true)] [(V, true), (W, true)])
    (g : Coupon [(V, true), (W, true)] [(P, true)])
    (hs : T.strandsAlong (𝓡 3) _root_.id (flatten 3 2 ⁻¹' {z | ∀ k, |z k| ≤ 1}) =
      placeStrand _root_.id '' (inserted f g).drawnStrands)
    (hc : ((RibbonPicture.ofGraph T).restrict
      (flatten 3 2 ⁻¹' {z | ∀ k, |z k| ≤ 1})).coupons =
      (fun q => (q.2, q.1)) '' (inserted f g).drawnCoupons) :
    IsDrawing ((flatPicture T 3 2).restrict {z | ∀ k, |z k| ≤ 1}) (inserted f g) := by
  set Q := (flatPicture T 3 2).restrict {z | ∀ k, |z k| ≤ 1}
  let c : Fin 6 → κ := ![P, V, W, V, W, P]
  have hQ : Q.ribbons = ⋃ i, RibbonPicture.strandRibbon (flatStrand (legOf i)) (Icc 0 1) (c i) :=
    ribbons_flatPicture_restrict isRisingPiece_legOf (by rw [hs, drawnStrands_inserted_legOf])
  let cf : Space := !₂[-(5 / 6), -(2 / 3), 0]
  let cg : Space := !₂[-(5 / 6), 1 / 3, 0]
  have hbox : ∀ (k : ℕ) (e : Space), e = !₂[-(5 / 6), (k : ℝ) - 2 / 3, 0] → ∀ p,
      flatten 3 2 (couponBox (k : ℝ) (0 : ℕ) p) = flatCoupon e (1 / 3) (1 / 3) p := by
    rintro k e rfl p
    ext i
    rw [flatCoupon_apply]
    fin_cases i <;> simp [flatten_zero, flatten_one, flatten_two, couponBox] <;> ring
  have hcf := hbox 0 cf (by simp [cf])
  have hcg := hbox 1 cg (by simp [cg]; norm_num)
  let lf : CouponLabel κ Coupon := ⟨_, _, f⟩
  let lg : CouponLabel κ Coupon := ⟨_, _, g⟩
  have hQc : Q.coupons = {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon cf (1 / 3) (1 / 3) p, lf),
      (fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon cg (1 / 3) (1 / 3) p, lg)} := by
    show ((RibbonPicture.ofGraph T).map (flatten 3 2) |>.restrict
      {z | ∀ k, |z k| ≤ 1}).coupons = _
    rw [RibbonPicture.restrict_map]
    show _ '' ((RibbonPicture.ofGraph T).restrict
      (flatten 3 2 ⁻¹' {z | ∀ k, |z k| ≤ 1})).coupons = _
    rw [hc]
    ext z
    constructor
    · rintro ⟨_, ⟨⟨l, q⟩, ⟨k, x, hx, hg, hq⟩, rfl⟩, rfl⟩
      match k, hx with
      | 0, hx =>
        cases hx
        obtain ⟨s, t, b⟩ := l
        cases hg
        exact .inl (Prod.ext (funext fun p => by
          exact (congrArg (flatten 3 2) (hq p)).trans (hcf p)) rfl)
      | 1, hx =>
        cases hx
        obtain ⟨s, t, b⟩ := l
        cases hg
        exact .inr (Prod.ext (funext fun p => by
          exact (congrArg (flatten 3 2) (hq p)).trans (hcg p)) rfl)
      | n + 2, hx => simp [inserted] at hx
    · rintro (rfl | rfl)
      · exact ⟨_, ⟨(lf, fun p => couponBox (0 : ℕ) (0 : ℕ) p),
          ⟨0, ⟨[], .coupon f, []⟩, rfl, rfl, fun p => rfl⟩, rfl⟩,
          Prod.ext (funext fun p => hcf p) rfl⟩
      · exact ⟨_, ⟨(lg, fun p => couponBox (1 : ℕ) (0 : ℕ) p),
          ⟨1, ⟨[], .coupon g, []⟩, rfl, rfl, fun p => rfl⟩, rfl⟩,
          Prod.ext (funext fun p => hcg p) rfl⟩
  have hcoords : ∀ (e : Space) (p : Icc (0 : ℝ × ℝ) 1), e 0 = -(5 / 6) → e 2 = 0 →
      flatCoupon e (1 / 3) (1 / 3) p 0 ∈ Icc (-(5 / 6) : ℝ) (-(1 / 2)) ∧
      flatCoupon e (1 / 3) (1 / 3) p 1 ∈ Icc (e 1) (e 1 + 1 / 3) ∧
      flatCoupon e (1 / 3) (1 / 3) p 2 = 0 := by
    intro e p h0 h2
    obtain ⟨⟨a, b⟩, a', b'⟩ := p.2
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a b a' b'
    simp [flatCoupon_apply, h0, h2]
    exact ⟨⟨a, by linarith⟩, b, by linarith⟩
  have hpts : ∀ z ∈ Q.points, |z 0| < 1 ∧ |z 1| ≤ 1 ∧ |z 2| < 1 := by
    rintro z (hz | hz)
    · rw [ribbonSet_flatStrands hQ] at hz
      obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hz
      have h0 := legOf_zero i u
      have hb : base i ∈ Icc (0 : ℝ) (5 / 3) := by fin_cases i <;> simp [base] <;> norm_num
      have hy := flatten_legOf i u
      rw [abs_lt, abs_le, abs_lt, hy, flatten_zero, flatten_two, legOf_one]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
        linarith [h0.1, h0.2, hu.1, hu.2, hb.1, hb.2]
    · obtain ⟨q, hq, p, rfl⟩ := mem_iUnion₂.1 hz
      rw [hQc] at hq
      rw [abs_lt, abs_le, abs_lt]
      rcases hq with rfl | rfl
      · obtain ⟨a, b, c⟩ := hcoords cf p (by simp [cf]) (by simp [cf])
        simp only [cf] at b
        norm_num at a b
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by rw [c]; norm_num,
          by rw [c]; norm_num⟩
      · obtain ⟨a, b, c⟩ := hcoords cg p (by simp [cg]) (by simp [cg])
        simp only [cg] at b
        norm_num at a b
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by rw [c]; norm_num,
          by rw [c]; norm_num⟩
  have hstr : ∀ {m : ℕ} (e : Fin m → TangleEnd κ) (ι : Fin m → Fin 6) (lo hi : Fin m → ℝ)
      (U : Set Space), (∀ j, (e j).2 = true) → (∀ j, (e j).1 = c (ι j)) →
      (∀ j, ∀ y ∈ Icc (lo j) (hi j), 3 * (y + 1 - base (ι j)) ∈ Icc (0 : ℝ) 1 ∧
        legAt (ι j) y ∈ U) →
      (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, flatten 3 2 (legOf i u) ∈ U →
        ∃ j, ∃ v, base (ι j) + v / 3 - 1 ∈ Icc (lo j) (hi j) ∧ legOf (ι j) v = legOf i u) →
      IsStrands (Q.restrict U) e lo hi fun j => legAt (ι j) := by
    intro m e ι lo hi U hup hcol hrange hcover
    refine isStrands_flatStrands (γ := legOf) (c := c) isRisingPiece_legOf hQ hup
      (fun j => (continuous_legAt _).continuousOn) (fun j y _ => legAt_one _ y)
      (fun j y hy => ⟨(hrange j y hy).2, ι j, _, (hrange j y hy).1, rfl⟩)
      (fun i u hu hU => ?_) fun j y hy i u hu he => ?_
    · obtain ⟨j, v, hv, e⟩ := hcover i u hu hU
      exact ⟨j, _, hv, (legAt_eq _ _).trans (congrArg _ e)⟩
    · rw [hcol j]
      exact (legs_meet P V W hu (hrange j y (Ioo_subset_Icc_self hy)).1
        (injective_flatten (by norm_num) (by norm_num) he)).1
  have hempty : ∀ U : Set Space, (∀ z ∈ Q.points, z ∉ U) → ∀ a b,
      IsVertical (Q.restrict U) [] a b := fun U hU a b => by
    refine ⟨eq_empty_of_forall_notMem fun q hq => ?_, fun i => i.elim0,
      ⟨fun i => i.elim0, fun i => i.elim0, ?_, fun d hd => ?_⟩, fun i => i.elim0⟩
    · obtain ⟨hq, p, hp⟩ := hq
      exact hU _ (.inr (mem_iUnion₂.2 ⟨q, hq, p, rfl⟩)) hp
    · rw [RibbonTangle.restrict_ribbonSet]
      exact (eq_empty_of_forall_notMem fun z hz => hU z (.inl hz.1) hz.2).trans
        (Set.ext fun z => ⟨fun h => h.elim, fun h => (mem_iUnion.1 h).choose.elim0⟩)
    · exact absurd hd.2 (hU _ (.inl ⟨d, hd.1, rfl⟩))
  have hmid : ∀ a b z, z ∈ Q.points → z 1 ∈ Icc a b →
      z ∈ {z : Space | z 1 ∈ Icc a b ∧ -1 < z 0 ∧ z 0 < 1} := fun a b z hz hy =>
    ⟨hy, (abs_lt.1 (hpts z hz).1).1, (abs_lt.1 (hpts z hz).1).2⟩
  have hleg : ∀ i u, u ∈ Icc (0 : ℝ) 1 → flatten 3 2 (legOf i u) ∈ Q.points := fun i u hu =>
    .inl (by rw [ribbonSet_flatStrands hQ]; exact mem_iUnion.2 ⟨i, u, hu, rfl⟩)
  have hwall : ∀ z ∈ Q.points, z 0 ≠ -1 ∧ z 0 ≠ 1 := fun z hz =>
    ⟨(abs_lt.1 (hpts z hz).1).1.ne', (abs_lt.1 (hpts z hz).1).2.ne⟩
  refine ⟨hpts, ?_, ?_⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, ⟨fun _ => -1, fun _ => 1, continuousOn_const,
      continuousOn_const, fun _ _ => by norm_num, fun z hz _ => hwall z hz,
      hempty _ (fun z hz h => absurd h.2 (not_lt.2 (abs_lt.1 (hpts z hz).1).1.le)) _ _, ?_,
      hempty _ (fun z hz h => absurd h.2 (not_lt.2 (abs_lt.1 (hpts z hz).1).2.le)) _ _⟩,
      3 / 4, ⟨by norm_num, by norm_num⟩, ⟨fun _ => -1, fun _ => 1, continuousOn_const,
      continuousOn_const, fun _ _ => by norm_num, fun z hz _ => hwall z hz,
      hempty _ (fun z hz h => absurd h.2 (not_lt.2 (abs_lt.1 (hpts z hz).1).1.le)) _ _, ?_,
      hempty _ (fun z hz h => absurd h.2 (not_lt.2 (abs_lt.1 (hpts z hz).1).2.le)) _ _⟩, ?_⟩
    · refine ⟨cf, 1 / 3, 1 / 3, fun j => legAt ((![0, 1, 2] : Fin 3 → Fin 6) j), by norm_num,
        by norm_num, by simp [cf]; norm_num, by simp [cf]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext q
        constructor
        · rintro ⟨hq, p, hp, -⟩
          rw [hQc] at hq
          rcases hq with rfl | rfl
          · rfl
          · have := (hcoords cg p (by simp [cg]) (by simp [cg])).2.1.1
            simp [cg] at this hp
            linarith [hp.2]
        · rintro rfl
          have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
          refine ⟨hQc ▸ .inl rfl, ⟨0, h0⟩, ?_, ?_, ?_⟩ <;>
            simp [cf, flatCoupon_apply] <;> norm_num
      · refine hstr _ _ _ _ _ ?_ ?_ ?_ fun i u hu hU => ?_
        · exact Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_succ.2 ⟨rfl,
            Fin.forall_fin_succ.2 ⟨rfl, fun j => j.elim0⟩⟩⟩
        · exact Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_succ.2 ⟨rfl,
            Fin.forall_fin_succ.2 ⟨rfl, fun j => j.elim0⟩⟩⟩
        · intro j y hy
          have hu : 3 * (y + 1 - base (![0, 1, 2] j)) ∈ Icc (0 : ℝ) 1 := by
            fin_cases j <;> simp [Fin.append, Fin.addCases, cf, base] at hy ⊢ <;>
              constructor <;> linarith [hy.1, hy.2]
          refine ⟨hu, hmid _ _ _ (hleg _ _ hu) ?_⟩
          show legAt _ y 1 ∈ _
          rw [legAt_one]
          fin_cases j <;> simp [Fin.append, Fin.addCases, cf] at hy ⊢ <;> constructor <;>
            linarith [hy.1, hy.2]
        · obtain ⟨hy, -⟩ := hU
          rw [flatten_legOf] at hy
          obtain ⟨hy, hy'⟩ := hy
          obtain ⟨a, a'⟩ := hu
          fin_cases i <;> simp [base] at hy hy'
          · exact ⟨(0 : Fin 3), u, by simp [Fin.append, Fin.addCases, cf, base]; constructor <;>
              linarith, rfl⟩
          · exact ⟨(1 : Fin 3), u, by simp [Fin.append, Fin.addCases, cf, base]; constructor <;>
              linarith, rfl⟩
          · exact ⟨(2 : Fin 3), u, by simp [Fin.append, Fin.addCases, cf, base]; constructor <;>
              linarith, rfl⟩
          · obtain rfl : u = 0 := by linarith
            exact ⟨(1 : Fin 3), 1, by simp [Fin.append, Fin.addCases, cf, base]; norm_num,
              by simp [legOf, leg, swell]; norm_num⟩
          · obtain rfl : u = 0 := by linarith
            exact ⟨(2 : Fin 3), 1, by simp [Fin.append, Fin.addCases, cf, base]; norm_num,
              by simp [legOf, leg, swell]; norm_num⟩
          · linarith
      · intro i
        fin_cases i
        ext k
        fin_cases k <;> simp [legAt, legOf, base, leg, cf, flatten_zero, flatten_one, flatten_two,
          flatCoupon_apply, CouponLabel.portPoint, swell] <;> norm_num
      · intro i
        fin_cases i <;> ext k <;> fin_cases k <;> simp [legAt, legOf, base, leg, cf, flatten_zero,
          flatten_one, flatten_two, flatCoupon_apply, CouponLabel.portPoint, swell, Fin.natAdd] <;>
          norm_num
      · intro i i' h
        exact absurd h (by fin_cases i; fin_cases i'; simp)
      · intro j j' h y _
        fin_cases j <;> fin_cases j' <;> simp at h
        have := swell_mem (3 * (y + 1 - 2 / 3))
        simp [legAt, legOf, base, leg, flatten_zero, Fin.natAdd]
        linarith [this.1, this.2]
    · refine ⟨cg, 1 / 3, 1 / 3, fun j => legAt ((![3, 4, 5] : Fin 3 → Fin 6) j), by norm_num,
        by norm_num, by simp [cg], by simp [cg]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext q
        constructor
        · rintro ⟨hq, p, hp, -⟩
          rw [hQc] at hq
          rcases hq with rfl | rfl
          · have := (hcoords cf p (by simp [cf]) (by simp [cf])).2.1.2
            simp [cf] at this hp
            linarith [hp.1]
          · rfl
        · rintro rfl
          have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
          refine ⟨hQc ▸ .inr rfl, ⟨0, h0⟩, ?_, ?_, ?_⟩ <;>
            simp [cg, flatCoupon_apply] <;> norm_num
      · refine hstr _ _ _ _ _ ?_ ?_ ?_ fun i u hu hU => ?_
        · exact Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_succ.2 ⟨rfl,
            Fin.forall_fin_succ.2 ⟨rfl, fun j => j.elim0⟩⟩⟩
        · exact Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_succ.2 ⟨rfl,
            Fin.forall_fin_succ.2 ⟨rfl, fun j => j.elim0⟩⟩⟩
        · intro j y hy
          have hu : 3 * (y + 1 - base (![3, 4, 5] j)) ∈ Icc (0 : ℝ) 1 := by
            fin_cases j <;> simp [Fin.append, Fin.addCases, cg, base] at hy ⊢ <;>
              constructor <;> linarith [hy.1, hy.2]
          refine ⟨hu, hmid _ _ _ (hleg _ _ hu) ?_⟩
          show legAt _ y 1 ∈ _
          rw [legAt_one]
          fin_cases j <;> simp [Fin.append, Fin.addCases, cg] at hy ⊢ <;> constructor <;>
            linarith [hy.1, hy.2]
        · obtain ⟨hy, -⟩ := hU
          rw [flatten_legOf] at hy
          obtain ⟨hy, hy'⟩ := hy
          obtain ⟨a, a'⟩ := hu
          fin_cases i <;> simp [base] at hy hy'
          · linarith
          · obtain rfl : u = 1 := by linarith
            exact ⟨(0 : Fin 3), 0, by simp [Fin.append, Fin.addCases, cg, base],
              by simp [legOf, leg, swell]; norm_num⟩
          · obtain rfl : u = 1 := by linarith
            exact ⟨(1 : Fin 3), 0, by simp [Fin.append, Fin.addCases, cg, base],
              by simp [legOf, leg, swell]; norm_num⟩
          · exact ⟨(0 : Fin 3), u, by simp [Fin.append, Fin.addCases, cg, base]; constructor <;>
              linarith, rfl⟩
          · exact ⟨(1 : Fin 3), u, by simp [Fin.append, Fin.addCases, cg, base]; constructor <;>
              linarith, rfl⟩
          · exact ⟨(2 : Fin 3), u, by simp [Fin.append, Fin.addCases, cg, base]; constructor <;>
              linarith, rfl⟩
      · intro i
        fin_cases i <;> ext k <;> fin_cases k <;> simp [legAt, legOf, base, leg, cg, flatten_zero,
          flatten_one, flatten_two, flatCoupon_apply, CouponLabel.portPoint, swell,
          Fin.castAdd] <;> norm_num
      · intro i
        fin_cases i
        ext k
        fin_cases k <;> simp [legAt, legOf, base, leg, cg, flatten_zero, flatten_one, flatten_two,
          flatCoupon_apply, CouponLabel.portPoint, swell, Fin.natAdd] <;> norm_num
      · intro i i' h y _
        fin_cases i <;> fin_cases i' <;> simp at h
        have := swell_mem (3 * y)
        simp [legAt, legOf, base, leg, flatten_zero, Fin.castAdd]
        linarith [this.1, this.2]
      · intro j j' h
        exact absurd h (by fin_cases j; fin_cases j'; simp)
    · refine ⟨eq_empty_of_forall_notMem fun q hq => ?_,
        fun _ : Fin 1 => legAt 5, hstr _ (fun _ => 5) _ _ _ ?_ ?_ ?_ fun i u hu hU => ?_, ?_⟩
      · obtain ⟨hq, p, hp⟩ := hq
        rw [hQc] at hq
        rcases hq with rfl | rfl
        · have := (hcoords cf p (by simp [cf]) (by simp [cf])).2.1.2
          simp [cf] at this hp
          linarith [hp.1]
        · have := (hcoords cg p (by simp [cg]) (by simp [cg])).2.1.2
          simp [cg] at this hp
          linarith [hp.1]
      · intro j
        fin_cases j
        rfl
      · intro j
        fin_cases j
        rfl
      · intro j y hy
        refine ⟨?_, ?_⟩
        · simp [base]
          constructor <;> linarith [hy.1, hy.2]
        · show legAt 5 y 1 ∈ Icc (3 / 4 : ℝ) 1
          rw [legAt_one]
          exact hy
      · have hy : flatten 3 2 (legOf i u) 1 ∈ Icc (3 / 4 : ℝ) 1 := hU
        rw [flatten_legOf] at hy
        obtain ⟨hy, hy'⟩ := hy
        obtain ⟨a, a'⟩ := hu
        fin_cases i <;> simp [base] at hy hy' <;> first
          | (exfalso; linarith)
          | exact ⟨(0 : Fin 1), u, by simp [base]; constructor <;> linarith, rfl⟩
      · intro i j h
        exact absurd h (by fin_cases i; fin_cases j; simp)
  · refine isOfArcs_flatStrands isRisingPiece_legOf (fun i j u hu v hv e => ?_) hQ
    rcases (legs_meet P V W hu hv e).2 with ⟨rfl, rfl⟩ | ⟨h, h'⟩
    · rfl
    · rw [deriv_legOf_end h, deriv_legOf_end h']

/-- **The straight segment.** In the flattened box a graph that covers the straight segment is a
drawing of the diagram without slices. -/
theorem isDrawing_straight
    (hs : T.strandsAlong (𝓡 3) _root_.id (flatten 3 2 ⁻¹' {z | ∀ k, |z k| ≤ 1}) =
      placeStrand _root_.id '' {q | ∃ z ∈ Icc (0 : ℝ) 2, q = (P, !₂[1, 0, z], !₂[0, 0, 1])})
    (hc : ((RibbonPicture.ofGraph T).restrict
      (flatten 3 2 ⁻¹' {z | ∀ k, |z k| ≤ 1})).coupons = ∅) :
    IsDrawing ((flatPicture T 3 2).restrict {z | ∀ k, |z k| ≤ 1})
      (SlicedTangle.id [(P, true)] : SlicedTangle κ Coupon _ _) := by
  set Q := (flatPicture T 3 2).restrict {z | ∀ k, |z k| ≤ 1}
  let γ : Fin 1 → ℝ → Space := fun _ u => !₂[1, 0, 2 * u]
  have hd : ∀ i u, directionOf (deriv (γ i) u) = !₂[0, 0, 1] := fun i u => by
    show directionOf (deriv (fun u : ℝ => (!₂[1, 0, 2 * u] : Space)) u) = _
    rw [RibbonGraphExamples.deriv_vec (hasDerivAt_const u (1 : ℝ)) (hasDerivAt_const u (0 : ℝ))
      (((hasDerivAt_id' u).const_mul 2).congr_deriv (mul_one 2))]
    ext k
    fin_cases k <;> simp [directionOf, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hQ : Q.ribbons =
      ⋃ i, RibbonPicture.strandRibbon (flatStrand (γ i)) (Icc 0 1) ((fun _ => P) i) := by
    refine ribbons_flatPicture_restrict (fun _ => isRisingPiece_straight) ?_
    rw [hs]
    congr 1
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨0, z / 2, ⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩
      rw [hd 0]
      simp [γ, mul_div_cancel₀]
    · rintro ⟨i, u, hu, rfl⟩
      exact ⟨2 * u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by rw [hd i]⟩
  have hQc : Q.coupons = ∅ := by
    show ((RibbonPicture.ofGraph T).map (flatten 3 2) |>.restrict
      {z | ∀ k, |z k| ≤ 1}).coupons = _
    rw [RibbonPicture.restrict_map]
    show _ '' ((RibbonPicture.ofGraph T).restrict
      (flatten 3 2 ⁻¹' {z | ∀ k, |z k| ≤ 1})).coupons = _
    rw [hc, image_empty]
  have hflat : ∀ u, flatten 3 2 (!₂[1, 0, 2 * u] : Space) = !₂[-(1 / 3), 2 * u - 1, 0] :=
    fun u => by
      ext k
      fin_cases k <;> simp [flatten_zero, flatten_one, flatten_two]
      norm_num
  refine ⟨fun z hz => ?_, ⟨eq_empty_of_forall_notMem fun q hq => by
      exact (hQc ▸ hq.1 : q ∈ (∅ : Set _)),
      fun _ y => !₂[-(1 / 3), y, 0], ?_, fun i j h => absurd h (by fin_cases i; fin_cases j; simp)⟩,
      isOfArcs_flatStrands (fun _ => isRisingPiece_straight)
        (fun i j u _ v _ _ => by rw [hd i, hd j]) hQ⟩
  · rcases hz with hz | hz
    · rw [ribbonSet_flatStrands hQ] at hz
      obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hz
      show |flatten 3 2 (!₂[1, 0, 2 * u] : Space) 0| < 1 ∧
        |flatten 3 2 (!₂[1, 0, 2 * u] : Space) 1| ≤ 1 ∧
          |flatten 3 2 (!₂[1, 0, 2 * u] : Space) 2| < 1
      rw [hflat, abs_le]
      refine ⟨by simp; norm_num, ⟨?_, ?_⟩, by simp⟩ <;> simp <;> linarith [hu.1, hu.2]
    · obtain ⟨q, hq, -⟩ := mem_iUnion₂.1 hz
      exact absurd hq (hQc ▸ notMem_empty q)
  · refine isStrands_flatStrands (γ := γ) (fun _ => isRisingPiece_straight) hQ
      (fun j => by fin_cases j; rfl) (fun _ => by fun_prop) (fun _ y _ => by simp)
      (fun _ y hy => ⟨by simpa using hy, 0, (y + 1) / 2,
        ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩)
      (fun i u hu _ => ⟨(0 : Fin 1), 2 * u - 1, ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        (hflat u).symm⟩)
      fun j _ _ i _ _ _ => by fin_cases j; rfl
    rw [hflat, mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right]

end Canon.ModifiedStrand

end
