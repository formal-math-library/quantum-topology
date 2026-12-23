import Canon.Other.Proofs.Lemmas.Skein.Bigon.Cut.Restate
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.MulticurveMotion
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerArc
import Canon.Other.Proofs.Lemmas.Skein.StatedSmall.BigonClass
import Canon.Other.Proofs.Lemmas.Skein.StatedSmall.DiscDiagram
import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc.Circle

/-!
# Diagrams on a surface diffeomorphic to the bigon

Let a surface be carried onto the bigon, marked points to marked points, by a homeomorphism that
is an orientation preserving diffeomorphism off them. Positive order is carried to positive order,
every arc of a simple diagram leads from one edge to the other, and every such arc is parallel to
the corner arc at either marked point.

## Main results

* `Canon.Skein.BigonModel.boundaryPrecedes`
* `Canon.Skein.BigonModel.not_sameBoundaryEdge`
* `Canon.Skein.BigonModel.isParallelToCorner`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.Skein

/-- A homeomorphism of the bigon with a marked surface, marked points to marked points, that is
an orientation preserving diffeomorphism of the surfaces without them. -/
structure BigonModel (S : MarkedSurface) where
  /-- The homeomorphism. -/
  homeo : bigon.carrier ≃ₜ S.carrier
  /-- The diffeomorphism off the marked points. -/
  diffeo : bigon.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured
  marked_iff : ∀ z, homeo z ∈ S.marked ↔ z ∈ bigon.marked
  val_diffeo : ∀ z, (diffeo z).1 = homeo z.1
  orientation : IsOrientationPreserving bigon.puncturedOrientation S.puncturedOrientation diffeo

namespace Bigon

lemma continuousOn_stripPoint :
    ContinuousOn (fun q : ℝ × ℝ => stripPoint q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ univ) :=
  (contMDiffOn_stripPoint (x := fun q : ℝ × ℝ => q.1) (y := fun q : ℝ × ℝ => q.2) contDiff_fst
    contDiff_snd fun _ hq => hq.1).continuousOn

/-- Across the disc a point at either end of the strip is on the side of that end. -/
lemma val_zero_eq (x : bigon.punctured) :
    SmoothDisc.val x.1 0 = (2 * (stripInv x).1 - 1) * stripScale (stripInv x).2 := by
  conv_lhs => rw [← stripPoint_stripInv x]
  rw [val_stripPoint (stripInv_mem x), stripPlane, planePoint_zero]

/-- Two boundary points lie on one edge if they lie on one side of the axis. -/
lemma sameBoundaryEdge_iff_val {x y : bigon.punctured} (hx : (𝓡∂ 2).IsBoundaryPoint x)
    (hy : (𝓡∂ 2).IsBoundaryPoint y) :
    SameBoundaryEdge x y ↔ 0 < SmoothDisc.val x.1 0 * SmoothDisc.val y.1 0 := by
  have hs := mul_pos (stripScale_pos (stripInv x).2) (stripScale_pos (stripInv y).2)
  have ex := (isBoundaryPoint_iff (q := (x, (0 : ℝ)))).1 hx
  have ey := (isBoundaryPoint_iff (q := (y, (0 : ℝ)))).1 hy
  change (stripInv x).1 = 0 ∨ (stripInv x).1 = 1 at ex
  change (stripInv y).1 = 0 ∨ (stripInv y).1 = 1 at ey
  rw [val_zero_eq, val_zero_eq]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [stripInv_eq_of_sameBoundaryEdge h] at ex ⊢
    rcases ey with e | e <;> rw [e] <;> norm_num <;> nlinarith
  · refine sameBoundaryEdge_of_eq (p := (x, (0 : ℝ))) (q := (y, (0 : ℝ))) ex ?_
    show (stripInv x).1 = (stripInv y).1
    rcases ex with e | e <;> rcases ey with e' | e' <;> rw [e, e'] at h ⊢ <;> norm_num at h ⊢ <;>
      nlinarith [hs]

/-- The two marked points are those of the circle on the axis. -/
lemma mem_marked_iff_val_zero {z : SmoothDisc} :
    z ∈ bigon.marked ↔ ‖z.val‖ = 1 ∧ z.val 0 = 0 := by
  have h := norm_sq_plane z.val
  rw [Bigon.mem_marked_iff]
  refine ⟨fun h1 => ?_, fun ⟨h1, h0⟩ => ?_⟩
  · have hn := z.norm_val_le
    have hn' := norm_nonneg z.val
    constructor <;> nlinarith
  · rw [h1, h0] at h
    linarith

end Bigon

namespace BigonModel

open Bigon

variable {S : MarkedSurface} (M : BigonModel S)

/-- The order along the boundary is carried over. -/
theorem boundaryPrecedes {x y : bigon.punctured} (h : bigon.BoundaryPrecedes x.1 y.1) :
    S.BoundaryPrecedes (M.diffeo x).1 (M.diffeo y).1 := by
  have key := DiscTangle.precedes_sides (P := bigon.marked) DiscTangle.bigon_poles.1
    DiscTangle.bigon_poles.2 h
  have hedge := sameBoundaryEdge_of_boundaryPrecedes h
  obtain ⟨ψ, hψ, hs⟩ := exists_edgeChart_finite (o := bigon.puncturedOrientation)
    hedge.mem_boundary (finite_singleton y) (by simpa)
  obtain ⟨v, hv⟩ := hψ.eq_edgePoint hedge.mem_boundary (hs (mem_insert _ _))
  obtain ⟨w, hw⟩ := hψ.eq_edgePoint hedge.symm.mem_boundary (hs (mem_insert_of_mem _ rfl))
  subst hv hw
  rcases lt_trichotomy w v with e | e | e
  · exact (hψ.map M.orientation).boundaryPrecedes e
  · subst e
    rcases key with ⟨-, -, k⟩ | ⟨-, -, k⟩ <;> exact absurd k (lt_irrefl _)
  · have key' := DiscTangle.precedes_sides (P := bigon.marked) DiscTangle.bigon_poles.1
      DiscTangle.bigon_poles.2 (hψ.boundaryPrecedes e)
    rcases key with ⟨k1, -, k⟩ | ⟨k1, -, k⟩ <;> rcases key' with ⟨k1', k2', k'⟩ | ⟨k1', k2', k'⟩ <;>
      linarith

/-- Positive order is carried back to the bigon. -/
theorem isPositivelyOrdered {T : Tangle S.punctured} (hT : T.IsPositivelyOrdered) :
    (T.map M.diffeo.symm).IsPositivelyOrdered := fun p q h => by
  refine hT p q ?_
  have h' := M.boundaryPrecedes h
  rwa [show M.diffeo ((T.map M.diffeo.symm).endPoint p).proj.1 = (T.endPoint p).proj.1 from
      M.diffeo.apply_symm_apply _,
    show M.diffeo ((T.map M.diffeo.symm).endPoint q).proj.1 = (T.endPoint q).proj.1 from
      M.diffeo.apply_symm_apply _] at h'

lemma val_symm (x : S.punctured) : (M.diffeo.symm x).1 = M.homeo.symm x.1 := by
  rw [Homeomorph.eq_symm_apply, ← M.val_diffeo, Diffeomorph.apply_symm_apply]

/-- In a simple diagram each arc leads from one edge to the other. -/
theorem not_sameBoundaryEdge (hM : S.BoundaryMarked) {T : Tangle S.punctured} (hT : T.IsSimple)
    (i : Fin T.numArcs) :
    ¬SameBoundaryEdge (M.diffeo.symm (T.endPoint (i, false)).proj.1)
      (M.diffeo.symm (T.endPoint (i, true)).proj.1) := fun hsame => by
  let e : S.carrier ≃ₜ closedBall (0 : ℂ) 1 := M.homeo.symm.trans SmoothDisc.toClosedBall
  have hb : ∀ c, (𝓡∂ 2).IsBoundaryPoint (M.diffeo.symm (T.endPoint (i, c)).proj.1) := fun c =>
    (isBoundaryPoint_diffeomorph _ _).2 (T.isTangleBand.end_boundary i c)
  have hpos := (sameBoundaryEdge_iff_val (hb false) (hb true)).1 hsame
  have hre : ∀ z : S.carrier, (e z : ℂ).re = SmoothDisc.val (M.homeo.symm z) 0 ∧
      (e z : ℂ).im = SmoothDisc.val (M.homeo.symm z) 1 := fun z => by
    show (Complex.orthonormalBasisOneI.repr.symm _).re = _ ∧
      (Complex.orthonormalBasisOneI.repr.symm _).im = _
    simp
  set a := T.discEnd e (i, false)
  set b := T.discEnd e (i, true)
  have hab : a ≠ b := hT.1.discEnd_ne e (by simp)
  have hre' : 0 < a.re * b.re := by
    show 0 < (e _ : ℂ).re * (e _ : ℂ).re
    rw [(hre _).1, (hre _).1, ← M.val_symm, ← M.val_symm]
    exact hpos
  have hn : ∀ c, (T.discEnd e (i, c)).re ^ 2 + (T.discEnd e (i, c)).im ^ 2 = 1 := fun c => by
    have := Complex.normSq_eq_norm_sq (T.discEnd e (i, c))
    rw [T.norm_discEnd e, Complex.normSq_apply] at this
    linarith
  have ha : a.re ^ 2 + a.im ^ 2 = 1 := hn false
  have hb' : b.re ^ 2 + b.im ^ 2 = 1 := hn true
  have hdot : a.re * b.re + a.im * b.im < 1 := by
    by_contra hle
    refine hab (Complex.ext ?_ ?_) <;>
      nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)]
  -- the two marked points lie on one side of the chord
  have hK : (b.re - a.re) ^ 2 < (a.re * b.im - a.im * b.re) ^ 2 := by
    nlinarith [mul_pos hre' (sub_pos.2 hdot)]
  obtain ⟨p, hp, h₁⟩ := hT.exists_marked_lineHeight_nonpos e hM i false
  obtain ⟨q, hq, h₂⟩ := hT.exists_marked_lineHeight_nonpos e hM i true
  have hax : ∀ r ∈ S.marked, (e r : ℂ).re = 0 ∧ (e r : ℂ).im ^ 2 = 1 := fun r hr => by
    have hm : M.homeo.symm r ∈ bigon.marked := (M.marked_iff _).1 (by simpa using hr)
    obtain ⟨h1, h0⟩ := Bigon.mem_marked_iff_val_zero.1 hm
    refine ⟨(hre r).1.trans h0, ?_⟩
    rw [(hre r).2]
    have := norm_sq_plane (SmoothDisc.val (M.homeo.symm r))
    rw [h1, h0] at this
    linarith
  obtain ⟨hp0, hp1⟩ := hax p hp
  obtain ⟨hq0, hq1⟩ := hax q hq
  change lineHeight a b (e p) ≤ 0 at h₁
  change lineHeight b a (e q) ≤ 0 at h₂
  simp only [lineHeight, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, hp0, hq0] at h₁ h₂
  set K := a.re * b.im - a.im * b.re
  set D := b.re - a.re
  have e₁ : K + (e p : ℂ).im * D ≤ 0 := by simp only [K, D]; linarith
  have e₂ : 0 ≤ K + (e q : ℂ).im * D := by simp only [K, D]; linarith
  rcases sq_eq_one_iff.1 hp1 with ep | ep <;> rcases sq_eq_one_iff.1 hq1 with eq' | eq' <;>
    rw [ep] at e₁ <;> rw [eq'] at e₂
  · rw [show K = -D by linarith, neg_sq] at hK
    exact lt_irrefl _ hK
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg e₁ e₂]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg e₁ e₂]
  · rw [show K = D by linarith] at hK
    exact lt_irrefl _ hK

/-- An arc between the two edges is parallel to the corner arc at either marked point. -/
theorem isParallelToCorner (hM : S.BoundaryMarked) {T : Tangle S.punctured} {i : Fin T.numArcs}
    (hi : ¬SameBoundaryEdge (M.diffeo.symm (T.endPoint (i, false)).proj.1)
      (M.diffeo.symm (T.endPoint (i, true)).proj.1)) {p : S.carrier} (hp : p ∈ S.marked) :
    T.IsParallelToCorner i p := by
  obtain ⟨ψ, hψ⟩ := exists_isCornerChart hp (hM (by simpa using hp))
  refine ⟨1, 1, hψ.cornerArc 1 1, (0 : Fin 1), hψ.isCornerArc 1 1, ?_⟩
  set B := (hψ.cornerArc 1 1).toTangle
  set g : ℝ → SmoothDisc := fun y => M.homeo.symm (ψ (halfPlanePoint !₂[0, y, 0]))
  have hgc : Continuous g :=
    M.homeo.symm.continuous.comp (hψ.chart.2.1.continuous.comp (Continuous.subtype_mk
      (by fun_prop) _))
  have hgi : Injective g := fun y y' e => by
    have := congrArg Subtype.val (hψ.chart.1.injective (M.homeo.symm.injective e))
    simpa [halfPlanePoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) this
  have hg0 : g 0 ∈ bigon.marked := by
    refine (M.marked_iff _).1 ?_
    simp only [g, Homeomorph.apply_symm_apply]
    have : halfPlanePoint !₂[0, 0, 0] = halfPlanePoint 0 :=
      Subtype.ext (by simp [halfPlanePoint])
    rw [this, hψ.origin]
    exact hp
  have hgn : ∀ y, y ≠ 0 → g y ∉ bigon.marked := fun y hy hm => by
    have hm' : ψ (halfPlanePoint !₂[0, y, 0]) ∈ S.marked := by
      simpa [g] using (M.marked_iff _).2 hm
    have := congrArg Subtype.val (hψ.chart.1.injective ((hψ.isolated _ hm').trans hψ.origin.symm))
    simpa [halfPlanePoint, hy] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) this
  have hgb : ∀ y, ‖(g y).val‖ = 1 := fun y => by
    by_cases hy : y = 0
    · exact (Bigon.mem_marked_iff_val_zero.1 (hy ▸ hg0)).1
    have hbd : (𝓡∂ 2).IsBoundaryPoint (ψ (halfPlanePoint !₂[0, y, 0])) :=
      hψ.chart.isBoundaryPoint (by simp [halfPlanePoint])
    have hx : ψ (halfPlanePoint !₂[0, y, 0]) ∈ S.punctured := fun hm =>
      hgn y hy ((M.marked_iff _).1 (by simpa [g] using hm))
    have hb' : (𝓡∂ 2).IsBoundaryPoint (M.diffeo.symm ⟨_, hx⟩) :=
      (isBoundaryPoint_diffeomorph _ _).2
        (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2 hbd)
    have := SmoothDisc.mem_boundary_iff.1
      (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 hb')
    rwa [M.val_symm] at this
  have hside : ∀ y, y ≠ 0 → (g y).val 0 ≠ 0 := fun y hy h =>
    hgn y hy (Bigon.mem_marked_iff_val_zero.2 ⟨hgb y, h⟩)
  have hf : ∀ k : Fin 2, Continuous fun y => (g y).val k := fun k =>
    (PiLp.continuous_apply 2 _ k).comp (SmoothDisc.continuous_val.comp hgc)
  have hsq : ∀ y, (g y).val 0 ^ 2 + (g y).val 1 ^ 2 = 1 := fun y => by
    have := norm_sq_plane (g y).val
    rw [hgb y] at this
    linarith
  -- the chart passes the marked point from one edge to the other
  have hopp : (g (-(1 / 2))).val 0 * (g (1 / 2)).val 0 < 0 := by
    by_contra hle
    have hne := mul_ne_zero (hside (-(1 / 2)) (by norm_num)) (hside (1 / 2) (by norm_num))
    have hp0 : 0 < (g (-(1 / 2))).val 0 * (g (1 / 2)).val 0 :=
      (not_lt.1 hle).lt_of_ne hne.symm
    have hsign : ∀ y ∈ Icc (-(1 / 2) : ℝ) (1 / 2), y ≠ 0 →
        0 < (g (1 / 2)).val 0 * (g y).val 0 := by
      intro y hy hy0
      by_contra hn
      rcases lt_or_gt_of_ne hy0 with l | l
      · have hend : 0 ≤ (g (1 / 2)).val 0 * (g (-(1 / 2))).val 0 := by linarith
        obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hy.1
          (((hf 0).const_mul ((g (1 / 2)).val 0)).continuousOn) ⟨not_lt.1 hn, hend⟩
        exact hside z (by linarith [hz.2])
          ((mul_eq_zero.1 hz0).resolve_left (hside _ (by norm_num)))
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hy.2
          (((hf 0).const_mul ((g (1 / 2)).val 0)).continuousOn)
          ⟨not_lt.1 hn, mul_self_nonneg _⟩
        exact hside z (by linarith [hz.1])
          ((mul_eq_zero.1 hz0).resolve_left (hside _ (by norm_num)))
    set t := (g 0).val 1
    have ht : t ^ 2 = 1 := by
      have := hsq 0
      rw [(Bigon.mem_marked_iff_val_zero.1 hg0).2] at this
      linarith
    set F := fun y => t * (g y).val 1
    have hF0 : F 0 = 1 := by simp only [F]; linarith [sq t]
    have hlt : ∀ y, y ≠ 0 → F y < 1 := fun y hy => by
      have h2 : F y ^ 2 < 1 := by
        simp only [F, mul_pow, ht, one_mul]
        nlinarith [hsq y, (sq_pos_iff).2 (hside y hy)]
      nlinarith
    set m := max (F (-(1 / 2))) (F (1 / 2))
    have hm : m < 1 := max_lt (hlt _ (by norm_num)) (hlt _ (by norm_num))
    have hFc : Continuous F := (hf 1).const_mul t
    obtain ⟨y₁, hy₁, e₁⟩ := intermediate_value_Icc (show (-(1 / 2) : ℝ) ≤ 0 by norm_num)
      hFc.continuousOn (show (m + 1) / 2 ∈ Icc (F (-(1 / 2))) (F 0) by
        rw [hF0]; constructor <;> linarith [le_max_left (F (-(1 / 2))) (F (1 / 2))])
    obtain ⟨y₂, hy₂, e₂⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      hFc.continuousOn (show (m + 1) / 2 ∈ Icc (F (1 / 2)) (F 0) by
        rw [hF0]; constructor <;> linarith [le_max_right (F (-(1 / 2))) (F (1 / 2))])
    have hn₁ : y₁ ≠ 0 := fun e => by rw [e, hF0] at e₁; linarith
    have hn₂ : y₂ ≠ 0 := fun e => by rw [e, hF0] at e₂; linarith
    have ht0 : t ≠ 0 := fun e => by rw [e] at ht; norm_num at ht
    have h1 : (g y₁).val 1 = (g y₂).val 1 := mul_left_cancel₀ ht0 (e₁.trans e₂.symm)
    have h0 : (g y₁).val 0 = (g y₂).val 0 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1
        (show (g y₁).val 0 ^ 2 = (g y₂).val 0 ^ 2 by
          have a₁ := hsq y₁
          have a₂ := hsq y₂
          rw [h1] at a₁
          linarith) with e | e
      · exact e
      · have a₁ := hsign y₁ ⟨hy₁.1, hy₁.2.trans (by norm_num)⟩ hn₁
        have a₂ := hsign y₂ ⟨(by norm_num : (-(1 / 2) : ℝ) ≤ 0).trans hy₂.1, hy₂.2⟩ hn₂
        rw [e] at a₁
        nlinarith
    have := hgi (SmoothDisc.val_injective (plane_ext h0 h1))
    rcases lt_or_gt_of_ne hn₁ with l | l <;> linarith [hy₁.2, hy₂.1, lt_of_le_of_ne hy₂.1 hn₂.symm]
  -- homotopy in strip coordinates
  set X : ℝ → ℝ × ℝ := fun t => stripInv (M.diffeo.symm (T.arc i t).proj.1)
  set Y : ℝ → ℝ × ℝ := fun t => stripInv (M.diffeo.symm (B.arc (0 : Fin 1) t).proj.1)
  have hXc : ∀ (U : Tangle S.punctured) (j : Fin U.numArcs), ContinuousOn
      (fun t => stripInv (M.diffeo.symm (U.arc j t).proj.1)) (Icc 0 1) := fun U j =>
    contMDiff_stripInv.continuous.comp_continuousOn (M.diffeo.symm.continuous.comp_continuousOn
      (continuous_fst.comp_continuousOn ((U.contMDiffOn_arcCurve j).continuousOn)))
  have hends : ∀ (U : Tangle S.punctured) (j : Fin U.numArcs) (c : Bool),
      (stripInv (M.diffeo.symm (U.endPoint (j, c)).proj.1)).1 = 0 ∨
        (stripInv (M.diffeo.symm (U.endPoint (j, c)).proj.1)).1 = 1 := fun U j c =>
    (Bigon.isBoundaryPoint_iff (q := (M.diffeo.symm (U.endPoint (j, c)).proj.1, (0 : ℝ)))).1
      ((isBoundaryPoint_diffeomorph _ _).2 (U.isTangleBand.end_boundary j c))
  have hBcross : ¬SameBoundaryEdge (M.diffeo.symm (B.endPoint ((0 : Fin 1), false)).proj.1)
      (M.diffeo.symm (B.endPoint ((0 : Fin 1), true)).proj.1) := fun hs => by
    have hval : ∀ c, (M.diffeo.symm (B.endPoint ((0 : Fin 1), c)).proj.1).1 =
        g (cond c (1 / 2) (-(1 / 2))) := fun c => by
      rw [M.val_symm]
      exact congrArg M.homeo.symm
        (congrArg Prod.fst (hψ.val_endPoint_cornerArc 1 1 ((0 : Fin 1), c)))
    have := (sameBoundaryEdge_iff_val
      ((isBoundaryPoint_diffeomorph _ _).2 (B.isTangleBand.end_boundary _ _))
      ((isBoundaryPoint_diffeomorph _ _).2 (B.isTangleBand.end_boundary _ _))).1 hs
    erw [hval false, hval true] at this
    exact lt_asymm hopp this
  have hflip : ∀ {x y : bigon.punctured}, (stripInv x).1 = 0 ∨ (stripInv x).1 = 1 →
      (stripInv y).1 = 0 ∨ (stripInv y).1 = 1 → ¬SameBoundaryEdge x y →
      (stripInv y).1 = 1 - (stripInv x).1 := fun {x y} hx hy hn => by
    have hne : (stripInv x).1 ≠ (stripInv y).1 := fun e =>
      hn (sameBoundaryEdge_of_eq (p := (x, (0 : ℝ))) (q := (y, (0 : ℝ))) hx e)
    rcases hx with e | e <;> rcases hy with e' | e' <;> rw [e, e'] at hne ⊢ <;> simp_all
  have hX1 : (X 1).1 = 1 - (X 0).1 := hflip (hends T i false) (hends T i true) hi
  have hY1 : (Y 1).1 = 1 - (Y 0).1 :=
    hflip (hends B (0 : Fin 1) false) (hends B (0 : Fin 1) true) hBcross
  classical
  set r : Bool := decide ((X 0).1 ≠ (Y 0).1)
  set k : ℝ → ℝ := fun t => if r then 1 - t else t
  have hk : MapsTo k (Icc 0 1) (Icc 0 1) := fun t ht => by
    simp only [k]
    split_ifs <;> constructor <;> linarith [ht.1, ht.2]
  set Z : ℝ × ℝ → ℝ × ℝ := fun q => (1 - q.1) • X q.2 + q.1 • Y (k q.2)
  have hZ : MapsTo Z (Icc 0 1 ×ˢ Icc 0 1) (Icc (0 : ℝ) 1 ×ˢ univ) := fun q hq =>
    ⟨convex_Icc (0 : ℝ) 1 (stripInv_mem _) (stripInv_mem _) (sub_nonneg.2 hq.1.2) hq.1.1
      (sub_add_cancel 1 q.1), mem_univ _⟩
  refine ⟨r, fun q => M.diffeo (stripPoint (Z q).1 (Z q).2), ?_, fun t ht => ?_, fun t ht => ?_,
    fun c s hs => ?_⟩
  · refine M.diffeo.continuous.comp_continuousOn (continuousOn_stripPoint.comp ?_ hZ)
    exact ((continuousOn_const.sub continuousOn_fst).smul
      ((hXc T i).comp continuousOn_snd fun q hq => hq.2)).add
      (continuousOn_fst.smul ((hXc B (0 : Fin 1)).comp
        ((show Continuous k by simp only [k]; split_ifs <;> fun_prop).comp_continuousOn
          continuousOn_snd)
        fun q hq => hk hq.2))
  · simp only [Z, sub_zero, one_smul, zero_smul, add_zero, X, stripPoint_stripInv,
      Diffeomorph.apply_symm_apply]
  · simp only [Z, sub_self, one_smul, zero_smul, zero_add, Y, k, stripPoint_stripInv,
      Diffeomorph.apply_symm_apply]
    rfl
  · refine (isBoundaryPoint_diffeomorph _ _).2 ?_
    have hZ1 : (Z (s, endTime c)).1 = (X (endTime c)).1 := by
      have hXY : (Y (k (endTime c))).1 = (X (endTime c)).1 := by
        by_cases hr : (X 0).1 = (Y 0).1
        · have hr' : r = false := by simp [r, hr]
          cases c <;> simp [k, hr', endTime, hX1, hY1, hr]
        · have : (Y 0).1 = 1 - (X 0).1 := by
            rcases hends T i false with e | e <;> rcases hends B (0 : Fin 1) false with e' | e' <;>
              simp only [X, Y] at hr ⊢ <;>
              simp only [Tangle.endPoint, endTime, cond_false] at e e' <;>
              rw [e, e'] at hr ⊢ <;> simp_all
          have hr' : r = true := by simp [r, hr]
          cases c <;> simp [k, hr', endTime, hX1, hY1, this]
      simp only [Z, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hXY]
      ring
    exact (isBoundaryPoint_stripPoint (hZ ⟨hs, endTime_mem c⟩).1 _).2 (hZ1 ▸ hends T i c)

end BigonModel

end Canon.Skein

end
