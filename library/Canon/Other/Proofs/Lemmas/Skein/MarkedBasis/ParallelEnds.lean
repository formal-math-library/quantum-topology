import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.LinkSpan
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.ParallelArc
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart

/-!
# Separating the ends of a link with a parallel arc

Of the ends of a positively ordered link at one point the highest moves a little forward along the
edge, away from the half disc of a parallel arc. So all ends get distinct positions and the arc
stays parallel.

## Main results

* `Canon.MarkedSurface.exists_isParallelArc_injective_ends`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology
open Canon.Skein

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A positively ordered link with a parallel arc is isotopic to one with a parallel arc along the
same half disc and ends at distinct points in positive order. -/
theorem exists_isParallelArc_injective_ends {α : StatedTangle S.punctured} (hα : S.IsLink α)
    (hp : α.toTangle.IsPositivelyOrdered) {i : Fin α.numArcs}
    {f : Metric.closedBall (0 : ℂ) 1 → S.carrier} (h : α.toTangle.IsParallelArc i f) :
    ∃ (β : StatedTangle S.punctured) (j : Fin β.numArcs), α.IsIsotopic β ∧ S.IsLink β ∧
      β.toTangle.IsPositivelyOrdered ∧ Injective (fun p : β.End => (β.endPoint p).proj.1) ∧
      β.toTangle.IsParallelArc j f := by
  classical
  induction hn : {p : α.End | ∃ r, r ≠ p ∧ (α.endPoint r).proj.1 = (α.endPoint p).proj.1}.ncard
    using Nat.strong_induction_on generalizing α i with
  | _ n ih =>
  by_cases hinj : Injective fun p : α.End => (α.endPoint p).proj.1
  · exact ⟨α, i, .refl _, hα, hp, hinj, h⟩
  obtain ⟨p₀, r₀, he₀, hne₀⟩ := not_injective_iff.1 hinj
  set pos : α.End → S.punctured := fun p => (α.endPoint p).proj.1
  set x := pos p₀
  -- the highest end at the point
  obtain ⟨q, hq, hmax⟩ := (toFinite {p : α.End | pos p = x}).exists_maximalFor
    (fun p => (α.endPoint p).height) _ ⟨p₀, rfl⟩
  obtain ⟨r, hrq, hr⟩ : ∃ r, r ≠ q ∧ pos r = x := by
    rcases eq_or_ne p₀ q with rfl | e
    exacts [⟨r₀, hne₀.symm, he₀.symm⟩, ⟨p₀, e, rfl⟩]
  have hbq : (𝓡∂ 2).IsBoundaryPoint x := α.isTangleBand.end_boundary p₀.1 p₀.2
  have hm : HasMarkedCircle x := hα.2 p₀
  have hxD : x ∉ Tangle.overDisc f := fun hx => hrq <| α.toTangle.endPoint_injective <| by
    have key : ∀ p : α.End, pos p = x → ∃ t ∈ Icc (0 : ℝ) 1,
        (α.arc i t).proj = (α.endPoint p).proj := fun p e =>
      h.only _ ⟨_, α.toTangle.endPoint_mem_support p, rfl⟩ (e ▸ hx :)
    obtain ⟨s, hs, es⟩ := key r hr
    obtain ⟨t, ht, et⟩ := key q hq
    rw [← es, ← et, h.injOn hs ht (congrArg Subtype.val ((congrArg Prod.fst es).trans
      (hr.trans (hq.symm.trans (congrArg Prod.fst et).symm))))]
  -- a chart along the edge and a small one about the point
  set E := {z ∈ range pos | SameBoundaryEdge x z}
  have hEfin : E.Finite := (finite_range pos).subset (sep_subset _ _)
  obtain ⟨Ψ, hΨ, hΨE⟩ := exists_edgeChart_finite (o := S.puncturedOrientation) hbq hEfin
    fun z hz => hz.2
  obtain ⟨a, ha⟩ := hΨ.eq_edgePoint hbq (hΨE (mem_insert _ _))
  set W : Set S.punctured := (Tangle.overDisc f)ᶜ ∩ (range pos \ {x})ᶜ
  have hW : W ∈ 𝓝 x := ((Tangle.isClosed_overDisc h.isEmbedding).isOpen_compl.inter
    (((finite_range pos).subset sdiff_subset).isClosed.isOpen_compl)).mem_nhds
      ⟨hxD, fun e => e.2 rfl⟩
  obtain ⟨ψ, hψ, hψx, hψW⟩ := exists_isPositiveHalfPlaneChart (o := S.puncturedOrientation) hbq hW
  rw [← edgePoint_zero] at hψx
  obtain ⟨δ, hδ, -, hshift⟩ := exists_chartShift (F := S.punctured) (o := S.puncturedOrientation)
  obtain ⟨Φ, hΦ, h0, ⟨C, hC, hCψ, hΦout⟩, hΦv⟩ := hshift hψ
  have hfix : ∀ z ∉ range ψ, ∀ s, Φ s z = z := fun z hz s => hΦout s z fun hc => hz (hCψ hc)
  have : Nonempty (EuclideanHalfSpace 2) := ⟨edgePoint 0⟩
  set g : ℝ → ℝ := fun s => (invFun Ψ (ψ (edgePoint s))).1 1
  have hψc : Continuous fun s => ψ (edgePoint s) := hψ.1.continuous.comp continuous_edgePoint
  have hgc : ContinuousAt g 0 := ((PiLp.continuous_apply 2 _ 1).comp
    continuous_subtype_val).continuousAt.comp (ContinuousAt.comp' (by
      rw [hψx, ← ha]
      exact (IsPositiveHalfPlaneChart.contMDiffAt_invFun hΨ (edgePoint a)).continuousAt)
      hψc.continuousAt)
  have hΨv : ∀ b, (invFun Ψ (Ψ (edgePoint b))).1 1 = b := fun b => by
    rw [leftInverse_invFun hΨ.1.injective]
    simp [edgePoint_val]
  have hg0 : g 0 = a := by simp only [g, hψx, ← ha, hΨv]
  have hgap : ∀ᶠ s in 𝓝 0, ∀ z ∈ E, z ≠ x → |g s - a| < |(invFun Ψ z).1 1 - a| := by
    refine (eventually_all_finite hEfin).2 fun z hz => ?_
    by_cases hzx : z = x
    · exact .of_forall fun _ h => (h hzx).elim
    obtain ⟨b, rfl⟩ := hΨ.eq_edgePoint hz.2.symm.mem_boundary (hΨE (mem_insert_of_mem _ hz))
    have hba : 0 < |(invFun Ψ (Ψ (edgePoint b))).1 1 - a| := by
      rw [hΨv, abs_pos, sub_ne_zero]
      exact fun e => hzx (e ▸ ha)
    filter_upwards [((hgc.sub continuousAt_const).abs).eventually
      (eventually_lt_nhds (show |g 0 - a| < |(invFun Ψ (Ψ (edgePoint b))).1 1 - a| by
        rwa [hg0, sub_self, abs_zero]))] with s hs _ using hs
  obtain ⟨w, ⟨hwgap, hwΨ, hwδ⟩, hw0 : w < 0⟩ := (((hgap.and ((hψc.continuousAt.eventually
    (hΨ.1.isOpen_range.mem_nhds
        (show ψ (edgePoint 0) ∈ range Ψ from hψx ▸ hΨE (mem_insert _ _)))).and
      (eventually_abs_sub_lt 0 hδ))).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Iio 0))).exists
  rw [sub_zero] at hwδ
  set y := ψ (edgePoint w) with hy
  have hxy : S.BoundaryPrecedes x.1 y.1 := by
    rw [← hψx]
    exact hψ.boundaryPrecedes hw0
  obtain ⟨b₀, hb₀⟩ := hΨ.eq_edgePoint (hψ.isBoundaryPoint_edgePoint w) hwΨ
  have hgw : g w = b₀ := by simp only [g, ← hb₀, hΨv]
  have hma : HasMarkedCircle (Ψ (edgePoint a)) := ha.symm ▸ hm
  have hb₀a : b₀ < a := (hΨ.boundaryPrecedes_iff hma).1 (by rw [ha, hb₀]; exact hxy)
  have hyne : ∀ p, pos p ≠ y := fun p e => by
    have hyW : y ∈ W := hψW _
    have : pos p = x := by_contra fun hne => hyW.2 ⟨⟨p, e⟩, fun e' => hne (e.trans e')⟩
    have := hψ.1.injective (hψx.trans (this.symm.trans e))
    have := congrArg (fun v : EuclideanHalfSpace 2 => v.1 1) this
    simp [edgePoint_val] at this
    exact hw0.ne this.symm
  -- the moved link
  obtain ⟨χ, hχ, hχ1, -, hχO⟩ := exists_contDiff_bump
    (isCompact_singleton (x := (α.endPoint q).proj.2))
    (((finite_range fun p : α.End => (α.endPoint p).proj.2).subset
      (sdiff_subset (t := {(α.endPoint q).proj.2}))).isClosed.isOpen_compl)
    (singleton_subset_iff.2 fun hh => hh.2 rfl)
  rw [nhdsSet_singleton] at hχ1
  have hχ0 : ∀ p, (α.endPoint p).proj.2 ≠ (α.endPoint q).proj.2 →
      ∀ᶠ u in 𝓝 (α.endPoint p).proj.2, χ u = 0 := fun p hne =>
    notMem_tsupport_iff_eventuallyEq.1 fun hmem => hχO hmem ⟨⟨p, rfl⟩, hne⟩
  set ρ : ℝ → ℝ := fun u => w * χ u
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.mul hχ
  have hT : ∀ p : α.End, IsLayerPoint Φ ρ (α.endPoint p).proj := fun p => by
    refine .inl ?_
    by_cases hh : (α.endPoint p).proj.2 = (α.endPoint q).proj.2
    · rw [hh]
      filter_upwards [hχ1] with u hu
      simp only [ρ, hu, hχ1.self_of_nhds]
    · filter_upwards [hχ0 p hh] with u hu
      simp only [ρ, hu, (hχ0 p hh).self_of_nhds]
  have hpos : ∀ p, Φ (ρ (α.endPoint p).proj.2) (pos p) = if p = q then y else pos p := fun p => by
    split_ifs with e
    · subst e
      simp only [ρ, hχ1.self_of_nhds, mul_one]
      have := hΦv 0 w (by simpa using hδ) hwδ
      rw [sub_zero, hψx] at this
      rw [hq]
      exact this
    by_cases hx : pos p = x
    · have hne : (α.endPoint p).proj.2 ≠ (α.endPoint q).proj.2 :=
        α.isTangleBand.heights_ne p q e (by
          show SameBoundaryEdge (pos p) (pos q)
          rw [hx, hq]
          exact mem_connectedComponentIn hbq)
      simp only [ρ, (hχ0 p hne).self_of_nhds, mul_zero, h0]
    · exact hfix _ (fun ⟨v, hv⟩ => (hψW v).2 (hv.symm ▸ ⟨⟨p, rfl⟩, hx⟩)) _
  set β : StatedTangle S.punctured := ⟨layerTangle hΦ hρ h0 α.toTangle hT, α.state⟩
  have hiso : α.IsIsotopic β := isIsotopic_layerTangle hΦ hρ h0 α.toTangle hT α.state
  have hβpos : ∀ p : α.End, ((β.endPoint p).proj.1 : S.punctured) = if p = q then y else pos p :=
    hpos
  have hsame : ∀ z : S.punctured, z ∈ range pos → SameBoundaryEdge x z → z ≠ x →
      ∃ b, Ψ (edgePoint b) = z ∧ |b₀ - a| < |b - a| := fun z hz hxz hne => by
    obtain ⟨b, hb⟩ := hΨ.eq_edgePoint hxz.symm.mem_boundary
      (hΨE (mem_insert_of_mem _ ⟨hz, hxz⟩))
    have := hwgap z ⟨hz, hxz⟩ hne
    rw [hgw, ← hb, hΨv] at this
    exact ⟨b, hb, this⟩
  have hpβ : β.toTangle.IsPositivelyOrdered := by
    intro (u : α.End) (v : α.End) huv
    rw [hβpos, hβpos] at huv
    show (α.endPoint u).height < (α.endPoint v).height
    have hmy : HasMarkedCircle y := hm.of_sameBoundaryEdge
        (sameBoundaryEdge_of_boundaryPrecedes hxy)
    by_cases hu : u = q <;> by_cases hv : v = q
    · rw [if_pos hu, if_pos hv] at huv
      exact absurd huv (MarkedSurface.not_boundaryPrecedes_self hmy)
    · subst hu
      rw [if_pos rfl, if_neg hv] at huv
      refine hp _ _ ?_
      show S.BoundaryPrecedes (pos _).1 (pos v).1
      by_cases hvx : pos v = x
      · exact absurd (hvx ▸ huv) (MarkedSurface.not_boundaryPrecedes_symm hm hxy)
      obtain ⟨b, hb, hbd⟩ := hsame _ ⟨v, rfl⟩
        ((sameBoundaryEdge_of_boundaryPrecedes hxy).trans
          (sameBoundaryEdge_of_boundaryPrecedes huv)) hvx
      rw [← show Ψ (edgePoint b₀) = y from hb₀, ← hb,
        hΨ.boundaryPrecedes_iff (hb₀.symm ▸ hmy)] at huv
      rw [hq, ← ha, ← hb, hΨ.boundaryPrecedes_iff hma]
      exact huv.trans hb₀a
    · subst hv
      rw [if_pos rfl, if_neg hu] at huv
      by_cases hux : pos u = x
      · refine lt_of_le_of_ne ?_ (α.isTangleBand.heights_ne u _ hu (by
          show SameBoundaryEdge (pos u) (pos _)
          rw [hux, hq]
          exact mem_connectedComponentIn hbq))
        exact (le_total _ _).elim id fun hle => hmax hux hle
      refine hp _ _ ?_
      show S.BoundaryPrecedes (pos u).1 (pos _).1
      obtain ⟨b, hb, hbd⟩ := hsame _ ⟨u, rfl⟩
        ((sameBoundaryEdge_of_boundaryPrecedes hxy).trans
          (sameBoundaryEdge_of_boundaryPrecedes huv).symm) hux
      have hmb : HasMarkedCircle (Ψ (edgePoint b)) := hb.symm ▸ hα.2 u
      rw [← show Ψ (edgePoint b₀) = y from hb₀, ← hb, hΨ.boundaryPrecedes_iff hmb] at huv
      rw [hq, ← ha, ← hb, hΨ.boundaryPrecedes_iff hmb]
      by_contra hle
      rw [not_lt] at hle
      rw [abs_of_neg (sub_neg.2 hb₀a), abs_of_nonpos (sub_nonpos.2 hle)] at hbd
      linarith
    · rw [if_neg hu, if_neg hv] at huv
      exact hp u v huv
  obtain ⟨j, hj⟩ := h.exists_of_support_over_eq (T' := β.toTangle) fun z hz =>
    mem_support_layerTangle_iff hΦ hρ h0 α.toTangle hT
      (mem_of_superset (hC.isClosed.isOpen_compl.mem_nhds fun hc => by
          obtain ⟨v, hv⟩ := hCψ hc
          exact (hv ▸ hψW v).1 hz)
        fun _ hc s => hΦout s _ hc)
  have hlt : {p : β.End | ∃ r, r ≠ p ∧ (β.endPoint r).proj.1 = (β.endPoint p).proj.1}.ncard < n :=
      by
    rw [← hn]
    refine ncard_lt_ncard ((ssubset_iff_of_subset fun (p : α.End) hp' => ?_).2
      ⟨q, ⟨r, hrq, hr.trans hq.symm⟩, ?_⟩) (toFinite _)
    · obtain ⟨(s : α.End), hsp, hs⟩ := hp'
      rw [hβpos, hβpos] at hs
      split_ifs at hs with e1 e2 e2
      exacts [absurd (e1.trans e2.symm) hsp, absurd hs.symm (hyne p), absurd hs (hyne s),
        ⟨s, hsp, hs⟩]
    · rintro ⟨(s : α.End), hsq, hs⟩
      rw [hβpos, hβpos] at hs
      split_ifs at hs with e1 e2 e2
      exacts [hsq e1, hsq e1, hyne s hs, e2 rfl]
  obtain ⟨γ, k, hγ, h1, h2, h3, h4⟩ := ih _ hlt (hα.of_isIsotopic hiso) hpβ hj rfl
  exact ⟨γ, k, hiso.trans _ _ _ hγ, h1, h2, h3, h4⟩

end Canon.MarkedSurface

end
