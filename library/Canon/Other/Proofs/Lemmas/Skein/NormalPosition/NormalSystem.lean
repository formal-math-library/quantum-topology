import Canon.Other.Proofs.Lemmas.Analysis.CrossingGraph
import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Other.Proofs.Lemmas.Manifold.EdgeVelocity
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.NormalSystem.Basic
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.SegmentTimes
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.FacePieces
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.TanglePieces
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.VerticalPoint

/-!
# The shadow of a normal diagram is a normal curve system

An embedded diagram is immersed on the surface, and near each point of its shadow only one strand
passes. When the diagram is in normal position with respect to a cutting into triangles, the arcs
of its inverse images leave the edges transversally, so its shadow crosses every edge in finitely
many smooth graphs and runs in each face in disjoint arcs between different sides.

## Main results

* `Canon.Skein.Tangle.IsEmbeddedDiagram.eventually_exists_time`
* `Canon.SurfaceGluing.IsNormal.isNormalSystem`
-/

noncomputable section

open Set Filter Function Topology Asymptotics
open scoped Manifold ContDiff

namespace Canon

open Skein

variable {S : MarkedSurface}

namespace Skein.Tangle

variable {α : Tangle S.punctured}

/-- The points of the projection of a tangle are the points of its strands. -/
lemma mem_fst_image_iff {y : S.punctured} :
    y ∈ Prod.fst '' α.image ↔ ∃ c, ∃ t ∈ times c, strandPos α c t = y := by
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rcases hw with hw | hw
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hw
      exact ⟨.inl i, t, mem_univ t, rfl⟩
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hw
      exact ⟨.inr i, t, ht, rfl⟩
  · rintro ⟨c, t, ht, rfl⟩
    refine ⟨_, ⟨α.strands c t, ?_, rfl⟩, rfl⟩
    rcases c with i | i
    exacts [.inl (mem_iUnion.2 ⟨i, mem_range_self t⟩),
      .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)]

namespace IsEmbeddedDiagram

variable (hd : α.IsEmbeddedDiagram) {c d : Fin α.numLoops ⊕ Fin α.numArcs}
include hd

/-- A point of the shadow of an embedded diagram is at one time of one strand, up to periods. -/
lemma eq_of_strandPos_eq {s t : ℝ} (hs : s ∈ times c) (ht : t ∈ times d)
    (e : strandPos α c s = strandPos α d t) :
    c = d ∧ ∃ m : ℤ, (c.isRight → m = 0) ∧ t = s + m := by
  obtain ⟨-, -, hll, hla, haa⟩ := hd
  rcases c with i | i <;> rcases d with j | j
  · obtain ⟨rfl, m, hm⟩ := hll i j s t e
    exact ⟨rfl, m, by simp, hm⟩
  · exact absurd e (hla i j s t ht)
  · exact absurd e.symm (hla j i t s hs)
  · obtain ⟨rfl, rfl⟩ := haa i j s hs t ht e
    exact ⟨rfl, 0, fun _ => rfl, by simp⟩

/-- Near one of its points the shadow of an embedded diagram is run through by one strand near
one time. -/
theorem eventually_exists_time {t₀ : ℝ} (ht₀ : t₀ ∈ times c) {U : Set ℝ} (hU : U ∈ 𝓝 t₀) :
    ∀ᶠ y in 𝓝 (strandPos α c t₀), y ∈ Prod.fst '' α.image →
      ∃ t ∈ U ∩ times c, strandPos α c t = y := by
  classical
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  set K : Fin α.numLoops ⊕ Fin α.numArcs → Set ℝ :=
    Sum.elim (fun _ => Icc (t₀ - 1 / 2) (t₀ + 1 / 2)) fun _ => Icc 0 1
  have hKt : ∀ d, K d ⊆ times d := by rintro (i | i) <;> simp [K, times]
  have hKc : ∀ d, IsCompact (K d) := by rintro (i | i) <;> exact isCompact_Icc
  set K' : Fin α.numLoops ⊕ Fin α.numArcs → Set ℝ := fun d =>
    if d = c then K d \ Metric.ball t₀ r else K d
  have hK' : ∀ d, IsCompact (strandPos α d '' K' d) := fun d => by
    have h : IsCompact (K' d) := by
      by_cases hd' : d = c
      · rw [show K' d = _ from if_pos hd']
        exact (hKc d).diff Metric.isOpen_ball
      · rw [show K' d = _ from if_neg hd']
        exact hKc d
    refine h.image_of_continuousOn ((contMDiffOn_strandPos d).continuousOn.mono ?_)
    refine Subset.trans ?_ (hKt d)
    simp only [K']
    split_ifs
    exacts [sdiff_subset, subset_rfl]
  have hnot : strandPos α c t₀ ∉ ⋃ d, strandPos α d '' K' d := fun hm => by
    obtain ⟨d, s, hs, e⟩ := mem_iUnion.1 hm
    have hsK : s ∈ K d := by
      simp only [K'] at hs
      split_ifs at hs
      exacts [hs.1, hs]
    obtain ⟨rfl, m, hm, hts⟩ := hd.eq_of_strandPos_eq (hKt d hsK) ht₀ e
    simp only [K', if_true] at hs
    refine hs.2 ?_
    obtain rfl : m = 0 := by
      rcases d with i | i
      · have h1 : |(m : ℝ)| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hs.1.2], by linarith [hs.1.1]⟩
        have h2 : |m| < 1 := by
          exact_mod_cast (show |(m : ℝ)| < 1 by linarith)
        exact Int.abs_lt_one_iff.1 h2
      · exact hm rfl
    rw [show s = t₀ by simpa using hts.symm]
    exact Metric.mem_ball_self hr
  filter_upwards [(isClosed_iUnion_of_finite fun d => (hK' d).isClosed).isOpen_compl.mem_nhds hnot]
    with y hy hyX
  obtain ⟨d, s, hs, rfl⟩ := mem_fst_image_iff.1 hyX
  -- a time in the window
  obtain ⟨s', hs', hpos⟩ : ∃ s' ∈ K d, strandPos α d s' = strandPos α d s := by
    rcases d with i | i
    · refine ⟨s + (-⌊s - t₀ + 1 / 2⌋ : ℤ), ⟨?_, ?_⟩, Subtype.ext ?_⟩
      · push_cast
        linarith [Int.floor_le (s - t₀ + 1 / 2)]
      · push_cast
        linarith [Int.lt_floor_add_one (s - t₀ + 1 / 2)]
      · exact α.strandShadow_add_intCast (by simp) s
    · exact ⟨s, hs, rfl⟩
  have hout : s' ∈ K' d → False := fun hm => hy (mem_iUnion.2 ⟨d, s', hm, hpos⟩)
  by_cases hdc : d = c
  · subst hdc
    by_cases hb : s' ∈ Metric.ball t₀ r
    · exact ⟨s', ⟨hrU hb, hKt _ hs'⟩, hpos⟩
    · exact (hout (by simp only [K', if_true]; exact ⟨hs', hb⟩)).elim
  · exact (hout (by simpa only [K', if_neg hdc] using hs')).elim

/-- The shadow of an embedded diagram is immersed. -/
lemma strandVelocity_ne_zero {t : ℝ} (ht : t ∈ times c) : strandVelocity α c t ≠ 0 := by
  have hq := (contMDiffOn_strand_proj c t ht).mdifferentiableWithinAt (by simp)
  have e := fst_mfderivWithin hq (uniqueMDiffWithinAt_times ht)
  rw [strandVelocity]
  refine fun h0 => ?_
  rcases c with i | i
  · obtain ⟨a, ha, hv⟩ := hd.1 i t
    refine fst_ne_zero_of_linearIndependent ha.ne'
      (by rw [← hv]; exact α.isTangleBand.loops.independent i t) ?_
    rw [show times (Sum.inl i) = univ from rfl, mfderivWithin_univ] at h0
    rw [show times (Sum.inl i) = univ from rfl, mfderivWithin_univ, mfderivWithin_univ] at e
    exact e.trans h0
  · obtain ⟨a, ha, hv⟩ := hd.2.1 i t ht
    exact fst_ne_zero_of_linearIndependent ha.ne'
      (by rw [← hv]; exact α.isTangleBand.independent i t ht) (e.trans h0)

end IsEmbeddedDiagram

/-- The shadow of an arc leaves the boundary transversally at its ends. -/
lemma strandVelocity_endTime_apply_zero_ne_zero (i : Fin α.numArcs) (b : Bool) :
    strandVelocity α (.inr i) (endTime b) 0 ≠ 0 := fun h0 => by
  have e := fst_mfderivWithin ((contMDiffOn_strand_proj (T := α) (.inr i) _
    (endTime_mem b)).mdifferentiableWithinAt (by simp))
    (uniqueMDiffWithinAt_times (c := Sum.inr i) (endTime_mem b))
  exact α.isTangleBand.transverse i b ((congrArg (fun v => v 0) e).trans h0)

end Skein.Tangle

/-- A function with non-zero derivative at an end of the unit interval that is not negative on the
interval near that end is not negative only on the interval. -/
private lemma eventually_mem_Icc_of_nonneg {f : ℝ → ℝ} {t₀ d : ℝ} (h0 : f t₀ = 0)
    (hd : HasDerivAt f d t₀) (hne : d ≠ 0) (ht₀ : t₀ = 0 ∨ t₀ = 1)
    (hf : ∀ᶠ t in 𝓝[Icc 0 1] t₀, 0 ≤ f t) :
    ∀ᶠ t in 𝓝 t₀, 0 ≤ f t → t ∈ Icc (0 : ℝ) 1 := by
  have hsign := hd.eventually_mul_mul_sub_pos h0 hne
  -- the sign of the derivative
  have hI : t₀ ∈ Icc (0 : ℝ) 1 := by rcases ht₀ with rfl | rfl <;> simp
  have : (𝓝[Icc (0 : ℝ) 1 \ {t₀}] t₀).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (mem_of_subset_of_mem (closure_mono ?_)
      (by rw [closure_Ioo zero_ne_one]; exact hI : t₀ ∈ closure (Ioo (0 : ℝ) 1)))
    refine fun t ht => ⟨Ioo_subset_Icc_self ht, ?_⟩
    rcases ht₀ with rfl | rfl
    exacts [ht.1.ne', ht.2.ne]
  obtain ⟨t₁, ⟨h₁f, h₁s⟩, h₁I, h₁ne⟩ := (((hf.filter_mono (nhdsWithin_mono _ sdiff_subset)).and
    (hsign.filter_mono nhdsWithin_le_nhds)).and
    (self_mem_nhdsWithin (s := Icc (0 : ℝ) 1 \ {t₀}))).exists
  have hpos : ∀ t, t ≠ t₀ → 0 ≤ f t → (t ≠ t₀ → 0 < f t * d * (t - t₀)) → 0 < d * (t - t₀) :=
    fun t ht hft hs => pos_of_mul_pos_right ((mul_assoc (f t) d _).symm.trans_gt (hs ht)) hft
  have h₁pos := hpos t₁ h₁ne h₁f h₁s
  filter_upwards [hsign, Ioo_mem_nhds (sub_one_lt t₀) (lt_add_one t₀)] with t ht htb hft
  rcases eq_or_ne t t₀ with rfl | htne
  · exact hI
  have htpos := hpos t htne hft ht
  rcases ht₀ with rfl | rfl
  · have hd0 : 0 < d := pos_of_mul_pos_left (by simpa using h₁pos) h₁I.1
    exact ⟨(pos_of_mul_pos_right (by simpa using htpos) hd0.le).le, by linarith [htb.2]⟩
  · have hd0 : d < 0 := by nlinarith [h₁I.2]
    exact ⟨by linarith [htb.1], by nlinarith⟩

namespace SurfaceGluing.IsNormal

variable {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {α : Tangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}
  (h : G.IsNormal Tp α β) (htri : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)

include hG in
/-- The projection of the coordinates along an edge sends vectors at a boundary point of a piece
over it that leave the boundary off the axis. -/
lemma snd_mfderiv_coord_proj_ne_zero {e : Fin T.numEdges} (E : T.EdgeChart e) {k : Fin G.numPieces}
    {y : (G.piece k).punctured} (hy : (𝓡∂ 2).IsBoundaryPoint y) {s : ℝ}
    (hys : G.proj k y = E.toFun (s, 0)) {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 ≠ 0) :
    (show ℝ × ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (E.coord ∘ G.proj k) y v).2 ≠ 0 := by
  obtain ⟨e₀, he₀⟩ := (Tp k).exists_edge_of_isBoundaryPoint hy
  obtain ⟨E₀⟩ := (Tp k).exists_edgeChart e₀
  obtain ⟨s₀, rfl⟩ := E₀.exists_axis he₀
  -- the whole edge lies over the edge
  obtain rfl : π k e₀ = e := by
    by_contra hne
    exact disjoint_left.1 (T.edge_disjoint hne) (proj_mem_inner hG he₀)
      (hys ▸ E.toFun_axis_mem_inner s)
  set c : ℝ → (G.piece k).punctured := fun u => E₀.toFun (u, 0)
  have hcs : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) c s₀ :=
    ((contMDiffOn_univ.1 (E₀.contMDiffOn.comp
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
      fun u _ => E₀.axis_mem u)) s₀).mdifferentiableAt (by simp)
  set w : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ) (𝓡∂ 2) c s₀ (1 : ℝ)
  have hw0 : w 0 = 0 := mfderiv_apply_zero_of_curve hcs hy
  have hw : w ≠ 0 := fun h0 => by
    have hc := ((E₀.contMDiffAt_coord _ (E₀.axis_mem s₀)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp s₀ hcs.hasMFDerivAt
    obtain ⟨L, hL, hLw⟩ : ∃ L : ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (E₀.coord ∘ c) L s₀ ∧
        L 1 = (show EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ from
          mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) E₀.coord (E₀.toFun (s₀, 0))) w :=
      ⟨_, hasMFDerivAt_iff_hasFDerivAt.1 hc, rfl⟩
    have := hL.hasDerivAt.unique
      (((hasDerivAt_id' s₀).prodMk (hasDerivAt_const s₀ (0 : ℝ))).congr_of_eventuallyEq
        (Eventually.of_forall fun u => E₀.coord_toFun (E₀.axis_mem u)))
    have h1 : (1 : ℝ) = 0 := by
      have h2 : ((1 : ℝ), (0 : ℝ)) = 0 := by
        rw [← this, hLw, h0, map_zero]
      exact congrArg Prod.fst h2
    exact one_ne_zero h1
  set F := E.coord ∘ G.proj k
  have hcoord := (E.contMDiffAt_coord _ (E.axis_mem s)).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (G.proj k) (E₀.toFun (s₀, 0)) :=
    (G.proj_contMDiff k).mdifferentiableAt (by simp)
  have hFd : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) F (E₀.toFun (s₀, 0))
      ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) E.coord (G.proj k (E₀.toFun (s₀, 0)))).comp
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.proj k) (E₀.toFun (s₀, 0)))) :=
    (hys ▸ hcoord).hasMFDerivAt.comp _ hp.hasMFDerivAt
  have hinj : Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) F (E₀.toFun (s₀, 0))) := by
    rw [hFd.mfderiv]
    have h1 := E.injective_mfderiv_coord (E.axis_mem s)
    rw [← hys] at h1
    exact fun a b hab => (G.proj_orientation k _).bijective.injective (h1 hab)
  set DF : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) F (E₀.toFun (s₀, 0))
  have hDw : (DF w).2 = 0 := by
    obtain ⟨L, hL, hLw⟩ : ∃ L : ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (F ∘ c) L s₀ ∧ L 1 = DF w :=
      ⟨_, hasMFDerivAt_iff_hasFDerivAt.1
        ((hFd.mdifferentiableAt.hasMFDerivAt).comp s₀ hcs.hasMFDerivAt), rfl⟩
    rw [← hLw]
    refine (hL.hasDerivAt.hasFDerivAt.snd.hasDerivAt.congr_deriv (by simp)).unique
      ((hasDerivAt_const s₀ (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_))
    obtain ⟨r, hr⟩ := E.exists_axis (proj_mem_inner hG (E₀.toFun_axis_mem_inner u))
    show (E.coord (G.proj k (E₀.toFun (u, 0)))).2 = 0
    rw [← hr, E.coord_toFun (E.axis_mem r)]
  have ha : (DF w).1 ≠ 0 := fun h1 => hw (hinj ((Prod.ext h1 hDw).trans (map_zero _).symm))
  intro h0
  refine hv ?_
  rw [show v = ((DF v).1 / (DF w).1) • w from hinj (Prod.ext ?_ ?_)]
  · simp [hw0]
  · show (DF v).1 = (DF (((DF v).1 / (DF w).1) • w)).1
    simp [div_mul_cancel₀ _ ha]
  · show (DF v).2 = (DF (((DF v).1 / (DF w).1) • w)).2
    simp [hDw, show (DF v).2 = 0 from h0]

include h htri hG in
/-- Over a point of the shadow on an edge lies an end of an arc of an inverse image. -/
lemma exists_end_over_inner {x : S.punctured} {e : Fin T.numEdges}
    (hx : (x : S.carrier) ∈ (T.edge e).inner) (hX : x ∈ Prod.fst '' α.image) :
    ∃ k i b, G.proj k ((β k).arc i (endTime b)).proj.1 = x := by
  obtain ⟨⟨k, y⟩, rfl⟩ := G.isQuotientMap.surjective x
  have hy : (𝓡∂ 2).IsBoundaryPoint y := by
    rcases exists_edge_or_offCut (Tp := Tp) k y with ⟨e₀, he₀⟩ | ⟨hoff, g, hg⟩
    · exact (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (edge_isBoundary htri k e₀ he₀)
    · exact absurd (.inr (mem_iUnion.2 ⟨e, hx⟩)) (notMem_skeleton_of_openFace htri hG hg hoff)
  have hyβ : y ∈ Prod.fst '' (β k).image := by
    rw [h.isPreimage.shadow_eq k]
    exact hX
  obtain ⟨c, t, ht, rfl⟩ := Tangle.mem_fst_image_iff.1 hyβ
  rcases c with i | i
  · exact (Fin.cast (h.numLoops_eq k) i).elim0
  · obtain ⟨b, rfl⟩ := (β k).mem_endTimes_of_boundary i ht hy
    exact ⟨k, i, b, rfl⟩

include h htri hG in
/-- The shadow of a normal diagram meets each edge in finitely many points. -/
lemma finite_shadow_inter_inner (e : Fin T.numEdges) :
    (Subtype.val '' (Prod.fst '' α.image) ∩ (T.edge e).inner).Finite := by
  refine (finite_range fun q : Σ k, (β k).End =>
    (G.proj q.1 ((β q.1).endPoint q.2).proj.1 : S.carrier)).subset ?_
  rintro _ ⟨⟨x, hx, rfl⟩, hxe⟩
  obtain ⟨k, i, b, rfl⟩ := h.exists_end_over_inner htri hG hxe hx
  exact ⟨⟨k, i, b⟩, rfl⟩

include h htri hG in
/-- A smooth curve that agrees near a crossing with a strand read in the coordinates along the
edge is transverse to the axis there. -/
lemma snd_deriv_ne_zero {e : Fin T.numEdges} (E : T.EdgeChart e) {x : ℝ}
    {c : Fin α.numLoops ⊕ Fin α.numArcs} {t₀ : ℝ} (ht₀ : t₀ ∈ times c)
    (ht₀x : strandPos α c t₀ = E.toFun (x, 0)) {H : ℝ → ℝ × ℝ} (hH : ContDiff ℝ ∞ H)
    (hH0 : H t₀ = (x, 0)) (hne : deriv H t₀ ≠ 0)
    (hev : H =ᶠ[𝓝[times c] t₀] E.coord ∘ strandPos α c) : (deriv H t₀).2 ≠ 0 := fun h2 => by
  have hd := h.isEmbeddedDiagram
  have hHd : HasDerivAt H (deriv H t₀) t₀ := (hH.differentiable (by simp) t₀).hasDerivAt
  set γ : ℝ → S.punctured := strandPos α c
  set p := E.toFun (x, 0)
  have hx : p ∈ Prod.fst '' α.image := Tangle.mem_fst_image_iff.2 ⟨c, t₀, ht₀, ht₀x⟩
  have h1 : (deriv H t₀).1 ≠ 0 := fun h1 => hne (Prod.ext h1 h2)
  have hsmall : (fun t => (H t).2) =o[𝓝 t₀] fun t => (H t).1 - x := by
    have ha : (fun t => (H t).2) =o[𝓝 t₀] fun t => t - t₀ := by
      have hb : HasDerivAt (fun t => (H t).2) (deriv H t₀).2 t₀ :=
        hHd.hasFDerivAt.snd.hasDerivAt.congr_deriv (by simp)
      simpa [hH0, h2] using hasDerivAt_iff_isLittleO.1 hb
    refine ha.trans_isBigO ?_
    have hb : HasDerivAt (fun t => (H t).1) (deriv H t₀).1 t₀ :=
      hHd.hasFDerivAt.fst.hasDerivAt.congr_deriv (by simp)
    simpa [hH0, comp_def, isBigO_map] using (hb.isTheta_sub h1).2
  obtain ⟨k, i, b, hkib⟩ := h.exists_end_over_inner htri hG (E.toFun_axis_mem_inner x) hx
  set δ : ℝ → (G.piece k).punctured := strandPos (β k) (.inr i)
  have hδ : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ δ (Icc 0 1) := contMDiffOn_strandPos (T := β k) (.inr i)
  have hbd : (𝓡∂ 2).IsBoundaryPoint (δ (endTime b)) := (β k).isTangleBand.end_boundary i b
  set q : ℝ → ℝ × ℝ := fun u => E.coord (G.proj k (δ u))
  have hF : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (E.coord ∘ G.proj k) (δ (endTime b)) :=
    ((hkib.symm ▸ E.contMDiffAt_coord _ (E.axis_mem x) :
      ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ E.coord (G.proj k (δ (endTime b)))).comp _
        (G.proj_contMDiff k).contMDiffAt).mdifferentiableAt (by simp)
  obtain ⟨L, hL, hLv⟩ : ∃ L : ℝ →L[ℝ] ℝ × ℝ, HasFDerivWithinAt q L (Icc 0 1) (endTime b) ∧
      L 1 = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (E.coord ∘ G.proj k) (δ (endTime b))
        (strandVelocity (β k) (.inr i) (endTime b)) :=
    ⟨_, hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (hF.hasMFDerivAt.comp_hasMFDerivWithinAt _
      ((hδ _ (endTime_mem b)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt), rfl⟩
  have hq2 : (L 1).2 ≠ 0 := by
    rw [hLv]
    exact snd_mfderiv_coord_proj_ne_zero hG E hbd hkib
      ((β k).strandVelocity_endTime_apply_zero_ne_zero i b)
  have hq0 : q (endTime b) = (x, 0) := by
    show E.coord (G.proj k (δ (endTime b))) = (x, 0)
    rw [show G.proj k (δ (endTime b)) = p from hkib]
    exact E.coord_toFun (E.axis_mem x)
  refine hq2 ((uniqueDiffOn_Icc (zero_lt_one (α := ℝ)) _ (endTime_mem b)).eq_deriv (Icc 0 1)
    (f := fun u => (q u).2) (hL.snd.hasDerivWithinAt.congr_deriv (by simp))
    (hasDerivWithinAt_iff_isLittleO.2 ?_))
  have hbig : (fun u => (q u).1 - x) =O[𝓝[Icc 0 1] endTime b] fun u => u - endTime b := by
    simpa [hq0] using hL.fst.isBigO_sub
  refine IsLittleO.trans_isBigO ?_ hbig
  simp only [smul_zero, sub_zero, hq0]
  refine isLittleO_iff.2 fun ε hε => ?_
  have hq := (((G.proj_contMDiff k).continuous.continuousAt.comp_continuousWithinAt
    (hδ _ (endTime_mem b)).continuousWithinAt).tendsto.eventually
      (show ∀ᶠ y in 𝓝 (G.proj k (δ (endTime b))), y ∈ Prod.fst '' α.image →
          ∃ t ∈ {t | ‖(H t).2‖ ≤ ε * ‖(H t).1 - x‖} ∩ {t | H t = E.coord (γ t)}, γ t = y by
        rw [show G.proj k (δ (endTime b)) = γ t₀ from hkib.trans ht₀x.symm]
        obtain ⟨J, hJ, hJs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
        filter_upwards [hd.eventually_exists_time ht₀
          (inter_mem (hsmall.bound hε) hJ)] with y hy hyX
        obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, e⟩ := hy hyX
        exact ⟨t, ⟨h1, hJs ⟨h2, h3⟩⟩, e⟩))
  filter_upwards [hq, self_mem_nhdsWithin] with u hu huI
  obtain ⟨t, ⟨htb, htJ⟩, e⟩ := hu (by
    refine (h.isPreimage.shadow_eq k).subset ?_
    exact Tangle.mem_fst_image_iff.2 ⟨.inr i, u, huI, rfl⟩)
  rw [show q u = H t from (congrArg E.coord e).symm.trans htJ.symm]
  exact htb

include h htri hG in
/-- Across each edge the shadow of a normal diagram runs along smooth graphs. -/
lemma exists_graph {e : Fin T.numEdges} (E : T.EdgeChart e) {x : ℝ}
    (hx : E.toFun (x, 0) ∈ Prod.fst '' α.image) :
    ∃ (g : ℝ → ℝ) (W : Set ℝ), IsOpen W ∧ (0 : ℝ) ∈ W ∧ ContDiffOn ℝ ∞ g W ∧ g 0 = x ∧
      ∀ᶠ z in 𝓝[univ ×ˢ E.heights] (x, 0), (E.toFun z ∈ Prod.fst '' α.image ↔ z.1 = g z.2) := by
  have hd := h.isEmbeddedDiagram
  obtain ⟨c, t₀, ht₀, ht₀x⟩ := Tangle.mem_fst_image_iff.1 hx
  set O : Set S.punctured := E.toFun '' (univ ×ˢ E.heights)
  have hO : IsOpen O := by simpa [O] using E.isOpen_image univ isOpen_univ
  set p := E.toFun (x, 0)
  have hpO : p ∈ O := mem_image_of_mem _ (E.axis_mem x)
  set γ : ℝ → S.punctured := strandPos α c
  have hγ : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ γ (times c) := contMDiffOn_strandPos c
  have hzero : E.coord (γ t₀) = (x, 0) := by
    rw [show γ t₀ = p from ht₀x]
    exact E.coord_toFun (E.axis_mem x)
  -- an interval of times in the chart
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhdsWithin_iff.1
    ((hγ t₀ ht₀).continuousWithinAt.preimage_mem_nhdsWithin (hO.mem_nhds (ht₀x ▸ hpO)))
  obtain ⟨lo, hi, hlh, hJt, hJO, hJn⟩ : ∃ lo hi : ℝ, lo < hi ∧ Icc lo hi ⊆ times c ∧
      Icc lo hi ⊆ γ ⁻¹' O ∧ Icc lo hi ∈ 𝓝[times c] t₀ := by
    have hball : Icc (t₀ - r / 2) (t₀ + r / 2) ⊆ Metric.ball t₀ r := fun t ht => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hn : Icc (t₀ - r / 2) (t₀ + r / 2) ∈ 𝓝 t₀ :=
      Icc_mem_nhds (by linarith) (by linarith)
    rcases c with i | i
    · exact ⟨_, _, by linarith, fun _ _ => mem_univ _, fun t ht => hrO ⟨hball ht, mem_univ _⟩,
        mem_nhdsWithin_of_mem_nhds hn⟩
    · refine ⟨max (t₀ - r / 2) 0, min (t₀ + r / 2) 1, ?_, ?_, fun t ht => hrO ⟨hball ?_, ?_⟩, ?_⟩
      · exact max_lt (lt_min (by linarith) (by linarith [ht₀.2]))
          (lt_min (by linarith [ht₀.1]) one_pos)
      · exact fun t ht => ⟨(le_max_right _ _).trans ht.1, ht.2.trans (min_le_right _ _)⟩
      · exact ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
      · exact ⟨(le_max_right _ _).trans ht.1, ht.2.trans (min_le_right _ _)⟩
      · rw [← Icc_inter_Icc]
        exact inter_mem (mem_nhdsWithin_of_mem_nhds hn) self_mem_nhdsWithin
  have hsm : ContDiffOn ℝ ∞ (E.coord ∘ γ) (Icc lo hi) := fun t ht => by
    obtain ⟨z, hz, hzt⟩ := hJO ht
    exact ((hzt ▸ E.contMDiffAt_coord z hz : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ E.coord (γ t)
      ).comp_contMDiffWithinAt t ((hγ t (hJt ht)).mono hJt)).contDiffWithinAt
  obtain ⟨H, hH, hHeq⟩ := exists_contDiff_eqOn_Icc hlh hsm
  have hev : H =ᶠ[𝓝[times c] t₀] E.coord ∘ γ := mem_of_superset hJn fun t ht => hHeq ht
  have hH0 : H t₀ = (x, 0) := (hev.self_of_nhdsWithin ht₀).trans hzero
  have hHd : HasDerivAt H (deriv H t₀) t₀ := (hH.differentiable (by simp) t₀).hasDerivAt
  have hU₀ : UniqueDiffWithinAt ℝ (times c) t₀ :=
    (uniqueMDiffWithinAt_times ht₀).uniqueDiffWithinAt
  have hne : deriv H t₀ ≠ 0 := by
    rw [← hHd.hasDerivWithinAt.derivWithin hU₀, hev.derivWithin_eq_of_mem ht₀]
    exact E.derivWithin_coord_ne_zero (E.axis_mem x) ht₀x hU₀
      ((hγ t₀ ht₀).mdifferentiableWithinAt (by simp)) (hd.strandVelocity_ne_zero ht₀)
  -- the strand crosses the edge transversally
  have hne2 : (deriv H t₀).2 ≠ 0 := h.snd_deriv_ne_zero htri hG E ht₀ ht₀x hH hH0 hne hev
  obtain ⟨g, W, hW, hW0, hg, hg0, hgt, hgs⟩ :=
    exists_graph_of_transverse hH (congrArg Prod.snd hH0) hne2
  refine ⟨g, W, hW, hW0, hg, hg0.trans (congrArg Prod.fst hH0), ?_⟩
  -- times of the strand are the times at which it has a height of the chart
  obtain ⟨U, hU, hUt⟩ : ∃ U ∈ 𝓝 t₀, ∀ t ∈ U, (H t).2 ∈ E.heights →
      t ∈ Icc lo hi := by
    by_cases hint : t₀ ∈ innerTimes c
    · have hn : Icc lo hi ∈ 𝓝 t₀ := by
        rwa [nhdsWithin_eq_nhds.2 (mem_of_superset ((isOpen_innerTimes c).mem_nhds hint)
          (innerTimes_subset_times c))] at hJn
      exact ⟨_, hn, fun t ht _ => ht⟩
    rcases c with i | i
    · exact absurd (mem_univ _) hint
    have hend : t₀ = 0 ∨ t₀ = 1 :=
      (eq_endpoints_or_mem_Ioo_of_mem_Icc ht₀).imp id fun h' => h'.resolve_right hint
    have hheights : E.heights = Ici 0 := by
      rcases E.heights_eq with ⟨-, hi'⟩ | ⟨hh, -⟩
      · have hb : (𝓡∂ 2).IsBoundaryPoint p := by
          rw [← ht₀x]
          rcases hend with rfl | rfl
          exacts [α.isTangleBand.end_boundary i false, α.isTangleBand.end_boundary i true]
        exact absurd ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hb)
          ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
            (hi' (E.toFun_axis_mem_inner x)))
      · exact hh
    obtain ⟨U, hU, hU'⟩ := eventually_iff_exists_mem.1 <| eventually_mem_Icc_of_nonneg
      (f := fun t => (H t).2) (congrArg Prod.snd hH0)
      (hHd.hasFDerivAt.snd.hasDerivAt.congr_deriv (by simp)) hne2 hend
      (mem_of_superset hJn fun t ht => by
        obtain ⟨z, hz, hzt⟩ := hJO ht
        show (0 : ℝ) ≤ (H t).2
        rw [hHeq ht, comp_apply, ← hzt, E.coord_toFun hz]
        simpa [hheights] using hz.2)
    obtain ⟨J, hJ, hJs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hJn
    exact ⟨U ∩ J, inter_mem hU hJ, fun t ht htH =>
      hJs ⟨ht.2, hU' t ht.1 (by simpa [hheights] using htH)⟩⟩
  rw [eventually_nhdsWithin_iff]
  -- both directions near the point
  have hcont : ContinuousAt (fun z : ℝ × ℝ => z.2) (x, 0) := continuousAt_snd
  obtain ⟨J', hJ', hJs'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hJn
  have hnear := hd.eventually_exists_time ht₀ (inter_mem hJ' hgt)
  rw [show strandPos α c t₀ = p from ht₀x] at hnear
  filter_upwards [eventually_nhdsWithin_iff.1
      ((E.eventually_nhds_iff (E.axis_mem x)).1 hnear),
    hcont.eventually (hgs U hU)] with z hz hzs hzd
  refine ⟨fun hzX => ?_, fun hzg => ?_⟩
  · obtain ⟨t, ⟨⟨htJ, htg⟩, htT⟩, e⟩ := hz hzd hzX
    have hcz : H t = z :=
      (hHeq (hJs' ⟨htJ, htT⟩)).trans ((congrArg E.coord e).trans (E.coord_toFun hzd))
    rw [← hcz]
    exact htg
  · obtain ⟨t, htU, e⟩ := hzs
    have htI := hUt t htU (by rw [e]; exact hzd.2)
    refine Tangle.mem_fst_image_iff.2 ⟨c, t, hJt htI, ?_⟩
    obtain ⟨w, hw, hwt⟩ := hJO htI
    have hwz : w = z := by
      have : (E.coord ∘ γ) t = w := by rw [comp_apply, ← hwt, E.coord_toFun hw]
      rw [← this, ← hHeq htI, e]
      exact Prod.ext hzg.symm rfl
    rw [← hwz]
    exact hwt.symm

include h htri hG in
/-- The arcs of the inverse image in the piece over a face run across it between different
sides. -/
lemma isCrossingArc_proj {f : Fin T.numFaces} {k : Fin G.numPieces} {y : (G.piece k).punctured}
    (hy : (G.proj k y : S.carrier) ∈ T.openFace f) (i : Fin (β k).numArcs) :
    T.IsCrossingArc f fun t => G.proj k ((β k).arc i t).proj.1 := by
  set a : ℝ → (G.piece k).punctured := strandPos (β k) (.inr i)
  have ha : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ a (Icc 0 1) := contMDiffOn_strandPos (T := β k) (.inr i)
  have hint : ∀ u ∈ Ioo (0 : ℝ) 1, (G.proj k (a u) : S.carrier) ∉ T.skeleton := fun u hu => by
    rcases exists_edge_or_offCut (Tp := Tp) k (a u) with ⟨e₀, he₀⟩ | ⟨hoff, g, hg⟩
    · exact absurd ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
        (edge_isBoundary htri k e₀ he₀))
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          ((β k).isTangleBand.arc_interior i u hu))
    · exact notMem_skeleton_of_openFace htri hG hg hoff
  have hface : ∀ u ∈ Ioo (0 : ℝ) 1, (G.proj k (a u) : S.carrier) ∈ T.openFace f := fun u hu =>
    mem_openFace_of_piece_over_face htri hG hy _ (hint u hu)
  obtain ⟨f', z, m, hzc, hzi, hzf, hzs, hzm⟩ := exists_triangle_path_of_lift htri hG
    ha.continuousOn hint (e := fun b => (Tp k).endEdge (β k) (i, b))
    fun b => (Tp k).endOnEdge_endEdge (β k) (i, b)
  obtain rfl : f' = f := by
    by_contra hne
    obtain ⟨u, hu⟩ : (Ioo (0 : ℝ) 1).Nonempty := nonempty_Ioo.2 zero_lt_one
    exact (T.face_disjoint hne).notMem_of_mem_left
      ⟨z u, hzi hu, hzf u (Ioo_subset_Icc_self hu)⟩ (hface u hu)
  obtain ⟨hF, -⟩ := (htri k).numFaces_eq_one_and_side_injective (Tp k)
  have hm : m false ≠ m true := fun e => by
    obtain ⟨d, hd⟩ := hzm ⟨0, by omega⟩
    exact h.endEdge_ne k i ((hd false).trans (by rw [e]; exact (hd true).symm))
  have hinner : ∀ b, (G.proj k (a (endTime b)) : S.carrier) ∈
      (T.edge (T.side f' (m b))).inner := fun b =>
    hzf _ (endTime_mem b) ▸ (T.face_side f' (m b)).mapsTo (hzs b)
  have hsec : ∀ b, ∀ {l : Filter ℝ}, l ≤ 𝓝 (endTime b) → Ioo (0 : ℝ) 1 ∈ l →
      ∀ᶠ u in l, (G.proj k (a u) : S.carrier) ∈ T.face f' '' stdTriangleSector (m b) := by
    intro b l hl hI
    have h1 : Tendsto z l (𝓝 (z (endTime b))) := (hzc _ (endTime_mem b)).mono_left
      (le_inf hl (le_principal_iff.2 (mem_of_superset hI Ioo_subset_Icc_self)))
    filter_upwards [h1.eventually (IdealTriangulation.eventually_mem_stdTriangleSector (hzs b)),
      hI] with u hu hu'
    exact ⟨z u, hu (hzi hu'), hzf u (Ioo_subset_Icc_self hu')⟩
  refine ⟨(G.proj_contMDiff k).comp_contMDiffOn ha, fun u hu h0 => ?_, hface,
    fun u hu w hw e => (h.eq_of_proj_eq_of_mem_Ioo hu (Ioo_subset_Icc_self hw) e).2,
    m false, m true, hm, hinner false, hinner true,
    hsec false nhdsWithin_le_nhds (Ioo_mem_nhdsGT zero_lt_one),
    hsec true nhdsWithin_le_nhds (Ioo_mem_nhdsLT zero_lt_one)⟩
  refine (h.isPreimage.isEmbeddedDiagram h.isEmbeddedDiagram k).strandVelocity_ne_zero
    (c := .inr i) hu ?_
  change mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (G.proj k ∘ a) (Icc 0 1) u (1 : ℝ) = 0 at h0
  rw [mfderiv_comp_mfderivWithin u ((G.proj_contMDiff k).mdifferentiableAt (by simp))
    ((ha u hu).mdifferentiableWithinAt (by simp))
    (uniqueMDiffWithinAt_times (T := β k) (c := .inr i) hu)] at h0
  exact (G.proj_orientation k _).bijective.injective (h0.trans (map_zero _).symm)

include h htri hG in
/-- **The shadow of a normal diagram is a normal curve system.** -/
theorem isNormalSystem : T.IsNormalSystem (Prod.fst '' α.image) := by
  refine ⟨?_, h.finite_shadow_inter_inner htri hG, fun e E x hx => h.exists_graph htri hG E hx,
    fun f => ?_⟩
  · rw [Subtype.isCompact_iff, image_image]
    exact α.isCompact_surfaceShadow
  obtain ⟨K, ψ, E, hK⟩ := exists_pieces_over_faces htri hG
  obtain ⟨-, hψ, -, -⟩ := hK f
  obtain ⟨z₀, hz₀⟩ : stdTriangleInterior.Nonempty :=
    ⟨EuclideanSpace.single (0 : Fin 2) (1 / 4) + EuclideanSpace.single (1 : Fin 2) (1 / 4), by
      norm_num [stdTriangleInterior]⟩
  have hψ' : ∀ z ∈ stdTriangleInterior, (G.proj (K f) (ψ f z) : S.carrier) = T.face f z :=
    fun z hz => hψ z (stdTriangleInterior_subset_truncatedTriangle hz)
  have hy : (G.proj (K f) (ψ f z₀) : S.carrier) ∈ T.openFace f := ⟨z₀, hz₀, (hψ' z₀ hz₀).symm⟩
  refine ⟨(β (K f)).numArcs, fun i t => G.proj (K f) ((β (K f)).arc i t).proj.1,
    h.isCrossingArc_proj htri hG hy, fun i j hij => disjoint_left.2 ?_, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ ⟨w, hw, e⟩
    exact hij (eq_of_heq (Sigma.mk.inj
      (h.eq_of_proj_eq_of_mem_Ioo hu (Ioo_subset_Icc_self hw) e.symm).1).2)
  · refine iUnion_subset fun i => ?_
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨?_, (h.isCrossingArc_proj htri hG hy i).mapsTo u hu⟩
    exact (h.isPreimage.shadow_eq (K f)).subset
      (Tangle.mem_fst_image_iff.2 ⟨.inr i, u, Ioo_subset_Icc_self hu, rfl⟩)
  · rintro x ⟨hxX, w, hw, hwx⟩
    have hwx' : G.proj (K f) (ψ f w) = x := Subtype.ext ((hψ' w hw).trans hwx)
    have hwβ : ψ f w ∈ Prod.fst '' (β (K f)).image := by
      rw [h.isPreimage.shadow_eq (K f)]
      rwa [mem_preimage, hwx']
    obtain ⟨c, t, ht, hct⟩ := Tangle.mem_fst_image_iff.1 hwβ
    rcases c with i | i
    · exact (Fin.cast (h.numLoops_eq _) i).elim0
    refine mem_iUnion.2 ⟨i, t, ?_, (congrArg (G.proj (K f)) hct).trans hwx'⟩
    have hmem : ∀ b, t = endTime b → False := fun b hb => by
      have hin := proj_mem_inner hG ((Tp (K f)).endOnEdge_endEdge (β (K f)) (i, b))
      rw [show (((β (K f)).endPoint (i, b)).proj.1 : (G.piece (K f)).punctured) = ψ f w by
        rw [← hct, hb]; rfl] at hin
      exact (T.disjoint_openFace_skeleton f).notMem_of_mem_left ⟨w, hw, rfl⟩
        (.inr (mem_iUnion.2 ⟨_, hψ' w hw ▸ hin⟩))
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | hI
    exacts [(hmem false rfl).elim, (hmem true rfl).elim, hI]

end SurfaceGluing.IsNormal

end Canon
