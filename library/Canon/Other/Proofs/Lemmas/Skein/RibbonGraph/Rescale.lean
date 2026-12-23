import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartCoord
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph.Isotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Scaling the framing of a ribbon graph

Multiplying the framing vectors of a ribbon graph by positive functions of the parameters, periodic
on the closed strands, gives a ribbon graph isotopic to it.

## Main definitions

* `Canon.EmbeddedRibbonGraph.rescale`: the graph with scaled framing.

## Main statements

* `Canon.ClosedEmbeddedRibbonGraph.isIsotopic_rescale`: it is isotopic to the graph.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A framed point with its vector multiplied by a number. -/
def scaleVec (c : ℝ) (b : TangentBundle I M) : TangentBundle I M := ⟨b.proj, c • b.2⟩

omit [IsManifold I ∞ M] in
@[simp] lemma scaleVec_one (b : TangentBundle I M) : scaleVec 1 b = b := by simp [scaleVec]

/-- A smooth family of framed points multiplied by a smooth function is smooth. -/
lemma contMDiffWithinAt_scaleVec {Φ : P → TangentBundle I M} {f : P → ℝ} {s : Set P} {p : P}
    (hΦ : ContMDiffWithinAt 𝓘(ℝ, P) I.tangent ∞ Φ s p)
    (hf : ContMDiffWithinAt 𝓘(ℝ, P) 𝓘(ℝ) ∞ f s p) :
    ContMDiffWithinAt 𝓘(ℝ, P) I.tangent ∞ (fun q => scaleVec (f q) (Φ q)) s p := by
  set x := (Φ p).proj
  set U : Set (TangentBundle I M) := Bundle.TotalSpace.proj ⁻¹' (extChartAt I x).source
  have hs : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hU : IsOpen U :=
    (isOpen_extChartAt_source x).preimage (FiberBundle.continuous_proj E (TangentSpace I))
  have hc : ContMDiffWithinAt 𝓘(ℝ, P) 𝓘(ℝ, E × E) ∞ (fun q => Skein.tangentCoord I x (Φ q)) s p :=
    ((Skein.contMDiffOn_tangentCoord (I := I) x).contMDiffAt
      (hU.mem_nhds hs)).comp_contMDiffWithinAt p hΦ
  have h2 : ContMDiffWithinAt 𝓘(ℝ, P) 𝓘(ℝ, E × E) ∞ (fun q => ((Skein.tangentCoord I x (Φ q)).1,
      f q • (Skein.tangentCoord I x (Φ q)).2)) s p :=
    ((hc.contDiffWithinAt.fst).prodMk
      (hf.contDiffWithinAt.smul hc.contDiffWithinAt.snd)).contMDiffWithinAt
  have h3 := ((Skein.contMDiffOn_tangentPoint (I := I) x) _
    (show _ ∈ (extChartAt I x).target ×ˢ (univ : Set E) from
      ⟨(extChartAt I x).map_source hs, trivial⟩)).comp p (h2.mono inter_subset_left)
      (show MapsTo _ (s ∩ Φ ⁻¹' U) _ from fun q hq => ⟨(extChartAt I x).map_source hq.2, trivial⟩)
  have he : ∀ q, Φ q ∈ U → scaleVec (f q) (Φ q) = Skein.tangentPoint I x
      ((Skein.tangentCoord I x (Φ q)).1, f q • (Skein.tangentCoord I x (Φ q)).2) := fun q hq => by
    conv_lhs => rw [← Skein.tangentPoint_tangentCoord (p := scaleVec (f q) (Φ q)) hq]
    congr 1
    exact Prod.ext rfl (map_smul _ _ _)
  exact (h3.congr (fun q hq => he q hq.2) (he p hs)).mono_of_mem_nhdsWithin
    (Filter.inter_mem self_mem_nhdsWithin
      (hΦ.continuousWithinAt.preimage_mem_nhdsWithin (hU.mem_nhds hs)))

namespace EmbeddedRibbonGraph

variable (T : EmbeddedRibbonGraph κ Coupon I M)

/-- Positive factors for the framings of the strands, periodic on the closed ones. -/
structure IsScaling (f : T.Strand → ℝ → ℝ) : Prop where
  smooth : ∀ a, ContDiffOn ℝ ∞ (f a) (T.domain a)
  periodic : ∀ i, Periodic (f (.inl i)) 1
  pos : ∀ a t, t ∈ T.domain a → 0 < f a t

variable {f : T.Strand → ℝ → ℝ} (hf : T.IsScaling f)

/-- The graph with the framing vectors multiplied by positive factors. -/
def rescale : EmbeddedRibbonGraph κ Coupon I M where
  numLoops := T.numLoops
  numEdges := T.numEdges
  numCoupons := T.numCoupons
  numEnds := T.numEnds
  loop i t := scaleVec (f (.inl i) t) (T.loop i t)
  edge i t := scaleVec (f (.inr i) t) (T.edge i t)
  coupon := T.coupon
  loopColour := T.loopColour
  edgeColour := T.edgeColour
  label := T.label
  endpoint := T.endpoint
  isFramedLinkBand := by
    refine ⟨fun i t => ?_, fun i t => ?_, fun i j s t h => T.isFramedLinkBand.injective i j s t h,
      fun i t => ?_⟩
    · exact contMDiffWithinAt_univ.1 (contMDiffWithinAt_scaleVec
        (T.isFramedLinkBand.smooth i t).contMDiffWithinAt
        (contMDiffWithinAt_iff_contDiffWithinAt.2 (hf.smooth (.inl i) t (mem_univ t))))
    · show scaleVec (f (.inl i) (t + 1)) (T.loop i (t + 1)) = scaleVec (f (.inl i) t) (T.loop i t)
      rw [hf.periodic i t, T.isFramedLinkBand.periodic i t]
    · refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
      obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 (T.isFramedLinkBand.independent i t) x
        (y * f (.inl i) t) (by rw [mul_smul]; exact hxy)
      exact ⟨hx, (mul_eq_zero.1 hy).resolve_right (hf.pos (.inl i) t (mem_univ t)).ne'⟩
  smooth_edge i := fun t ht => contMDiffWithinAt_scaleVec (T.smooth_edge i t ht)
    (contMDiffWithinAt_iff_contDiffWithinAt.2 (hf.smooth (.inr i) t ht))
  independent_edge i t ht := by
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 (T.independent_edge i t ht) x
      (y * f (.inr i) t) (by rw [mul_smul]; exact hxy)
    exact ⟨hx, (mul_eq_zero.1 hy).resolve_right (hf.pos (.inr i) t ht).ne'⟩
  smooth_coupon := T.smooth_coupon
  immersed_coupon := T.immersed_coupon
  injOn_edge := T.injOn_edge
  injOn_coupon := T.injOn_coupon
  loop_ne_edge := T.loop_ne_edge
  loop_notMem_coupon := T.loop_notMem_coupon
  edge_notMem_coupon := T.edge_notMem_coupon
  end_notMem_coupon := T.end_notMem_coupon
  attached i b c p h := by
    obtain ⟨h1, h2, h3, a, e, ha, hae, hv, hn⟩ := T.attached i b c p h
    have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    refine ⟨h1, h2, h3, a, f (.inr i) ((b : ℕ) : ℝ) * e, ha, ?_, hv, ?_⟩
    · calc a * (f (.inr i) ((b : ℕ) : ℝ) * e) = f (.inr i) ((b : ℕ) : ℝ) * (a * e) := by ring
        _ < 0 := mul_neg_of_pos_of_neg (hf.pos _ _ hb) hae
    · show (f (.inr i) ((b : ℕ) : ℝ) • (T.edge i ((b : ℕ) : ℝ)).2 : E) = _
      rw [mul_smul]
      exact congrArg _ hn

/-- The core of a strand of the scaled graph. -/
lemma curve_rescale (a : T.Strand) (t : ℝ) : (T.rescale hf).curve a t = T.curve a t := by
  rcases a with i | i <;> rfl

/-- A strand of the scaled graph with its framing. -/
lemma band_rescale (a : T.Strand) (t : ℝ) :
    (T.rescale hf).band a t = scaleVec (f a t) (T.band a t) := by
  rcases a with i | i <;> rfl

/-- The velocity of a strand of the scaled graph. -/
lemma velocity_rescale (a : T.Strand) (t : ℝ) :
    (T.rescale hf).velocity a t = T.velocity a t := by
  rcases a with i | i <;> rfl

/-- The scaled graph covers the same points. -/
lemma image_rescale : (T.rescale hf).image = T.image := by
  unfold image
  congr 1
  exact iUnion_congr fun a => image_congr fun t _ => T.curve_rescale hf a t

end EmbeddedRibbonGraph

namespace ClosedEmbeddedRibbonGraph

variable (T : ClosedEmbeddedRibbonGraph κ Coupon I M) {f : T.1.Strand → ℝ → ℝ}
  (hf : T.1.IsScaling f)

/-- The closed graph with the framing vectors multiplied by positive factors. -/
def rescale : ClosedEmbeddedRibbonGraph κ Coupon I M := ⟨T.1.rescale hf, T.2⟩

/-- Scaling the framing is an isotopy. -/
theorem isIsotopic_rescale : T.IsIsotopic (T.rescale hf) := by
  set c : ℝ → ℝ := Real.smoothTransition
  set g : ℝ → T.1.Strand → ℝ → ℝ := fun s a t => (1 - c s) + c s * f a t
  have hg : ∀ s, T.1.IsScaling (g s) := fun s => by
    refine ⟨fun a => contDiffOn_const.add (contDiffOn_const.mul (hf.smooth a)),
      fun i t => by simp only [g, hf.periodic i t], fun a t ht => ?_⟩
    have h0 := Real.smoothTransition.nonneg s
    rcases (Real.smoothTransition.le_one s).eq_or_lt with h | h
    · simp [g, c, h, hf.pos a t ht]
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg h0 (hf.pos a t ht).le)
  have hjoint : ∀ (a : T.1.Strand) (p : ℝ × ℝ), p.2 ∈ T.1.domain a →
      ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun q : ℝ × ℝ => g q.1 a q.2)
        (univ ×ˢ T.1.domain a) p := fun a p hp => by
    refine contMDiffWithinAt_iff_contDiffWithinAt.2 ?_
    have h1 : ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℝ => f a q.2) (univ ×ˢ T.1.domain a) p :=
      (hf.smooth a p.2 hp).comp p contDiffWithinAt_snd fun q hq => hq.2
    have h2 : ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℝ => c q.1) (univ ×ˢ T.1.domain a) p :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffWithinAt
    exact (contDiffWithinAt_const.sub h2).add (h2.mul h1)
  refine .rel _ _ ⟨fun i p => scaleVec (g p.1 (.inl i) p.2) (T.1.loop i p.2),
    fun i p => scaleVec (g p.1 (.inr i) p.2) (T.1.edge i p.2), fun k p => T.1.coupon k p.2,
    fun i p => ?_, fun i p hp => ?_, fun k => (T.1.smooth_coupon k).comp contDiff_snd.contMDiff,
    fun s => ⟨T.rescale (hg s), Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun i t => by simp [g, c], fun i t _ => by simp [g, c], fun _ _ _ => rfl,
    Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i t => ?_, fun i t _ => ?_, fun _ _ _ => rfl⟩
  · have hu : (univ : Set ℝ) ×ˢ T.1.domain (.inl i) = univ := univ_prod_univ
    have h := contMDiffWithinAt_scaleVec (Φ := fun q : ℝ × ℝ => T.1.loop i q.2)
      (f := fun q : ℝ × ℝ => g q.1 (.inl i) q.2) (s := univ ×ˢ T.1.domain (.inl i)) (p := p)
      (((T.1.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff) p).contMDiffWithinAt
      (hjoint (.inl i) p (mem_univ _))
    rwa [hu, contMDiffWithinAt_univ] at h
  · exact contMDiffWithinAt_scaleVec (Φ := fun q : ℝ × ℝ => T.1.edge i q.2)
      (f := fun q : ℝ × ℝ => g q.1 (.inr i) q.2)
      ((T.1.smooth_edge i p.2 hp.2).comp p contDiff_snd.contMDiff.contMDiffAt.contMDiffWithinAt
        fun q hq => hq.2)
      (hjoint (.inr i) p hp.2)
  · simp [g, c, rescale, EmbeddedRibbonGraph.rescale]; rfl
  · simp [g, c, rescale, EmbeddedRibbonGraph.rescale]; rfl

end ClosedEmbeddedRibbonGraph

end Canon
