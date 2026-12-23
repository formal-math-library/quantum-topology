import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Other framings of a ribbon graph in a vector space

In a vector space a field along every strand that is nowhere tangent to it, and unchanged at the
ends of the arcs, frames the cores of a ribbon graph anew. A smooth family of such fields is an
isotopy, also beside a second graph.

## Main definitions

* `Canon.EmbeddedRibbonGraph.IsFramingField`, `Canon.EmbeddedRibbonGraph.reframe`

## Main results

* `Canon.EmbeddedRibbonGraph.exists_framingFields_of_interval`
* `Canon.ClosedEmbeddedRibbonGraph.isotopyStep_reframe_family_union`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Smoothly varying points and vectors of a vector space are smoothly varying framed points. -/
lemma contMDiffWithinAt_framedPoint {Φ : P → TangentBundle 𝓘(ℝ, E) E} {W : P → E} {s : Set P}
    {p : P} (hΦ : ContMDiffWithinAt 𝓘(ℝ, P) 𝓘(ℝ, E).tangent ∞ Φ s p)
    (hW : ContDiffWithinAt ℝ ∞ W s p) :
    ContMDiffWithinAt 𝓘(ℝ, P) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨(Φ q).proj, W q⟩ : TangentBundle 𝓘(ℝ, E) E)) s p := by
  have h1 : ContMDiffWithinAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => (Φ q).proj) s p :=
    (Bundle.contMDiff_proj (IB := 𝓘(ℝ, E)) _).contMDiffAt.comp_contMDiffWithinAt p hΦ
  have h : ContMDiffWithinAt 𝓘(ℝ, P) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q => ((Φ q).proj, W q)) s p := h1.prodMk hW.contMDiffWithinAt
  rw [chartedSpaceSelf_prod] at h
  exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, E))
    (n := ∞)).contMDiffAt.comp_contMDiffWithinAt p h

/-- A map of two variables that vanishes outside a closed interval inside a period, repeated in
every period of the second. -/
lemma contDiff_comp_fract_sub {D : ℝ × ℝ → E} (hD : ContDiff ℝ ∞ D) {c d c' : ℝ} (hc : c' < c)
    (hd : d < c' + 1) (h0 : ∀ u v, v ∉ Icc c d → D (u, v) = 0) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => D (p.1, c' + Int.fract (p.2 - c')) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have hfl := Int.fract_add_floor (p.2 - c')
  set n := ⌊p.2 - c'⌋
  rcases (Int.fract_nonneg (p.2 - c')).eq_or_lt with h | h
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually (Metric.ball_mem_nhds p.2
      (lt_min (sub_pos.2 hc) (lt_min (sub_pos.2 hd) one_pos)))] with q hq
    rw [Real.dist_eq, abs_lt] at hq
    have hm₁ := min_le_left (c - c') (min (c' + 1 - d) 1)
    have hm₂ := (min_le_right (c - c') (min (c' + 1 - d) 1)).trans (min_le_left _ _)
    have hm₃ := (min_le_right (c - c') (min (c' + 1 - d) 1)).trans (min_le_right _ _)
    refine h0 _ _ fun hv => ?_
    rcases le_or_gt (n : ℝ) (q.2 - c') with hle | hlt
    · rw [Int.fract, Int.floor_eq_iff.2 ⟨hle, by linarith⟩] at hv
      linarith [hv.1]
    · rw [Int.fract, Int.floor_eq_iff.2 (show ((n - 1 : ℤ) : ℝ) ≤ q.2 - c' ∧ _ from
        ⟨by push_cast; linarith, by push_cast; linarith⟩)] at hv
      push_cast at hv
      linarith [hv.2]
  · refine ((hD.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))) :
      ContDiff ℝ ∞ fun q : ℝ × ℝ => D (q.1, q.2 - n)).contDiffAt.congr_of_eventuallyEq ?_
    have hI : p.2 - c' ∈ Ioo (n : ℝ) (n + 1) :=
      ⟨by linarith, Int.lt_floor_add_one _⟩
    filter_upwards [(continuous_snd.sub continuous_const).continuousAt.eventually
      (isOpen_Ioo.mem_nhds hI)] with q hq
    have hq₁ : (n : ℝ) ≤ q.2 - c' := hq.1.le
    have hq₂ : q.2 - c' < n + 1 := hq.2
    show D (q.1, c' + (q.2 - c' - ⌊q.2 - c'⌋)) = D (q.1, q.2 - n)
    rw [Int.floor_eq_iff.2 ⟨hq₁, hq₂⟩]
    congr 2
    ring

namespace EmbeddedRibbonGraph

variable (T : EmbeddedRibbonGraph κ Coupon 𝓘(ℝ, E) E)

/-- Fields along the strands that may serve as framings: smooth, periodic on the closed strands,
nowhere tangent, and the framing itself at the ends of the arcs. -/
structure IsFramingField (W : T.Strand → ℝ → E) : Prop where
  smooth : ∀ a, ContDiffOn ℝ ∞ (W a) (T.domain a)
  periodic : ∀ i, Periodic (W (.inl i)) 1
  independent : ∀ a, ∀ t ∈ T.domain a, LinearIndependent ℝ ![T.velocity a t, W a t]
  ends : ∀ i, ∀ b : Fin 2, W (.inr i) (b : ℕ) = (T.edge i (b : ℕ)).2

variable {W : T.Strand → ℝ → E} (hW : T.IsFramingField W)

/-- The graph framed by other fields. -/
def reframe : EmbeddedRibbonGraph κ Coupon 𝓘(ℝ, E) E where
  numLoops := T.numLoops
  numEdges := T.numEdges
  numCoupons := T.numCoupons
  numEnds := T.numEnds
  loop i t := ⟨(T.loop i t).proj, W (.inl i) t⟩
  edge i t := ⟨(T.edge i t).proj, W (.inr i) t⟩
  coupon := T.coupon
  loopColour := T.loopColour
  edgeColour := T.edgeColour
  label := T.label
  endpoint := T.endpoint
  isFramedLinkBand := by
    refine ⟨fun i t => ?_, fun i t => ?_, fun i j s t h => T.isFramedLinkBand.injective i j s t h,
      fun i t => ?_⟩
    · exact contMDiffWithinAt_univ.1 (contMDiffWithinAt_framedPoint
        (T.isFramedLinkBand.smooth i t).contMDiffWithinAt (hW.smooth (.inl i) t (mem_univ t)))
    · show (⟨(T.loop i (t + 1)).proj, W (.inl i) (t + 1)⟩ : TangentBundle 𝓘(ℝ, E) E) = _
      rw [hW.periodic i t, T.isFramedLinkBand.periodic i t]
    · have h := hW.independent (.inl i) t (mem_univ t)
      rw [velocity, show T.domain (.inl i) = univ from rfl, mfderivWithin_univ] at h
      exact h
  smooth_edge i := fun t ht =>
    contMDiffWithinAt_framedPoint (T.smooth_edge i t ht) (hW.smooth (.inr i) t ht)
  independent_edge i t ht := hW.independent (.inr i) t ht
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
    exact ⟨h1, h2, h3, a, e, ha, hae, hv, (hW.ends i b).trans hn⟩

omit hW in
/-- The velocity and the framing of a strand are independent. -/
private lemma linearIndependent_band (a : T.Strand) {t : ℝ} (ht : t ∈ T.domain a) :
    LinearIndependent ℝ ![T.velocity a t, ((T.band a t).2 : E)] := by
  rcases a with i | i
  · have h := T.isFramedLinkBand.independent i t
    rw [velocity, show T.domain (.inl i) = univ from rfl, mfderivWithin_univ]
    exact h
  · exact T.independent_edge i t ht

/-- The cores stay. -/
lemma curve_reframe (a : T.Strand) (t : ℝ) : (T.reframe hW).curve a t = T.curve a t := by
  rcases a with i | i <;> rfl

/-- The strands carry the new fields. -/
lemma band_reframe (a : T.Strand) (t : ℝ) :
    (T.reframe hW).band a t = ⟨T.curve a t, W a t⟩ := by
  rcases a with i | i <;> rfl

/-- The velocities stay. -/
lemma velocity_reframe (a : T.Strand) (t : ℝ) :
    (T.reframe hW).velocity a t = T.velocity a t := by
  rcases a with i | i <;> rfl

/-- The graph covers the same points. -/
lemma image_reframe : (T.reframe hW).image = T.image := by
  unfold image
  congr 1
  exact iUnion_congr fun a => image_congr fun t _ => T.curve_reframe hW a t

/-- Where to read a deformation supported in an interval along a strand. -/
private lemma exists_wrap (e : T.Strand) {c d : ℝ}
    (hI : Icc c d ⊆ interior (T.domain e)) (hinj : InjOn (T.curve e) (Icc c d))
    {F : ℝ → ℝ → E} (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2) (univ ×ˢ T.domain e))
    (h0 : ∀ t ∈ T.domain e, F 0 t = (T.band e t).2)
    (hout : ∀ u t, t ∉ Icc c d → F u t = (T.band e t).2) :
    ∃ w : ℝ → ℝ,
      (∀ t ∈ T.domain e, w t ∈ T.domain e ∧ T.band e (w t) = T.band e t ∧
        T.velocity e (w t) = T.velocity e t) ∧
      (∀ i, e = .inl i → Periodic w 1) ∧ (∀ i, e = .inr i → w = id) ∧
      (∀ t ∈ T.domain e, ∀ τ ∈ Icc c d, T.curve e t = T.curve e τ → w t = τ) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F p.1 (w p.2)) (univ ×ˢ T.domain e) := by
  rcases e with i | i
  · have hper : ∀ (k : ℤ), Periodic (T.band (.inl i)) (k : ℝ) := fun k t => by
      have := (T.isFramedLinkBand.periodic i).int_mul k t
      rwa [mul_one] at this
    have hvper : ∀ (k : ℤ) t, T.velocity (.inl i) (t + k) = T.velocity (.inl i) t := fun k t => by
      show mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) (T.curve (.inl i)) univ (t + k) (1 : ℝ) =
        mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) (T.curve (.inl i)) univ t (1 : ℝ)
      rw [mfderivWithin_univ, mfderiv_eq_fderiv, mfderiv_eq_fderiv]
      show deriv (T.curve (.inl i)) (t + k) = deriv (T.curve (.inl i)) t
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · t)
        (funext fun x => congrArg (fun b : TangentBundle 𝓘(ℝ, E) E => b.proj) (hper k x))
    rcases le_or_gt c d with hcd | hcd
    · set c' := (c + d - 1) / 2 with hc'
      have hlen : d - c < 1 := by
        by_contra hle
        have := hinj (show c + 1 ∈ Icc c d from ⟨by linarith, by linarith [not_lt.1 hle]⟩)
          (left_mem_Icc.2 hcd) (congrArg (fun b : TangentBundle 𝓘(ℝ, E) E => b.proj)
            (show T.band (.inl i) (c + 1) = T.band (.inl i) c by simpa using hper 1 c))
        linarith
      set w := fun t => c' + Int.fract (t - c') with hwdef
      have hk : ∀ t, ∃ k : ℤ, w t = t + k := fun t =>
        ⟨-⌊t - c'⌋, by simp only [w, Int.fract]; push_cast; ring⟩
      refine ⟨w, fun t _ => ?_, fun _ _ t => ?_, fun j hj => by simp at hj,
        fun t _ τ hτ h => ?_, ?_⟩
      · obtain ⟨k, hk⟩ := hk t
        rw [hk]
        exact ⟨mem_univ _, hper k t, hvper k t⟩
      · simp only [w, show t + 1 - c' = t - c' + 1 by ring, Int.fract_add_one]
      · obtain ⟨-, k, hk⟩ := T.isFramedLinkBand.injective i i t τ h
        have hf : Int.fract (τ - c') = τ - c' :=
          Int.fract_eq_self.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        rw [hk, show t + k - c' = t - c' + k by ring, Int.fract_add_intCast] at hf
        simp only [w]
        linarith
      · have hband : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F 0 p.2) (univ ×ˢ univ) :=
          hF.comp (contDiff_const.prodMk contDiff_snd).contDiffOn fun p hp => hp
        have hD : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2 - F 0 p.2 := by
          rw [← contDiffOn_univ, ← univ_prod_univ]
          exact hF.sub hband
        have hG := contDiff_comp_fract_sub hD (c := c) (d := d) (c' := c') (by linarith)
          (by linarith)
          fun u t ht => sub_eq_zero.2 ((hout u t ht).trans (hout 0 t ht).symm)
        refine (hG.contDiffOn.add hband).congr fun p _ => ?_
        obtain ⟨k, hk⟩ := hk p.2
        show F p.1 (w p.2) = F p.1 (w p.2) - F 0 (w p.2) + F 0 p.2
        rw [show F 0 (w p.2) = F 0 p.2 from ((h0 _ (mem_univ _)).trans
          (congrArg (fun b : TangentBundle 𝓘(ℝ, E) E => (b.2 : E)) (hk ▸ hper k p.2))).trans
          (h0 _ (mem_univ _)).symm, sub_add_cancel]
    · refine ⟨fun t => t - ⌊t⌋, fun t _ => ?_, fun _ _ t => by simp,
        fun j hj => by simp at hj, fun t _ τ hτ => absurd hτ (by simp [hcd]), ?_⟩
      · beta_reduce
        rw [show t - (⌊t⌋ : ℝ) = t + ((-⌊t⌋ : ℤ) : ℝ) by push_cast; ring]
        exact ⟨mem_univ _, hper _ t, hvper _ t⟩
      · have hband : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F 0 p.2) (univ ×ˢ univ) :=
          hF.comp (contDiff_const.prodMk contDiff_snd).contDiffOn fun p hp => hp
        refine hband.congr fun p _ => ?_
        show F p.1 (p.2 - ⌊p.2⌋) = F 0 p.2
        rw [show p.2 - (⌊p.2⌋ : ℝ) = p.2 + ((-⌊p.2⌋ : ℤ) : ℝ) by push_cast; ring]
        exact ((hout _ _ (by simp [hcd])).trans
          (congrArg (fun b : TangentBundle 𝓘(ℝ, E) E => (b.2 : E)) (hper _ p.2))).trans
            (h0 _ (mem_univ _)).symm
  · exact ⟨id, fun t ht => ⟨ht, rfl, rfl⟩, fun j hj => by simp at hj, fun _ _ => rfl,
      fun t ht τ hτ h => congrArg Prod.snd (T.injOn_edge
        (show (i, t) ∈ {p : Fin T.numEdges × ℝ | p.2 ∈ Icc (0 : ℝ) 1} from ht)
        (show (i, τ) ∈ {p : Fin T.numEdges × ℝ | p.2 ∈ Icc (0 : ℝ) 1} from
          interior_subset (s := T.domain (.inr i)) (hI hτ)) h),
      hF⟩

/-- A deformation of the framing over an interval of inner parameters of one strand, on which the
core is injective and which rests outside it, gives framing fields of the whole graph: they are
repeated in every period of a closed strand. -/
theorem exists_framingFields_of_interval (e : T.Strand) {c d : ℝ}
    (hI : Icc c d ⊆ interior (T.domain e)) (hinj : InjOn (T.curve e) (Icc c d))
    {F : ℝ → ℝ → E} (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2) (univ ×ˢ T.domain e))
    (h0 : ∀ t ∈ T.domain e, F 0 t = (T.band e t).2)
    (hout : ∀ u t, t ∉ Icc c d → F u t = (T.band e t).2)
    (hind : ∀ u, ∀ t ∈ Icc c d, LinearIndependent ℝ ![T.velocity e t, F u t]) :
    ∃ W : ℝ → T.Strand → ℝ → E, (∀ u, T.IsFramingField (W u)) ∧
      (∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => W p.1 a p.2) (univ ×ˢ T.domain a)) ∧
      (∀ a, ∀ t ∈ T.domain a, W 0 a t = (T.band a t).2) ∧
      ∀ t ∈ T.domain e, ∀ τ ∈ Icc c d, T.curve e t = T.curve e τ → ∀ u, W u e t = F u τ := by
  obtain ⟨w, hwd, hwper, hwend, hwsame, hwsm⟩ := T.exists_wrap e hI hinj hF h0 hout
  have hband : ∀ a, ContDiffOn ℝ ∞ (fun t => ((T.band a t).2 : E)) (T.domain a) := fun a t ht => by
    have h : ContMDiffWithinAt 𝓘(ℝ) 𝓘(ℝ, E).tangent ∞ (T.band a) (T.domain a) t := by
      rcases a with i | i
      exacts [(T.isFramedLinkBand.smooth i t).contMDiffWithinAt, T.smooth_edge i t ht]
    exact contMDiffWithinAt_iff_contDiffWithinAt.1
      ((contMDiff_snd_tangentBundle_modelSpace _ 𝓘(ℝ, E)).contMDiffAt.comp_contMDiffWithinAt t h)
  set base : T.Strand → ℝ → E := fun a t => (T.band a t).2 with hbase
  set W : ℝ → T.Strand → ℝ → E := fun u => Function.update base e fun t => F u (w t) with hWdef
  have hsm : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => W p.1 a p.2) (univ ×ˢ T.domain a) := fun a => by
    rcases eq_or_ne a e with rfl | h
    · simpa [W] using hwsm
    · simp only [W, Function.update_of_ne h]
      exact (hband a).comp contDiff_snd.contDiffOn fun p hp => hp.2
  refine ⟨W, fun u => ⟨fun a => (hsm a).comp (contDiff_prodMk_right u).contDiffOn fun t ht =>
    ⟨mem_univ _, ht⟩, fun i t => ?_, fun a t ht => ?_, fun i b => ?_⟩, hsm, fun a t ht => ?_,
    fun t ht τ hτ h u => by simp [W, hwsame t ht τ hτ h]⟩
  · rcases eq_or_ne (Sum.inl i) e with h | h
    · subst h; simp [W, hwper i rfl t]
    · simp only [W, Function.update_of_ne h]
      exact congrArg (fun b : TangentBundle 𝓘(ℝ, E) E => (b.2 : E))
        (T.isFramedLinkBand.periodic i t)
  · rcases eq_or_ne a e with rfl | h
    · simp only [W, Function.update_self]
      by_cases hm : w t ∈ Icc c d
      · rw [← (hwd t ht).2.2]
        exact hind u _ hm
      · rw [hout u _ hm, (hwd t ht).2.1]
        exact T.linearIndependent_band a ht
    · simp only [W, Function.update_of_ne h]
      exact T.linearIndependent_band a ht
  · rcases eq_or_ne (Sum.inr i) e with h | h
    · subst h
      simp only [W, Function.update_self, hwend i rfl, id]
      refine hout u _ fun hb => ?_
      have := hI hb
      rw [show T.domain (.inr i) = Icc 0 1 from rfl, interior_Icc] at this
      fin_cases b <;> simp at this
    · simp only [W, Function.update_of_ne h]
      rfl
  · rcases eq_or_ne a e with rfl | h
    · simp only [W, Function.update_self]
      rw [h0 _ (hwd t ht).1, (hwd t ht).2.1]
    · exact congrFun (Function.update_of_ne (β := fun _ => ℝ → E) h _ base) t

end EmbeddedRibbonGraph

namespace ClosedEmbeddedRibbonGraph

variable (T : ClosedEmbeddedRibbonGraph κ Coupon 𝓘(ℝ, E) E)

/-- The closed graph framed by other fields. -/
def reframe {W : T.1.Strand → ℝ → E} (hW : T.1.IsFramingField W) :
    ClosedEmbeddedRibbonGraph κ Coupon 𝓘(ℝ, E) E :=
  ⟨T.1.reframe hW, T.2⟩

/-- A smooth family of framing fields that starts with the framing is an isotopy of the unions
with a graph that misses the given one. -/
theorem isotopyStep_reframe_family_union (C : ClosedEmbeddedRibbonGraph κ Coupon 𝓘(ℝ, E) E)
    {W : ℝ → T.1.Strand → ℝ → E} (hW : ∀ s, T.1.IsFramingField (W s))
    (hs : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => W p.1 a p.2) (univ ×ˢ T.1.domain a))
    (h0 : ∀ a, ∀ t ∈ T.1.domain a, W 0 a t = (T.1.band a t).2)
    (hd : Disjoint T.1.image C.1.image)
    (h1 : Disjoint (T.reframe (hW 1)).1.image C.1.image) :
    IsotopyStep (T.union C hd) ((T.reframe (hW 1)).union C h1) := by
  have hC := EmbeddedRibbonGraph.hasPieces_self C.1
  have hT : ∀ s, (T.reframe (hW s)).1.HasPieces T.1
      (fun i t => ⟨(T.1.loop i t).proj, W s (.inl i) t⟩)
      (fun i t => ⟨(T.1.edge i t).proj, W s (.inr i) t⟩) T.1.coupon := fun s =>
    ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hzero : ∀ a, ∀ t ∈ T.1.domain a,
      (⟨T.1.curve a t, W 0 a t⟩ : TangentBundle 𝓘(ℝ, E) E) = T.1.band a t := fun a t ht =>
    Bundle.TotalSpace.ext rfl (heq_of_eq (h0 a t ht))
  refine ⟨fun i => Sum.elim
      (fun i p => ⟨(T.1.loop i p.2).proj, W p.1 (.inl i) p.2⟩)
      (fun i p => C.1.loop i p.2) (finSumFinEquiv.symm i),
    fun i => Sum.elim (fun i p => ⟨(T.1.edge i p.2).proj, W p.1 (.inr i) p.2⟩)
      (fun i p => C.1.edge i p.2) (finSumFinEquiv.symm i),
    fun i => Sum.elim (fun i p => T.1.coupon i p.2) (fun i p => C.1.coupon i p.2)
      (finSumFinEquiv.symm i),
    fun i => ?_, fun i => ?_, fun i => ?_, fun s => ?_, fun i t => ?_, fun i t ht => ?_,
    fun i p hp => ?_, ?_⟩
  · show ContMDiff _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i))
    rcases finSumFinEquiv.symm i with j | j
    · refine fun p => contMDiffWithinAt_univ.1 (contMDiffWithinAt_framedPoint
        ((T.1.isFramedLinkBand.smooth j).comp contDiff_snd.contMDiff p).contMDiffWithinAt ?_)
      have h := hs (.inl j) p ⟨mem_univ _, mem_univ _⟩
      rwa [show T.1.domain (.inl j) = univ from rfl, univ_prod_univ] at h
    · exact (C.1.isFramedLinkBand.smooth j).comp contDiff_snd.contMDiff
  · show ContMDiffOn _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i)) _
    rcases finSumFinEquiv.symm i with j | j
    · exact fun p hp => contMDiffWithinAt_framedPoint
        ((T.1.smooth_edge j p.2 hp.2).comp p
          contDiff_snd.contMDiff.contMDiffAt.contMDiffWithinAt fun _ hq => hq.2)
        (hs (.inr j) p hp)
    · exact (C.1.smooth_edge j).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2
  · show ContMDiff _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i))
    rcases finSumFinEquiv.symm i with j | j
    exacts [(T.1.smooth_coupon j).comp contDiff_snd.contMDiff,
      (C.1.smooth_coupon j).comp contDiff_snd.contMDiff]
  · have hsd : Disjoint (T.reframe (hW s)).1.image C.1.image := by
      rw [reframe, EmbeddedRibbonGraph.image_reframe]
      exact hd
    exact ⟨(T.reframe (hW s)).union C hsd, ((hT s).union hC hsd hd).congr
      (fun i t => (EmbeddedRibbonGraph.sumElim_apply_eq_append (fun _ => by rfl)
        (fun _ => by rfl) i).symm)
      (fun i t _ => (EmbeddedRibbonGraph.sumElim_apply_congr (fun _ => by rfl) (fun _ => by rfl)
        i).symm)
      fun i p _ => (EmbeddedRibbonGraph.sumElim_apply_congr (fun _ => by rfl) (fun _ => by rfl)
        i).symm⟩
  · exact EmbeddedRibbonGraph.sumElim_apply_eq_append
      (fun j => by exact hzero (.inl j) t (mem_univ t)) (fun _ => by rfl) i
  · exact EmbeddedRibbonGraph.sumElim_apply_congr
      (fun j => by exact hzero (.inr j) t ht) (fun _ => by rfl) i
  · exact EmbeddedRibbonGraph.sumElim_apply_congr (fun _ => by rfl) (fun _ => by rfl) i
  · exact ((hT 1).union hC h1 hd).congr
      (fun i t => (EmbeddedRibbonGraph.sumElim_apply_eq_append (fun _ => by rfl)
        (fun _ => by rfl) i).symm)
      (fun i t _ => (EmbeddedRibbonGraph.sumElim_apply_congr (fun _ => by rfl) (fun _ => by rfl)
        i).symm)
      fun i p _ => (EmbeddedRibbonGraph.sumElim_apply_congr (fun _ => by rfl) (fun _ => by rfl)
        i).symm

end ClosedEmbeddedRibbonGraph

end Canon

end
