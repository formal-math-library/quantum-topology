import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.BottomAgreement
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Cut
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Stability

/-!
# The picture of a cut graph on the closed cube

A tangle cut out of a collared graph shows, at its free ends, the graph on the face of the cube,
so a graph obtained by regluing an isotopic tangle consists of the graph off the closed cube and
the whole image of that tangle.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A boxed tangle shows in the open cube everything but points on the horizontal faces. -/
lemma IsBoxed.mem_or_face {G : Tangle κ Coupon} {δ : ℝ} (hG : IsBoxed G δ) (e : G.Strand)
    {t : ℝ} (ht : t ∈ G.domain e) : G.curve e t ∈ modelBox ∨ |G.curve e t 1| = 1 := by
  obtain ⟨h0, h1, h1', h2⟩ := hG.curve_mem e ht
  rcases (abs_le.2 ⟨h1, h1'⟩).eq_or_lt with he | hlt
  · exact .inr he
  refine .inl fun j => ?_
  fin_cases j
  exacts [h0, hlt, h2]

/-- A boxed tangle crosses the horizontal faces transversally. -/
lemma IsBoxed.transversal {G : Tangle κ Coupon} {δ : ℝ} (hG : IsBoxed G δ)
    {d : RibbonPoint κ (𝓡 3) Space} (hd : d ∈ (RibbonPicture.ofGraph G).ribbons)
    (h : |d.framed.proj 1| = 1) : coord 1 d.direction ≠ 0 := by
  obtain ⟨e, t, ht, r, hr, rfl⟩ := hd
  change |G.curve e t 1| = 1 at h
  rcases e with i | i
  · have := (hG.loop_mem i t).2
    change |G.curve (Sum.inl i) t 1| < 1 - δ at this
    linarith [hG.pos]
  · have hle : 1 - δ ≤ |(G.edge i t).proj 1| := by
      change _ ≤ |G.curve (Sum.inr i) t 1|
      linarith [hG.pos]
    show (r • speed G (Sum.inr i) t) 1 ≠ 0
    simp [hr.ne', (hG.collar i t ht hle).2.1]

/-- Isotopic boxed tangles show the same ribbons outside the open cube. -/
lemma IsBoxed.ribbons_notMem_iff {G G' : Tangle κ Coupon} {δ δ' : ℝ} (hG : IsBoxed G δ)
    (hG' : IsBoxed G' δ') (h : RelIsotopic G G') (d : RibbonPoint κ (𝓡 3) Space)
    (hd : d.framed.proj ∉ modelBox) :
    d ∈ (RibbonPicture.ofGraph G').ribbons ↔ d ∈ (RibbonPicture.ofGraph G).ribbons := by
  obtain ⟨ε, hε, he⟩ := h.exists_restrict_endStrips_eq
  have hlow : ∀ {S : Tangle κ Coupon} {δ₀ : ℝ}, IsBoxed S δ₀ →
      d ∈ (RibbonPicture.ofGraph S).ribbons → d.framed.proj ∈ endStrips ε := by
    intro S δ₀ hS hm
    obtain ⟨e, t, ht, r, -, rfl⟩ := hm
    show 1 - ε < |S.curve e t 1|
    rw [(hS.mem_or_face e ht).resolve_left hd]
    linarith
  have := Set.ext_iff.1 (congrArg Prod.fst he) d
  exact ⟨fun hm => (this.1 ⟨hm, hlow hG' hm⟩).1, fun hm => (this.2 ⟨hm, hlow hG hm⟩).1⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {φ : Space → M} {T : ClosedEmbeddedRibbonGraph κ Coupon I M} {o : ManifoldOrientation I M}
  {δ : ℝ} {G : Tangle κ Coupon}

/-- Where the graph crosses the face of the cube the cut out tangle has a free end. -/
lemma IsCutOut.exists_of_crossing (h : IsCutOut φ T G) (hφ : IsPositiveEmbedding o φ)
    (hT : IsCollared φ T δ) {e : T.1.Strand} {t : ℝ} (ht : t ∈ T.1.domain e)
    (hK : T.1.curve e t ∈ φ '' closedBox) (hU : T.1.curve e t ∉ φ '' modelBox) :
    ∃ σ, ∃ u ∈ G.domain σ, φ (G.curve σ u) = T.1.curve e t := by
  set S := ⋃ σ, (fun u => φ (G.curve σ u)) '' Icc (0 : ℝ) 1
  have hS : IsClosed S := (isCompact_iUnion fun σ => isCompact_Icc.image_of_continuousOn
    (h.smooth.continuous.comp_continuousOn ((contDiffOn_curve G σ).continuousOn.mono
      (unit_subset_domain G σ)))).isClosed
  have hnear : ∀ x ∈ T.1.domain e, T.1.curve e x ∈ φ '' modelBox → T.1.curve e x ∈ S := by
    intro x hx hm
    obtain ⟨σ, u, hu, heq⟩ := h.covered e x hx hm
    obtain ⟨k, hk, hk'⟩ := exists_shift_mem_unit G σ hu
    exact mem_iUnion.2 ⟨σ, u - k, hk', by
      show φ (G.curve σ (u - k)) = _
      rw [apply_sub_shift (periodic_curve G) hk, heq]⟩
  have hdom := hT.domain_mem_nhds ht hK hU
  have hc : ContinuousAt (T.1.curve e) t :=
    ((T.1.contMDiffOn_curve e).continuousOn.continuousAt hdom)
  have hmem : T.1.curve e t ∈ S := by
    refine hS.closure_eq ▸ ?_
    rcases hT.eventually_crossing hφ ht hK hU with ⟨h1, -⟩ | ⟨h1, -⟩
    · refine mem_closure_of_tendsto
        (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t))) ?_
      filter_upwards [h1, mem_nhdsWithin_of_mem_nhds hdom] with x hx hxd using hnear x hxd hx
    · refine mem_closure_of_tendsto
        (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))) ?_
      filter_upwards [h1, mem_nhdsWithin_of_mem_nhds hdom] with x hx hxd using hnear x hxd hx
  obtain ⟨σ, u, hu, heq⟩ := mem_iUnion.1 hmem
  exact ⟨σ, u, unit_subset_domain G σ hu, heq⟩

/-- On the face of the cube the picture of a collared graph is the image of that of the cut out
tangle. -/
lemma IsCutOut.ribbons_boundary_iff (h : IsCutOut φ T G) (hφ : IsPositiveEmbedding o φ)
    (hT : IsCollared φ T δ) {δ' : ℝ} (hG : IsBoxed G δ') (x : RibbonPoint κ I M) :
    x ∈ (RibbonPicture.ofGraph T.1).ribbons ∧ x.framed.proj ∈ φ '' closedBox ∧
        x.framed.proj ∉ φ '' modelBox ↔
      ∃ d ∈ (RibbonPicture.ofGraph G).ribbons, d.framed.proj ∉ modelBox ∧
        (tangentMap (𝓡 3) I φ d.framed, tangentMap (𝓡 3) I φ d.direction, d.colour) = x := by
  constructor
  · rintro ⟨⟨e, t, ht, r, hr, rfl⟩, hK, hU⟩
    obtain ⟨σ, u, hu, heq⟩ := h.exists_of_crossing hφ hT ht hK hU
    obtain ⟨d, hd, hb, hc, hv⟩ := h.exists_velocity_eq hu ht heq
    refine ⟨_, ⟨σ, u, hu, r * d⁻¹, by positivity, rfl⟩, ?_, ?_⟩
    · exact fun hm => hU (show T.1.curve e t ∈ _ from ⟨G.curve σ u, hm, heq⟩)
    · refine Prod.ext hb.symm (Prod.ext (Bundle.TotalSpace.ext heq (heq_of_eq ?_)) hc.symm)
      let L : Space →L[ℝ] E := mfderiv (𝓡 3) I φ (G.curve σ u)
      show L ((r * d⁻¹) • G.velocity σ u) = r • (T.1.velocity e t : E)
      have hv' : (d • (T.1.velocity e t : E) : E) = L (G.velocity σ u) := hv
      rw [map_smul, ← hv', smul_smul, mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]
  · rintro ⟨_, ⟨σ, u, hu, r, hr, rfl⟩, hn, rfl⟩
    obtain ⟨e, θ, -, -, -, hall⟩ := h.band_eq σ
    obtain ⟨ht, hbe⟩ := hall u hu
    have heq : φ (G.curve σ u) = T.1.curve e (θ u) :=
      (congrArg Bundle.TotalSpace.proj hbe).symm
    obtain ⟨d, hd, hb, hc, hv⟩ := h.exists_velocity_eq hu ht heq
    refine ⟨⟨e, _, ht, r * d, by positivity, ?_⟩, ?_, ?_⟩
    · refine Prod.ext hb.symm (Prod.ext (Bundle.TotalSpace.ext heq (heq_of_eq ?_)) hc.symm)
      let L : Space →L[ℝ] E := mfderiv (𝓡 3) I φ (G.curve σ u)
      show L (r • G.velocity σ u) = (r * d) • (T.1.velocity e (θ u) : E)
      have hv' : (d • (T.1.velocity e (θ u) : E) : E) = L (G.velocity σ u) := hv
      rw [map_smul, ← hv', smul_smul]
    · refine mem_image_of_mem φ fun j => ?_
      obtain ⟨h0, h1, h1', h2⟩ := hG.curve_mem σ hu
      fin_cases j
      exacts [h0.le, abs_le.2 ⟨h1, h1'⟩, h2.le]
    · exact fun hm => hn ((h.injective.mem_set_image).1 hm)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A tangle cut out of a collared graph has nothing on the top face. -/
lemma IsCutOut.levelSet_one_eq_empty (h : IsCutOut φ T G) (hT : IsCollared φ T δ) {δ' : ℝ}
    (hG : IsBoxed G δ') : levelSet G 1 = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro _ ⟨⟨_, ⟨σ, u, hu, r, -, rfl⟩, rfl⟩, hz⟩
  obtain ⟨e, θ, -, -, -, hall⟩ := h.band_eq σ
  obtain ⟨ht, hbe⟩ := hall u hu
  obtain ⟨h0, h1, h1', h2⟩ := hG.curve_mem σ hu
  have hcl : G.curve σ u ∈ closedBox := fun j => by
    fin_cases j
    exacts [h0.le, abs_le.2 ⟨h1, h1'⟩, h2.le]
  exact ((hT.strand_mem e _ ht _ hcl (congrArg Bundle.TotalSpace.proj hbe)).2.2).ne hz

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A coupon of a collared graph that meets the closed cube lies in the open one. -/
lemma IsCollared.coupon_mem_open (hT : IsCollared φ T δ) {c : Fin T.1.numCoupons}
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) (hm : T.1.coupon c p ∈ φ '' closedBox) :
    T.1.coupon c p ∈ φ '' modelBox := by
  obtain ⟨z, hz, he⟩ := hm
  exact ⟨z, (hT.coupon_mem c p hp z hz he.symm).1, he⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A collared graph off the closed cube is disjoint from it. -/
lemma IsCollared.disjoint_points (hT : IsCollared φ T δ) (h : IsCutOut φ T G) :
    Disjoint ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ).points (φ '' closedBox) := by
  rw [disjoint_left]
  rintro x (⟨d, hd, rfl⟩ | hx)
  · exact hd.2
  simp only [mem_iUnion] at hx
  obtain ⟨_, ⟨⟨c, rfl⟩, p, hp⟩, q, rfl⟩ := hx
  intro hq
  have hq' := hT.coupon_mem_open q.2 hq
  rcases h.coupon_cases c with ⟨c₀, -, hall⟩ | hall
  · refine hp (image_mono modelBox_subset_closedBox ?_)
    show T.1.coupon c p.1 ∈ _
    rw [hall p.1 p.2]
    exact mem_image_of_mem φ (h.coupon_mem c₀ p.1 p.2)
  · exact hall q.1 q.2 hq'

/-- The graph off the open cube together with the inside of an isotopic boxed tangle is the graph
off the closed cube together with all of that tangle. -/
theorem IsCutOut.union_eq_closed (h : IsCutOut φ T G) (hφ : IsPositiveEmbedding o φ)
    (hT : IsCollared φ T δ) {δ₁ δ₂ : ℝ} (hG : IsBoxed G δ₁) {G' : Tangle κ Coupon}
    (hG' : IsBoxed G' δ₂) (hrel : RelIsotopic G G') :
    ((RibbonPicture.ofGraph T.1).restrict (φ '' modelBox)ᶜ).union
        (((RibbonPicture.ofGraph G').restrict modelBox).map φ) =
      ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ).union
        ((RibbonPicture.ofGraph G').map φ) := by
  refine Prod.ext (Set.ext fun x => ⟨?_, ?_⟩) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro (⟨hx, hn⟩ | ⟨d, ⟨hd, -⟩, rfl⟩)
    · by_cases hK : x.framed.proj ∈ φ '' closedBox
      · obtain ⟨d, hd, hdn, hdx⟩ := (h.ribbons_boundary_iff hφ hT hG x).1 ⟨hx, hK, hn⟩
        exact .inr ⟨d, (hG.ribbons_notMem_iff hG' hrel d hdn).2 hd, hdx⟩
      · exact .inl ⟨hx, hK⟩
    · exact .inr ⟨d, hd, rfl⟩
  · rintro (⟨hx, hn⟩ | ⟨d, hd, rfl⟩)
    · exact .inl ⟨hx, fun hm => hn (image_mono modelBox_subset_closedBox hm)⟩
    · by_cases hm : d.framed.proj ∈ modelBox
      · exact .inr ⟨d, ⟨hd, hm⟩, rfl⟩
      · obtain ⟨hx, -, hn⟩ := (h.ribbons_boundary_iff hφ hT hG _).2
          ⟨d, (hG.ribbons_notMem_iff hG' hrel d hm).1 hd, hm, rfl⟩
        exact .inl ⟨hx, hn⟩
  · rintro (⟨⟨c, rfl⟩, p, hp⟩ | ⟨c, ⟨hc, -⟩, rfl⟩)
    · exact .inl ⟨⟨c, rfl⟩, p, fun hm => hp (hT.coupon_mem_open p.2 hm)⟩
    · exact .inr ⟨c, hc, rfl⟩
  · rintro (⟨hc, p, hp⟩ | ⟨_, ⟨c, rfl⟩, rfl⟩)
    · exact .inl ⟨hc, p, fun hm => hp (image_mono modelBox_subset_closedBox hm)⟩
    · exact .inr ⟨_, ⟨⟨c, rfl⟩, ⟨(0, 0), le_rfl, zero_le_one⟩,
        (hG'.coupon_mem c _ ⟨le_rfl, zero_le_one⟩).1⟩, rfl⟩

end Canon.Skein.RibbonTangle

end
