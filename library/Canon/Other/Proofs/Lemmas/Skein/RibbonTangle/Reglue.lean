import Canon.Other.Proofs.Lemmas.Analysis.IncreasingGerms
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.MotionBand

/-!
# Moving a tangle cut out of a closed graph

A tangle in the cube is cut out of a closed graph by an embedding of space when the embedding
takes it, piece by piece and up to increasing changes of parameter, onto the part of the graph in the
image of the cube. A motion of such a tangle moves that part of the graph, and as the motion is
constant near the free ends the moved part fits smoothly to the rest.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The tangle `G` is the part of the closed graph `T` in the image of the cube under `φ`, with
the free ends of `G` on the boundary. -/
structure IsCutOut (φ : Space → M) (T : ClosedEmbeddedRibbonGraph κ Coupon I M)
    (G : Tangle κ Coupon) : Prop where
  smooth : ContMDiff (𝓡 3) I ∞ φ
  injective : Injective φ
  immersive : ∀ x, Injective (mfderiv (𝓡 3) I φ x)
  mem_or_free : ∀ σ, ∀ u ∈ G.domain σ, G.curve σ u ∈ modelBox ∨ IsFreeParam G σ u
  free_notMem : ∀ σ u, IsFreeParam G σ u → G.curve σ u ∉ modelBox
  coupon_mem : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.coupon c p ∈ modelBox
  band_eq : ∀ σ, ∃ (e : T.1.Strand) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ ∧ (∀ x, 0 < deriv θ x) ∧
    T.1.strandColour e = G.strandColour σ ∧ ∀ u ∈ G.domain σ, θ u ∈ T.1.domain e ∧
      T.1.band e (θ u) = tangentMap (𝓡 3) I φ (G.band σ u)
  coupon_eq : ∀ c, ∃ c', T.1.label c' = G.label c ∧
    ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c' p = φ (G.coupon c p)
  covered : ∀ e, ∀ t ∈ T.1.domain e, T.1.curve e t ∈ φ '' modelBox →
    ∃ σ, ∃ u ∈ G.domain σ, φ (G.curve σ u) = T.1.curve e t
  coupon_covered : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' modelBox →
    ∃ c₀, ∃ p₀ ∈ Icc (0 : ℝ × ℝ) 1, φ (G.coupon c₀ p₀) = T.1.coupon c p

omit [IsManifold I ∞ M] in
/-- The velocity of a curve that is another, moved by a map and run by a change of parameter. -/
lemma smul_mfderivWithin_param {φ : Space → M} (hφ : MDifferentiable (𝓡 3) I φ) {f : ℝ → M}
    {g : ℝ → Space} {D D' : Set ℝ} {A : ℝ → ℝ} {d u : ℝ} (hA : HasDerivAt A d u) (hu : u ∈ D')
    (hD' : UniqueMDiffWithinAt 𝓘(ℝ) D' u) (hmaps : MapsTo A D' D)
    (hf : MDifferentiableWithinAt 𝓘(ℝ) I f D (A u))
    (hg : MDifferentiableWithinAt 𝓘(ℝ) (𝓡 3) g D' u)
    (he : ∀ x ∈ D', f (A x) = φ (g x)) :
    (d • (mfderivWithin 𝓘(ℝ) I f D (A u) (1 : ℝ) : E) : E) =
      mfderiv (𝓡 3) I φ (g u) (mfderivWithin 𝓘(ℝ) (𝓡 3) g D' u (1 : ℝ)) := by
  have hA' : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) A D' u
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d) :=
    hA.hasDerivWithinAt.hasFDerivWithinAt.hasMFDerivWithinAt
  have h1 := (hf.hasMFDerivWithinAt.comp u hA' hmaps).mfderivWithin hD'
  have h2 : mfderivWithin 𝓘(ℝ) I (f ∘ A) D' u = mfderivWithin 𝓘(ℝ) I (φ ∘ g) D' u :=
    mfderivWithin_congr he (he u hu)
  have h3 := mfderiv_comp_mfderivWithin u (hφ (g u)) hg hD'
  refine Eq.trans ?_ (DFunLike.congr_fun (h1.symm.trans (h2.trans h3)) (1 : ℝ))
  show _ = mfderivWithin 𝓘(ℝ) I f D (A u)
    ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d) (1 : ℝ))
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
  exact (map_smul (mfderivWithin 𝓘(ℝ) I f D (A u)) d (1 : ℝ)).symm.trans
    (congrArg _ (mul_one d))

namespace IsCutOut

variable {φ : Space → M} {T : ClosedEmbeddedRibbonGraph κ Coupon I M} {G G' : Tangle κ Coupon}
  (h : IsCutOut φ T G)
include h

/-- The change of parameter between a strand of the tangle and the strand of the graph at one of
its points. -/
lemma exists_param {σ : G.Strand} {u : ℝ} (hu : u ∈ G.domain σ) {e : T.1.Strand} {t : ℝ}
    (ht : t ∈ T.1.domain e) (heq : φ (G.curve σ u) = T.1.curve e t) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x, 0 < deriv θ x) ∧ θ u = t ∧
      T.1.strandColour e = G.strandColour σ ∧ ∀ u' ∈ G.domain σ, θ u' ∈ T.1.domain e ∧
        T.1.band e (θ u') = tangentMap (𝓡 3) I φ (G.band σ u') := by
  obtain ⟨e', θ, hθ, hθ', hcol, hall⟩ := h.band_eq σ
  obtain ⟨rfl, k, rfl, hk, -⟩ := T.1.exists_shift_of_curve_eq (hall u hu).1 ht
    ((congrArg Bundle.TotalSpace.proj (hall u hu).2).trans heq)
  refine ⟨fun x => θ x + k, hθ.add contDiff_const, fun x => by simpa using hθ' x, rfl, hcol,
    fun u' hu' => ?_⟩
  dsimp only
  rcases e' with i | i
  · exact ⟨mem_univ _, (T.1.band_inl_add_int i _ k).trans (hall u' hu').2⟩
  · rw [hk i rfl, Int.cast_zero, add_zero]
    exact hall u' hu'

/-- The framed point of the graph over a point of the tangle. -/
lemma band_eq_map {σ : G.Strand} {u : ℝ} (hu : u ∈ G.domain σ) {e : T.1.Strand} {t : ℝ}
    (ht : t ∈ T.1.domain e) (heq : φ (G.curve σ u) = T.1.curve e t) :
    T.1.band e t = tangentMap (𝓡 3) I φ (G.band σ u) := by
  obtain ⟨θ, -, -, rfl, -, hall⟩ := h.exists_param hu ht heq
  exact (hall u hu).2

/-- Exactly the points other than free ends lie in the image of the cube. -/
lemma mem_image_iff {σ : G.Strand} {u : ℝ} (hu : u ∈ G.domain σ) {x : M}
    (heq : φ (G.curve σ u) = x) : x ∈ φ '' modelBox ↔ ¬IsFreeParam G σ u := by
  rw [← heq, h.injective.mem_set_image]
  exact ⟨fun hm hf => h.free_notMem σ u hf hm, (h.mem_or_free σ u hu).resolve_right⟩

/-- A coupon of the graph at a point of a coupon of the tangle is its image. -/
lemma coupon_eq_map {c₀ : Fin G.numCoupons} {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Icc (0 : ℝ × ℝ) 1)
    {c : Fin T.1.numCoupons} {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1)
    (heq : φ (G.coupon c₀ p₀) = T.1.coupon c p) :
    p₀ = p ∧ T.1.label c = G.label c₀ ∧
      ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c q = φ (G.coupon c₀ q) := by
  obtain ⟨c', hlab, hall⟩ := h.coupon_eq c₀
  have := T.1.injOn_coupon (x₁ := (c', p₀)) (x₂ := (c, p)) hp₀ hp ((hall p₀ hp₀).trans heq)
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨rfl, hlab, hall⟩

/-- A coupon of the graph is the image of one of the tangle or misses the image of the cube. -/
lemma coupon_cases (c : Fin T.1.numCoupons) :
    (∃ c₀, T.1.label c = G.label c₀ ∧
      ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c q = φ (G.coupon c₀ q)) ∨
    ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c q ∉ φ '' modelBox := by
  refine or_iff_not_imp_right.2 fun hn => ?_
  push Not at hn
  obtain ⟨q, hq, hm⟩ := hn
  obtain ⟨c₀, p₀, hp₀, heq⟩ := h.coupon_covered c q hq hm
  exact ⟨c₀, (h.coupon_eq_map hp₀ hq heq).2⟩

end IsCutOut

namespace Motion

variable {G G' : Tangle κ Coupon} (m : Motion G G')

open scoped Classical in
/-- The strands of a graph moved by a motion of a part of it. -/
def movedBand (φ : Space → M) (T : ClosedEmbeddedRibbonGraph κ Coupon I M) (e : T.1.Strand)
    (p : ℝ × ℝ) : TangentBundle I M :=
  if h : ∃ x : G.Strand × ℝ, x.2 ∈ G.domain x.1 ∧ φ (G.curve x.1 x.2) = T.1.curve e p.2 then
    tangentMap (𝓡 3) I φ (m.band h.choose.1 (p.1, h.choose.2))
  else T.1.band e p.2

open scoped Classical in
/-- The coupons of a graph moved by a motion of a part of it. -/
def movedCoupon (φ : Space → M) (T : ClosedEmbeddedRibbonGraph κ Coupon I M)
    (c : Fin T.1.numCoupons) (p : ℝ × (ℝ × ℝ)) : M :=
  if h : ∃ c₀, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c q = φ (G.coupon c₀ q) then
    φ (m.coupon h.choose p)
  else T.1.coupon c p.2

/-- The pieces of a graph moved by a motion of a part of it, at a time. -/
def movedPieces (φ : Space → M) (T : ClosedEmbeddedRibbonGraph κ Coupon I M) (s : ℝ) :
    RibbonPieces κ Coupon I M :=
  ⟨T.1.numLoops, T.1.numEdges, T.1.numCoupons,
    fun i t => m.movedBand φ T (Sum.inl i) (s, t), fun i t => m.movedBand φ T (Sum.inr i) (s, t),
    fun c p => m.movedCoupon φ T c (s, p), T.1.loopColour, T.1.edgeColour, T.1.label⟩

end Motion

namespace IsCutOut

variable {φ : Space → M} {T : ClosedEmbeddedRibbonGraph κ Coupon I M} {G G' : Tangle κ Coupon}
  (h : IsCutOut φ T G) (m : Motion G G')
include h

/-- Over a point of the tangle the graph moves as the image of the motion. -/
lemma movedBand_eq {σ : G.Strand} {u : ℝ} (hu : u ∈ G.domain σ) {e : T.1.Strand} {t : ℝ}
    (heq : φ (G.curve σ u) = T.1.curve e t) (s : ℝ) :
    m.movedBand φ T e (s, t) = tangentMap (𝓡 3) I φ (m.band σ (s, u)) := by
  have hex : ∃ x : G.Strand × ℝ, x.2 ∈ G.domain x.1 ∧ φ (G.curve x.1 x.2) = T.1.curve e t :=
    ⟨(σ, u), hu, heq⟩
  rw [Motion.movedBand, dif_pos hex]
  exact congrArg _ (m.band_eq_of_curve_eq s hex.choose_spec.1 hu
    (h.injective (hex.choose_spec.2.trans heq.symm)))

/-- Outside the image of the cube the graph stands still. -/
lemma movedBand_eq_self {e : T.1.Strand} {t : ℝ} (ht : t ∈ T.1.domain e)
    (hn : T.1.curve e t ∉ φ '' modelBox) (s : ℝ) :
    m.movedBand φ T e (s, t) = T.1.band e t := by
  by_cases hc : ∃ σ, ∃ u ∈ G.domain σ, φ (G.curve σ u) = T.1.curve e t
  · obtain ⟨σ, u, hu, heq⟩ := hc
    rw [h.movedBand_eq m hu heq, h.band_eq_map hu ht heq,
      m.band_free (not_not.1 fun hf => hn ((h.mem_image_iff hu heq).2 hf))]
  · rw [Motion.movedBand, dif_neg fun ⟨x, hx⟩ => hc ⟨x.1, x.2, hx⟩]

/-- The moved graph begins with the graph. -/
lemma movedBand_zero {e : T.1.Strand} {t : ℝ} (ht : t ∈ T.1.domain e) :
    m.movedBand φ T e (0, t) = T.1.band e t := by
  by_cases hn : T.1.curve e t ∈ φ '' modelBox
  · obtain ⟨σ, u, hu, heq⟩ := h.covered e t ht hn
    rw [h.movedBand_eq m hu heq, m.band_zero σ hu, h.band_eq_map hu ht heq]
  · exact h.movedBand_eq_self m ht hn 0

/-- The moved strands are in the image of the cube where the graph is. -/
lemma proj_movedBand_mem_iff {e : T.1.Strand} {t : ℝ} (ht : t ∈ T.1.domain e) (s : ℝ) :
    (m.movedBand φ T e (s, t)).proj ∈ φ '' modelBox ↔ T.1.curve e t ∈ φ '' modelBox := by
  by_cases hn : T.1.curve e t ∈ φ '' modelBox
  · obtain ⟨σ, u, hu, heq⟩ := h.covered e t ht hn
    rw [h.movedBand_eq m hu heq]
    exact iff_of_true
      (mem_image_of_mem φ (m.band_proj_mem hu ((h.mem_image_iff hu heq).1 hn) s)) hn
  · rw [h.movedBand_eq_self m ht hn]
    rfl

/-- Parameters of one point of the graph give one moved framed point. -/
lemma movedBand_eq_of_curve_eq {e e' : T.1.Strand} {t t' : ℝ} (ht : t ∈ T.1.domain e)
    (ht' : t' ∈ T.1.domain e') (heq : T.1.curve e t = T.1.curve e' t') (s : ℝ) :
    m.movedBand φ T e (s, t) = m.movedBand φ T e' (s, t') := by
  by_cases hn : T.1.curve e t ∈ φ '' modelBox
  · obtain ⟨σ, u, hu, h'⟩ := h.covered e t ht hn
    rw [h.movedBand_eq m hu h', h.movedBand_eq m hu (h'.trans heq)]
  · rw [h.movedBand_eq_self m ht hn, h.movedBand_eq_self m ht' (heq ▸ hn),
      T.1.band_eq_of_curve_eq ht ht' heq]

/-- Points of the graph that meet while moving meet at the start. -/
lemma curve_eq_of_movedBand_eq {e e' : T.1.Strand} {s t t' : ℝ} (ht : t ∈ T.1.domain e)
    (ht' : t' ∈ T.1.domain e')
    (heq : (m.movedBand φ T e (s, t)).proj = (m.movedBand φ T e' (s, t')).proj) :
    T.1.curve e t = T.1.curve e' t' := by
  by_cases hn : T.1.curve e t ∈ φ '' modelBox
  · have hn' := (h.proj_movedBand_mem_iff m ht' s).1
      (heq ▸ (h.proj_movedBand_mem_iff m ht s).2 hn)
    obtain ⟨σ, u, hu, h1⟩ := h.covered e t ht hn
    obtain ⟨σ', u', hu', h2⟩ := h.covered e' t' ht' hn'
    rw [h.movedBand_eq m hu h1, h.movedBand_eq m hu' h2] at heq
    rw [← h1, ← h2, m.curve_eq_of_band_proj_eq hu hu' (h.injective heq)]
  · have hn' : T.1.curve e' t' ∉ φ '' modelBox := fun hm => hn
      ((h.proj_movedBand_mem_iff m ht s).1 (heq ▸ (h.proj_movedBand_mem_iff m ht' s).2 hm))
    rw [h.movedBand_eq_self m ht hn, h.movedBand_eq_self m ht' hn'] at heq
    exact heq

/-- A coupon over one of the tangle moves as its image. -/
lemma movedCoupon_eq {c : Fin T.1.numCoupons} {c₀ : Fin G.numCoupons}
    (hc : ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c q = φ (G.coupon c₀ q)) (p : ℝ × (ℝ × ℝ)) :
    m.movedCoupon φ T c p = φ (m.coupon c₀ p) := by
  have hex : ∃ c₀, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c q = φ (G.coupon c₀ q) := ⟨c₀, hc⟩
  have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
  have he := G.injOn_coupon (x₁ := (hex.choose, 0)) (x₂ := (c₀, 0)) h0 h0
    (h.injective ((hex.choose_spec 0 h0).symm.trans (hc 0 h0)))
  rw [Motion.movedCoupon, dif_pos hex]
  exact congrArg (fun k => φ (m.coupon k p)) (Prod.ext_iff.1 he).1

/-- A coupon outside the image of the cube stands still. -/
lemma movedCoupon_eq_self {c : Fin T.1.numCoupons}
    (hc : ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c q ∉ φ '' modelBox) (p : ℝ × (ℝ × ℝ)) :
    m.movedCoupon φ T c p = T.1.coupon c p.2 := by
  rw [Motion.movedCoupon, dif_neg fun ⟨c₀, hc₀⟩ => hc 0 (left_mem_Icc.2 zero_le_one) <|
    (hc₀ 0 (left_mem_Icc.2 zero_le_one)).symm ▸
      mem_image_of_mem φ (h.coupon_mem c₀ 0 (left_mem_Icc.2 zero_le_one))]

/-- The moved coupons are smooth. -/
lemma contMDiff_movedCoupon (c : Fin T.1.numCoupons) :
    ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) I ∞ (m.movedCoupon φ T c) := by
  rcases h.coupon_cases c with ⟨c₀, -, hc⟩ | hc
  · rw [funext (h.movedCoupon_eq m hc)]
    exact h.smooth.comp (m.smooth_coupon c₀)
  · rw [funext (h.movedCoupon_eq_self m hc)]
    exact (T.1.smooth_coupon c).comp contDiff_snd.contMDiff

/-- A point of a strand is on a coupon while moving exactly when it is so at the start. -/
lemma movedBand_eq_movedCoupon_iff {e : T.1.Strand} {t : ℝ} (ht : t ∈ T.1.domain e)
    {c : Fin T.1.numCoupons} {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) (s : ℝ) :
    (m.movedBand φ T e (s, t)).proj = m.movedCoupon φ T c (s, q) ↔
      T.1.curve e t = T.1.coupon c q := by
  rcases h.coupon_cases c with ⟨c₀, -, hc⟩ | hc
  · rw [h.movedCoupon_eq m hc, hc q hq]
    by_cases hn : T.1.curve e t ∈ φ '' modelBox
    · obtain ⟨σ, u, hu, h1⟩ := h.covered e t ht hn
      rw [h.movedBand_eq m hu h1, ← h1]
      exact h.injective.eq_iff.trans
        ((m.band_proj_eq_coupon_iff s hu hq).trans h.injective.eq_iff.symm)
    · exact iff_of_false
        (fun e' => hn ((h.proj_movedBand_mem_iff m ht s).1
          (e' ▸ mem_image_of_mem φ (m.coupon_mem c₀ s q hq))))
        (fun e' => hn (e' ▸ mem_image_of_mem φ (h.coupon_mem c₀ q hq)))
  · rw [h.movedCoupon_eq_self m hc]
    by_cases hn : T.1.curve e t ∈ φ '' modelBox
    · exact iff_of_false
        (fun e' => hc q hq (e' ▸ (h.proj_movedBand_mem_iff m ht s).2 hn))
        (fun e' => hc q hq (e' ▸ hn))
    · rw [h.movedBand_eq_self m ht hn]
      rfl

/-- The moved coupons meet only as at the start. -/
lemma coupon_eq_of_movedCoupon_eq {c c' : Fin T.1.numCoupons} {q q' : ℝ × ℝ} {s : ℝ}
    (hq : q ∈ Icc (0 : ℝ × ℝ) 1) (hq' : q' ∈ Icc (0 : ℝ × ℝ) 1)
    (heq : m.movedCoupon φ T c (s, q) = m.movedCoupon φ T c' (s, q')) :
    T.1.coupon c q = T.1.coupon c' q' := by
  rcases h.coupon_cases c with ⟨c₀, -, hc⟩ | hc <;>
    rcases h.coupon_cases c' with ⟨c₁, -, hc'⟩ | hc'
  · rw [h.movedCoupon_eq m hc, h.movedCoupon_eq m hc'] at heq
    obtain ⟨rfl, rfl⟩ := m.coupon_injective hq hq' (h.injective heq)
    rw [hc q hq, hc' q hq]
  · rw [h.movedCoupon_eq m hc, h.movedCoupon_eq_self m hc'] at heq
    exact absurd (heq ▸ mem_image_of_mem φ (m.coupon_mem c₀ s q hq)) (hc' q' hq')
  · rw [h.movedCoupon_eq_self m hc, h.movedCoupon_eq m hc'] at heq
    exact absurd (heq ▸ mem_image_of_mem φ (m.coupon_mem c₁ s q' hq')) (hc q hq)
  · rwa [h.movedCoupon_eq_self m hc, h.movedCoupon_eq_self m hc'] at heq

/-- Near a point outside the image of the cube the graph stands still. -/
lemma eventually_movedBand_eq_self [T2Space M] {e : T.1.Strand} {t : ℝ} (ht : t ∈ T.1.domain e)
    (hn : T.1.curve e t ∉ φ '' modelBox) :
    ∀ᶠ t' in 𝓝[T.1.domain e] t, ∀ s, m.movedBand φ T e (s, t') = T.1.band e t' := by
  obtain ⟨η, hη, hfix⟩ := m.fixed_ends
  let W : G.Strand → Set ℝ := fun σ => Icc 0 1 ∩ ⋂ (i : Fin G.numEdges) (b : Fin 2)
    (_ : σ = Sum.inr i) (_ : IsFreeEnd G i b), {u | η ≤ |u - ((b : ℕ) : ℝ)|}
  have hsub : ∀ σ : G.Strand, Icc (0 : ℝ) 1 ⊆ G.domain σ := fun σ => by
    rcases σ with i | i
    exacts [subset_univ _, Subset.rfl]
  have hK : IsClosed (φ '' ⋃ σ, G.curve σ '' W σ) := by
    refine ((isCompact_iUnion fun σ => ?_).image h.smooth.continuous).isClosed
    refine IsCompact.image_of_continuousOn ?_
      ((G.contMDiffOn_curve σ).continuousOn.mono (inter_subset_left.trans (hsub σ)))
    exact isCompact_Icc.inter_right (isClosed_iInter fun i => isClosed_iInter fun b =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))
  have hmem : T.1.curve e t ∉ φ '' ⋃ σ, G.curve σ '' W σ := by
    rintro ⟨x, hx, heq⟩
    obtain ⟨σ, u, hu, rfl⟩ := mem_iUnion.1 hx
    refine hn ((h.mem_image_iff (hsub σ hu.1) heq).2 fun ⟨i, b, hi, hub, hb⟩ => ?_)
    have := hu.2
    simp only [mem_iInter, mem_ofPred_eq] at this
    have := this i b hi hb
    rw [hub, sub_self, abs_zero] at this
    linarith
  filter_upwards [((T.1.contMDiffOn_curve e).continuousOn t ht).eventually
    (hK.isOpen_compl.mem_nhds hmem), self_mem_nhdsWithin] with t' ht'K ht' s
  by_cases hc : ∃ σ, ∃ u ∈ G.domain σ, φ (G.curve σ u) = T.1.curve e t'
  swap
  · rw [Motion.movedBand, dif_neg fun ⟨x, hx⟩ => hc ⟨x.1, x.2, hx⟩]
  obtain ⟨σ, u, hu, heq⟩ := hc
  rw [h.movedBand_eq m hu heq, h.band_eq_map hu ht' heq]
  rcases σ with i | i
  · refine absurd ⟨G.curve (Sum.inl i) (Int.fract u), mem_iUnion.2 ⟨Sum.inl i, Int.fract u,
      ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, by simp⟩, rfl⟩, ?_⟩ ht'K
    rw [← heq]
    refine congrArg φ (congrArg Bundle.TotalSpace.proj ?_)
    rw [← G.band_inl_add_int i (Int.fract u) ⌊u⌋, Int.fract_add_floor]
  · by_cases hW : u ∈ W (Sum.inr i)
    · exact absurd ⟨_, mem_iUnion.2 ⟨Sum.inr i, u, hW, rfl⟩, heq⟩ ht'K
    simp only [W, mem_inter_iff, mem_iInter, mem_ofPred_eq, not_and, not_forall, not_le] at hW
    obtain ⟨j, b, hj, hb, hlt⟩ := hW hu
    obtain rfl : i = j := Sum.inr_injective hj
    exact congrArg _ (hfix i b hb s u hu hlt)

/-- Near a point in the image of the cube the graph moves as the image of one strand. -/
lemma eventually_param {e : T.1.Strand} {t : ℝ} (ht : t ∈ T.1.domain e)
    (hn : T.1.curve e t ∈ φ '' modelBox) :
    ∃ (σ : G.Strand) (g : ℝ → ℝ), ContDiff ℝ ∞ g ∧ ∀ᶠ t' in 𝓝[T.1.domain e] t,
      g t' ∈ G.domain σ ∧ φ (G.curve σ (g t')) = T.1.curve e t' := by
  obtain ⟨σ, u, hu, heq⟩ := h.covered e t ht hn
  obtain ⟨θ, hθ, hθ', hut, -, hall⟩ := h.exists_param hu ht heq
  obtain ⟨g, hg, -, hgu, -, hinv⟩ := exists_increasing_inverse hθ hθ' u
  rw [hut] at hgu hinv
  refine ⟨σ, g, hg, ?_⟩
  suffices hev : ∀ᶠ t' in 𝓝[T.1.domain e] t, g t' ∈ G.domain σ by
    filter_upwards [hev, hinv.filter_mono nhdsWithin_le_nhds] with t' ht' hθg
    refine ⟨ht', ?_⟩
    have := congrArg Bundle.TotalSpace.proj (hall _ ht').2
    rw [hθg] at this
    exact this.symm
  rcases σ with i | i
  · exact Eventually.of_forall fun _ => mem_univ _
  have hlim : Tendsto g (𝓝[T.1.domain e] t) (𝓝 u) :=
    (hgu ▸ hg.continuous.tendsto t).mono_left nhdsWithin_le_nhds
  by_cases hi : u ∈ Ioo (0 : ℝ) 1
  · filter_upwards [hlim.eventually (Ioo_mem_nhds hi.1 hi.2)] with t' ht'
      using Ioo_subset_Icc_self ht'
  obtain ⟨b, rfl⟩ : ∃ b : Fin 2, u = ((b : ℕ) : ℝ) := by
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · exact ⟨0, by simp [h0]⟩
    rcases eq_or_lt_of_le hu.2 with h1 | h1
    · exact ⟨1, by simp [h1]⟩
    exact absurd ⟨h0, h1⟩ hi
  obtain ⟨⟨c, p⟩, hp⟩ : ∃ x, G.endpoint (i, b) = Sum.inl x := by
    rcases hx : G.endpoint (i, b) with x | k
    · exact ⟨x, rfl⟩
    · exact absurd ⟨i, b, rfl, rfl, k, hx⟩ ((h.mem_image_iff hu heq).1 hn)
  obtain ⟨c', -, hc'⟩ := h.coupon_eq c
  have hat : T.1.curve e t = T.1.coupon c' ((G.label c).portPoint p) :=
    heq.symm.trans ((congrArg φ (G.attached i b c p hp).2.2.1).trans
      (hc' _ ((G.label c).portPoint_mem p)).symm)
  obtain ⟨j, b', -, rfl, rfl, -, -⟩ :=
    T.1.exists_port_of_curve_eq_coupon ht ((G.label c).portPoint_mem p) hat
  have hmono : StrictMono θ := strictMono_of_deriv_pos hθ'
  have h0 := (hall 0 ⟨le_rfl, zero_le_one⟩).1
  have h1 := (hall 1 ⟨zero_le_one, le_rfl⟩).1
  have h01 := hmono (zero_lt_one' ℝ)
  simp only [EmbeddedRibbonGraph.domain, Sum.elim_inr, mem_Icc] at h0 h1
  have hdom := hlim.eventually
    (Ioo_mem_nhds (sub_lt_self ((b : ℕ) : ℝ) one_pos) (lt_add_one ((b : ℕ) : ℝ)))
  filter_upwards [hdom, hinv.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with t' hnear hθg ht'
  simp only [EmbeddedRibbonGraph.domain, Sum.elim_inr, mem_Icc] at ht' ⊢
  fin_cases b <;> fin_cases b' <;> simp at hnear hut ⊢
  · exact ⟨hmono.le_iff_le.1 (by rw [hθg, hut]; exact ht'.1), hnear.2.le⟩
  · linarith
  · linarith
  · exact ⟨by linarith [hnear.1], hmono.le_iff_le.1 (by rw [hθg, hut]; exact ht'.2)⟩

/-- The moved strands are smooth. -/
lemma contMDiffOn_movedBand [T2Space M] (e : T.1.Strand) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (m.movedBand φ T e) (univ ×ˢ T.1.domain e) := by
  rintro ⟨s, t⟩ ⟨-, ht⟩
  have hsnd : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝[univ ×ˢ T.1.domain e] (s, t))
      (𝓝[T.1.domain e] t) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin fun p hp => hp.2
  by_cases hn : T.1.curve e t ∈ φ '' modelBox
  · obtain ⟨σ, g, hg, hev⟩ := h.eventually_param ht hn
    set S : Set (ℝ × ℝ) := {p | g p.2 ∈ G.domain σ ∧ φ (G.curve σ (g p.2)) = T.1.curve e p.2}
    have hS : S ∈ 𝓝[univ ×ˢ T.1.domain e] (s, t) := hsnd.eventually hev
    have hmem : (s, t) ∈ S := mem_of_mem_nhdsWithin (mk_mem_prod (mem_univ s) ht) hS
    have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, g p.2) :=
      contDiff_fst.prodMk (hg.comp contDiff_snd)
    have hsm := (h.smooth.contMDiff_tangentMap (by simp)).comp_contMDiffOn
      ((m.contMDiffOn_band σ).comp (s := S) hA.contMDiff.contMDiffOn
        fun p hp => ⟨mem_univ _, hp.1⟩)
    refine ((hsm.congr fun p hp => ?_) _ hmem).mono_of_mem_nhdsWithin hS
    exact h.movedBand_eq m hp.1 hp.2 p.1
  · have hev : ∀ᶠ p in 𝓝[univ ×ˢ T.1.domain e] (s, t),
        m.movedBand φ T e p = T.1.band e p.2 := by
      filter_upwards [hsnd.eventually (h.eventually_movedBand_eq_self m ht hn)] with p hp
        using hp p.1
    exact ((T.1.contMDiffOn_band e).comp contDiff_snd.contMDiff.contMDiffOn
      (fun p hp => hp.2) (s, t) (mk_mem_prod (mem_univ s) ht)).congr_of_eventuallyEq hev
        (h.movedBand_eq_self m ht hn s)

/-- The moved strands at one time are smooth. -/
lemma contMDiffOn_movedBand_slice [T2Space M] (e : T.1.Strand) (s : ℝ) :
    ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun t => m.movedBand φ T e (s, t)) (T.1.domain e) :=
  (h.contMDiffOn_movedBand m e).comp (contDiff_prodMk_right s).contMDiff.contMDiffOn
    fun _ ht => ⟨mem_univ _, ht⟩

/-- The moved cores at one time are differentiable. -/
lemma mdifferentiableWithinAt_movedCurve [T2Space M] {e : T.1.Strand} {t : ℝ}
    (ht : t ∈ T.1.domain e) (s : ℝ) :
    MDifferentiableWithinAt 𝓘(ℝ) I (fun u => (m.movedBand φ T e (s, u)).proj) (T.1.domain e) t :=
  (((Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp_contMDiffOn
    (h.contMDiffOn_movedBand_slice m e s)) t ht).mdifferentiableWithinAt (by simp)

/-- In the image of the cube the moved velocity is a positive multiple of the image of that of
the motion. -/
lemma exists_velocity_movedBand [T2Space M] {σ : G.Strand} {u : ℝ} (hu : u ∈ G.domain σ)
    {e : T.1.Strand} {t : ℝ} (ht : t ∈ T.1.domain e) (heq : φ (G.curve σ u) = T.1.curve e t)
    (s : ℝ) :
    ∃ d : ℝ, 0 < d ∧ d • (mfderivWithin 𝓘(ℝ) I (fun u => (m.movedBand φ T e (s, u)).proj)
        (T.1.domain e) t (1 : ℝ) : E) =
      mfderiv (𝓡 3) I φ (m.band σ (s, u)).proj ((m.tangleAt s).velocity σ u) := by
  obtain ⟨θ, hθ, hθ', rfl, -, hall⟩ := h.exists_param hu ht heq
  refine ⟨deriv θ u, hθ' u, ?_⟩
  have hdom := m.domain_tangleAt s σ
  have hcurve : (m.tangleAt s).curve σ = fun x => (m.band σ (s, x)).proj :=
    funext (m.curve_tangleAt s σ)
  have huS : u ∈ (m.tangleAt s).domain σ := hdom.symm ▸ hu
  have := smul_mfderivWithin_param (f := fun x => (m.movedBand φ T e (s, x)).proj)
    (h.smooth.mdifferentiable
        (by simp)) (hθ.differentiable (by simp) u).hasDerivAt huS
              ((m.tangleAt s).uniqueMDiffOn_domain σ u huS)
    (D := T.1.domain e) (fun x hx => (hall x (hdom ▸ hx)).1)
    (h.mdifferentiableWithinAt_movedCurve m ht s)
    ((((m.tangleAt s).contMDiffOn_curve σ) u huS).mdifferentiableWithinAt (by simp))
    fun x hx => by
      rw [m.curve_tangleAt, h.movedBand_eq m (hdom ▸ hx)
        (congrArg Bundle.TotalSpace.proj (hall x (hdom ▸ hx)).2).symm]
      rfl
  simp only [EmbeddedRibbonGraph.velocity]
  rw [hcurve] at this ⊢
  exact this

/-- The moved velocity and framing are independent. -/
lemma independent_movedBand [T2Space M] {e : T.1.Strand} {t : ℝ} (ht : t ∈ T.1.domain e)
    (s : ℝ) :
    LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ) I (fun u => (m.movedBand φ T e (s, u)).proj)
      (T.1.domain e) t (1 : ℝ) : E), ((m.movedBand φ T e (s, t)).2 : E)] := by
  by_cases hn : T.1.curve e t ∈ φ '' modelBox
  · obtain ⟨σ, u, hu, heq⟩ := h.covered e t ht hn
    obtain ⟨d, hd, hv⟩ := h.exists_velocity_movedBand m hu ht heq s
    rw [h.movedBand_eq m hu heq]
    set X : E := mfderivWithin 𝓘(ℝ) I (fun u => (m.movedBand φ T e (s, u)).proj)
      (T.1.domain e) t (1 : ℝ)
    let L : Space →L[ℝ] E := mfderiv (𝓡 3) I φ (m.band σ (s, u)).proj
    set V : Space := (m.tangleAt s).velocity σ u
    set W : Space := (m.band σ (s, u)).2
    have hVW : LinearIndependent ℝ ![V, W] := by
      have := (m.tangleAt s).linearIndependent_band σ ((m.domain_tangleAt s σ).symm ▸ hu)
      rw [m.band_tangleAt] at this
      exact this
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have hv' : d • X = L V := hv
    have hab' : a • X + b • L W = 0 := hab
    have hX : X = d⁻¹ • L V := by
      rw [← hv', smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
    have h0 : L ((a * d⁻¹) • V + b • W) = 0 := by
      rw [map_add, map_smul, map_smul, ← smul_smul, ← hX, hab']
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 hVW _ _
      (h.immersive _ (h0.trans (map_zero L).symm))
    exact ⟨(mul_eq_zero.1 ha).resolve_right (inv_ne_zero hd.ne'), hb⟩
  · have hev : (fun u => (m.movedBand φ T e (s, u)).proj) =ᶠ[𝓝[T.1.domain e] t] T.1.curve e := by
      filter_upwards [h.eventually_movedBand_eq_self m ht hn] with x hx
      exact congrArg Bundle.TotalSpace.proj (hx s)
    have hd := DFunLike.congr_fun (hev.mfderivWithin_eq (I := 𝓘(ℝ)) (I' := I)
      (congrArg Bundle.TotalSpace.proj (h.movedBand_eq_self m ht hn s))) (1 : ℝ)
    have := T.1.linearIndependent_band e ht
    rw [← h.movedBand_eq_self m ht hn s] at this
    exact hd.symm ▸ this

end IsCutOut

end Canon.Skein.RibbonTangle

end
