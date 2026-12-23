/-
Tests for vertically framed tangles and their bridge position.
-/
import Canon.Lemmas.Manifold.BoundaryLine
import Canon.Lemmas.Skein.ArcCrossing
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Lemmas.Skein.HalfPlaneDiagramLoops
import Canon.Published2.SurfaceTangle.BridgePosition
import Canon.Published2.SurfaceTangle.VerticalFraming
import Canon.Published2.ThinPosition

/-!
# Tests for vertically framed tangles and their bridge position

The framing of a vertically framed tangle points upwards on the strands with ends.  Tangle diagrams
and curves with the vertical framing give vertically framed tangles, and stacks of such tangles are
vertically framed; a flat loop is not.

A tangle in bridge position has finitely many maxima and minima, and a knot in general position for
the height of its projection is in bridge position.  The arc across the strip and the U-turn are in
bridge position.  Two U-turns on top of each other are not, as their maxima have the same level; a
tangle over a critical point of the sweep is not; and neither is an arc along which the level has a
degenerate critical point.
-/

namespace Published2.SurfaceTangle.BridgePositionSanity

open scoped Manifold ContDiff Topology

open Set Skein

variable {L : Type*}

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n m : ℕ}

/-! ### The vertical framing -/

/-- Curves with the vertical framing form a vertically framed tangle. -/
theorem isVerticallyFramed_ofCurves {k : Fin n → ℝ → S × ℝ} {l : Fin m → ℝ → S × ℝ} {r : ℝ}
    (h : IsPresentation I (verticalFraming k r) (verticalFraming l r)) (σ : Fin m → Bool → L) :
    IsVerticallyFramed (ofCurves h σ) :=
  ⟨n, m, _, _, σ, h, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- The tangle of a tangle diagram is vertically framed. -/
theorem isVerticallyFramed_of_isInDiagramPosition {T : SurfaceTangle I S L}
    (h : T.IsInDiagramPosition) : IsVerticallyFramed T := by
  obtain ⟨n, m, c, a, σ, h, e⟩ := h
  exact ⟨n, m, c, a, σ, h.1, e, h.2.1, fun j t ht s hs => h.2.2.1 j (t, s) ⟨ht, hs⟩⟩

/-- The stack of two vertically framed tangles is vertically framed. -/
theorem isVerticallyFramed_stack {T₁ T₂ : SurfaceTangle I S L} (h₁ : IsVerticallyFramed T₁)
    (h₂ : IsVerticallyFramed T₂) : IsVerticallyFramed (StatedTangle.stack T₁ T₂) := by
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, t₁, e₁, v₁⟩ := h₁
  obtain ⟨n₂, m₂, c₂, a₂, σ₂, t₂, e₂, v₂⟩ := h₂
  refine ⟨n₁ + n₂, m₁ + m₂, _, _, Fin.append σ₁ σ₂,
    TangleStack.isTangleParam_layers t₁ t₂ Height.contDiff_up Height.deriv_up_pos
      Height.contDiff_down Height.deriv_down_pos fun p _ q _ => Height.up_ne_down p.2 q.2,
    Prod.ext ?_ ?_, ?_, ?_⟩
  · simp only [StatedTangle.stack, e₁, e₂]
    rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp,
      TangleStack.bandSystemSet_comp]
  · simp only [StatedTangle.stack, e₁, e₂]
    funext l
    rw [TangleStack.bandEnds_append, TangleStack.bandEnds_comp, TangleStack.bandEnds_comp]
  · intro i t s hs
    refine i.addCases (fun i => ?_) fun i => ?_
    · simpa using v₁.1 i t s hs
    · simpa using v₂.1 i t s hs
  · intro j t ht s hs
    refine j.addCases (fun j => ?_) fun j => ?_
    · simpa using v₁.2 j t ht s hs
    · simpa using v₂.2 j t ht s hs

/-- On a vertical band with ends the framing points upwards everywhere, since it does so at the
ends. -/
theorem strictMonoOn_height {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsPresentation I c a) (hv : IsVertical c a) (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun s => (a j (t, s)).2) (Icc (-1) 1) := by
  have hc : ContinuousOn (fun p => (a j p).2) bandRect :=
    continuous_snd.comp_continuousOn (h.1.2.1 j).continuousOn
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (fun s => (a j (t, s)).2) (Icc (-1) 1) :=
    fun t ht => hc.comp (by fun_prop) fun s hs => ⟨ht, hs⟩
  have hi : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun s => (a j (t, s)).2) (Icc (-1) 1) := by
    intro t ht s hs s' hs' e
    have := h.1.2.2.2.1 j j (t, s) ⟨ht, hs⟩ (t, s') ⟨ht, hs'⟩
      (Prod.ext ((hv.2 j t ht s hs).trans (hv.2 j t ht s' hs').symm) e)
    exact congrArg Prod.snd this.2
  have m1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have m1' : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  refine ((hs t ht).strictMonoOn_of_injOn_Icc' (by norm_num) (hi t ht)).resolve_right
    fun hanti => ?_
  have hD : ContinuousOn (fun t => (a j (t, 1)).2 - (a j (t, -1)).2) (Icc 0 1) :=
    (hc.comp (by fun_prop) fun t ht => ⟨ht, m1⟩).sub (hc.comp (by fun_prop) fun t ht => ⟨ht, m1'⟩)
  have h0 : 0 < (a j (0, 1)).2 - (a j (0, -1)).2 :=
    sub_pos.2 (h.2.2.1 j 0 (by simp) m1' m1 (by norm_num))
  have ht' : (a j (t, 1)).2 - (a j (t, -1)).2 < 0 := sub_neg.2 (hanti m1' m1 (by norm_num))
  obtain ⟨u, hu, e⟩ := isPreconnected_Icc.intermediate_value₂ (left_mem_Icc.2 zero_le_one) ht
    continuousOn_const hD h0.le ht'.le
  have hu' := hi u hu m1 m1' (sub_eq_zero.1 e.symm)
  norm_num at hu'

/-- A vertically framed tangle has at least two points over each point of its projection. -/
theorem exists_ne {T : SurfaceTangle I S L} (hT : IsVerticallyFramed T) {p : S × ℝ}
    (hp : p ∈ T.1.1) : ∃ q ∈ T.1.1, ∃ q' ∈ T.1.1, q.1 = p.1 ∧ q'.1 = p.1 ∧ q ≠ q' := by
  obtain ⟨n, m, c, a, σ, h, e, hv⟩ := hT
  have m1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have m1' : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  rw [e] at hp ⊢
  rcases hp with ⟨i, t, s, hs, rfl⟩ | hp
  · have hs := abs_le.1 hs
    refine ⟨c i (t, 1), .inl ⟨i, t, 1, by norm_num, rfl⟩, c i (t, -1),
      .inl ⟨i, t, -1, by norm_num, rfl⟩, ?_, ?_, fun e => ?_⟩
    · rw [hv.1 i t 1 m1, hv.1 i t s hs]
    · rw [hv.1 i t _ m1', hv.1 i t s hs]
    · have := (h.1.1.2.2.2.1 i i t 1 t (-1) (by norm_num) (by norm_num) e).2.1
      norm_num at this
  · obtain ⟨j, ⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ := mem_iUnion.1 hp
    refine ⟨a j (t, 1), .inr (mem_iUnion.2 ⟨j, (t, 1), ⟨ht, m1⟩, rfl⟩), a j (t, -1),
      .inr (mem_iUnion.2 ⟨j, (t, -1), ⟨ht, m1'⟩, rfl⟩), ?_, ?_, fun e => ?_⟩
    · exact (hv.2 j t ht 1 m1).trans (hv.2 j t ht s hs).symm
    · exact (hv.2 j t ht _ m1').trans (hv.2 j t ht s hs).symm
    · have := congrArg Prod.snd (h.1.2.2.2.1 j j (t, 1) ⟨ht, m1⟩ (t, -1) ⟨ht, m1'⟩ e).2
      norm_num at this

end General

/-- The flat loop of the half-plane, framed in its horizontal plane, is not vertically framed. -/
theorem not_isVerticallyFramed_flatLoop :
    ¬ IsVerticallyFramed (I := 𝓡∂ 2) (flatLoop Unit) := by
  have key : ∀ p ∈ (flatLoop Unit).1.1, p.2 = 0 := by
    rw [flatLoop_bands]
    rintro _ ⟨q, hq, rfl⟩
    exact hq.1
  intro h
  obtain ⟨p, hp⟩ : (flatLoop Unit).1.1.Nonempty := ⟨_, 0, 0, 0, by norm_num, rfl⟩
  obtain ⟨q, hq, q', hq', e, e', hne⟩ := exists_ne h hp
  exact hne (Prod.ext (e.trans e'.symm) ((key q hq).trans (key q' hq').symm))

/-! ### Strands -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n m : ℕ}

/-- The segment across the band with the index `κ` at the time `t`. -/
def segment {S : Type*} {n m : ℕ} (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (p : (Fin n ⊕ Fin m) × ℝ) (s : ℝ) : S × ℝ :=
  Sum.elim (fun i => c i (p.2, s)) (fun j => a j (p.2, s)) p.1

/-- Each point of a tangle lies on a segment across one of its bands. -/
theorem exists_segment {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsPresentation I c a) {q : S × ℝ} (hq : q ∈ bandSystemSet c a) :
    ∃ p : (Fin n ⊕ Fin m) × ℝ, p.2 ∈ coreDomain n m p.1 ∧
      ∃ s ∈ Icc (-1 : ℝ) 1, segment c a p s = q := by
  rcases hq with ⟨i, t, s, hs, rfl⟩ | hq
  · refine ⟨(.inl i, Int.fract t), ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, s, abs_le.1 hs, ?_⟩
    have hp : Function.Periodic (fun t => c i (t, s)) 1 := fun t => h.1.1.2.1 i t s
    have := hp.sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one] at this
  · obtain ⟨j, ⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ := mem_iUnion.1 hq
    exact ⟨(.inr j, t), ht, s, hs, rfl⟩

/-- The parameters of a strand lie between `0` and `1`. -/
theorem coreDomain_subset {κ : Fin n ⊕ Fin m} : coreDomain n m κ ⊆ Icc 0 1 := by
  rcases κ with i | j
  · exact Ico_subset_Icc_self
  · exact Subset.rfl

omit [TopologicalSpace S] in
/-- The segments lie on the bands. -/
theorem segment_mem {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    {p : (Fin n ⊕ Fin m) × ℝ} (hp : p.2 ∈ coreDomain n m p.1) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    segment c a p s ∈ bandSystemSet c a := by
  rcases p with ⟨i | j, t⟩
  · exact .inl ⟨i, t, s, abs_le.2 hs, rfl⟩
  · exact .inr (mem_iUnion.2 ⟨j, (t, s), ⟨hp, hs⟩, rfl⟩)

omit [TopologicalSpace S] in
/-- The segments across vertical bands stand on the projection of the strand. -/
theorem segment_fst {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (hv : IsVertical c a)
    {p : (Fin n ⊕ Fin m) × ℝ} (hp : p.2 ∈ coreDomain n m p.1) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    (segment c a p s).1 = strandShadow c a p.1 p.2 := by
  rcases p with ⟨i | j, t⟩
  · exact hv.1 i t s hs
  · exact hv.2 j t hp s hs

/-- The segments are continuous curves. -/
theorem continuousOn_segment {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsPresentation I c a) {p : (Fin n ⊕ Fin m) × ℝ} (hp : p.2 ∈ coreDomain n m p.1) :
    ContinuousOn (segment c a p) (Icc (-1) 1) := by
  rcases p with ⟨i | j, t⟩
  · exact ((h.1.1.1 i).continuous.comp (by fun_prop)).continuousOn
  · exact (h.1.2.1 j).continuousOn.comp (by fun_prop) fun s hs => ⟨hp, hs⟩

/-- The level is smooth along a closed strand. -/
theorem contDiff_level_inl {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsPresentation I c a) (f : C^∞⟮I, S; 𝓘(ℝ, ℝ), ℝ⟯) (i : Fin n) :
    ContDiff ℝ ∞ (level f c a (.inl i)) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (t, (0 : ℝ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  exact (f.contMDiff.comp (contMDiff_fst.comp ((h.1.1.1 i).comp h1))).contDiff

/-- The level is smooth along a strand with ends. -/
theorem contDiffOn_level_inr {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsPresentation I c a) (f : C^∞⟮I, S; 𝓘(ℝ, ℝ), ℝ⟯) (j : Fin m) :
    ContDiffOn ℝ ∞ (level f c a (.inr j)) (Icc 0 1) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (t, (0 : ℝ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  exact (f.contMDiff.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn
    ((h.1.2.1 j).comp h1.contMDiffOn fun t ht => ⟨ht, by simp⟩))).contDiffOn

/-! ### Bridge position -/

/-- A tangle in bridge position is vertically framed. -/
theorem isVerticallyFramed_of_isInBridgePosition {f : C^∞⟮I, S; 𝓘(ℝ, ℝ), ℝ⟯}
    {T : SurfaceTangle I S L} (h : IsInBridgePosition f T) : IsVerticallyFramed T := by
  obtain ⟨n, m, c, a, σ, h, e, hv, -⟩ := h
  exact ⟨n, m, c, a, σ, h, e, hv⟩

/-- A differentiable function on `[0, 1]` whose zeros are simple has finitely many zeros. -/
theorem finite_zeros {D : ℝ → ℝ} (hD : DifferentiableOn ℝ D (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, D t = 0 → derivWithin D (Icc 0 1) t ≠ 0) :
    {t ∈ Icc (0 : ℝ) 1 | D t = 0}.Finite := by
  have hc : IsClosed {t ∈ Icc (0 : ℝ) 1 | D t = 0} :=
    hD.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  refine (isCompact_Icc.of_isClosed_subset hc (sep_subset _ _)).finite
    (isDiscrete_iff_nhdsNE.2 fun t ht => ?_)
  have h1 := (hD t ht.1).hasDerivWithinAt.eventually_ne (c := 0) (h t ht.1 ht.2)
  rw [Filter.inf_principal_eq_bot]
  rw [eventually_nhdsWithin_iff] at h1
  refine mem_nhdsWithin_iff_eventually.2 (h1.mono fun s hs hst hs' => hs ⟨hs'.1, hst⟩ hs'.2)

/-- The derivative of a function of period one has period one. -/
theorem deriv_level_one {g : ℝ → ℝ} (hg : ∀ t, g (t + 1) = g t) (t : ℝ) :
    deriv g (t + 1) = deriv g t := by
  rw [← deriv_comp_add_const g 1 t]
  exact congrArg (deriv · t) (funext hg)

/-- **Finitely many extrema.** -/
theorem finite_turningPoints {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsPresentation I c a) {f : C^∞⟮I, S; 𝓘(ℝ, ℝ), ℝ⟯}
    (hf : ∀ p ∈ turningPoints f c a,
      derivWithin (derivWithin (level f c a p.1) (Icc 0 1)) (Icc 0 1) p.2 ≠ 0) :
    (turningPoints f c a).Finite := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have key : ∀ κ, {t ∈ Icc (0 : ℝ) 1 | derivWithin (level f c a κ) (Icc 0 1) t = 0}.Finite := by
    rintro (i | j)
    · have hg := contDiff_level_inl h f i
      have e1 : ∀ t ∈ Icc (0 : ℝ) 1,
          derivWithin (level f c a (.inl i)) (Icc 0 1) t = deriv (level f c a (.inl i)) t :=
        fun t ht => (hg.differentiable (by simp) t).derivWithin (hu t ht)
      have hg' : ContDiff ℝ ∞ (deriv (level f c a (.inl i))) := by
        exact (contDiff_infty_iff_deriv.1 hg).2
      have e2 : ∀ t ∈ Icc (0 : ℝ) 1,
          derivWithin (derivWithin (level f c a (.inl i)) (Icc 0 1)) (Icc 0 1) t =
            deriv (deriv (level f c a (.inl i))) t :=
        fun t ht => (derivWithin_congr e1 (e1 t ht)).trans
          ((hg'.differentiable (by simp) t).derivWithin (hu t ht))
      have hp : ∀ t, level f c a (.inl i) (t + 1) = level f c a (.inl i) t :=
        fun t => congrArg (fun x : S × ℝ => f x.1) (h.1.1.2.1 i t 0)
      refine finite_zeros (((hg'.differentiable (by simp)).differentiableOn).congr e1)
        fun t ht h0 => ?_
      rw [e2 t ht]
      rw [e1 t ht] at h0
      rcases ht.2.lt_or_eq with h1 | rfl
      · have := hf (.inl i, t) ⟨⟨ht.1, h1⟩, (e1 t ht).trans h0⟩
        rwa [e2 t ht] at this
      · have e3 := deriv_level_one hp 0
        have e4 := deriv_level_one (deriv_level_one hp) 0
        rw [zero_add] at e3 e4
        have := hf (.inl i, 0) ⟨⟨le_rfl, zero_lt_one⟩,
          (e1 0 (by simp)).trans (e3.symm.trans h0)⟩
        rwa [e2 0 (by simp), ← e4] at this
    · have hg := contDiffOn_level_inr h f j
      exact finite_zeros ((hg.derivWithin hu (m := 1) (by norm_cast)).differentiableOn (by simp))
        fun t ht h0 => hf (.inr j, t) ⟨ht, h0⟩
  refine (finite_iUnion fun κ => (key κ).image (Prod.mk κ)).subset fun p hp => ?_
  refine mem_iUnion.2 ⟨p.1, p.2, ⟨?_, hp.2⟩, rfl⟩
  rcases p with ⟨i | j, t⟩
  · exact Ico_subset_Icc_self hp.1
  · exact hp.1

/-- The level is stationary where it is largest, away from the ends of the tangle. -/
theorem mem_turningPoints {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsPresentation I c a) {f : C^∞⟮I, S; 𝓘(ℝ, ℝ), ℝ⟯} {p : (Fin n ⊕ Fin m) × ℝ}
    (hp : p.2 ∈ coreDomain n m p.1) (hb : strandShadow c a p.1 p.2 ∉ I.boundary S)
    (hmax : ∀ q ∈ bandSystemSet c a, f q.1 ≤ f (strandShadow c a p.1 p.2)) :
    p ∈ turningPoints f c a := by
  refine ⟨hp, ?_⟩
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  rcases p with ⟨i | j, t⟩
  · rw [((contDiff_level_inl h f i).differentiable (by simp) t).derivWithin
      (hu t (Ico_subset_Icc_self hp))]
    exact IsLocalMax.deriv_eq_zero (.of_forall fun t' => hmax _ (.inl ⟨i, t', 0, by simp, rfl⟩))
  · have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
    have hb' : a j (t, 0) ∉ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := fun h' => hb <| by
      rw [ModelWithCorners.boundary_of_boundaryless_right] at h'
      exact h'.1
    rw [h.1.2.2.2.2.1 j (t, 0) ⟨hp, h0⟩, not_or] at hb'
    have ht : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
      Icc_mem_nhds (lt_of_le_of_ne hp.1 (Ne.symm hb'.1)) (lt_of_le_of_ne hp.2 hb'.2)
    rw [derivWithin_of_mem_nhds ht]
    refine IsLocalMax.deriv_eq_zero (Filter.mem_of_superset ht fun t' ht' => ?_)
    exact hmax _ (.inr (mem_iUnion.2 ⟨j, (t', 0), ⟨ht', h0⟩, rfl⟩))

/-- **Distinct levels.**  If a vertically framed tangle passes over itself at the highest level that
it reaches, then it has two maxima at the same level and is not in bridge position. -/
theorem not_isInBridgePosition_of_mem_doublePoints {f : C^∞⟮I, S; 𝓘(ℝ, ℝ), ℝ⟯}
    {T : SurfaceTangle I S L} {x : S} (hx : x ∈ T.doublePoints) (hb : x ∉ I.boundary S)
    (hmax : ∀ q ∈ T.1.1, f q.1 ≤ f x) : ¬ IsInBridgePosition f T := by
  rintro ⟨n, m, c, a, σ, h, e, hv, -, hinj⟩
  obtain ⟨u, v, w, huv, hvw, hu, hv', hw⟩ := hx
  have e1 : T.1.1 = bandSystemSet c a := congrArg Prod.fst e
  rw [e1] at hu hv' hw hmax
  obtain ⟨p, hp, s, hs, ep⟩ := exists_segment h hu
  obtain ⟨p', hp', s', hs', ep'⟩ := exists_segment h hw
  have ex : strandShadow c a p.1 p.2 = x := by rw [← segment_fst hv hp hs, ep]
  have ex' : strandShadow c a p'.1 p'.2 = x := by rw [← segment_fst hv hp' hs', ep']
  obtain rfl : p = p' := hinj (mem_turningPoints h hp (ex ▸ hb) (ex ▸ hmax))
    (mem_turningPoints h hp' (ex' ▸ hb) (ex' ▸ hmax)) (congrArg f (ex.trans ex'.symm))
  obtain ⟨r, hr, er⟩ := isPreconnected_Icc.intermediate_value hs hs'
    (continuous_snd.comp_continuousOn (continuousOn_segment h hp))
    (⟨by simpa [ep] using huv.le, by simpa [ep'] using hvw.le⟩ :
      v ∈ Icc (segment c a p s).2 (segment c a p s').2)
  have e2 : segment c a p r = (x, v) := Prod.ext ((segment_fst hv hp hr).trans ex) er
  exact hv' (e2 ▸ segment_mem hp hr)

/-- **Critical points of the sweep.**  A tangle that passes over a critical point of the sweep is
not in bridge position. -/
theorem not_isInBridgePosition_of_mfderiv_eq_zero {f : C^∞⟮I, S; 𝓘(ℝ, ℝ), ℝ⟯}
    {T : SurfaceTangle I S L} {q : S × ℝ} (hq : q ∈ T.1.1) (hf : mfderiv I 𝓘(ℝ, ℝ) f q.1 = 0) :
    ¬ IsInBridgePosition f T := by
  rintro ⟨n, m, c, a, σ, h, e, hv, hnd, -⟩
  rw [congrArg Prod.fst e] at hq
  obtain ⟨p, hp, s, hs, rfl⟩ := exists_segment h hq
  rw [segment_fst hv hp hs] at hf
  refine (hnd p ⟨hp, ?_⟩).2.2 hf
  have ht : p.2 ∈ Icc (0 : ℝ) 1 := coreDomain_subset hp
  have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (strandShadow c a p.1) (Icc 0 1) p.2 := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (t, (0 : ℝ)) :=
      (contDiff_id.prodMk contDiff_const).contMDiff
    rcases p with ⟨i | j, t⟩
    · exact ((contMDiff_fst.comp ((h.1.1.1 i).comp h1)).mdifferentiable (by simp) t)
        |>.mdifferentiableWithinAt
    · exact (contMDiff_fst.comp_contMDiffOn ((h.1.2.1 j).comp h1.contMDiffOn
        fun t ht => ⟨ht, by simp⟩)).mdifferentiableOn (by simp) t ht
  have h2 := mfderiv_comp_mfderivWithin p.2 (f.contMDiff.mdifferentiable (by simp) _) h1
    ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn p.2 ht)
  rw [hf, mfderivWithin_eq_fderivWithin] at h2
  exact congrArg (fun l : ℝ →L[ℝ] ℝ => l 1) h2

/-- **General position.**  A knot in the thickened surface that is in general position with respect
to the height `f` of its projection, as in `Published2.ThinPosition.IsGeneric`, is in bridge
position for `f` when it gets the vertical framing. -/
theorem isInBridgePosition_of_isGeneric {K : Knot.Link (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) 1}
    {f : C^∞⟮I, S; 𝓘(ℝ, ℝ), ℝ⟯}
    (hK : ThinPosition.IsGeneric K (f.comp ⟨Prod.fst, contMDiff_fst⟩)) {r : ℝ}
    (h : IsPresentation I (verticalFraming (fun (i : Fin 1) t => K i (2 * Real.pi * t)) r)
      (verticalFraming (fun j : Fin 0 => j.elim0) r)) (σ : Fin 0 → Bool → L) :
    IsInBridgePosition f (ofCurves h σ) := by
  set c := verticalFraming (fun (i : Fin 1) t => K i (2 * Real.pi * t)) r
  set a : Fin 0 → ℝ × ℝ → S × ℝ := verticalFraming (fun j : Fin 0 => j.elim0) r
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  set g : ℝ → ℝ := fun s => f (K 0 s).1
  have hg : ContDiff ℝ ∞ g :=
    (f.contMDiff.comp (contMDiff_fst.comp (K.contMDiff 0))).contDiff
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have e0 : level f c a (.inl 0) = fun t => g (2 * Real.pi * t) := rfl
  have e1 : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (level f c a (.inl 0)) (Icc 0 1) t =
      2 * Real.pi * deriv g (2 * Real.pi * t) := fun t ht => by
    have := ((hg.differentiable (by simp) (2 * Real.pi * t)).hasDerivAt.scomp t
      ((hasDerivAt_id' t).const_mul (2 * Real.pi))).hasDerivWithinAt (s := Icc 0 1)
    exact (this.derivWithin (hu t ht)).trans (by simp)
  have e2 : ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (derivWithin (level f c a (.inl 0)) (Icc 0 1)) (Icc 0 1) t =
      2 * Real.pi * (2 * Real.pi * deriv (deriv g) (2 * Real.pi * t)) := fun t ht => by
    rw [derivWithin_congr e1 (e1 t ht)]
    have := (((hg'.differentiable (by simp) (2 * Real.pi * t)).hasDerivAt.scomp t
      ((hasDerivAt_id' t).const_mul (2 * Real.pi))).const_mul (2 * Real.pi)).hasDerivWithinAt
      (s := Icc 0 1)
    exact (this.derivWithin (hu t ht)).trans (by simp)
  have hc : ∀ p ∈ turningPoints f c a, ∃ t ∈ Ico (0 : ℝ) 1, p = (.inl 0, t) ∧
      deriv g (2 * Real.pi * t) = 0 := by
    rintro ⟨i | j, t⟩ ⟨ht, hp⟩
    · obtain rfl := Subsingleton.elim i 0
      exact ⟨t, ht, rfl, by simpa [e1 t (Ico_subset_Icc_self ht), hpi] using hp⟩
    · exact j.elim0
  refine ⟨1, 0, c, a, σ, h, rfl, ⟨fun _ _ _ _ => rfl, fun j => j.elim0⟩, fun p hp => ?_, ?_⟩
  · obtain ⟨t, ht, rfl, h0⟩ := hc p hp
    refine ⟨?_, fun hb => ?_, fun h1 => ?_⟩
    · rw [e2 t (Ico_subset_Icc_self ht)]
      exact mul_ne_zero hpi (mul_ne_zero hpi (hK.nondegenerate _ h0))
    · have h2 : c 0 (t, 0) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
        rw [ModelWithCorners.boundary_of_boundaryless_right]
        exact ⟨hb, trivial⟩
      exact ((I.prod 𝓘(ℝ, ℝ)).disjoint_interior_boundary (M := S × ℝ)).le_bot
        ⟨h.1.1.2.2.2.2 0 t 0 (by simp), h2⟩
    · have h2 : MDifferentiableAt I 𝓘(ℝ, ℝ) f (K 0 (2 * Real.pi * t)).1 :=
        f.contMDiff.mdifferentiable (by simp) _
      refine hK.not_isCriticalPoint (2 * Real.pi * t) ⟨h2.comp _ mdifferentiableAt_fst, ?_⟩
      refine (mfderiv_comp _ h2 mdifferentiableAt_fst).trans ?_
      rw [show mfderiv I 𝓘(ℝ, ℝ) f (K 0 (2 * Real.pi * t)).1 = 0 from h1]
      exact ContinuousLinearMap.zero_comp _
  · intro p hp p' hp' e
    obtain ⟨t, ht, rfl, h0⟩ := hc p hp
    obtain ⟨t', ht', rfl, h0'⟩ := hc p' hp'
    obtain ⟨-, k, hk⟩ := K.injective' 0 0 _ _ (hK.injOn ⟨_, rfl, h0⟩ ⟨_, rfl, h0'⟩ e)
    have hk : t - t' = k := mul_right_cancel₀ hpi (by linarith)
    have h1 : k < 1 := by exact_mod_cast (by linarith [ht.2, ht'.1] : (k : ℝ) < 1)
    have h2 : -1 < k := by exact_mod_cast (by linarith [ht.1, ht'.2] : (-1 : ℝ) < k)
    obtain rfl : k = 0 := by lia
    rw [sub_eq_zero.1 (hk.trans Int.cast_zero)]

end General

/-! ### Examples -/

/-- The first coordinate, as a sweep of the half-plane from its edge. -/
def depth : C^∞⟮𝓡∂ 2, EuclideanHalfSpace 2; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x => x.val 0, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contMDiff.comp
    (𝓡∂ 2).contMDiff⟩

/-- The first coordinate, as a sweep of the strip from one edge to the other. -/
def across : C^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), Icc (0 : ℝ) 1 × ℝ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x => (x.1 : ℝ), contMDiff_subtypeVal_Icc.comp contMDiff_fst⟩

/-- The arc across the strip is in bridge position, without maximum or minimum. -/
theorem isInBridgePosition_stripTangle {h₀ h₁ r : ℝ} (hr : 0 < r) (ε₀ ε₁ : L) :
    IsInBridgePosition across (stripTangle h₀ h₁ r hr ε₀ ε₁) := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have he : turningPoints across (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand stripPath (fun t => h₀ + (h₁ - h₀) * t) r) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro ⟨i | j, t⟩ ⟨ht, h⟩
    · exact i.elim0
    · have := (hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).congr (f₁ := level across
        (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand stripPath
          (fun t => h₀ + (h₁ - h₀) * t) r) (.inr j)) (fun s hs => stripPath_fst_coe hs)
          (stripPath_fst_coe ht)
      rw [this.derivWithin (hu t ht)] at h
      exact one_ne_zero h
  refine ⟨0, 1, _, _, _, isTangleParam_stripPath hr _, rfl,
    ⟨fun i => i.elim0, fun _ _ _ _ _ => rfl⟩, ?_, ?_⟩
  · rw [he]
    exact fun p hp => hp.elim
  · rw [he]
    exact injOn_empty _

/-- A sweep of the strip without critical points, whose level lines are tangent to the arc across
the strip at its middle. -/
noncomputable def bentAcross : C^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), Icc (0 : ℝ) 1 × ℝ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x => (x.1 - 1 / 2) ^ 3 + x.2,
    (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 - 1 / 2) ^ 3 + p.2).comp_contMDiff
      ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space contMDiff_snd)⟩

/-- **Degenerate points.**  The arc across the strip is not in bridge position for the bent sweep:
the level is stationary in its middle, but has no maximum or minimum there. -/
theorem not_isInBridgePosition_bent
    {f : C^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), Icc (0 : ℝ) 1 × ℝ; 𝓘(ℝ, ℝ), ℝ⟯}
    (hf : ∀ x, f x = (x.1 - 1 / 2) ^ 3 + x.2) {h₀ h₁ r : ℝ} (hr : 0 < r) (ε₀ ε₁ : L) :
    ¬ IsInBridgePosition f (stripTangle h₀ h₁ r hr ε₀ ε₁) := by
  obtain rfl : f = bentAcross := DFunLike.ext _ _ hf
  rintro ⟨n, m, c, a, σ, h, e, hv, hnd, -⟩
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hq : (((⟨1 / 2, by norm_num⟩, 0), h₀ + (h₁ - h₀) * (1 / 2)) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
      (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1 :=
    (mem_stripTangle_bands hr ε₀ ε₁ _).2 ⟨rfl, by simpa using hr.le⟩
  have e' : (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1 = bandSystemSet c a := congrArg Prod.fst e
  have hT : ∀ q ∈ bandSystemSet c a, q.1.2 = 0 := fun q hq =>
    ((mem_stripTangle_bands hr ε₀ ε₁ q).1 (e' ▸ hq)).1
  rw [e'] at hq
  obtain ⟨⟨κ, t₀⟩, hp, s, hs, ep⟩ := exists_segment h hq
  have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := coreDomain_subset hp
  set g : ℝ → ℝ := level across c a κ
  have hg : ContDiffOn ℝ ∞ g (Icc 0 1) := by
    rcases κ with i | j
    · exact (contDiff_level_inl h across i).contDiffOn
    · exact contDiffOn_level_inr h across j
  have hg0 : g t₀ = 1 / 2 := by
    have := segment_fst hv hp hs
    rw [ep] at this
    exact (congrArg (fun x : Icc (0 : ℝ) 1 × ℝ => (x.1 : ℝ)) this).symm
  have hg1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (derivWithin g (Icc 0 1) t) (Icc 0 1) t :=
    fun t ht => (hg.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hg2 := ((hg.derivWithin hu (m := 1) (by norm_cast)).differentiableOn (by simp) t₀
    ht₀).hasDerivWithinAt
  have e0 : EqOn (level bentAcross c a κ) (fun t => (g t - 1 / 2) ^ 3) (Icc 0 1) := fun t ht => by
    have : (strandShadow c a κ t).2 = 0 := by
      rcases κ with i | j
      · exact hT _ (.inl ⟨i, t, 0, by simp, rfl⟩)
      · exact hT _ (.inr (mem_iUnion.2 ⟨j, (t, 0), ⟨ht, by simp⟩, rfl⟩))
    change _ + (strandShadow c a κ t).2 = _
    rw [this, add_zero]
    rfl
  have e1 : EqOn (derivWithin (level bentAcross c a κ) (Icc 0 1))
      (fun t => 3 * (g t - 1 / 2) ^ 2 * derivWithin g (Icc 0 1) t) (Icc 0 1) := fun t ht => by
    rw [derivWithin_congr e0 (e0 ht)]
    exact ((((hg1 t ht).sub_const (1 / 2)).pow 3).derivWithin (hu t ht)).trans (by norm_num)
  refine (hnd (κ, t₀) ⟨hp, (e1 ht₀).trans (by simp [hg0])⟩).1 ?_
  rw [derivWithin_congr e1 (e1 ht₀)]
  refine ((((((hg1 t₀ ht₀).sub_const (1 / 2)).pow 2).const_mul 3).mul hg2).derivWithin
    (hu t₀ ht₀)).trans ?_
  simp [hg0]

/-- The U-turn is in bridge position, with one maximum, in its middle. -/
theorem isInBridgePosition_uTurnTangle {h₀ h₁ : ℝ} (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : L) :
    IsInBridgePosition depth (uTurnTangle h₀ h₁ hh ε₀ ε₁) := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  set c : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ := fun i => i.elim0
  set a : Fin 1 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ := fun _ =>
    verticalBand (arch id) (fun t => h₀ + (h₁ - h₀) * t) (1 / 2)
  have e0 : EqOn (level depth c a (.inr 0)) (fun t => t * (1 - t)) (Icc 0 1) :=
    fun t ht => (ArcCrossing.arch_id_val ht).1
  have e1 : EqOn (derivWithin (level depth c a (.inr 0)) (Icc 0 1)) (fun t => 1 - 2 * t)
      (Icc 0 1) := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * t) t := by
      refine ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)).congr_deriv ?_
      ring
    rw [derivWithin_congr e0 (e0 ht), h1.hasDerivWithinAt.derivWithin (hu t ht)]
  have e2 : ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (derivWithin (level depth c a (.inr 0)) (Icc 0 1)) (Icc 0 1) t = -2 := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1
    rw [derivWithin_congr e1 (e1 ht), h1.hasDerivWithinAt.derivWithin (hu t ht)]
  have he : turningPoints depth c a ⊆ {(.inr 0, 1 / 2)} := by
    rintro ⟨i | j, t⟩ ⟨ht, h⟩
    · exact i.elim0
    · obtain rfl := Subsingleton.elim j 0
      rw [e1 ht] at h
      rw [mem_singleton_iff, Prod.mk.injEq]
      exact ⟨rfl, by linarith⟩
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine ⟨0, 1, c, a, _, isTangleParam_uTurn hh, rfl, ⟨fun i => i.elim0, fun _ _ _ _ _ => rfl⟩,
    fun p hp => ?_, (injOn_singleton _ _).mono he⟩
  rw [he hp]
  refine ⟨by rw [e2 _ hm]; norm_num, fun h => ?_, fun h => ?_⟩
  · have := (arch_mem_boundary_iff id hm).1 h
    norm_num at this
  · have hd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := (arch id (1 / 2)).1)
    have h' : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) = (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      hd.fderiv.symm.trans <|
        (Manifold.mfderiv_comp_val_halfSpace hd.differentiableAt).symm.trans h
    simpa using congrArg (fun l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => l (.single 0 1)) h'

/-- Two U-turns, one above the other, are vertically framed, but they turn back at the same level
and are not in bridge position. -/
theorem not_isInBridgePosition_stack {f : C^∞⟮𝓡∂ 2, EuclideanHalfSpace 2; 𝓘(ℝ, ℝ), ℝ⟯}
    (hf : ∀ x, f x = x.val 0) {h₀ h₁ : ℝ} (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : L) :
    IsVerticallyFramed
        ((uTurnTangle h₀ h₁ hh ε₀ ε₁).stack (uTurnTangle h₀ h₁ hh ε₀ ε₁)) ∧
      ¬ IsInBridgePosition f
        ((uTurnTangle h₀ h₁ hh ε₀ ε₁).stack (uTurnTangle h₀ h₁ hh ε₀ ε₁)) := by
  obtain rfl : f = depth := DFunLike.ext _ _ hf
  have hv := isVerticallyFramed_of_isInBridgePosition (isInBridgePosition_uTurnTangle hh ε₀ ε₁)
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hval := (ArcCrossing.arch_id_val hm).1
  obtain ⟨u, hu⟩ : ∃ u, (arch id (1 / 2), u) ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.1 := by
    rw [uTurnTangle, arcTangle_bands]
    exact ⟨_, (1 / 2, 0), ⟨hm, by norm_num⟩, rfl⟩
  refine ⟨isVerticallyFramed_stack hv hv, not_isInBridgePosition_of_mem_doublePoints
    (x := arch id (1 / 2)) ⟨Height.down u, 0, Height.up u, Height.down_neg u, Height.up_pos u,
      .inr ⟨_, hu, rfl⟩, ?_, .inl ⟨_, hu, rfl⟩⟩ ?_ ?_⟩
  · rintro (⟨q, -, e⟩ | ⟨q, -, e⟩)
    · exact (Height.up_pos q.2).ne' (congrArg Prod.snd e)
    · exact (Height.down_neg q.2).ne (congrArg Prod.snd e)
  · intro h
    have := (arch_mem_boundary_iff id hm).1 h
    norm_num at this
  · have key : ∀ q ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.1, depth q.1 ≤ depth (arch id (1 / 2)) := by
      rw [uTurnTangle, arcTangle_bands]
      rintro _ ⟨p, hp, rfl⟩
      change (arch id p.1).val 0 ≤ (arch id (1 / 2)).val 0
      rw [hval, (ArcCrossing.arch_id_val hp.1).1]
      nlinarith [sq_nonneg (p.1 - 1 / 2)]
    rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact key q hq
    · exact key q hq

end Published2.SurfaceTangle.BridgePositionSanity
