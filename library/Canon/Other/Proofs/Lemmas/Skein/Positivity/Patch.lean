import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Replace
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Bypass
import Canon.Other.Proofs.Lemmas.Skein.Positivity.LoopValues

/-!
# Patching a track into a curve

A track with the germs of a curve at the ends of an interval of parameters is put in there. When
the track has the value of the segment that it replaces, the curve keeps its value as a whole, so
curves changed in this way give a deformation of the diagram.

## Main definitions

* `Canon.MarkedSurface.CurveDiagram.IsCurveLike`;
* `Canon.MarkedSurface.CurveDiagram.HasSameValue`.

## Main results

* `Canon.MarkedSurface.CurveDiagram.IsCurveLike.patch`,
  `Canon.MarkedSurface.CurveDiagram.HasSameValue.patch`;
* `Canon.MarkedSurface.CurveDiagram.Deforms.of_hasSameValue`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A period apart, two inner parameters differ by an admissible shift. -/
lemma isShift_of_mem_innerDomain {A : Bool} {r : ℝ} {z : ℤ} (h : r ∈ innerDomain A)
    (h' : r + z ∈ innerDomain A) : IsShift A z := fun hA => by
  rw [hA] at h h'
  have h1 : (z : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h.1, h'.2]
  have h2 : ((-1 : ℤ) : ℝ) < z := by push_cast; linarith [h.2, h'.1]
  rw [Int.cast_lt] at h1 h2
  omega

namespace CurveDiagram

variable (D : CurveDiagram S)

/-- A curve of the shape and with the ends of the curve `k` of the diagram. -/
structure IsCurveLike (k : Fin D.numCurves) (f : ℝ → S.carrier) : Prop where
  periodic : D.isArc k = false → Periodic f 1
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ f (paramDomain (D.isArc k))
  velocity_ne_zero : ∀ t ∈ innerDomain (D.isArc k), curveVelocityWithin S false f t ≠ 0
  mem_freePoints : ∀ t ∈ innerDomain (D.isArc k), f t ∈ S.freePoints
  end_eq : D.isArc k = true → ∀ b, f =ᶠ[𝓝[Icc 0 1] endParam b] D.curve k

/-- The curves of a diagram are curves of their shapes. -/
lemma isCurveLike_curve (k : Fin D.numCurves) : D.IsCurveLike k (D.curve k) :=
  ⟨D.isTransverse.periodic, D.isTransverse.contMDiffOn k, fun t ht => by
    rw [← curveVelocityWithin_eq_plain _ ht]
    exact D.isTransverse.2.2.1 k t (innerDomain_subset _ ht),
    fun _ ht => D.isTransverse.mem_freePoints ht, fun _ _ => EventuallyEq.rfl⟩

variable {D} {k : Fin D.numCurves} {f q : ℝ → S.carrier} {lo hi : ℝ}
  {A : Fin D.numCurves → ℝ → Prop} {C : Set S.carrier}

/-- Germs at the ends of an interval give agreement in its two margins. -/
lemma exists_margin (hlo : q =ᶠ[𝓝 lo] f) (hhi : q =ᶠ[𝓝 hi] f) :
    ∃ δ > 0, ∀ u, |u - lo| < δ ∨ |u - hi| < δ → q u = f u := by
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 hlo
  obtain ⟨δ', hδ', h2⟩ := Metric.eventually_nhds_iff.1 hhi
  refine ⟨min δ δ', lt_min hδ hδ', fun u hu => ?_⟩
  rcases hu with hu | hu
  · exact h1 (by rw [Real.dist_eq]; exact hu.trans_le (min_le_left _ _))
  · exact h2 (by rw [Real.dist_eq]; exact hu.trans_le (min_le_right _ _))

variable (hf : D.IsCurveLike k f) (hq : D.IsTrack A C q lo hi) (hlen : hi ≤ lo + 1)
  (hin : Icc lo hi ⊆ innerDomain (D.isArc k)) (hlo : q =ᶠ[𝓝 lo] f) (hhi : q =ᶠ[𝓝 hi] f)

include hf hlen hlo hhi in
/-- Off the piece the patched curve is the old one. -/
lemma patch_eventuallyEq_off {t : ℝ} (h : OffPiece (D.isArc k) lo hi t) :
    replacePiece (D.isArc k) lo hi f q =ᶠ[𝓝 t] f := by
  obtain ⟨δ, hδ, heq⟩ := exists_margin hlo hhi
  filter_upwards [Metric.ball_mem_nhds t hδ] with u hu
  refine replacePiece_eq_of_offPiece hlen h (by simpa [Real.dist_eq] using hu) fun l hl h1 h2 => ?_
  rw [heq (u + l) ?_]
  · cases hA : D.isArc k
    · simpa using (hf.periodic hA).int_mul l u
    · simp [hl hA]
  · rcases h1 with h1 | h1
    · exact .inl (abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩)
    · exact .inr (abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩)

include hlen in
/-- On the piece the patched curve is the track. -/
lemma patch_eventuallyEq_on {t : ℝ} {z : ℤ} (hz : IsShift (D.isArc k) z)
    (hm : t + z ∈ Ioo lo hi) :
    replacePiece (D.isArc k) lo hi f q =ᶠ[𝓝 t] q ∘ fun u => u + z := by
  filter_upwards [(show Continuous fun u : ℝ => u + z by fun_prop).continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds hm)] with u hu
  exact replacePiece_of_mem hlen hz hu

include hq hlen in
/-- The patched curve runs along what the track runs along. -/
lemma runsAlong_patch {t : ℝ} {z : ℤ} (hz : IsShift (D.isArc k) z) (hm : t + z ∈ Ioo lo hi)
    {l : Fin D.numCurves} {r : ℝ} (h : D.RunsAlong l r q (t + z)) :
    D.RunsAlong l r (replacePiece (D.isArc k) lo hi f q) t :=
  (h.comp (g := fun u => u + z)
    ((hq.contMDiffAt _ (Ioo_subset_Icc_self hm)).mdifferentiableAt (by simp))
    ((hasDerivAt_id' t).add_const _) one_ne_zero).congr (patch_eventuallyEq_on hlen hz hm)

include hf hq hlen hin hlo hhi in
/-- **A patched curve is a curve of the same shape.** -/
theorem IsCurveLike.patch : D.IsCurveLike k (replacePiece (D.isArc k) lo hi f q) := by
  obtain ⟨δ, hδ, heq⟩ := exists_margin hlo hhi
  have hv : ∀ {g g' : ℝ → S.carrier} {t : ℝ}, g =ᶠ[𝓝 t] g' →
      curveVelocityWithin S false g t = curveVelocityWithin S false g' t := fun {g g' t} hg => by
    show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g univ t (1 : ℝ) =
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g' univ t (1 : ℝ)
    rw [mfderivWithin_univ, mfderivWithin_univ, hg.mfderiv_eq]
    rfl
  refine ⟨fun hA => periodic_replacePiece hlen hA (hf.periodic hA), ?_, fun t ht => ?_,
    fun t ht => ?_, fun hA b => ?_⟩
  · exact contMDiffOn_replacePiece₁ hlen hδ hf.periodic hf.contMDiffOn
      (fun u hu => (hq.contMDiffAt u (Ioo_subset_Icc_self hu.2)).contMDiffWithinAt) fun u _ hu => by
        refine heq u ?_
        rcases hu with hu | hu
        · exact .inl (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        · exact .inr (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  · rcases offPiece_or_exists (D.isArc k) lo hi t with h | ⟨z, hz, hm⟩
    · rw [hv (patch_eventuallyEq_off hf hlen hlo hhi h)]
      exact hf.velocity_ne_zero t ht
    · rw [hv (patch_eventuallyEq_on hlen hz hm), velocity_comp_hasDerivAt (g := fun u : ℝ => u + z)
        ((hq.contMDiffAt _ (Ioo_subset_Icc_self hm)).mdifferentiableAt (by simp))
        ((hasDerivAt_id' t).add_const _), one_smul]
      exact hq.velocity_ne_zero _ (Ioo_subset_Icc_self hm)
  · rcases offPiece_or_exists (D.isArc k) lo hi t with h | ⟨z, hz, hm⟩
    · rw [replacePiece_of_offPiece h]
      exact hf.mem_freePoints t ht
    · rw [replacePiece_of_mem hlen hz hm]
      exact hq.mem_freePoints _ (Ioo_subset_Icc_self hm)
  · refine EventuallyEq.trans ?_ (hf.end_eq hA b)
    refine (patch_eventuallyEq_off hf hlen hlo hhi fun z hz hm => ?_).filter_mono
      nhdsWithin_le_nhds
    have := hin (Ioo_subset_Icc_self hm)
    rw [hA, hz hA, Int.cast_zero, add_zero] at this
    cases b <;> simp [innerDomain, endParam] at this

variable (D) in
/-- Seen from `x₀` two curves of the shape of the curve `k` have one value: conjugate for loops,
and for arcs equal between parameters near the ends, beyond which they agree. -/
def HasSameValue (x₀ : S.freePoints) (k : Fin D.numCurves) (f g : ℝ → S.carrier) : Prop :=
  RunsIn x₀ f (innerDomain (D.isArc k)) ∧ RunsIn x₀ g (innerDomain (D.isArc k)) ∧
  (D.isArc k = false → IsConj (segmentValue x₀ f 0 1) (segmentValue x₀ g 0 1)) ∧
  (D.isArc k = true → ∃ d₀ > 0, d₀ < 1 / 2 ∧ ∀ d ∈ Ioc 0 d₀,
    EqOn g f (Icc 0 d ∪ Icc (1 - d) 1) ∧
      segmentValue x₀ f d (1 - d) = segmentValue x₀ g d (1 - d))

/-- A curve has its own value. -/
lemma hasSameValue_refl {x₀ : S.freePoints} (h : RunsIn x₀ f (innerDomain (D.isArc k))) :
    D.HasSameValue x₀ k f f :=
  ⟨h, h, fun _ => IsConj.refl _, fun _ => ⟨1 / 4, by norm_num, by norm_num,
    fun _ _ => ⟨eqOn_refl _ _, rfl⟩⟩⟩

/-- Having one value is transitive. -/
lemma HasSameValue.trans {x₀ : S.freePoints} {g h : ℝ → S.carrier}
    (h₁ : D.HasSameValue x₀ k f g) (h₂ : D.HasSameValue x₀ k g h) :
    D.HasSameValue x₀ k f h := by
  refine ⟨h₁.1, h₂.2.1, fun hk => (h₁.2.2.1 hk).trans (h₂.2.2.1 hk), fun hk => ?_⟩
  obtain ⟨d₁, p₁, q₁, e₁⟩ := h₁.2.2.2 hk
  obtain ⟨d₂, p₂, q₂, e₂⟩ := h₂.2.2.2 hk
  refine ⟨min d₁ d₂, lt_min p₁ p₂, (min_le_left _ _).trans_lt q₁, fun d hd => ?_⟩
  obtain ⟨a₁, b₁⟩ := e₁ d ⟨hd.1, hd.2.trans (min_le_left _ _)⟩
  obtain ⟨a₂, b₂⟩ := e₂ d ⟨hd.1, hd.2.trans (min_le_right _ _)⟩
  exact ⟨a₂.trans a₁, b₁.trans b₂⟩

include hf hq hlen hin hlo hhi in
/-- **A patch with the value of what it replaces keeps the value of the curve.** -/
theorem HasSameValue.patch (hlh : lo < hi) {x₀ : S.freePoints}
    (hrf : RunsIn x₀ f (innerDomain (D.isArc k))) (hrq : RunsIn x₀ q (Icc lo hi))
    (hv : segmentValue x₀ q lo hi = segmentValue x₀ f lo hi) :
    D.HasSameValue x₀ k f (replacePiece (D.isArc k) lo hi f q) := by
  set g := replacePiece (D.isArc k) lo hi f q with hg
  have hgc : ContinuousOn g (innerDomain (D.isArc k)) :=
    (hf.patch hq hlen hin hlo hhi).contMDiffOn.continuousOn.mono (innerDomain_subset _)
  have hrg : RunsIn x₀ g (innerDomain (D.isArc k)) := ⟨hgc, fun t ht => by
    rcases offPiece_or_exists (D.isArc k) lo hi t with h | ⟨z, hz, hm⟩
    · rw [hg, replacePiece_of_offPiece h]
      exact hrf.2 t ht
    · rw [hg, replacePiece_of_mem hlen hz hm]
      exact hrq.2 _ (Ioo_subset_Icc_self hm)⟩
  -- on the piece and on what follows it
  have hmid : EqOn q g (Icc lo hi) := fun t ht => by
    by_cases h : t ∈ Ioo lo hi
    · rw [hg, replacePiece_of_mem hlen (k := 0) (fun _ => rfl) (by simpa using h)]
      simp
    · have hoff : OffPiece (D.isArc k) lo hi t := fun z hz hm => by
        have h1 : (z : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.1, hm.2]
        have h2 : ((-1 : ℤ) : ℝ) < z := by push_cast; linarith [ht.2, hm.1]
        rw [Int.cast_lt] at h1 h2
        obtain rfl : z = 0 := by omega
        exact h (by simpa using hm)
      rw [hg, replacePiece_of_offPiece hoff]
      rcases not_and_or.1 h with h | h
      · obtain rfl : t = lo := le_antisymm (not_lt.1 h) ht.1
        exact hlo.eq_of_nhds
      · obtain rfl : t = hi := le_antisymm ht.2 (not_lt.1 h)
        exact hhi.eq_of_nhds
  have hmidv : segmentValue x₀ g lo hi = segmentValue x₀ f lo hi := by
    have hu : uIcc lo hi = Icc lo hi := uIcc_of_le hlh.le
    rw [segmentValue_congr (hu ▸ hrq) (hu ▸ hmid), hv]
  have houtv : ∀ p r, uIcc p r ⊆ innerDomain (D.isArc k) →
      (∀ t ∈ uIcc p r, OffPiece (D.isArc k) lo hi t) →
      segmentValue x₀ g p r = segmentValue x₀ f p r := fun p r hsub hoff =>
    segmentValue_congr (hrf.mono hsub) fun t ht => (replacePiece_of_offPiece (hoff t ht)).symm
  refine ⟨hrf, hrg, fun hk => ?_, fun hk => ?_⟩
  · have hdom : innerDomain (D.isArc k) = univ := by rw [hk]; rfl
    rw [hdom] at hrf hrg
    have hfp := hf.periodic hk
    have hgp : Periodic g 1 := (hf.patch hq hlen hin hlo hhi).periodic hk
    refine (isConj_segmentValue_period hrf hfp lo).trans ?_
    refine IsConj.trans ?_ (isConj_segmentValue_period hrg hgp lo).symm
    rw [← segmentValue_mul' hrf lo hi (lo + 1), ← segmentValue_mul' hrg lo hi (lo + 1), hmidv,
      houtv hi (lo + 1) (by rw [hdom]; exact subset_univ _) fun t ht z _ hm => by
        rw [uIcc_of_le hlen] at ht
        rcases le_or_gt (1 : ℤ) z with h1 | h1
        · have : (1 : ℝ) ≤ z := by exact_mod_cast h1
          linarith [ht.1, hm.2]
        rcases le_or_gt z (-1 : ℤ) with h2 | h2
        · have : (z : ℝ) ≤ -1 := by exact_mod_cast h2
          linarith [ht.2, hm.1]
        obtain rfl : z = 0 := by omega
        simp only [Int.cast_zero, add_zero] at hm
        linarith [ht.1, hm.2]]
  · have hdom : innerDomain (D.isArc k) = Ioo 0 1 := by rw [hk]; rfl
    rw [hdom] at hin hrf hrg
    have l0 : 0 < lo := (hin (left_mem_Icc.2 hlh.le)).1
    have h1 : hi < 1 := (hin (right_mem_Icc.2 hlh.le)).2
    have hoff : ∀ t, t ≤ lo ∨ hi ≤ t → OffPiece (D.isArc k) lo hi t := fun t ht z hz hm => by
      rw [hz hk, Int.cast_zero, add_zero] at hm
      rcases ht with ht | ht <;> linarith [hm.1, hm.2]
    refine ⟨min (min lo (1 - hi)) (1 / 4) , lt_min (lt_min l0 (by linarith)) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun d hd => ?_⟩
    have hd₁ : d ≤ lo := hd.2.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hd₂ : hi ≤ 1 - d := by
      linarith [hd.2.trans ((min_le_left _ _).trans (min_le_right lo (1 - hi)))]
    refine ⟨fun t ht => replacePiece_of_offPiece (hoff t ?_), ?_⟩
    · rcases ht with ht | ht
      · exact .inl (ht.2.trans hd₁)
      · exact .inr (hd₂.trans ht.1)
    have hI : Icc d (1 - d) ⊆ Ioo (0 : ℝ) 1 := fun t ht =>
      ⟨hd.1.trans_le ht.1, by linarith [ht.2, hd.1]⟩
    have p₀ : d ∈ Icc d (1 - d) := ⟨le_rfl, by linarith⟩
    have p₁ : lo ∈ Icc d (1 - d) := ⟨hd₁, by linarith⟩
    have p₂ : hi ∈ Icc d (1 - d) := ⟨by linarith, hd₂⟩
    have p₃ : 1 - d ∈ Icc d (1 - d) := ⟨by linarith, le_rfl⟩
    rw [← segmentValue_mul p₀ p₁ p₃ (hrf.mono hI), ← segmentValue_mul p₁ p₂ p₃ (hrf.mono hI),
      ← segmentValue_mul p₀ p₁ p₃ (hrg.mono hI), ← segmentValue_mul p₁ p₂ p₃ (hrg.mono hI),
      hmidv,
      houtv d lo (by rw [hdom]; exact (uIcc_subset_Icc p₀ p₁).trans hI) fun t ht => by
        rw [uIcc_of_le hd₁] at ht
        exact hoff t (.inl ht.2),
      houtv hi (1 - d) (by rw [hdom]; exact (uIcc_subset_Icc p₂ p₃).trans hI) fun t ht => by
        rw [uIcc_of_le hd₂] at ht
        exact hoff t (.inr ht.1)]

/-- Curves with the values of those of a diagram are reached by a deformation. -/
theorem Deforms.of_hasSameValue {c : Fin D.numCurves → ℝ → S.carrier}
    (hc : IsTransverseMulticurve S D.isArc c)
    (h : ∀ k, ∃ x₀, D.HasSameValue x₀ k (D.curve k) (c k)) :
    D.Deforms ⟨D.numCurves, D.isArc, c, hc⟩ := by
  refine Deforms.of_segmentValue (Equiv.refl _) (fun _ => rfl) (fun k hk => ?_) fun k hk => ?_
  · obtain ⟨x₀, h₁, h₂, h₃, -⟩ := h k
    rw [hk] at h₁ h₂
    exact ⟨x₀, h₁, h₂, h₃ hk⟩
  · obtain ⟨x₀, h₁, h₂, -, h₄⟩ := h k
    obtain ⟨d, hd₀, hd₁, hd⟩ := h₄ hk
    obtain ⟨he, hv⟩ := hd d ⟨hd₀, le_rfl⟩
    have hI : Icc d (1 - d) ⊆ innerDomain (D.isArc k) := by
      rw [hk]; exact fun t ht => ⟨hd₀.trans_le ht.1, by linarith [ht.2]⟩
    exact ⟨d, hd₀, hd₁, he, x₀, h₁.mono hI, h₂.mono hI, hv⟩

end CurveDiagram

end Canon.MarkedSurface
