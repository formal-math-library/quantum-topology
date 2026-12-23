import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FramingAtHit
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily

/-!
# Prescribing the framing near one parameter of a link

By an isotopy that keeps all curves and changes the framed points only near one parameter of one
component, the framing there becomes any given field independent of the velocity.
-/

noncomputable section

open Set Filter Function Bundle Topology Module
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The coordinate velocity of a component. -/
lemma fderiv_tangentCoord_band (L : FramedLink I M) (i : Fin L.numComponents) {x : M} {t s : ℝ}
    (ht : L.curve i t ∈ (extChartAt I x).source) :
    fderiv ℝ (fun q : ℝ × ℝ => (tangentCoord I x (L.band i q.2)).1) (s, t) (0, 1) =
      deriv (fun u => extChartAt I x (L.curve i u)) t := by
  have hd : DifferentiableAt ℝ (fun u => (tangentCoord I x (L.band i u)).1) t :=
    ((contDiffAt_tangentCoord (L.isFramedLinkBand.smooth i t) ht).fst).differentiableAt (by simp)
  have h : HasFDerivAt (fun q : ℝ × ℝ => (tangentCoord I x (L.band i q.2)).1) _ (s, t) :=
    hd.hasDerivAt.hasFDerivAt.comp (f := fun q : ℝ × ℝ => q.2) (s, t) hasFDerivAt_snd
  rw [h.fderiv]
  simp [tangentCoord, FramedLink.curve]

omit [FiniteDimensional ℝ E] in
/-- Near one parameter the framing of a link becomes a given field, independent of the velocity
there, by an isotopy that keeps the curves and everything away from that parameter. -/
theorem exists_framing_near (hE : finrank ℝ E = 3) (L : FramedLink I M) (i : Fin L.numComponents)
    {s₀ η : ℝ} (hη : 0 < η) {x : M} (hx : L.curve i s₀ ∈ (extChartAt I x).source) {W : ℝ → E}
    (hWper : Periodic W 1) (hW : ∀ᶠ t in 𝓝 s₀, ContDiffAt ℝ ∞ W t)
    (hind : LinearIndependent ℝ ![deriv (fun u => extChartAt I x (L.curve i u)) s₀, W s₀]) :
    ∃ (Ψ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M) (hΨ : FramedLink.IsSmoothFamily Ψ),
      L.IsIsotopic (hΨ.member 1) ∧ (∀ j p, (Ψ j p).proj = L.curve j p.2) ∧
      (∀ j t, Ψ j (0, t) = L.band j t) ∧
      (∀ j p, (j ≠ i ∨ η < |Real.sin (Real.pi * (p.2 - s₀))|) → Ψ j p = L.band j p.2) ∧
      ∃ r > 0, ∀ t, |Real.sin (Real.pi * (t - s₀))| ≤ r →
        L.curve i t ∈ (extChartAt I x).source ∧ (tangentCoord I x (Ψ i (1, t))).2 = W t := by
  set C : ℝ → E := fun t => deriv (fun u => extChartAt I x (L.curve i u)) t
  set v : ℝ → E := fun t => (tangentCoord I x (L.band i t)).2
  have hLI : LinearIndependent ℝ ![C s₀, v s₀] := by
    have := (linearIndependent_extChartAt_pair_iff hx _ _).2
      (L.isFramedLinkBand.independent i s₀)
    rwa [show (fun u => (L.band i u).proj) = L.curve i from rfl, mfderiv_extChartAt_curveVelocity
      (((L.contMDiff_curve i) s₀).mdifferentiableAt (by simp)) hx] at this
  obtain ⟨q, hq1, hq2⟩ := exists_independent_both hE hLI hind
  set Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M := fun j p => L.band j p.2
  have hΦ := FramedLink.isSmoothFamily_const L
  let Q : ℝ × ℝ → Prop := fun p => L.curve i p.2 ∈ (extChartAt I x).source ∧
    LinearIndependent ℝ ![C p.2, v p.2, q] ∧ LinearIndependent ℝ ![C p.2, q, W p.2] ∧
    ContDiffAt ℝ ∞ W p.2
  have hQper : ∀ (p : ℝ × ℝ) (k : ℤ), Q (p.1, p.2 - k) → Q p := by
    intro p k h
    have hb : L.band i (p.2 - k) = L.band i p.2 := by
      simpa using (L.isFramedLinkBand.periodic i).sub_int_mul_eq (x := p.2) k
    have hC : C (p.2 - k) = C p.2 := by
      simp only [C]
      conv_rhs => rw [show (fun u => extChartAt I x (L.curve i u)) =
        fun u => extChartAt I x (L.curve i (u - k)) from funext fun u => by
          rw [show L.curve i (u - k) = L.curve i u by
            simpa using (L.periodic_curve i).sub_int_mul_eq (x := u) k]]
      exact (deriv_comp_sub_const (f := fun u => extChartAt I x (L.curve i u)) ..).symm
    have hW' : W (p.2 - k) = W p.2 := by simpa using hWper.sub_int_mul_eq (x := p.2) k
    obtain ⟨ha, hb₁, hb₂, hWd⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [FramedLink.curve, hb] using ha
    · simpa only [v, hb, hC] using hb₁
    · simpa only [hC, hW'] using hb₂
    · have he : W = fun u => W (u - k) := funext fun u =>
        (by simpa using hWper.sub_int_mul_eq (x := u) k : W (u - k) = W u).symm
      rw [he]
      exact hWd.comp p.2 (contDiffAt_id.sub contDiffAt_const)
  have hQ : ∀ᶠ p in 𝓝 ((1 : ℝ), s₀), Q p := by
    suffices h : ∀ᶠ t in 𝓝 s₀, L.curve i t ∈ (extChartAt I x).source ∧
        LinearIndependent ℝ ![C t, v t, q] ∧ LinearIndependent ℝ ![C t, q, W t] ∧
          ContDiffAt ℝ ∞ W t from
      (continuous_snd.tendsto' ((1 : ℝ), s₀) s₀ rfl).eventually h
    have hcoord := contDiffAt_tangentCoord (L.isFramedLinkBand.smooth i s₀) hx
    have hCc : ContinuousAt C s₀ := (hcoord.fst.derivWithin (m := 0) (by simp)).continuousAt
    have hvc : ContinuousAt v s₀ := hcoord.snd.continuousAt
    have h1 : ContinuousAt (fun t => (![C t, v t, q] : Fin 3 → E)) s₀ :=
      continuousAt_pi.2 fun j => by
        fin_cases j
        exacts [hCc, hvc, continuousAt_const]
    have h2 : ContinuousAt (fun t => (![C t, q, W t] : Fin 3 → E)) s₀ :=
      continuousAt_pi.2 fun j => by
        fin_cases j
        exacts [hCc, continuousAt_const, hW.self_of_nhds.continuousAt]
    filter_upwards [(L.contMDiff_curve i).continuous.continuousAt.eventually_mem
        ((isOpen_extChartAt_source x).mem_nhds hx),
      h1.eventually_mem (isOpen_setOfPred_linearIndependent.mem_nhds hq1),
      h2.eventually_mem (isOpen_setOfPred_linearIndependent.mem_nhds hq2), hW] with t a b c d
      using ⟨a, b, c, d⟩
  obtain ⟨R₀, hR₀, hRQ₀⟩ := exists_periodicSquare_subset hQper hQ
  set R := min R₀ (min η (1 / 4))
  have hR : 0 < R := lt_min hR₀ (lt_min hη (by norm_num))
  have hmono : ∀ {a b : ℝ}, a ≤ b → ∀ p ∈ periodicSquare 1 s₀ a, p ∈ periodicSquare 1 s₀ b :=
    fun hab p hp => ⟨hp.1.trans hab, hp.2.trans hab⟩
  have hRQ : ∀ p ∈ periodicSquare 1 s₀ R, Q p := fun p hp => hRQ₀ p (hmono (min_le_left _ _) p hp)
  obtain ⟨Ψ₁, hΨ₁, hproj₁, hout₁, hin₁⟩ := exists_reframed_family hΦ i (W := fun _ => q)
    (s₀ := 1) (t₀ := s₀) (r := R / 2) (by positivity)
    (fun p hp => (hRQ p (hmono (by linarith) p hp)).1) (fun p _ => contDiffAt_const)
    (fun p _ => rfl) fun p hp => by
      have := (hRQ p (hmono (by linarith) p hp))
      rw [fderiv_tangentCoord_band L i this.1]
      exact this.2.1
  have hcur : ∀ p, (fun q => (tangentCoord I x (Ψ₁ i q)).1) p =
      (fun q : ℝ × ℝ => (tangentCoord I x (L.band i q.2)).1) p := fun p =>
    congrArg (extChartAt I x) (hproj₁ i p)
  obtain ⟨Ψ₂, hΨ₂, hproj₂, hout₂, hin₂⟩ := exists_reframed_family hΨ₁ i (W := fun p => W p.2)
    (s₀ := 1) (t₀ := s₀) (r := R / 4) (by positivity)
    (fun p hp => by rw [hproj₁ i p]; exact (hRQ p (hmono (by linarith) p hp)).1)
    (fun p hp => (hRQ p (hmono (by linarith) p hp)).2.2.2.comp p contDiffAt_snd)
    (fun p _ => hWper p.2) fun p hp => by
      have := (hRQ p (hmono (by linarith) p hp))
      rw [funext hcur, fderiv_tangentCoord_band L i this.1, hin₁ p (hmono (by linarith) p hp)]
      exact this.2.2.1
  have hR' : R ≤ η ∧ R ≤ 1 / 4 :=
    ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hout : ∀ j p, (j ≠ i ∨ p ∉ periodicSquare 1 s₀ R) → Ψ₂ j p = L.band j p.2 := by
    intro j p hp
    rw [hout₂ j p (hp.imp_right fun h hm => h (hmono (by linarith) p hm)),
      hout₁ j p (hp.imp_right fun h hm => h (hmono (by linarith) p hm))]
  have hzero : ∀ j t, Ψ₂ j (0, t) = L.band j t := fun j t =>
    hout j _ (.inr fun h => by
      have := h.1
      simp only [zero_sub, abs_neg, abs_one] at this
      linarith)
  refine ⟨Ψ₂, hΨ₂, ?_, fun j p => (hproj₂ j p).trans (hproj₁ j p), hzero,
    fun j p hp => hout j p (hp.imp_right fun h hm => (hm.2.trans hR'.1).not_gt h), R / 4,
    by positivity, fun t ht => ?_⟩
  · exact .trans _ (hΨ₂.member 0) _
      (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun j => funext (hzero j))
      hΨ₂.isIsotopic
  · have hp : ((1 : ℝ), t) ∈ periodicSquare 1 s₀ (R / 4) :=
      ⟨by simpa using (by positivity : 0 ≤ R / 4), ht⟩
    exact ⟨(hRQ _ (hmono (by linarith) _ hp)).1, congrArg Prod.snd (hin₂ _ hp)⟩

omit [FiniteDimensional ℝ E] in
/-- Two changes of the framing with disjoint supports combine into one. -/
lemma exists_combined_family {L : FramedLink I M}
    {Φ₁ Φ₂ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M}
    (h₁ : FramedLink.IsSmoothFamily Φ₁) (h₂ : FramedLink.IsSmoothFamily Φ₂)
    (hc₁ : ∀ j p, (Φ₁ j p).proj = L.curve j p.2) (hc₂ : ∀ j p, (Φ₂ j p).proj = L.curve j p.2)
    (hd : ∀ j t, (∀ᶠ u in 𝓝 t, ∀ s, Φ₁ j (s, u) = L.band j u) ∨
      ∀ᶠ u in 𝓝 t, ∀ s, Φ₂ j (s, u) = L.band j u) :
    ∃ (Ψ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M) (_ : FramedLink.IsSmoothFamily Ψ),
      (∀ j p, (Ψ j p).proj = L.curve j p.2) ∧
      (∀ j s t, (∀ s', Φ₂ j (s', t) = L.band j t) → Ψ j (s, t) = Φ₁ j (s, t)) ∧
      ∀ j s t, (∀ s', Φ₁ j (s', t) = L.band j t) → Ψ j (s, t) = Φ₂ j (s, t) := by
  classical
  set Ψ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M := fun j p =>
    if ∀ s', Φ₁ j (s', p.2) = L.band j p.2 then Φ₂ j p else Φ₁ j p with hΨ
  have e₁ : ∀ j s t, (∀ s', Φ₂ j (s', t) = L.band j t) → Ψ j (s, t) = Φ₁ j (s, t) := by
    intro j s t h
    simp only [hΨ]
    split
    · rename_i h'; rw [h, h']
    · rfl
  have e₂ : ∀ j s t, (∀ s', Φ₁ j (s', t) = L.band j t) → Ψ j (s, t) = Φ₂ j (s, t) :=
    fun j s t h => by simp only [hΨ]; rw [if_pos h]
  have hproj : ∀ j p, (Ψ j p).proj = L.curve j p.2 := fun j p => by
    simp only [hΨ]; split <;> simp [hc₁, hc₂]
  refine ⟨Ψ, ⟨fun j p => ?_, fun s => ⟨fun j t => ?_, fun j t => ?_, fun i j a b h => ?_,
    fun j t => ?_⟩⟩, hproj, e₁, e₂⟩
  · rcases hd j p.2 with h | h
    · exact ((h₂.1 j) p).congr_of_eventuallyEq <| (continuousAt_snd.eventually h).mono
        fun q hq => e₂ j q.1 q.2 hq
    · exact ((h₁.1 j) p).congr_of_eventuallyEq <| (continuousAt_snd.eventually h).mono
        fun q hq => e₁ j q.1 q.2 hq
  · rcases hd j t with h | h
    · exact ((h₂.2 s).smooth j t).congr_of_eventuallyEq (h.mono fun u hu => e₂ j s u hu)
    · exact ((h₁.2 s).smooth j t).congr_of_eventuallyEq (h.mono fun u hu => e₁ j s u hu)
  · have hL := L.isFramedLinkBand.periodic j t
    have hp₁ := fun s' => (h₁.2 s').periodic j t
    have hp₂ := fun s' => (h₂.2 s').periodic j t
    simp only [hΨ, hL, hp₁, hp₂]
  · exact L.isFramedLinkBand.injective i j a b (by simpa only [hproj, FramedLink.curve] using h)
  · rw [funext fun u => hproj j (s, u)]
    rcases hd j t with h | h
    · have := (h₂.2 s).independent j t
      rwa [funext fun u => hc₂ j (s, u), ← e₂ j s t h.self_of_nhds] at this
    · have := (h₁.2 s).independent j t
      rwa [funext fun u => hc₁ j (s, u), ← e₁ j s t h.self_of_nhds] at this

end Canon.Skein
