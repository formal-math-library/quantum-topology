import Canon.Other.Proofs.Lemmas.Skein.Homotopy.EmbeddedFamily
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FramingAtHit
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PushedFamily
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily

/-!
# Moving a component off the boundary

Near one parameter a component of a framed link may be pushed into the interior by an isotopy;
the same push serves every framing of the component.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- The curve of a pushed field only depends on the curve. -/
lemma proj_pushed_congr {W : PushWindow I M} {β : ℝ × ℝ → ℝ} {Φ Ψ : ℝ × ℝ → TangentBundle I M}
    {θ : ℝ × E} {p : ℝ × ℝ} (h : (Ψ p).proj = (Φ p).proj) :
    (pushed I W β Ψ (θ, p)).proj = (pushed I W β Φ (θ, p)).proj := by
  unfold pushed
  split_ifs
  · exact h
  · simp only [proj_tangentPoint, Prod.fst_add, tangentCoord, h]

section Push

variable {L : FramedLink I M} {i : Fin L.numComponents}
  {W : PushWindow I M} {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
  (hβ01 : ∀ p, β p ∈ Icc (0 : ℝ) 1)
  (hdom : ∀ p ∈ tsupport β, L.curve i p.2 ∈ W.dom)
include hβ hβ01 hdom

lemma contMDiffOn_pushed_band :
    ContMDiffOn 𝓘(ℝ, (ℝ × E) × ℝ) I.tangent ∞
      (fun r => pushed I W β (fun p => L.band i p.2) (r.1, (0, r.2))) (W.params ×ˢ univ) :=
  (contMDiffOn_pushed ((L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff) hβ hβ01 hdom).comp
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contMDiff.contMDiffOn
    fun _ hr => ⟨hr.1, trivial⟩

/-- Along a path of admissible pushes the links are isotopic. -/
lemma isIsotopic_pushed {lam : ℝ} (hlam : ∀ a ∈ Icc (0 : ℝ) 1, ((a * lam, (0 : E))) ∈ W.params ∧
      IsFramedLinkBand
        (update L.band i fun t => pushed I W β (fun p => L.band i p.2) ((a * lam, 0), (0, t))))
    (h : IsFramedLinkBand
      (update L.band i fun t => pushed I W β (fun p => L.band i p.2) ((lam, 0), (0, t)))) :
    L.IsIsotopic ⟨_, _, h⟩ := by
  classical
  let a : ℝ → ℝ := Real.smoothTransition
  have ha : ∀ s, a s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  refine .rel _ _ ⟨Equiv.refl _, fun _ => false, fun j p =>
    update L.band i (fun t => pushed I W β (fun q => L.band i q.2)
      ((a p.1 * lam, 0), (0, t))) j p.2,
    fun j => ?_, fun s => (hlam _ (ha s)).2, fun j t => ?_, fun j t => ?_⟩
  · rcases eq_or_ne j i with hj | hj
    · rw [hj]
      simp only [update_self]
      exact (contMDiffOn_pushed_band hβ hβ01 hdom).comp_contMDiff
        ((((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).prodMk
          contDiff_const).prodMk contDiff_snd).contMDiff
        fun p => ⟨(hlam _ (ha p.1)).1, trivial⟩
    · simp only [update_of_ne hj]
      exact (L.isFramedLinkBand.smooth j).comp contDiff_snd.contMDiff
  · rcases eq_or_ne j i with hj | hj
    · rw [hj]
      simp only [update_self, a, Real.smoothTransition.zero, zero_mul]
      exact pushed_eq_self hdom (by
        rw [show ((0 : ℝ), (0 : E)) = 0 from rfl] at *
        simp [PushWindow.shift])
    · simp only [update_of_ne hj]
  · simp [a, Real.smoothTransition.one]

variable [FiniteDimensional ℝ E] [T2Space M] (hβp : ∀ s, Periodic (fun t => β (s, t)) 1)
include hβp

/-- Small pushes of one component give framed links. -/
lemma eventually_isFramedLinkBand_pushed : ∀ᶠ θ in 𝓝 ((0 : ℝ), (0 : E)),
    IsFramedLinkBand
      (update L.band i fun t => pushed I W β (fun p => L.band i p.2) (θ, (0, t))) := by
  classical
  let G : Fin L.numComponents → (ℝ × E) × ℝ → TangentBundle I M := fun j r =>
    update L.band i (fun t => pushed I W β (fun p => L.band i p.2) (r.1, (0, t))) j r.2
  refine eventually_isFramedLinkBand (G := G) W.isOpen_params (fun j => ?_) (fun j θ _ => ?_)
    W.zero_mem_params ?_
  · rcases eq_or_ne j i with hj | hj
    · rw [hj]
      simp only [G, update_self]
      exact contMDiffOn_pushed_band hβ hβ01 hdom
    · simp only [G, update_of_ne hj]
      exact ((L.isFramedLinkBand.smooth j).comp contDiff_snd.contMDiff).contMDiffOn
  · rcases eq_or_ne j i with hj | hj
    · rw [hj]
      intro t
      have hB : β (0, t + 1) = β (0, t) := hβp 0 t
      simp only [G, update_self, pushed, hB, L.isFramedLinkBand.periodic i t]
    · simp only [G, update_of_ne hj]
      exact L.isFramedLinkBand.periodic j
  · have e : (fun j t => G j (((0 : ℝ), (0 : E)), t)) = L.band := funext fun j => funext fun t => by
      rcases eq_or_ne j i with hj | hj
      · rw [hj]
        simp only [G, update_self]
        exact pushed_eq_self hdom (by rw [W.shift_zero, smul_zero])
      · simp only [G, update_of_ne hj]
    rw [e]
    exact L.isFramedLinkBand

end Push

/-- By an isotopy, common to the framing of a component and another one, a component comes to
have an interior point. -/
theorem exists_push_interior [FiniteDimensional ℝ E] [T2Space M] (L : FramedLink I M)
    (i : Fin L.numComponents) {g : ℝ → TangentBundle I M}
    (h : IsFramedLinkBand (update L.band i g)) (hproj : ∀ t, (g t).proj = (L.band i t).proj) :
    ∃ (b g' : ℝ → TangentBundle I M) (hb : IsFramedLinkBand (update L.band i b))
      (hg' : IsFramedLinkBand (update L.band i g')),
      L.IsIsotopic ⟨_, _, hb⟩ ∧
      FramedLink.IsIsotopic (⟨_, _, h⟩ : FramedLink I M) ⟨_, _, hg'⟩ ∧
      (∀ t, (g' t).proj = (b t).proj) ∧ I.IsInteriorPoint (b 0).proj := by
  classical
  obtain ⟨W, hW⟩ := exists_pushWindow (I := I) (L.curve i 0)
  have hc : Continuous fun p : ℝ × ℝ => L.curve i p.2 :=
    (FramedLink.contMDiff_curve L i).continuous.comp continuous_snd
  obtain ⟨r, hr, hr'⟩ := exists_periodicSquare_subset (Q := fun p => L.curve i p.2 ∈ W.dom)
    (s₀ := 0) (t₀ := 0) (fun p k hp => by
      rwa [show L.curve i (p.2 - k) = L.curve i p.2 by
        simpa using (FramedLink.periodic_curve L i).sub_int_mul_eq (x := p.2) k] at hp)
    (hc.continuousAt.eventually_mem (W.isOpen_dom.mem_nhds
      (show L.curve i 0 ∈ W.dom from hW ▸ W.centre_mem_dom)))
  set β := squareBump 0 0 (r / 2) (half_pos hr)
  have hβ : ContDiff ℝ ∞ β := contDiff_squareBump _
  have hdom : ∀ p ∈ tsupport β, L.curve i p.2 ∈ W.dom := fun p hp => by
    have := tsupport_squareBump_subset (half_pos hr) hp
    rw [show 2 * (r / 2) = r by ring] at this
    exact hr' p this
  let L' : FramedLink I M := ⟨_, _, h⟩
  have hdom' : ∀ p ∈ tsupport β, L'.curve i p.2 ∈ W.dom := fun p hp => by
    rw [show L'.curve i p.2 = L.curve i p.2 from by simp [L', FramedLink.curve, hproj]]
    exact hdom p hp
  have hev := ((eventually_isFramedLinkBand_pushed (L := L) (i := i) hβ (squareBump_mem_Icc _) hdom
    (periodic_squareBump _)).and
    ((eventually_isFramedLinkBand_pushed (L := L') (i := i) hβ (squareBump_mem_Icc _) hdom'
    (periodic_squareBump _)).and (W.isOpen_params.mem_nhds W.zero_mem_params)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem : ∀ a ∈ Icc (0 : ℝ) 1, dist ((a * (δ / 2), (0 : E))) ((0 : ℝ), (0 : E)) < δ :=
    fun a ha => by
      simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
      rw [max_lt_iff, abs_of_nonneg (by nlinarith [ha.1])]
      exact ⟨by nlinarith [ha.2], hδ⟩
  have hone := hball (hmem 1 ⟨zero_le_one, le_rfl⟩)
  rw [one_mul] at hone
  obtain ⟨hb, hg, hθ⟩ := hone
  have hg2 : IsFramedLinkBand (update L.band i fun t =>
      pushed I W β (fun p => g p.2) ((δ / 2, 0), (0, t))) := by
    simpa [L', update_idem] using hg
  refine ⟨_, _, hb, hg2, isIsotopic_pushed hβ (squareBump_mem_Icc _) hdom
    (fun a ha => ⟨(hball (hmem a ha)).2.2, (hball (hmem a ha)).1⟩) hb, ?_, fun t => ?_, ?_⟩
  · refine .trans _ _ _ (isIsotopic_pushed (L := L') (i := i) hβ (squareBump_mem_Icc _)
      hdom' (fun a ha => ⟨(hball (hmem a ha)).2.2, (hball (hmem a ha)).2.1⟩)
      hg) (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun j => ?_)
    simp [L', update_idem]
  · exact proj_pushed_congr (hproj t)
  · have hd : (L.band i ((0 : ℝ), (0 : ℝ)).2).proj ∈ W.dom := by
      show L.curve i 0 ∈ W.dom
      exact hW ▸ W.centre_mem_dom
    obtain ⟨hs, hcoord⟩ := tangentCoord_pushed (Φ := fun p => L.band i p.2)
      (β := β) (squareBump_mem_Icc _) hθ hd
    rw [isInteriorPoint_iff_extChartAt hs,
      show extChartAt I W.centre (pushed I W β (fun p => L.band i p.2) ((δ / 2, 0), (0, 0))).proj =
        extChartAt I W.centre (L.band i 0).proj + β (0, 0) • W.shift (δ / 2, 0) from
          congrArg Prod.fst hcoord]
    refine (W.push_mem hd hθ (squareBump_mem_Icc _ _).1 (squareBump_mem_Icc _ _).2).2 ?_
    have h1 : β (0, 0) = 1 := squareBump_eq_one _ ⟨by simp [(half_pos hr).le],
      by simp [(half_pos hr).le]⟩
    rw [show squareBump 0 0 (r / 2) (half_pos hr) (0, 0) = 1 from h1, one_smul]
    exact pow_ne_zero 2 (half_pos hδ).ne'

end Canon.Skein
