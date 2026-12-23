import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Preimage
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.StepMember
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The segments along an admissible family

Along a family of tangles admissible at the zero lines of bands over the cuts the times over the
cuts move smoothly and do not collide. So near a parameter the segments between them are moving
intervals, one for each segment at that parameter.

## Main results

* `Canon.Skein.exists_segment_motion`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {S : MarkedSurface} {G : SurfaceGluing S} {ι : Type*} {b : ι → LevelBand S.punctured}
  {n m : ℕ} {Γ : Fin n ⊕ Fin m → ℝ × ℝ → FramedPoint S.punctured}

/-- The breaks of a member of a family: the times over the cuts and the ends of the arcs. -/
lemma mem_cutBreaks_member (hT : ∀ x, IsTangle fun c u => Γ c (x, u)) {x : ℝ}
    {c : Fin n ⊕ Fin m} {t : ℝ} :
    t ∈ cutBreaks G (hT x).tangle c ↔ t ∈ times c ∧ (Γ c (x, t)).proj.1 ∉ G.offCut ∨
      c.isRight ∧ (t = 0 ∨ t = 1) := by
  rcases c with i | i
  · simp [cutBreaks, strandPos, Tangle.strands]
  · simp [cutBreaks, strandPos, Tangle.strands]
    tauto

variable (hb : Pairwise (Disjoint on fun e => (b e).range))
  (hcuts : ∀ x, (∀ e, x ∉ (b e).strip 0 0) → x ∈ G.offCut)
  (hΓ : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Γ c) (univ ×ˢ times c))
  (hT : ∀ x, IsTangle fun c u => Γ c (x, u))

omit hb hcuts hT in
include hΓ in
/-- Near a parameter and a time off the cuts the family is off the cuts. -/
lemma eventually_offCut {x₀ t₀ : ℝ} {c : Fin n ⊕ Fin m} (ht₀ : t₀ ∈ times c)
    (h : (Γ c (x₀, t₀)).proj.1 ∈ G.offCut) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, t₀), p.2 ∈ times c → (Γ c p).proj.1 ∈ G.offCut := by
  have hc : ContinuousWithinAt (fun p => (Γ c p).proj.1) (univ ×ˢ times c) (x₀, t₀) :=
    (continuous_fst.comp_continuousOn ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace thickeningModel : S.punctured × ℝ → Type _)).comp_continuousOn
        (hΓ c).continuousOn)) (x₀, t₀) ⟨trivial, ht₀⟩
  filter_upwards [eventually_nhdsWithin_iff.1 (hc.eventually_mem (G.isOpen_offCut.mem_nhds h))]
    with p hp hp' using hp ⟨trivial, hp'⟩

include hb hcuts hΓ hT in
/-- Near a break of one member the breaks of the members are the values of one branch, and near
another time there are none. -/
lemma exists_break_branch (hline : ∀ e, ∀ x ∈ (b e).strip 0 0, x ∉ G.offCut)
    (hadm : ∀ x, IsAdmissible b (fun _ => 0) fun c u => Γ c (x, u)) (x₀ : ℝ)
    (c : Fin n ⊕ Fin m) (t₀ : ℝ) :
    (t₀ ∉ cutBreaks G (hT x₀).tangle c →
      ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, t₀), p.2 ∉ cutBreaks G (hT p.1).tangle c) ∧
    (t₀ ∈ cutBreaks G (hT x₀).tangle c → ∃ φ : ℝ → ℝ, φ x₀ = t₀ ∧ ContDiffAt ℝ ∞ φ x₀ ∧
      (∀ᶠ x in 𝓝 x₀, φ x ∈ cutBreaks G (hT x).tangle c) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, t₀), p.2 ∈ cutBreaks G (hT p.1).tangle c → p.2 = φ p.1) := by
  classical
  by_cases ht₀ : t₀ ∈ times c
  swap
  · refine ⟨fun _ => ?_, fun h => ?_⟩
    · have hcl : IsClosed (times c) := by cases c; exacts [isClosed_univ, isClosed_Icc]
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds ht₀)]
        with p hp hmem
      rcases (mem_cutBreaks_member hT).1 hmem with h | ⟨hr, hend⟩
      · exact hp h.1
      · rcases c with i | i
        · simp at hr
        · exact hp (by rcases hend with e | e <;> simp [times, e])
    · rcases (mem_cutBreaks_member hT).1 h with h | ⟨hr, hend⟩
      · exact absurd h.1 ht₀
      · rcases c with i | i
        · simp at hr
        · exact absurd (by rcases hend with e | e <;> simp [times, e]) ht₀
  by_cases hcut : (Γ c (x₀, t₀)).proj.1 ∈ G.offCut
  · have hoff := eventually_offCut hΓ ht₀ hcut
    refine ⟨fun hn => ?_, fun h => ?_⟩
    · have hends : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, t₀), ¬(c.isRight ∧ (p.2 = 0 ∨ p.2 = 1)) := by
        by_cases hr : c.isRight
        · have h0 : t₀ ≠ 0 := fun e => hn ((mem_cutBreaks_member hT).2 (.inr ⟨hr, .inl e⟩))
          have h1 : t₀ ≠ 1 := fun e => hn ((mem_cutBreaks_member hT).2 (.inr ⟨hr, .inr e⟩))
          filter_upwards [(continuousAt_snd (p := (x₀, t₀))).eventually_ne h0,
            (continuousAt_snd (p := (x₀, t₀))).eventually_ne h1] with p hp0 hp1 hp
          exact hp.2.elim hp0 hp1
        · exact .of_forall fun p hp => hr hp.1
      filter_upwards [hoff, hends] with p hp he hmem
      exact ((mem_cutBreaks_member hT).1 hmem).elim (fun h => h.2 (hp h.1)) he
    · obtain ⟨hr, hend⟩ := ((mem_cutBreaks_member hT).1 h).resolve_left fun h => h.2 hcut
      refine ⟨fun _ => t₀, rfl, contDiffAt_const,
        .of_forall fun x => (mem_cutBreaks_member hT).2 (.inr ⟨hr, hend⟩), ?_⟩
      filter_upwards [hoff, continuous_snd.continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds t₀ one_pos)] with p hp hb' hmem
      rcases (mem_cutBreaks_member hT).1 hmem with hoff' | ⟨-, hp01⟩
      · exact absurd (hp hoff'.1) hoff'.2
      · have hd : |p.2 - t₀| < 1 := by simpa [Real.dist_eq] using hb'
        rcases hend with rfl | rfl <;> rcases hp01 with e | e <;>
          first | exact e | (rw [e] at hd; norm_num at hd)
  -- a crossing of a cut
  refine ⟨fun hn => absurd ((mem_cutBreaks_member hT).2 (.inl ⟨ht₀, hcut⟩)) hn, fun _ => ?_⟩
  obtain ⟨e, he, hev⟩ := SurfaceGluing.exists_band_of_notMem_offCut hb hcuts hcut
  have hin : t₀ ∈ innerTimes c := (hT x₀).mem_innerTimes ht₀
    (SurfaceGluing.isInteriorPoint_of_notMem_offCut hcuts hcut)
  have hr := (b e).strip_subset_range 0 0 he
  have hnhds : univ ×ˢ times c ∈ 𝓝 (x₀, t₀) := prod_mem_nhds univ_mem
    (mem_of_superset ((isOpen_innerTimes c).mem_nhds hin) (innerTimes_subset_times c))
  have hsm : ContDiffAt ℝ ∞ (fun p => (b e).coords (Γ c p)) (x₀, t₀) :=
    (b e).contDiffAt_coords_comp ((hΓ c).contMDiffAt hnhds) hr
  set f : ℝ × ℝ → ℝ := fun p => ((b e).coords (Γ c p)).1.1
  have hf : ContDiffAt ℝ ∞ f (x₀, t₀) := hsm.fst.fst
  set Ψ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, f p)
  have hΨ : ContDiffAt ℝ ∞ Ψ (x₀, t₀) := contDiffAt_fst.prodMk hf
  set D := fderiv ℝ f (x₀, t₀)
  have hD : D (0, 1) ≠ 0 := by
    have h1 := (hadm x₀ e).transverse c t₀ ht₀ he
    have hpair : HasDerivAt (fun u : ℝ => (x₀, u)) ((0 : ℝ), (1 : ℝ)) t₀ :=
      (hasDerivAt_const t₀ x₀).prodMk (hasDerivAt_id t₀)
    have hd : HasDerivAt (fun u => (b e).coords (Γ c (x₀, u)))
        (fderiv ℝ (fun p => (b e).coords (Γ c p)) (x₀, t₀) (0, 1)) t₀ :=
      (hsm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₀ hpair
    have hd1 := ((ContinuousLinearMap.fst ℝ (ℝ × ℂ) (ℝ × ℂ)).hasFDerivAt.comp_hasDerivAt t₀ hd)
    have hd2 : HasDerivAt (fun u => f (x₀, u)) (D (0, 1)) t₀ :=
      (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₀ hpair
    have hd3 := (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t₀ hd1
    rw [show D (0, 1) = _ from hd2.unique hd3]
    rw [coordVelocity, show deriv (fun u => ((b e).coords (Γ c (x₀, u))).1) t₀ = _ from
      hd1.deriv] at h1
    exact h1
  set L₀ : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod D
  have hinj : Injective (L₀ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj (show ((v.1 : ℝ), D v) = (0, 0) from hv)
    have hv' : v = v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [h1]
    rw [hv', map_smul, smul_eq_mul, mul_eq_zero] at h2
    rw [hv', h2.resolve_right hD, zero_smul]
  set L := (LinearEquiv.ofInjectiveEndo (L₀ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) hinj).toContinuousLinearEquiv
  have hL : HasFDerivAt Ψ (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (x₀, t₀) := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x₀, t₀))).prodMk
      (hf.differentiableAt (by simp)).hasFDerivAt
    exact h.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  have h0 : f (x₀, t₀) = 0 :=
    show (b e).level (Γ c (x₀, t₀)).proj.1 = 0 from
      le_antisymm ((b e).mem_strip.1 he).2.2 ((b e).mem_strip.1 he).2.1
  set g := hΨ.localInverse hL (by simp)
  have hg : ContDiffAt ℝ ∞ g (x₀, 0) := by
    simpa [Ψ, h0] using hΨ.to_localInverse hL (by simp)
  have hg0 : g (x₀, 0) = (x₀, t₀) := by
    simpa [Ψ, h0] using hΨ.localInverse_apply_image hL (by simp)
  have hstrict := hΨ.hasStrictFDerivAt' hL (by simp)
  have hright : ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), Ψ (g q) = q := by
    rw [show (x₀, (0 : ℝ)) = Ψ (x₀, t₀) from Prod.ext rfl h0.symm]
    exact hstrict.eventually_right_inverse
  have hleft : ∀ᶠ p in 𝓝 (x₀, t₀), g (Ψ p) = p := hstrict.eventually_left_inverse
  have hpair0 : ContinuousAt (fun x : ℝ => (x, (0 : ℝ))) x₀ := by fun_prop
  have hcont : ContinuousAt (fun p => (Γ c p).proj.1) (x₀, t₀) :=
    continuous_fst.continuousAt.comp ((FiberBundle.continuous_proj
      (EuclideanSpace ℝ (Fin 2) × ℝ) (TangentSpace thickeningModel : S.punctured × ℝ → Type _)
        ).continuousAt.comp ((hΓ c).contMDiffAt hnhds).continuousAt)
  refine ⟨fun x => (g (x, 0)).2, by show (g (x₀, 0)).2 = t₀; rw [hg0],
    (hg.comp x₀ (f := fun x : ℝ => (x, (0 : ℝ))) (contDiffAt_id.prodMk contDiffAt_const)).snd,
    ?_, ?_⟩
  · have hgx : Tendsto (fun x : ℝ => g (x, 0)) (𝓝 x₀) (𝓝 (x₀, t₀)) := by
      have := hg.continuousAt.comp (f := fun x : ℝ => (x, (0 : ℝ))) hpair0
      rwa [ContinuousAt, comp_apply, hg0] at this
    have hrange : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, t₀),
        p.2 ∈ times c ∧ (Γ c p).proj.1 ∈ (b e).range := by
      filter_upwards [hnhds, hcont.eventually_mem ((b e).isOpen_range.mem_nhds hr)] with p hp hp'
      exact ⟨hp.2, hp'⟩
    filter_upwards [hgx.eventually hrange, hpair0.eventually hright] with x ⟨hx1, hx2⟩ hx3
    obtain ⟨ex, ef⟩ := Prod.mk.inj hx3
    have hgp : g (x, 0) = (x, (g (x, 0)).2) := Prod.ext ex rfl
    refine (mem_cutBreaks_member hT).2 (.inl ⟨hx1, ?_⟩)
    rw [← hgp]
    refine hline e _ ((b e).mem_strip.2 ⟨hx2, ?_⟩)
    have : (b e).level (Γ c (g (x, 0))).proj.1 = 0 := ef
    simp [this]
  · have hinner : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, t₀), p.2 ∈ innerTimes c :=
      continuous_snd.continuousAt.eventually_mem ((isOpen_innerTimes c).mem_nhds hin)
    filter_upwards [hleft, hcont.eventually hev, hinner] with p hp hpe hpin hmem
    rcases (mem_cutBreaks_member hT).1 hmem with ⟨-, hc⟩ | ⟨hr', he'⟩
    · have hfp : f p = 0 := (hpe hc).trans h0
      simp only [Ψ, hfp] at hp
      exact (congrArg Prod.snd hp).symm
    · rcases c with i | i
      · simp at hr'
      · exact absurd hpin (by rcases he' with e | e <;> simp [innerTimes, e])

include hb hcuts hΓ hT in
/-- A branch of the breaks is smooth near its parameter. -/
lemma exists_smooth_branch (hline : ∀ e, ∀ x ∈ (b e).strip 0 0, x ∉ G.offCut)
    (hadm : ∀ x, IsAdmissible b (fun _ => 0) fun c u => Γ c (x, u)) {x₀ : ℝ}
    {c : Fin n ⊕ Fin m} {t₀ : ℝ} (h : t₀ ∈ cutBreaks G (hT x₀).tangle c) :
    ∃ φ : ℝ → ℝ, φ x₀ = t₀ ∧
      (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ φ x ∧ φ x ∈ cutBreaks G (hT x).tangle c) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, t₀), p.2 ∈ cutBreaks G (hT p.1).tangle c → p.2 = φ p.1 := by
  obtain ⟨φ, h0, hd, hm, hu⟩ := (exists_break_branch hb hcuts hΓ hT hline hadm x₀ c t₀).2 h
  refine ⟨φ, h0, ?_, hu⟩
  have hφ : ∀ᶠ x in 𝓝 x₀, ∀ᶠ p : ℝ × ℝ in 𝓝 (x, φ x),
      p.2 ∈ cutBreaks G (hT p.1).tangle c → p.2 = φ p.1 := by
    have ht : Tendsto (fun x => (x, φ x)) (𝓝 x₀) (𝓝 (x₀, t₀)) :=
      h0 ▸ (continuousAt_id.prodMk hd.continuousAt)
    exact ht.eventually (eventually_eventually_nhds.2 hu)
  filter_upwards [hm, hφ] with x hx hxu
  obtain ⟨ψ, hψ0, hψd, hψm, -⟩ := (exists_break_branch hb hcuts hΓ hT hline hadm x c (φ x)).2 hx
  refine ⟨hψd.congr_of_eventuallyEq ?_, hx⟩
  have ht : Tendsto (fun y => (y, ψ y)) (𝓝 x) (𝓝 (x, φ x)) :=
    hψ0 ▸ (continuousAt_id.prodMk hψd.continuousAt)
  filter_upwards [hψm, ht.eventually hxu] with y hy hy'
  exact (hy' hy).symm

/-- Along an admissible family the segments between the breaks move smoothly. -/
theorem exists_segment_motion (hb : Pairwise (Disjoint on fun e => (b e).range))
    (hcuts : ∀ x, (∀ e, x ∉ (b e).strip 0 0) → x ∈ G.offCut)
    (hline : ∀ e, ∀ x ∈ (b e).strip 0 0, x ∉ G.offCut)
    (hΓ : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Γ c) (univ ×ˢ times c))
    (hT : ∀ x, IsTangle fun c u => Γ c (x, u))
    (hadm : ∀ x, IsAdmissible b (fun _ => 0) fun c u => Γ c (x, u)) (x₀ : ℝ) :
    ∃ V : Set ℝ, IsOpen V ∧ Convex ℝ V ∧ x₀ ∈ V ∧
      ∃ P : Segment (cutBreaks G (hT x₀).tangle) → ℝ × ℝ → ℝ,
        (∀ j, ContDiffOn ℝ ∞ (P j) (V ×ˢ univ) ∧ ∀ u, P j (x₀, u) = j.time u) ∧
        (∀ x ∈ V, ∀ i, cutBreaks G (hT x).tangle (.inl i) = ∅ ↔
          cutBreaks G (hT x₀).tangle (.inl i) = ∅) ∧
        ∀ x ∈ V, ∃ e : Segment (cutBreaks G (hT x₀).tangle) ≃ Segment (cutBreaks G (hT x).tangle),
          ∀ j, ∀ u ∈ Icc (0 : ℝ) 1,
            SameTime j.strand (P j (x, u)) (e j).strand ((e j).time u) := by
  classical
  set K : ℝ → Fin n ⊕ Fin m → Set ℝ := fun x => cutBreaks G (hT x).tangle
  have hK : ∀ x, IsBreaks (K x) := fun x => isBreaks_cutBreaks hb hcuts
    (by rw [(hT x).strands_tangle]; exact hadm x)
  have hbr := fun c t => exists_break_branch hb hcuts hΓ hT hline hadm x₀ c t
  have hfinseg := (hK x₀).finite_segment
  choose σ hσ0 hσ hσu using fun j : Segment (K x₀) =>
    exists_smooth_branch hb hcuts hΓ hT hline hadm (c := j.strand) j.start_mem
  choose τ hτ0 hτ hτu using fun j : Segment (K x₀) =>
    exists_smooth_branch hb hcuts hΓ hT hline hadm (c := j.strand) (j.stop_spec (hK x₀)).1
  have hσc : ∀ j, ContinuousAt (σ j) x₀ := fun j => (hσ j).self_of_nhds.1.continuousAt
  have hτc : ∀ j, ContinuousAt (τ j) x₀ := fun j => (hτ j).self_of_nhds.1.continuousAt
  -- no break between the two ends of a segment
  have hgap : ∀ j : Segment (K x₀), ∀ᶠ x in 𝓝 x₀, σ j x < τ j x ∧
      ∀ s ∈ K x j.strand, ¬(σ j x < s ∧ s < τ j x) := by
    intro j
    obtain ⟨-, hlt, -, hle⟩ := j.stop_spec (hK x₀)
    have htube : ∀ᶠ x in 𝓝 x₀, ∀ s ∈ Icc (j.start - 1) (j.stop + 1),
        s ∈ K x j.strand → ¬(σ j x < s ∧ s < τ j x) := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually
        (P := fun x s => s ∈ K x j.strand → ¬(σ j x < s ∧ s < τ j x)) fun t _ => ?_
      rcases lt_trichotomy t j.start with h | rfl | h
      · have hc : ContinuousAt (fun p : ℝ × ℝ => σ j p.1) (x₀, t) :=
          ContinuousAt.comp (x := (x₀, t)) (hσc j) continuousAt_fst
        filter_upwards [continuousAt_snd.eventually_lt hc (by simpa [hσ0] using h)]
          with p hp _ hp'
        exact hp'.1.asymm hp
      · filter_upwards [hσu j] with p hp hmem hp'
        exact hp'.1.ne' (hp hmem)
      · rcases lt_trichotomy t j.stop with h' | rfl | h'
        · filter_upwards [(hbr j.strand t).1 fun hmem => (hle t hmem h).not_gt h'] with p hp hmem
          exact absurd hmem hp
        · filter_upwards [hτu j] with p hp hmem hp'
          exact hp'.2.ne (hp hmem)
        · have hc : ContinuousAt (fun p : ℝ × ℝ => τ j p.1) (x₀, t) :=
            ContinuousAt.comp (x := (x₀, t)) (hτc j) continuousAt_fst
          filter_upwards [hc.eventually_lt continuousAt_snd (by simpa [hτ0] using h')]
            with p hp _ hp'
          exact hp'.2.asymm hp
    filter_upwards [htube, (hσc j).eventually_lt (hτc j) (by rw [hσ0, hτ0]; exact hlt),
      continuousAt_const.eventually_lt (hσc j) (by rw [hσ0]; exact sub_one_lt j.start),
      (hτc j).eventually_lt continuousAt_const (by rw [hτ0]; exact lt_add_one j.stop)]
      with x hx hlt' hlo hhi
    exact ⟨hlt', fun s hs hs' => hx s ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ hs hs'⟩
  -- the starts stay apart
  have hapart : ∀ j j' : Segment (K x₀), j ≠ j' → ∀ᶠ x in 𝓝 x₀,
      ¬SameTime j.strand (σ j x) j'.strand (σ j' x) := by
    intro j j' hne
    by_cases hs : j.strand = j'.strand
    swap
    · exact .of_forall fun x h => hs h.1
    have hd : j'.start - j.start ∈ Ioo (-1 : ℝ) 1 ∧ j'.start - j.start ≠ 0 := by
      have a₀ : (0 : ℝ) ≤ j.start := j.2.2.1
      have a₁ : j.start < 1 := j.2.2.2
      have b₀ : (0 : ℝ) ≤ j'.start := j'.2.2.1
      have b₁ : j'.start < 1 := j'.2.2.2
      refine ⟨⟨?_, ?_⟩, fun e => hne (Subtype.ext (Prod.ext hs (sub_eq_zero.1 e).symm))⟩ <;>
        linarith
    have hc : ContinuousAt (fun x => σ j' x - σ j x) x₀ := (hσc j').sub (hσc j)
    filter_upwards [hc.eventually_mem (s := Ioo (-1 : ℝ) 1)
        (isOpen_Ioo.mem_nhds (by rw [hσ0, hσ0]; exact hd.1)),
      hc.eventually_ne (by rw [hσ0, hσ0]; exact hd.2)] with x hx hx0 h
    obtain ⟨-, k, hk, -⟩ := h
    have e : σ j' x - σ j x = k := by linarith
    rw [e] at hx hx0
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hx.1
    have h2 : k < 1 := by exact_mod_cast hx.2
    exact hx0 (by exact_mod_cast (show k = 0 by omega))
  -- every break is on a branch
  have hcover : ∀ c, ∀ᶠ x in 𝓝 x₀, ∀ s ∈ Icc (0 : ℝ) 1, s ∈ K x c →
      (∃ j : Segment (K x₀), SameTime j.strand (σ j x) c s) ∨ c.isRight ∧ s = 1 := by
    intro c
    refine isCompact_Icc.eventually_forall_of_forall_eventually (P := fun x s => s ∈ K x c →
      (∃ j : Segment (K x₀), SameTime j.strand (σ j x) c s) ∨ c.isRight ∧ s = 1) fun t _ => ?_
    by_cases ht : t ∈ K x₀ c
    swap
    · exact ((hbr c t).1 ht).mono fun p hp hmem => absurd hmem hp
    obtain ⟨φ, -, -, -, hu⟩ := (hbr c t).2 ht
    by_cases hlast : c.isRight → t < 1
    · obtain ⟨j, hjc, l, hl, hl0⟩ := (hK x₀).exists_segment_start ht hlast
      subst hjc
      rw [j.time_zero] at hl
      have hψ : Tendsto (fun p : ℝ × ℝ => (p.1, σ j p.1 + l)) (𝓝 (x₀, t)) (𝓝 (x₀, t)) := by
        have : ContinuousAt (fun p : ℝ × ℝ => (p.1, σ j p.1 + (l : ℝ))) (x₀, t) :=
          continuousAt_fst.prodMk ((ContinuousAt.comp (x := (x₀, t)) (hσc j)
            continuousAt_fst).add continuousAt_const)
        simpa [ContinuousAt, hσ0, ← hl] using this
      filter_upwards [hu, hψ.eventually hu, continuousAt_fst.eventually (hσ j)]
        with p hp hp' hσp hmem
      have hst : SameTime j.strand (σ j p.1) j.strand (σ j p.1 + l) := ⟨rfl, l, rfl, hl0⟩
      have hin : σ j p.1 + l ∈ times j.strand := by
        rcases hj : j.strand with i | i
        · trivial
        · rw [hl0 (by rw [hj]; rfl), Int.cast_zero, add_zero, ← hj]
          exact (hK p.1).subset_times _ hσp.2
      exact .inl ⟨j, rfl, l,
        (hp hmem).trans (hp' ((hK p.1).mem_of_sameTime hst hin hσp.2)).symm, hl0⟩
    · push Not at hlast
      rcases c with i | i
      · simp at hlast
      obtain rfl : t = 1 := le_antisymm ((hK x₀).subset_times _ ht).2 hlast.2
      have h1 : Tendsto (fun p : ℝ × ℝ => (p.1, (1 : ℝ))) (𝓝 (x₀, 1)) (𝓝 (x₀, 1)) :=
        continuousAt_fst.prodMk continuousAt_const
      filter_upwards [hu, h1.eventually hu] with p hp hp' hmem
      exact .inr ⟨rfl, (hp hmem).trans (hp' ((hK p.1).mem_ends i).2).symm⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((eventually_all.2 hσ).and ((eventually_all.2 hτ).and ((eventually_all.2 hgap).and
      ((eventually_all.2 fun j => eventually_all.2 fun j' =>
        eventually_imp_distrib_left.2 (hapart j j')).and (eventually_all.2 hcover)))))
  refine ⟨Metric.ball x₀ ε, Metric.isOpen_ball, convex_ball x₀ ε, Metric.mem_ball_self hε,
    fun j q => σ j q.1 + (τ j q.1 - σ j q.1) * q.2, fun j => ⟨?_, fun u => ?_⟩, ?_, ?_⟩
  · intro q hq
    obtain ⟨h1, h2, -⟩ := hball (Metric.mem_ball.1 hq.1)
    exact (((h1 j).1.comp q contDiffAt_fst).add ((((h2 j).1.comp q contDiffAt_fst).sub
      ((h1 j).1.comp q contDiffAt_fst)).mul contDiffAt_snd)).contDiffWithinAt
  · simp [Segment.time, hσ0, hτ0]
  · intro x hx i
    obtain ⟨h1, -, -, -, h5⟩ := hball (Metric.mem_ball.1 hx)
    constructor <;> intro he <;> refine eq_empty_of_forall_notMem fun s hs => ?_
    · obtain ⟨j, hj⟩ := (hK x₀).exists_segment_start hs fun h => by simp at h
      have hmem := (h1 j).2
      rw [show j.strand = .inl i from hj.1] at hmem
      exact (notMem_empty _) (he.subset hmem)
    · have hst : SameTime (Sum.inl i : Fin n ⊕ Fin m) s (.inl i) (Int.fract s) :=
        ⟨rfl, -⌊s⌋, by rw [Int.fract]; push_cast; ring, fun h => by simp at h⟩
      rcases h5 (.inl i) (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
        ((hK x).mem_of_sameTime hst trivial hs) with ⟨j, hj⟩ | ⟨hr, -⟩
      · have hmem := j.start_mem
        rw [show j.strand = .inl i from hj.1] at hmem
        exact (notMem_empty _) (he.subset hmem)
      · simp at hr
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := hball (Metric.mem_ball.1 hx)
  have hseg : ∀ j : Segment (K x₀), ∃ j' : Segment (K x), j'.strand = j.strand ∧
      ∃ l : ℤ, (j.strand.isRight → l = 0) ∧ j'.start = σ j x + l ∧ j'.stop = τ j x + l := by
    intro j
    obtain ⟨j', hjc, l, hl, hl0⟩ := (hK x).exists_segment_start (h1 j).2 fun hr => by
      obtain ⟨i, hi⟩ := Sum.isRight_iff.1 hr
      have := (hK x).subset_times _ (h2 j).2
      rw [hi] at this
      linarith [(h3 j).1, this.2]
    obtain ⟨he, hlt, -, hle⟩ := j'.stop_spec (hK x)
    rw [j'.time_zero] at hl
    have hshift : ∀ {v : ℝ}, v ∈ K x j.strand → v + ((-l : ℤ) : ℝ) ∈ K x j'.strand := fun hv => by
      refine (hK x).mem_of_sameTime ⟨hjc.symm, -l, rfl, fun h => by
        rw [hl0 (by rwa [← hjc] at h), neg_zero]⟩ ?_ hv
      rcases hc : j'.strand with i | i
      · trivial
      · rw [hl0 (by rw [hc]; rfl), neg_zero, Int.cast_zero, add_zero, ← hc, hjc]
        exact (hK x).subset_times _ hv
    refine ⟨j', hjc, -l, fun hr => by rw [hl0 (by rwa [hjc]), neg_zero], by
      push_cast; linarith, le_antisymm (hle _ (hshift (h2 j).2) ?_) ?_⟩
    · push_cast; linarith [(h3 j).1]
    · by_contra hlt'
      push Not at hlt'
      push_cast at hlt'
      refine (h3 j).2 (j'.stop + l) ?_ ⟨by linarith, by linarith⟩
      refine (hK x).mem_of_sameTime ⟨hjc, l, rfl, hl0⟩ ?_ he
      rcases hc : j.strand with i | i
      · trivial
      · rw [hl0 (by rw [hjc, hc]; rfl), Int.cast_zero, add_zero, ← hc, ← hjc]
        exact (hK x).subset_times _ he
  choose e hes l hl0 hstart hstop using hseg
  have hbij : Bijective e := by
    refine ⟨fun j j' ej => ?_, fun j' => ?_⟩
    · by_contra hne
      refine h4 j j' hne ⟨((hes j).symm.trans (congrArg Segment.strand ej)).trans (hes j'),
        l j - l j', ?_, fun hr => ?_⟩
      · have e1 := congrArg Segment.start ej
        rw [hstart, hstart] at e1
        push_cast
        linarith
      · rw [hl0 j hr, hl0 j' (by rwa [← hes j', ← ej, hes j]), sub_zero]
    · have hmem := j'.start_mem
      rcases h5 j'.strand j'.start ⟨j'.2.2.1, j'.2.2.2.le⟩ hmem with ⟨j, hjc, k, hk, -⟩ | ⟨-, h⟩
      · refine ⟨j, Subtype.ext (Prod.ext ((hes j).trans hjc) ?_)⟩
        have hd : (((l j - k : ℤ)) : ℝ) = (e j).start - j'.start := by
          rw [hstart j, hk]; push_cast; ring
        have h0 : l j - k = 0 := by
          have a₀ : (0 : ℝ) ≤ (e j).start := (e j).2.2.1
          have a₁ : (e j).start < 1 := (e j).2.2.2
          have b₀ : (0 : ℝ) ≤ j'.start := j'.2.2.1
          have b₁ : j'.start < 1 := j'.2.2.2
          have a : ((-1 : ℤ) : ℝ) < ((l j - k : ℤ) : ℝ) := by
            rw [hd, Int.cast_neg, Int.cast_one]
            linarith
          have b' : ((l j - k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
            rw [hd, Int.cast_one]
            linarith
          have := Int.cast_lt.1 a
          have := Int.cast_lt.1 b'
          omega
        rw [h0, Int.cast_zero] at hd
        exact sub_eq_zero.1 hd.symm
      · exact absurd h (j'.2.2.2 : j'.start < 1).ne
  refine ⟨Equiv.ofBijective e hbij, fun j u _ => ⟨(hes j).symm, l j, ?_, hl0 j⟩⟩
  show (e j).time u = _
  simp only [Segment.time, hstart, hstop]
  ring

end Canon.Skein

end
