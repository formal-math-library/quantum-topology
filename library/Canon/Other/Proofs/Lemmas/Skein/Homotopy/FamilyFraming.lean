import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FramingChange
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.GeneralFamily

/-!
# Framings of families of embedded curves

A family of closed curves whose member at one time is embedded carries vector fields with which
the members at nearby times are framed links.
-/

noncomputable section

open Set Filter Bundle Function MeasureTheory Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- A change of framing in one chart: it keeps the curves, the framed points outside the chart
square and the independence on a compact set of parameters of one member, and adds a core. -/
lemma exists_framing_step (hE : finrank ℝ E = 3) {b : ℝ × ℝ → TangentBundle I M}
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ b) (hper : ∀ s, Periodic (fun t => b (s, t)) 1)
    {s₀ a r : ℝ} (hr : 0 < r) {x : M}
    (hsrc : ∀ p ∈ periodicSquare s₀ a (2 * r), (b p).proj ∈ (extChartAt I x).source)
    (himm : ∀ t, curveVelocity I (fun u => (b (s₀, u)).proj) t ≠ 0) {K : Set ℝ} (hK : IsCompact K)
    (hKb : ∀ t ∈ K,
      LinearIndependent ℝ ![curveVelocity I (fun u => (b (s₀, u)).proj) t, (b (s₀, t)).2]) :
    ∃ b' : ℝ × ℝ → TangentBundle I M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ b' ∧
      (∀ s, Periodic (fun t => b' (s, t)) 1) ∧ (∀ p, (b' p).proj = (b p).proj) ∧
      (∀ p ∉ periodicSquare s₀ a (2 * r), b' p = b p) ∧
      ∀ t ∈ K ∪ {t | |Real.sin (Real.pi * (t - a))| ≤ r},
        LinearIndependent ℝ ![curveVelocity I (fun u => (b' (s₀, u)).proj) t, (b' (s₀, t)).2] := by
  borelize E
  let μ : Measure E := Measure.addHaarMeasure (Module.finBasis ℝ E).parallelepiped
  set χ := squareBump s₀ a r hr
  let g : E × ℝ × ℝ → TangentBundle I M := reframe I x (fun z : E × ℝ × ℝ => χ z.2)
    (fun z => (tangentCoord I x (b z.2)).2 + z.1) (fun z => b z.2)
  have hts : ∀ z ∈ tsupport (fun z : E × ℝ × ℝ => χ z.2),
      z.2 ∈ periodicSquare s₀ a (2 * r) := fun z hz =>
    tsupport_squareBump_subset hr (tsupport_comp_subset_preimage χ continuous_snd hz)
  have hgs : ∀ z ∈ tsupport (fun z : E × ℝ × ℝ => χ z.2),
      (b z.2).proj ∈ (extChartAt I x).source := fun z hz => hsrc _ (hts z hz)
  have hgproj : ∀ z, (g z).proj = (b z.2).proj := proj_reframe hgs
  have hg : ContMDiff 𝓘(ℝ, E × ℝ × ℝ) I.tangent ∞ g := contMDiff_reframe hgs
    (hb.comp contDiff_snd.contMDiff) ((contDiff_squareBump hr).comp contDiff_snd) fun z hz =>
      ((contDiffAt_tangentCoord (hb _) (hgs z hz)).snd.comp z contDiffAt_snd).add contDiffAt_fst
  let g' : (E × ℝ) × ℝ → TangentBundle I M := fun z => g (z.1.1, z.1.2, z.2)
  have hg' : ContMDiff 𝓘(ℝ, (E × ℝ) × ℝ) I.tangent ∞ g' :=
    hg.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contMDiff
  have hg0 : ∀ p, g (0, p) = b p := fun p => by
    by_cases h : χ p = 0
    · exact if_pos h
    · have hp := hgs (0, p) (subset_closure h)
      rw [show g (0, p) = tangentPoint I x ((tangentCoord I x (b p)).1,
          (1 - χ p) • (tangentCoord I x (b p)).2 + χ p • ((tangentCoord I x (b p)).2 + 0))
        from reframe_of_mem hp]
      rw [add_zero, ← add_smul, sub_add_cancel, one_smul]
      exact tangentPoint_tangentCoord hp
  have hkeep : ∀ᶠ v in 𝓝 (0 : E), ∀ t ∈ K,
      LinearIndependent ℝ ![curveVelocity I (fun u => (g (v, s₀, u)).proj) t,
        (g (v, s₀, t)).2] := by
    refine hK.eventually_forall_of_forall_eventually fun t ht => ?_
    have hev := eventually_independent (g := g') isOpen_univ hg'.contMDiffOn (θ₀ := ((0 : E), s₀))
      trivial (t₀ := t) (by
        show LinearIndependent ℝ ![curveVelocity I (fun u => (g (0, s₀, u)).proj) t, _]
        rw [show g' ((0, s₀), t) = b (s₀, t) from hg0 _]
        rw [show (fun u => (g (0, s₀, u)).proj) = fun u => (b (s₀, u)).proj from
          funext fun u => hgproj _]
        exact hKb t ht)
    have hl : Continuous fun z : E × ℝ => ((z.1, s₀), z.2) := by fun_prop
    exact (hl.tendsto' (0, t) ((0, s₀), t) rfl).eventually hev
  obtain ⟨U, hUsub, hUo, hU0⟩ := mem_nhds_iff.1 hkeep
  let C : ℝ × ℝ → E := fun p => (tangentCoord I x (b p)).1
  let f : ℝ × ℝ → E := fun y =>
    y.1 • fderiv ℝ C (s₀, y.2) (0, 1) - (tangentCoord I x (b (s₀, y.2))).2
  let T : Set (ℝ × ℝ) := {y | (b (s₀, y.2)).proj ∈ (extChartAt I x).source}
  have hf : ∀ y ∈ T, DifferentiableAt ℝ f y := fun y hy => by
    have hc := contDiffAt_tangentCoord (hb (s₀, y.2)) hy
    exact (differentiableAt_fst.smul (((hc.fst.fderiv_right (m := ∞) le_rfl).clm_apply
      contDiffAt_const).differentiableAt (by simp) |>.comp y
        (f := fun y : ℝ × ℝ => (s₀, y.2)) (by fun_prop))).sub
      ((hc.snd.differentiableAt (by simp)).comp y (f := fun y : ℝ × ℝ => (s₀, y.2)) (by fun_prop))
  obtain ⟨v, hv, hv'⟩ := exists_mem_notMem_of_null μ hUo ⟨0, hU0⟩
    (null_image_of_finrank_lt μ (by simp [hE]) f hf)
  refine ⟨fun p => g (v, p), hg.comp (contDiff_const.prodMk contDiff_id).contMDiff,
    fun s t => ?_, fun p => hgproj _, fun p hp => if_pos ?_, ?_⟩
  · have hB : χ (s, t + 1) = χ (s, t) := periodic_squareBump hr s t
    have hP : b (s, t + 1) = b (s, t) := hper s t
    simp only [g, reframe, hB, hP]
  · exact by_contra fun h => hp (tsupport_squareBump_subset hr (subset_closure h))
  rintro t (ht | ht)
  · exact hUsub hv t ht
  have hmem : (s₀, t) ∈ periodicSquare s₀ a r := ⟨by simpa using hr.le, ht⟩
  have hone : χ (s₀, t) = 1 := squareBump_eq_one hr hmem
  have hs : (b (s₀, t)).proj ∈ (extChartAt I x).source :=
    hsrc _ ⟨by simp [hr.le], ht.trans (by linarith)⟩
  have hcur : (fun u => (g (v, s₀, u)).proj) = fun u => (b (s₀, u)).proj :=
    funext fun u => hgproj _
  have hvel := mfderiv_extChartAt_curveVelocity_comp (γ := fun u => (s₀, u)) (r := t)
    (hb (s₀, t)) (hasDerivAt_slice s₀ t) hs
  have hne : fderiv ℝ C (s₀, t) (0, 1) ≠ 0 := fun he =>
    himm t (injective_mfderiv_extChartAt hs ((hvel.trans he).trans (map_zero _).symm))
  have hli : LinearIndependent ℝ
      ![fderiv ℝ C (s₀, t) (0, 1), (tangentCoord I x (b (s₀, t))).2 + v] := by
    refine (LinearIndependent.pair_iff' hne).2 fun c hc => hv' ⟨(c, t), hs, ?_⟩
    simp only [f, hc, add_sub_cancel_left]
  have hs' : (g (v, s₀, t)).proj ∈ (extChartAt I x).source := by rw [hgproj]; exact hs
  rw [← linearIndependent_extChartAt_pair_iff hs']
  rw [← hgproj (v, s₀, t), ← hcur] at hvel
  rw [show mfderiv I 𝓘(ℝ, E) (extChartAt I x) (g (v, s₀, t)).proj
      (curveVelocity I (fun u => (g (v, s₀, u)).proj) t) = _ from hvel,
    show mfderiv I 𝓘(ℝ, E) (extChartAt I x) (g (v, s₀, t)).proj (g (v, s₀, t)).2 =
      (tangentCoord I x (g (v, s₀, t))).2 from rfl,
    show (tangentCoord I x (g (v, s₀, t))).2 = (1 - χ (s₀, t)) • (tangentCoord I x (b (s₀, t))).2 +
      χ (s₀, t) • ((tangentCoord I x (b (s₀, t))).2 + v) from
        congrArg Prod.snd (tangentCoord_reframe (P := E × ℝ × ℝ) (Φ := fun z => b z.2) hs)]
  simpa [hone] using hli

/-- The curves of a periodic family carry a vector field that is nowhere tangent to an immersed
member, and it may be prescribed on a closed periodic set where it already is so. -/
theorem exists_framing_extend (hE : finrank ℝ E = 3) {b : ℝ × ℝ → TangentBundle I M}
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ b) (hper : ∀ s, Periodic (fun t => b (s, t)) 1)
    {s₀ : ℝ} (himm : ∀ t, curveVelocity I (fun u => (b (s₀, u)).proj) t ≠ 0)
    {D : Set ℝ} (hD : IsClosed D) (hDper : ∀ t (k : ℤ), t ∈ D → t + k ∈ D)
    (hDb : ∀ t ∈ D,
      LinearIndependent ℝ ![curveVelocity I (fun u => (b (s₀, u)).proj) t, (b (s₀, t)).2]) :
    ∃ b' : ℝ × ℝ → TangentBundle I M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ b' ∧
      (∀ s, Periodic (fun t => b' (s, t)) 1) ∧ (∀ p, (b' p).proj = (b p).proj) ∧
      (∀ p : ℝ × ℝ, p.2 ∈ D → b' p = b p) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        LinearIndependent ℝ ![curveVelocity I (fun u => (b' (s₀, u)).proj) t, (b' (s₀, t)).2] := by
  classical
  -- the parameters already framed form an open set
  let U : Set ℝ := {t | LinearIndependent ℝ
    ![curveVelocity I (fun u => (b (s₀, u)).proj) t, (b (s₀, t)).2]}
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun t ht =>
    ((continuous_const.prodMk continuous_id).tendsto t).eventually
      (eventually_independent (U := univ) (g := b) isOpen_univ hb.contMDiffOn trivial ht)
  have hspot : ∀ a : ↥(Icc (0 : ℝ) 1 \ U), ∃ r > 0, ∀ p ∈ periodicSquare s₀ a.1 (2 * r),
      (b p).proj ∈ (extChartAt I (b (s₀, a.1)).proj).source ∧ p.2 ∉ D := fun a => by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      ((((isOpen_extChartAt_source (I := I) (b (s₀, a.1)).proj).preimage
        ((FiberBundle.continuous_proj E _).comp hb.continuous)).inter
          (hD.isOpen_compl.preimage continuous_snd)).mem_nhds
        (show (s₀, a.1) ∈ (fun p => (b p).proj) ⁻¹' _ ∩ Prod.snd ⁻¹' Dᶜ from
          ⟨mem_extChartAt_source (I := I) _, fun h => a.2.2 (hDb _ h)⟩))
    refine ⟨δ / 4, by positivity, fun p hp => ?_⟩
    obtain ⟨k, hk⟩ := exists_int_dist_le hp
    have hp' := hball (show (p.1, p.2 - k) ∈ Metric.ball (s₀, a.1) δ from
      hk.trans_lt (by linarith))
    have e : b (p.1, p.2 - k) = b p := by
      simpa using (hper p.1).sub_int_mul_eq (x := p.2) k
    exact ⟨e ▸ hp'.1, fun h => hp'.2 (by simpa [sub_eq_add_neg] using hDper p.2 (-k) h)⟩
  choose r hr hsrc using hspot
  let cover : ↥(Icc (0 : ℝ) 1 \ U) → Set ℝ :=
    fun a => {t | |Real.sin (Real.pi * (t - a.1))| < r a}
  have hcover : ∀ a, IsOpen (cover a) := fun a => isOpen_lt (by fun_prop) continuous_const
  obtain ⟨all, hall⟩ := (isCompact_Icc.diff hU).elim_finite_subcover cover hcover
    fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, by simp [cover, hr]⟩
  let rest : Set ℝ := Icc 0 1 \ ⋃ a ∈ all, cover a
  have hrest : IsCompact rest := isCompact_Icc.diff (isOpen_biUnion fun a _ => hcover a)
  let core : ↥(Icc (0 : ℝ) 1 \ U) → Set ℝ :=
    fun a => {t | |Real.sin (Real.pi * (t - a.1))| ≤ r a} ∩ Icc 0 1
  suffices key : ∀ part : Finset ↥(Icc (0 : ℝ) 1 \ U), ∃ b' : ℝ × ℝ → TangentBundle I M,
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ b' ∧ (∀ s, Periodic (fun t => b' (s, t)) 1) ∧
      (∀ p, (b' p).proj = (b p).proj) ∧ (∀ p : ℝ × ℝ, p.2 ∈ D → b' p = b p) ∧
      ∀ t ∈ rest ∪ ⋃ a ∈ part, core a,
        LinearIndependent ℝ ![curveVelocity I (fun u => (b' (s₀, u)).proj) t, (b' (s₀, t)).2] by
    obtain ⟨b', h1, h2, h3, h4, h5⟩ := key all
    refine ⟨b', h1, h2, h3, h4, fun t ht => h5 t ?_⟩
    by_cases h : t ∈ ⋃ a ∈ all, cover a
    · obtain ⟨a, ha, ha'⟩ := mem_iUnion₂.1 h
      exact .inr (mem_iUnion₂.2 ⟨a, ha, le_of_lt (α := ℝ) ha', ht⟩)
    · exact .inl ⟨ht, h⟩
  intro part
  induction part using Finset.induction_on with
  | empty =>
    refine ⟨b, hb, hper, fun _ => rfl, fun _ _ => rfl, fun t ht => ?_⟩
    rcases ht with ⟨ht, ht'⟩ | ht
    · by_contra h
      exact ht' (hall ⟨ht, h⟩)
    · simp at ht
  | insert a part _ ih =>
    obtain ⟨b', hb', hper', hproj, hkeep, hind⟩ := ih
    obtain ⟨b'', hb'', hper'', hproj', hkeep', hind'⟩ := exists_framing_step hE hb' hper' (hr a)
      (fun p hp => (hproj p).symm ▸ (hsrc a p hp).1)
      (fun t => by
        rw [show (fun u => (b' (s₀, u)).proj) = fun u => (b (s₀, u)).proj from
          funext fun u => hproj _]
        exact himm t)
      (hrest.union (part.isCompact_biUnion fun c _ =>
        isCompact_Icc.inter_left (isClosed_le (by fun_prop) continuous_const))) hind
    refine ⟨b'', hb'', hper'', fun p => (hproj' p).trans (hproj p), fun p hp =>
      (hkeep' p fun h => (hsrc a p h).2 hp).trans (hkeep p hp), fun t ht => hind' t ?_⟩
    rw [Finset.set_biUnion_insert] at ht
    rcases ht with ht | ht | ht
    exacts [.inl (.inl ht), .inr ht.1, .inl (.inr ht)]

/-- The curves of a periodic family carry a vector field that is nowhere tangent to an immersed
member. -/
theorem exists_framing (hE : finrank ℝ E = 3) {b : ℝ × ℝ → TangentBundle I M}
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ b) (hper : ∀ s, Periodic (fun t => b (s, t)) 1)
    {s₀ : ℝ} (himm : ∀ t, curveVelocity I (fun u => (b (s₀, u)).proj) t ≠ 0) :
    ∃ b' : ℝ × ℝ → TangentBundle I M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ b' ∧
      (∀ s, Periodic (fun t => b' (s, t)) 1) ∧ (∀ p, (b' p).proj = (b p).proj) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        LinearIndependent ℝ ![curveVelocity I (fun u => (b' (s₀, u)).proj) t, (b' (s₀, t)).2] := by
  obtain ⟨b', h1, h2, h3, -, h4⟩ := exists_framing_extend hE hb hper himm (D := ∅) isClosed_empty
    (fun _ _ h => h) fun _ h => h.elim
  exact ⟨b', h1, h2, h3, h4⟩

variable [T2Space M] {n : ℕ}

/-- Near a time at which a family of closed curves is embedded, vector fields along it make all
members framed links. -/
theorem exists_framed_near (hE : finrank ℝ E = 3) {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) {s₀ : ℝ}
    (hemb : ∀ i t, IsEmbeddedAt I Φ (i, s₀, t)) :
    ∃ Ψ : Fin n → ℝ × ℝ → TangentBundle I M, (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Ψ i)) ∧
      (∀ i p, (Ψ i p).proj = (Φ i p).proj) ∧
      ∀ᶠ s in 𝓝 s₀, IsFramedLinkBand fun i t => Ψ i (s, t) := by
  choose Ψ hΨ hΨper hproj hind using fun i =>
    exists_framing hE (hΦ i) (hper i) (s₀ := s₀) fun t => (hemb i t).1
  refine ⟨Ψ, hΨ, hproj, eventually_isFramedLinkBand isOpen_univ (G := Ψ)
    (fun i => (hΨ i).contMDiffOn) (fun i s _ => hΨper i s) trivial ?_⟩
  refine IsBandOn.isFramedLinkBand (fun i => (hΨ i).comp
    (contDiff_const.prodMk contDiff_id).contMDiff) (fun i => hΨper i s₀)
    ⟨hind, fun i j a _ c _ e => ?_⟩
  rw [hproj, hproj] at e
  exact (hemb i a).2 j c e

end Canon.Skein
