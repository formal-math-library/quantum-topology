/-
A curve moved to minimal position with a fixed minimal family.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Filled.CurveParam
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Minimal position relative to a fixed family

Let a minimal family of curves of a closed surface be given.  A curve that is not null-homotopic
is freely homotopic up to direction to a curve generic to the family and in minimal position with
each of its members, the family itself not moved: while the curve returns on a member it is
surgered along the parallel of the return, on the side which loses the first of the two crossings.
In particular a curve which can be made disjoint from each member separately can be made disjoint
from all of them at once.

## Main results

* `NormalSurfaces.Conjugacy.exists_fewer_crossings_fixed`: the surgery step.
* `NormalSurfaces.Conjugacy.exists_homotopic_isMinimalWith`: relative minimal position.
* `NormalSurfaces.Conjugacy.exists_homotopic_disjoint`: relative disjointness.
-/

noncomputable section

open Set Function Filter Topology Canon Surface
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [IsManifold (𝓡 2) ∞ F] in
/-- Near a crossing of the core of a band a curve meets each parallel at most once. -/
theorem exists_nhds_subsingleton_parallel {f : ℝ × ℝ → F} (hf : IsAnnularBand (𝓡 2) f)
    {g : SimpleClosedCurve (𝓡 2) F} (hg : (hf.parallel 0).IsTransverse g) {z : F}
    (hzb : z ∈ (hf.parallel 0).range) (hzg : z ∈ g.range) :
    ∃ W ∈ 𝓝 z, ∀ s, (W ∩ g.range ∩ (hf.parallel s).range).Subsingleton := by
  obtain ⟨u, rfl⟩ := hzg
  obtain ⟨hzr, hz0⟩ := hf.mem_range_parallel_iff.1 hzb
  set y := fun v => bandHeight f (g v) with hy
  have hd : HasStrictDerivAt y (deriv y u) u :=
    (hf.contDiffAt_height_comp g hzr).hasStrictDerivAt (by simp)
  have hne : deriv y u ≠ 0 := (hf.isTransverse_parallel_iff g 0).1 hg u hzr hz0
  obtain ⟨r, hr, hinj⟩ := Metric.eventually_nhds_iff.1 (hd.eventually_left_inverse hne)
  obtain ⟨W, hW, hWp⟩ := exists_nhds_exists_param g u hr
  refine ⟨W, hW, fun s => ?_⟩
  rintro _ ⟨⟨hxW, hxg⟩, hxs⟩ _ ⟨⟨hx'W, hx'g⟩, hx's⟩
  obtain ⟨v, hv, rfl⟩ := hWp _ hxW hxg
  obtain ⟨v', hv', rfl⟩ := hWp _ hx'W hx'g
  have e₁ : y v = s := (hf.mem_range_parallel_iff.1 hxs).2
  have e₂ : y v' = s := (hf.mem_range_parallel_iff.1 hx's).2
  have h₁ := hinj hv
  have h₂ := hinj hv'
  rw [e₁] at h₁
  rw [e₂] at h₂
  exact congrArg g.toFun (h₁.symm.trans h₂)

/-- An arc of a near parallel, slightly lengthened, meets a curve at most as often as the closed
arc of the core. -/
theorem exists_eventually_ncard_inter_parallel_arc (o : ManifoldOrientation (𝓡 2) F)
    {f : ℝ × ℝ → F} (hf : IsAnnularBand (𝓡 2) f) {g : SimpleClosedCurve (𝓡 2) F}
    (hg : (hf.parallel 0).IsTransverse g) {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) :
    ∃ η > 0, ∀ᶠ s in 𝓝 (0 : ℝ),
      (g.range ∩ (fun t => f (t, s)) '' Icc (t₀ - η) (t₁ + η)).Finite ∧
      (g.range ∩ (fun t => f (t, s)) '' Icc (t₀ - η) (t₁ + η)).ncard ≤
        (g.range ∩ (hf.parallel 0).toFun '' Icc t₀ t₁).ncard := by
  set P := g.range ∩ (hf.parallel 0).toFun '' Icc t₀ t₁ with hP
  have hPfin : P.Finite := (finite_inter_range o hg).subset fun z hz =>
    ⟨image_subset_range _ _ hz.2, hz.1⟩
  choose! W hW hWs using fun z (hz : z ∈ P) =>
    exists_nhds_subsingleton_parallel hf hg (image_subset_range _ _ hz.2) hz.1
  have hgc : IsClosed g.range := g.isCompact_range.isClosed
  set V : Set (ℝ × ℝ) := {q | f q ∈ g.range → ∃ z ∈ P, f q ∈ W z} with hV
  have hcover : ∀ t ∈ Icc t₀ t₁, V ∈ 𝓝 ((t, 0) : ℝ × ℝ) := by
    intro t ht
    by_cases htg : f (t, 0) ∈ g.range
    · have hzP : f (t, 0) ∈ P := ⟨htg, t, ht, rfl⟩
      filter_upwards [hf.contMDiff.continuous.continuousAt.preimage_mem_nhds (hW _ hzP)]
        with q hq using fun _ => ⟨_, hzP, hq⟩
    · filter_upwards [hf.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (hgc.isOpen_compl.mem_nhds htg)] with q hq using fun h => absurd h hq
  obtain ⟨U, hU, hIU, hUV⟩ := (mem_nhdsSet_iff_exists).1 (mem_nhdsSet_iff_forall.2
    fun q (hq : q ∈ Icc t₀ t₁ ×ˢ ({0} : Set ℝ)) => by
      obtain ⟨hq₁, hq₂⟩ := hq
      rw [show q = (q.1, 0) from Prod.ext rfl hq₂]
      exact hcover _ hq₁)
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open
    hU hIU
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ)] with s hs
  set S := g.range ∩ (fun t => f (t, s)) '' Icc (t₀ - δ / 2) (t₁ + δ / 2) with hS
  have hsW : ∀ x ∈ S, ∃ z ∈ P, x ∈ W z := by
    rintro _ ⟨hxg, t, ht, rfl⟩
    have hmem : ((t, s) : ℝ × ℝ) ∈ V := by
      refine hUV (hδU (Metric.mem_thickening_iff.2 ⟨(max t₀ (min t t₁), 0),
        ⟨⟨le_max_left _ _, max_le h (min_le_right _ _)⟩, rfl⟩, ?_⟩))
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      refine ⟨?_, ?_⟩
      · rw [abs_lt]
        rcases le_total t t₀ with h' | h'
        · rw [max_eq_left ((min_le_left _ _).trans h')]; constructor <;> linarith [ht.1]
        · rcases le_total t t₁ with h'' | h''
          · rw [min_eq_left h'', max_eq_right h']; constructor <;> linarith
          · rw [min_eq_right h'', max_eq_right h]; constructor <;> linarith [ht.2]
      · rw [Metric.mem_ball, Real.dist_eq] at hs
        exact hs.trans (half_lt_self hδ)
    exact hmem hxg
  choose! φ hφP hφW using hsW
  have hinj : InjOn φ S := by
    intro x hx x' hx' he
    exact hWs _ (hφP x hx) s ⟨⟨hφW x hx, hx.1⟩, image_subset_range _ _ hx.2⟩
      ⟨⟨he ▸ hφW x' hx', hx'.1⟩, image_subset_range _ _ hx'.2⟩
  have hfin : S.Finite := Set.Finite.of_injOn (fun x hx => hφP x hx) hinj hPfin
  exact ⟨hfin, ncard_le_ncard_of_injOn φ hφP hinj hPfin⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- An arc of a curve of less than a period which carries no more points of a curve than an arc
without inner crossings has no inner crossing itself. -/
theorem notMem_range_of_ncard_le {A b b' : SimpleClosedCurve (𝓡 2) F} {φ₀ φ₁ ψ₀ ψ₁ : ℝ}
    {S : Set F} (hfree : ∀ t ∈ Ioo φ₀ φ₁, b t ∉ A.range) (hS : S.Finite)
    (hcard : S.ncard ≤ (A.range ∩ b.toFun '' Icc φ₀ φ₁).ncard)
    (hsub : A.range ∩ b'.toFun '' Icc ψ₀ ψ₁ ⊆ S) (h₀ : b' ψ₀ ∈ A.range) (h₁ : b' ψ₁ ∈ A.range)
    (hψ : ψ₀ < ψ₁) (hψ' : ψ₁ < ψ₀ + 1) : ∀ t ∈ Ioo ψ₀ ψ₁, b' t ∉ A.range := by
  intro t ht htA
  have hinj : InjOn b'.toFun (Ico ψ₀ (ψ₀ + 1)) := b'.injOn_Ico ψ₀
  have m₀ : ψ₀ ∈ Ico ψ₀ (ψ₀ + 1) := ⟨le_rfl, by linarith⟩
  have m₁ : ψ₁ ∈ Ico ψ₀ (ψ₀ + 1) := ⟨hψ.le, hψ'⟩
  have mt : t ∈ Ico ψ₀ (ψ₀ + 1) := ⟨ht.1.le, ht.2.trans hψ'⟩
  have h3 : ({b' ψ₀, b' t, b' ψ₁} : Set F).ncard = 3 := ncard_eq_three.2 ⟨_, _, _,
    fun e => ht.1.ne (hinj m₀ mt e), fun e => hψ.ne (hinj m₀ m₁ e),
    fun e => ht.2.ne (hinj mt m₁ e), rfl⟩
  have h2 : (A.range ∩ b.toFun '' Icc φ₀ φ₁).ncard ≤ 2 := by
    refine (ncard_le_ncard (t := {b φ₀, b φ₁}) ?_).trans ?_
    · rintro _ ⟨hzA, u, hu, rfl⟩
      rcases hu.1.eq_or_lt with h | h
      · exact .inl (by rw [h])
      rcases hu.2.eq_or_lt with h' | h'
      · exact .inr (by rw [h']; exact mem_singleton _)
      · exact absurd hzA (hfree u ⟨h, h'⟩)
    · exact (ncard_insert_le _ _).trans (by rw [ncard_singleton])
  have hsub' : ({b' ψ₀, b' t, b' ψ₁} : Set F) ⊆ S := by
    rintro z (rfl | rfl | rfl)
    exacts [hsub ⟨h₀, ψ₀, left_mem_Icc.2 hψ.le, rfl⟩, hsub ⟨htA, t, Ioo_subset_Icc_self ht, rfl⟩,
      hsub ⟨h₁, ψ₁, right_mem_Icc.2 hψ.le, rfl⟩]
  have := ncard_le_ncard hsub' hS
  omega

/-- The estimate of an arc of parallels holds for finitely many curves with one lengthening, as
short as desired. -/
theorem exists_eventually_ncard_inter_parallel_arcs (o : ManifoldOrientation (𝓡 2) F)
    {f : ℝ × ℝ → F} (hf : IsAnnularBand (𝓡 2) f) {κ : Type*} [Finite κ]
    {g : κ → SimpleClosedCurve (𝓡 2) F} (hg : ∀ k, (hf.parallel 0).IsTransverse (g k))
    {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) {c : ℝ} (hc : 0 < c) :
    ∃ μ > 0, μ < c ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ k,
      ((g k).range ∩ (fun t => f (t, s)) '' Icc (t₀ - μ) (t₁ + μ)).Finite ∧
      ((g k).range ∩ (fun t => f (t, s)) '' Icc (t₀ - μ) (t₁ + μ)).ncard ≤
        ((g k).range ∩ (hf.parallel 0).toFun '' Icc t₀ t₁).ncard := by
  choose η hη hev using fun k => exists_eventually_ncard_inter_parallel_arc o hf (hg k) h
  have hμ : ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ < c ∧ ∀ k, μ < η k :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((gt_mem_nhds hc).and (eventually_all.2 fun k => gt_mem_nhds (hη k)))
  obtain ⟨μ, ⟨hμc, hμη⟩, hμ0⟩ := (hμ.and self_mem_nhdsWithin).exists
  refine ⟨μ, hμ0, hμc, (eventually_all.2 hev).mono fun s hs k => ?_⟩
  have hsub : (g k).range ∩ (fun t => f (t, s)) '' Icc (t₀ - μ) (t₁ + μ) ⊆
      (g k).range ∩ (fun t => f (t, s)) '' Icc (t₀ - η k) (t₁ + η k) :=
    inter_subset_inter_right _ (image_mono (Icc_subset_Icc (by linarith [hμη k])
      (by linarith [hμη k])))
  exact ⟨(hs k).1.subset hsub, (ncard_le_ncard hsub (hs k).1).trans (hs k).2⟩

/-- The parallels near the core of a band avoid the crossings of the other members of a
minimal family. -/
theorem eventually_disjoint_crossings_parallel (o : ManifoldOrientation (𝓡 2) F) {ι : Type*}
    [Finite ι] {d : ι → SimpleClosedCurve (𝓡 2) F} (hd : SimpleClosedCurve.IsMinimalFamily d)
    {i : ι} {f : ℝ × ℝ → F} (hf : IsAnnularBand (𝓡 2) f) (hfb : hf.parallel 0 = d i) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j k, j ≠ i → k ≠ i → j ≠ k →
      Disjoint ((d j).range ∩ (d k).range) (hf.parallel s).range := by
  refine eventually_all.2 fun j => eventually_all.2 fun k => ?_
  by_cases hjk : j = i ∨ k = i ∨ j = k
  · exact .of_forall fun s h h' h'' => absurd hjk (by tauto)
  push Not at hjk
  obtain ⟨hj, hk, hjk⟩ := hjk
  refine ((eventually_all_finite (finite_inter_range o (hd.transverse hjk))).2 fun z hz =>
    show ∀ᶠ s in 𝓝 (0 : ℝ), z ∉ (hf.parallel s).range from ?_).mono fun s h _ _ _ =>
      disjoint_left.2 h
  have hzb : z ∉ (d i).range := fun h =>
    disjoint_left.1 (hd.triple j k i hjk (Ne.symm hj) (Ne.symm hk)) hz h
  by_cases hz' : z ∈ range f
  · filter_upwards [eventually_ne_nhds (show (0 : ℝ) ≠ bandHeight f z from fun h0 =>
      hzb (hfb ▸ hf.mem_range_parallel_iff.2 ⟨hz', h0.symm⟩))] with r hr hmem
    exact hr (hf.mem_range_parallel_iff.1 hmem).2.symm
  · exact .of_forall fun r h => hz' (hf.mem_range_parallel_iff.1 h).1

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Near a parameter of a curve a lift of the band meets the lift of the curve, and a parallel of
the band close to the core crosses the curve there at the height of the parallel. -/
theorem exists_nhds_band_preimage {E : Type} [TopologicalSpace E] {p : E → F}
    {f : ℝ × ℝ → F} (hf : IsAnnularBand (𝓡 2) f) {L : C(ℝ × ℝ, E)} (hL : IsLocalHomeomorph L)
    (hLp : ∀ q, p (L q) = f q) {A : SimpleClosedCurve (𝓡 2) F} {Â : C(ℝ, E)}
    (hÂ : ∀ t, p (Â t) = A t) {x φ μ : ℝ} (hμ : 0 < μ) (he : L (φ, 0) = Â x) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ s, A (x + τ) ∈ (hf.parallel s).range →
      ∃ ψ, |ψ - φ| < μ ∧ L (ψ, s) = Â (x + τ) := by
  have hn := hL.map_nhds_eq ((φ, 0) : ℝ × ℝ) ▸
    image_mem_map (Metric.ball_mem_nhds ((φ, 0) : ℝ × ℝ) hμ)
  rw [he] at hn
  have ht : Tendsto (fun τ => Â (x + τ)) (𝓝 0) (𝓝 (Â x)) :=
    (Â.continuous.comp (continuous_const.add continuous_id)).tendsto' 0 _ (by simp)
  filter_upwards [ht.eventually_mem hn] with τ ⟨q, hq, hLq⟩ s hs
  have hfq : f q = A (x + τ) := by rw [← hLp, hLq, hÂ]
  have hqs : q = (q.1, s) := Prod.ext rfl (by
    rw [← hf.bandHeight_apply q, hfq]; exact (hf.mem_range_parallel_iff.1 hs).2)
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hq
  exact ⟨q.1, hq.1, hqs ▸ hLq⟩

/-- A return of a curve on the core of a band, continued to a parallel on the side where the
curve enters: the two ends move only a little, and the shortened segment keeps the crossings of
the closed segment with the core but the first. -/
theorem exists_shifted_return (o : ManifoldOrientation (𝓡 2) F) {E : Type} [TopologicalSpace E]
    {p : E → F} {f : ℝ × ℝ → F} (hf : IsAnnularBand (𝓡 2) f) {L : C(ℝ × ℝ, E)}
    (hL : IsLocalHomeomorph L) (hLp : ∀ q, p (L q) = f q) {A : SimpleClosedCurve (𝓡 2) F}
    (hA : (hf.parallel 0).IsTransverse A) {Â : C(ℝ, E)} (hÂ : ∀ t, p (Â t) = A t)
    {x₀ x₁ φ₀ φ₁ : ℝ} (hx : x₀ < x₁) (hx' : x₁ < x₀ + 1) (he₀ : L (φ₀, 0) = Â x₀)
    (he₁ : L (φ₁, 0) = Â (x₁ - 1)) {P : ℝ → Prop} (hP : ∀ᶠ s in 𝓝 0, P s)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) :
    ∃ s y₀ y₁ ψ₀ ψ₁, s ≠ 0 ∧ P s ∧ (hf.parallel s).IsTransverse A ∧
      x₀ < y₀ ∧ y₀ < y₁ ∧ y₁ < y₀ + 1 ∧ |y₀ - x₀| < ρ ∧ |y₁ - x₁| < ρ ∧
      |ψ₀ - φ₀| < μ ∧ |ψ₁ - φ₁| < μ ∧ L (ψ₀, s) = Â y₀ ∧ L (ψ₁, s) = Â (y₁ - 1) ∧
      A.toFun '' Ioo y₀ y₁ ∩ (hf.parallel 0).range ⊆ A.toFun '' Ioc x₀ x₁ := by
  have hper : ∀ t, A (t - 1) = A t := fun t => A.periodic.sub_eq t
  have hA₀ : A x₀ ∈ (hf.parallel 0).range := ⟨φ₀, by rw [← hÂ, ← he₀, hLp]; rfl⟩
  have hA₁ : A x₁ ∈ (hf.parallel 0).range := ⟨φ₁, by rw [← hper, ← hÂ, ← he₁, hLp]; rfl⟩
  obtain ⟨θ, hθ, hθ1, hgap⟩ := exists_crossing_gap_Icc o hA x₀ x₁
  obtain ⟨ρ', hρ', hball⟩ := Metric.eventually_nhds_iff.1
    ((exists_nhds_band_preimage hf hL hLp hÂ hμ he₀).and
      (exists_nhds_band_preimage hf hL hLp hÂ hμ he₁))
  set η := min (min (min ρ ρ') θ) ((x₁ - x₀) / 2) with hη
  obtain ⟨δ, hδ, hcont⟩ := hf.exists_continuation hA (η₀ := η)
    (lt_min (lt_min (lt_min hρ hρ') hθ) (by linarith))
  obtain ⟨θ', hθ', hsmall⟩ := Metric.eventually_nhds_iff.1
    (((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually (gt_mem_nhds hδ)).and hP)
  have hder : deriv (fun t => bandHeight f (A t)) x₀ ≠ 0 :=
    (hf.isTransverse_parallel_iff A 0).1 hA x₀ (hf.mem_range_parallel_iff.1 hA₀).1
      (hf.mem_range_parallel_iff.1 hA₀).2
  obtain ⟨s, hs0, hsθ, hsign⟩ : ∃ s, s ≠ 0 ∧ |s| < θ' ∧
      0 < s * deriv (fun t => bandHeight f (A t)) x₀ := by
    have habs : |(θ' / 2)| < θ' := by rw [abs_of_pos (half_pos hθ')]; linarith
    rcases hder.lt_or_gt with h | h
    · exact ⟨-(θ' / 2), by simp [hθ'.ne'], by rwa [abs_neg],
        mul_pos_of_neg_of_neg (by linarith) h⟩
    · exact ⟨θ' / 2, (half_pos hθ').ne', habs, mul_pos (half_pos hθ') h⟩
  obtain ⟨hsδ, hPs⟩ := hsmall (show dist s 0 < θ' by rwa [Real.dist_eq, sub_zero])
  obtain ⟨hsA, τ, hτ, -⟩ := hcont s hsδ
  obtain ⟨hy₀, hτ₀, hτs, -⟩ := hτ x₀ hA₀
  obtain ⟨hy₁, hτ₁, -, -⟩ := hτ x₁ hA₁
  have hτpos : 0 < τ x₀ := (mul_pos_iff_of_pos_left hsign).1 (hτs hs0)
  simp only [hη, lt_min_iff] at hτ₀ hτ₁
  obtain ⟨ψ₀, hψ₀, hL₀⟩ :=
    (hball (show dist (τ x₀) 0 < ρ' by rw [Real.dist_eq, sub_zero]; exact hτ₀.1.1.2)).1 s hy₀
  obtain ⟨ψ₁, hψ₁, hL₁⟩ :=
    (hball (show dist (τ x₁) 0 < ρ' by rw [Real.dist_eq, sub_zero]; exact hτ₁.1.1.2)).2 s
      (by rwa [show x₁ - 1 + τ x₁ = x₁ + τ x₁ - 1 by ring, hper])
  obtain ⟨hτ₀l, hτ₀r⟩ := abs_lt.1 hτ₀.2
  obtain ⟨hτ₁l, hτ₁r⟩ := abs_lt.1 hτ₁.2
  obtain ⟨-, hτ₁θ⟩ := abs_lt.1 hτ₁.1.2
  have hy' : x₁ + τ x₁ < x₀ + τ x₀ + 1 := by
    by_contra! h
    have := (hgap (x₀ + 1) ⟨⟨by linarith, by linarith⟩,
      show A (x₀ + 1) ∈ _ from (A.periodic x₀).symm ▸ hA₀⟩).2 hx'
    linarith
  refine ⟨s, x₀ + τ x₀, x₁ + τ x₁, ψ₀, ψ₁, hs0, hPs, hsA, by linarith, by linarith, hy',
    by simpa using hτ₀.1.1.1, by simpa using hτ₁.1.1.1, hψ₀, hψ₁, hL₀,
    hL₁.trans (congrArg Â (by ring)), ?_⟩
  rintro _ ⟨⟨t, ht, rfl⟩, htb⟩
  obtain ⟨-, h₁⟩ := hgap t ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, htb⟩
  exact ⟨t, ⟨by linarith [ht.1], not_lt.1 fun h => by linarith [h₁ h, ht.2]⟩, rfl⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The half-open segment of a curve misses one of its crossings with a set. -/
theorem ncard_inter_image_Ioc_lt {A : SimpleClosedCurve (𝓡 2) F} {B : Set F} {x₀ x₁ : ℝ}
    (hfin : (A.range ∩ B).Finite) (hx' : x₁ < x₀ + 1) (h₀ : A x₀ ∈ B) :
    (A.toFun '' Ioc x₀ x₁ ∩ B).ncard < (A.range ∩ B).ncard := by
  refine ncard_lt_ncard ⟨inter_subset_inter_left _ (image_subset_range _ _), fun h => ?_⟩ hfin
  obtain ⟨t, htI, hta⟩ := (h ⟨⟨x₀, rfl⟩, h₀⟩).1
  linarith [A.injOn_Ico x₀ ⟨le_rfl, by linarith⟩ ⟨htI.1.le, htI.2.trans_lt hx'⟩ hta.symm, htI.1]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The shortened segment and the surgery arc meet another curve at most as often as the curve
itself, once the surgery arc is bounded by the complementary segment. -/
theorem ncard_inter_union_le {A g : SimpleClosedCurve (𝓡 2) F} {S T : Set F} {x₀ x₁ y₀ y₁ n : ℝ}
    (hfin : (g.range ∩ A.range).Finite) (hx : x₀ < x₁) (hx' : x₁ < x₀ + 1) (hy₀ : x₀ < y₀)
    (hy₁ : |y₁ - x₁| ≤ n) (hoff : ∀ t, |t - x₁| ≤ n → A t ∉ g.range) (hT : T.Finite)
    (hS : S ∩ g.range ⊆ T)
    (hTn : T.ncard ≤ (g.range ∩ A.toFun '' Ioo (x₁ - 1) x₀).ncard) :
    ((A.toFun '' Ioo y₀ y₁ ∪ S) ∩ g.range).ncard ≤ (A.range ∩ g.range).ncard := by
  have hAarc : A.toFun '' Ioo y₀ y₁ ∩ g.range ⊆ g.range ∩ A.toFun '' Ioo x₀ x₁ := by
    rintro _ ⟨⟨t, ht, rfl⟩, htj⟩
    refine ⟨htj, t, ⟨by linarith [ht.1], ?_⟩, rfl⟩
    by_contra! h
    exact hoff t (le_trans (by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [ht.2])]
      linarith [ht.2]) hy₁) htj
  have hsub : ∀ I : Set ℝ, g.range ∩ A.toFun '' I ⊆ g.range ∩ A.range := fun I =>
    inter_subset_inter_right _ (image_subset_range _ _)
  rw [union_inter_distrib_right]
  refine (ncard_union_le _ _).trans ((add_le_add (ncard_le_ncard hAarc (hfin.subset (hsub _)))
    ((ncard_le_ncard hS hT).trans hTn)).trans ?_)
  rw [← ncard_union_eq
    (show Disjoint (g.range ∩ A.toFun '' Ioo x₀ x₁) (g.range ∩ A.toFun '' Ioo (x₁ - 1) x₀) from
      disjoint_left.2 fun z ⟨_, t, ht, htz⟩ ⟨_, t', ht', htz'⟩ => by
      linarith [ht.1, ht'.2, A.injOn_Ico (x₁ - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        ⟨ht'.1.le, by linarith [ht'.2]⟩ (htz.trans htz'.symm)])
    (hfin.subset (hsub _)) (hfin.subset (hsub _)), inter_comm A.range]
  exact ncard_le_ncard (union_subset (hsub _) (hsub _)) hfin

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The image of a closed segment meets a set as its interior does when its ends avoid the set. -/
theorem inter_image_Icc_eq_of_notMem {b : SimpleClosedCurve (𝓡 2) F} {B : Set F} {φ₀ φ₁ : ℝ}
    (h₀ : b φ₀ ∉ B) (h₁ : b φ₁ ∉ B) :
    B ∩ b.toFun '' Icc φ₀ φ₁ = B ∩ b.toFun '' Ioo φ₀ φ₁ := by
  refine subset_antisymm ?_ (inter_subset_inter_right _ (image_mono Ioo_subset_Icc_self))
  rintro _ ⟨hzj, u, hu, rfl⟩
  rcases hu.1.eq_or_lt with rfl | h
  · exact absurd hzj h₀
  rcases hu.2.eq_or_lt with rfl | h'
  · exact absurd hzj h₁
  · exact ⟨hzj, u, ⟨h, h'⟩, rfl⟩

variable [ConnectedSpace F]

/-- The surgery of a curve along an arc of a parallel gives a curve generic to a family, on
which the crossings with each member are those of the two arcs. -/
theorem exists_surgery_isGenericTo (o : ManifoldOrientation (𝓡 2) F) {E : Type}
    [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → F}
    (hp : IsCoveringMap p) (hps : Surjective p) {ι : Type*} [Finite ι]
    {d : ι → SimpleClosedCurve (𝓡 2) F} {i : ι} {A b : SimpleClosedCurve (𝓡 2) F}
    (hAd : A.IsGenericTo d) (hbi : Disjoint b.range (d i).range)
    (hbd : ∀ j, j ≠ i → b.IsTransverse (d j) ∧
      ∀ k, k ≠ i → j ≠ k → Disjoint ((d j).range ∩ (d k).range) b.range)
    (hAb : A.IsTransverse b) {β Â : C(ℝ, E)} (hβ : ∀ t, p (β t) = b t)
    (hÂ : ∀ t, p (Â t) = A t) {y₀ y₁ ψ₀ ψ₁ : ℝ} (hy : y₀ < y₁) (hy' : y₁ < y₀ + 1)
    (hψ : ψ₀ < ψ₁) (hψ' : ψ₁ < ψ₀ + 1) (he₀ : β ψ₀ = Â y₀) (he₁ : β ψ₁ = Â (y₁ - 1))
    (hfree : ∀ t ∈ Ioo ψ₀ ψ₁, b t ∉ A.range)
    (hoff : ∀ j, j ≠ i → A y₀ ∉ (d j).range ∧ A y₁ ∉ (d j).range) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.IsGenericTo d ∧ γ.IsHomotopicTo A ∧
      ∀ j, γ.range ∩ (d j).range =
        (A.toFun '' Ioo y₀ y₁ ∪ b.toFun '' Ioo ψ₀ ψ₁) ∩ (d j).range := by
  set K := ⋃ j, (d j).range
  have hK : IsClosed K := isClosed_iUnion_of_finite fun j => (d j).isCompact_range.isClosed
  have hjK : ∀ j, (d j).range ⊆ K := subset_iUnion fun j => (d j).range
  have hb₀ : A y₀ = b ψ₀ := by rw [← hÂ, ← he₀, hβ]
  have hb₁ : A y₁ = b ψ₁ := by rw [← A.periodic.sub_eq y₁, ← hÂ, ← he₁, hβ]
  have hoffK : ∀ {y ψ}, A y = b ψ → (∀ j, j ≠ i → A y ∉ (d j).range) → A y ∉ K := by
    intro y ψ e h hxK
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxK
    rcases eq_or_ne j i with rfl | hji
    exacts [disjoint_left.1 hbi ⟨ψ, e.symm⟩ hj, h j hji hj]
  obtain ⟨γ, -, hγK, hγt, jz, hjz, hγA, -⟩ := exists_surgery_loopHomotopic_pow o isOpen_univ
    (subset_univ A.range) (subset_univ b.range) hAb hp hps hβ hÂ (m := 1) hy hy' hψ hψ'
    he₀ (by simpa using he₁) hfree hK (hoffK hb₀ fun j hj => (hoff j hj).1)
    (hoffK hb₁ fun j hj => (hoff j hj).2)
  have hres : ∀ j, γ.range ∩ (d j).range =
      (A.toFun '' Ioo y₀ y₁ ∪ b.toFun '' Ioo ψ₀ ψ₁) ∩ (d j).range := fun j => by
    have := congrArg (· ∩ (d j).range) hγK
    simpa only [inter_assoc, inter_eq_right.2 (hjK j)] using this
  refine ⟨γ, ⟨fun j => ?_, fun j k hjk => disjoint_left.2 fun z hz hzk => ?_⟩, ?_, hres⟩
  · refine hγt _ (hjK j) (hAd.transverse j) ?_
    rcases eq_or_ne j i with rfl | hj
    exacts [SimpleClosedCurve.isTransverse_of_disjoint hbi, (hbd j hj).1]
  · rcases ((hres j).subset hz).1 with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩
    · exact disjoint_left.1 (hAd.triple j k hjk) ⟨⟨t, rfl⟩, hz.2⟩ hzk
    · rcases eq_or_ne j i with rfl | hj
      · exact disjoint_left.1 hbi ⟨t, rfl⟩ hz.2
      rcases eq_or_ne k i with rfl | hk
      · exact disjoint_left.1 hbi ⟨t, rfl⟩ hzk
      · exact disjoint_left.1 ((hbd j hj).2 k hk hjk) ⟨hz.2, hzk⟩ ⟨t, rfl⟩
  · rw [Int.natAbs_one] at hjz
    obtain rfl | rfl := show jz = 1 ∨ jz = -1 by omega
    exacts [⟨1, .inl rfl, by simpa using hγA⟩, ⟨-1, .inr rfl, by simpa using hγA⟩]

/-- The return of a curve on a member of a minimal family, moved to a parallel and surgered. -/
theorem exists_fewer_crossings_of_return (o : ManifoldOrientation (𝓡 2) F) {E : Type}
    [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → F}
    (hp : IsCoveringMap p) (hps : Surjective p) {ι : Type*} [Fintype ι]
    {d : ι → SimpleClosedCurve (𝓡 2) F} (hd : SimpleClosedCurve.IsMinimalFamily d) {i : ι}
    {A : SimpleClosedCurve (𝓡 2) F} (hA : A.IsGenericTo d) {β Â : C(ℝ, E)}
    (hβ : ∀ t, p (β t) = d i t) (hÂ : ∀ t, p (Â t) = A t) {φ₀ φ₁ x₀ x₁ : ℝ} (hφ : φ₀ < φ₁)
    (hφ' : φ₁ < φ₀ + 1) (hfree : ∀ t ∈ Ioo φ₀ φ₁, d i t ∉ A.range) (hx : x₀ < x₁)
    (hx' : x₁ < x₀ + 1) (he₀ : β φ₀ = Â x₀) (he₁ : β φ₁ = Â (x₁ - 1)) :
    ∃ a' : SimpleClosedCurve (𝓡 2) F, a'.IsGenericTo d ∧ a'.IsHomotopicTo A ∧
      ∑ j, (a'.range ∩ (d j).range).ncard < ∑ j, (A.range ∩ (d j).range).ncard := by
  classical
  have hA₀ : A x₀ = d i φ₀ := by rw [← hÂ, ← he₀, hβ]
  have hA₁ : A x₁ = d i φ₁ := by rw [← A.periodic.sub_eq x₁, ← hÂ, ← he₁, hβ]
  have hend : ∀ {x φ}, A x = d i φ → ∀ j, j ≠ i → d i φ ∉ (d j).range := fun {x φ} e j hji h =>
    disjoint_left.1 (hA.triple i j (Ne.symm hji)) ⟨⟨x, e⟩, φ, rfl⟩ h
  obtain ⟨f, hf, hfb, -⟩ := exists_annularBand_subset o isOpen_univ (subset_univ (d i).range)
  have hf0 : ∀ t, f (t, 0) = d i t := fun t => by rw [← hfb]; rfl
  obtain ⟨L, ⟨hL0, hLf⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨f, hf.contMDiff.continuous⟩ ((0, 0) : ℝ × ℝ) (β 0) (by rw [hβ]; exact (hf0 0).symm)
  have hLp : ∀ q, p (L q) = f q := congrFun hLf
  have hLβ : ∀ t, L (t, 0) = β t := congrFun (hp.eq_of_comp_eq
    (L.continuous.comp (Continuous.prodMk_left _)) β.continuous
    (funext fun t => by simp [hLp, hβ, hf0]) 0 hL0)
  have hLh : IsLocalHomeomorph L := IsLocalHomeomorph.of_comp
    ((show p ∘ L = f from funext hLp) ▸ hf.isLocalDiffeomorph.isLocalHomeomorph)
    hp.isLocalHomeomorph L.continuous
  have hg : ∀ k, (hf.parallel 0).IsTransverse (update d i A k) := fun k => by
    rw [hfb]
    rcases eq_or_ne k i with rfl | hk
    · simpa using (hA.transverse k).symm
    · simpa [update_of_ne hk] using hd.transverse (Ne.symm hk)
  obtain ⟨μ, hμ, hμφ, hev⟩ := exists_eventually_ncard_inter_parallel_arcs o hf hg hφ.le
    (lt_min (half_pos (sub_pos.2 hφ)) (half_pos (sub_pos.2 hφ')))
  obtain ⟨ρ, hρ, hopen⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun j =>
    show ∀ᶠ t in 𝓝 (0 : ℝ), j ≠ i → A (x₀ + t) ∉ (d j).range ∧ A (x₁ + t) ∉ (d j).range by
      by_cases hj : j = i
      · exact .of_forall fun _ h => absurd hj h
      have hop : ∀ x, A x ∉ (d j).range → ∀ᶠ t in 𝓝 (0 : ℝ), A (x + t) ∉ (d j).range := fun x h =>
        ((A.contMDiff_toFun.continuous.comp (continuous_const.add continuous_id)).tendsto' 0 (A x)
          (by simp)).eventually ((d j).isCompact_range.isClosed.isOpen_compl.mem_nhds h)
      filter_upwards [hop x₀ (hA₀ ▸ hend hA₀ j hj), hop x₁ (hA₁ ▸ hend hA₁ j hj)]
        with t h₀ h₁ _ using ⟨h₀, h₁⟩)
  have htr : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j, j ≠ i → (hf.parallel s).IsTransverse (d j) :=
    eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj =>
      (hf.eventually_ncard_eq o (hfb ▸ hd.transverse (Ne.symm hj))).mono fun s h => h.1
  obtain ⟨s, y₀, y₁, ψ₀, ψ₁, hs0, ⟨hsev, hsd, hst⟩, hsA, hxy, hy, hy', hy₀, hy₁, hψ₀, hψ₁, hL₀,
      hL₁, hseg⟩ := exists_shifted_return o hf hLh hLp (by simpa using hg i) hÂ hx hx'
    ((hLβ φ₀).trans he₀) ((hLβ φ₁).trans he₁)
    (hev.and ((eventually_disjoint_crossings_parallel o hd hf hfb).and htr)) hρ hμ
  let β' : C(ℝ, E) := ⟨fun t => L (t, s), by fun_prop⟩
  have hβ' : ∀ t, p (β' t) = hf.parallel s t := fun t => hLp (t, s)
  obtain ⟨⟨hψ₀l, hψ₀r⟩, hψ₁l, hψ₁r⟩ := abs_lt.1 hψ₀, abs_lt.1 hψ₁
  obtain ⟨hμ₀, hμ₁⟩ := lt_min_iff.1 hμφ
  have hsub : ∀ g : Set F, g ∩ (hf.parallel s).toFun '' Icc ψ₀ ψ₁ ⊆
      g ∩ (fun t => f (t, s)) '' Icc (φ₀ - μ) (φ₁ + μ) := fun g =>
    inter_subset_inter_right _ (image_mono (Icc_subset_Icc (by linarith) (by linarith)))
  have hfree' : ∀ t ∈ Ioo ψ₀ ψ₁, hf.parallel s t ∉ A.range := by
    have h := hsev i
    rw [update_self, hfb] at h
    refine notMem_range_of_ncard_le hfree h.1 h.2 (hsub _) ?_ ?_ (by linarith) (by linarith)
    exacts [⟨y₀, by rw [← hÂ, ← hL₀, hLp]; rfl⟩,
      ⟨y₁ - 1, by rw [← hÂ, ← hL₁, hLp]; rfl⟩]
  have hbb : Disjoint (hf.parallel s).range (d i).range :=
    hfb ▸ hf.disjoint_parallel hs0
  obtain ⟨γ, hγ, hγA, hres⟩ := exists_surgery_isGenericTo o hp hps hA hbb
    (fun j hj => ⟨hst j hj, fun k hk hjk => hsd j k hj hk hjk⟩) hsA.symm hβ' hÂ hy hy'
    (by linarith) (by linarith) hL₀ hL₁ hfree' fun j hj => ⟨
      by simpa using (hopen (show dist (y₀ - x₀) 0 < ρ by rwa [Real.dist_eq, sub_zero]) j hj).1,
      by simpa using (hopen (show dist (y₁ - x₁) 0 < ρ by rwa [Real.dist_eq, sub_zero]) j hj).2⟩
  have hfin : ∀ j, (A.range ∩ (d j).range).Finite := fun j => finite_inter_range o (hA.transverse j)
  have hlt : (γ.range ∩ (d i).range).ncard < (A.range ∩ (d i).range).ncard := by
    refine lt_of_le_of_lt (ncard_le_ncard ?_ ((hfin i).subset (inter_subset_inter_left _
      (image_subset_range _ _)))) (ncard_inter_image_Ioc_lt (hfin i) hx' ⟨φ₀, hA₀.symm⟩)
    rw [hres, union_inter_distrib_right, (hbb.mono_left (image_subset_range _ _)).inter_eq,
      union_empty]
    exact subset_inter (hfb ▸ hseg) inter_subset_right
  refine ⟨γ, hγ, hγA, Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, hlt⟩⟩
  rcases eq_or_ne j i with rfl | hj
  · exact hlt.le
  have h := hsev j
  rw [update_of_ne hj, hfb, inter_image_Icc_eq_of_notMem (hend hA₀ j hj) (hend hA₁ j hj)] at h
  have harc := (hd.minimal hj).ncard_inter_arc_le o (hd.transverse hj) (hA.transverse j).symm hp
    hβ hÂ hφ hφ' (y₀ := x₀) (y₁ := x₁ - 1) (by linarith) (by linarith) he₀ he₁
    (hend hA₀ j hj) (hend hA₁ j hj)
  rw [hres]
  refine ncard_inter_union_le (n := |y₁ - x₁|) (inter_comm _ (d j).range ▸ hfin j) hx hx' hxy
    le_rfl (fun t ht => ?_) h.1 ?_ (h.2.trans harc)
  · simpa using (hopen (show dist (t - x₁) 0 < ρ by
      rw [Real.dist_eq, sub_zero]; exact ht.trans_lt hy₁) j hj).2
  · rw [inter_comm]
    exact (inter_subset_inter_right _ (image_mono Ioo_subset_Icc_self)).trans (hsub _)

/-- While a generic curve that is not null-homotopic is not in minimal position with a member of
a minimal family, a homotopic generic curve crosses the family in fewer points. -/
theorem exists_fewer_crossings_fixed (o : ManifoldOrientation (𝓡 2) F) {ι : Type*} [Fintype ι]
    {d : ι → SimpleClosedCurve (𝓡 2) F} (hd : SimpleClosedCurve.IsMinimalFamily d)
    {a : SimpleClosedCurve (𝓡 2) F} (hat : a.IsGenericTo d)
    (ha : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z) {i : ι}
    (hi : ¬ (a.IsMinimalWith (d i) ∧ (d i).IsMinimalWith a)) :
    ∃ a' : SimpleClosedCurve (𝓡 2) F, a'.IsGenericTo d ∧ a'.IsHomotopicTo a ∧
      ∑ j, (a'.range ∩ (d j).range).ncard < ∑ j, (a.range ∩ (d j).range).ncard := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨E, _, p, hp, hps, _, _⟩ := exists_simplyConnected_covering (X := F)
    (exists_nhds_loops_nullhomotopic_of_model (𝓡 2) (M := F))
  obtain ⟨β, A₀, φ₀, φ₁, u, v, hβ, hA₀, hφ, hφ', hfree₀, hu, hv⟩ :=
    (SimpleClosedCurve.isMinimalWith_or_exists_return o (hat.transverse i) hp hps).resolve_left hi
  obtain ⟨A, Â, x₀, x₁, ε, hε, hAr, hAfun, hÂ, hx, hx', he₀, he₁⟩ :=
    SimpleClosedCurve.exists_segment_of_return o (hat.transverse i) hp hps ha hβ hA₀ hφ hφ' hfree₀
      hu hv
  obtain ⟨a', hgen, hhom, hlt⟩ := exists_fewer_crossings_of_return o hp hps hd
    (A := A) ⟨fun j => (hat.transverse j).of_range_eq hAr rfl, fun j k h => hAr ▸ hat.triple j k h⟩
    hβ hÂ hφ hφ' (hAr ▸ hfree₀) hx hx' he₀ he₁
  refine ⟨a', hgen, hhom.trans ⟨ε, hε, ?_⟩, hAr ▸ hlt⟩
  rw [hAfun]
  exact .refl (a.contMDiff_toFun.continuous.comp (by fun_prop))
    fun t => by
      rcases hε with rfl | rfl
      · simpa using a.periodic t
      · rw [show (-1 : ℝ) * (t + 1) = -1 * t - 1 by ring]
        exact a.periodic.sub_eq _

/-- **Relative minimal position.**  A curve that is not null-homotopic is homotopic to a curve
generic to a fixed minimal family and in minimal position with each member. -/
theorem exists_homotopic_isMinimalWith (o : ManifoldOrientation (𝓡 2) F) {ι : Type*} [Finite ι]
    {d : ι → SimpleClosedCurve (𝓡 2) F} (hd : SimpleClosedCurve.IsMinimalFamily d)
    {a : SimpleClosedCurve (𝓡 2) F} (ha : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z) :
    ∃ a' : SimpleClosedCurve (𝓡 2) F, a'.IsGenericTo d ∧ a'.IsHomotopicTo a ∧
      ∀ i, a'.IsMinimalWith (d i) ∧ (d i).IsMinimalWith a' := by
  obtain ⟨_⟩ := nonempty_fintype ι
  obtain ⟨a₀, ha₀, ha₀d⟩ := SimpleClosedCurve.exists_isGenericTo o hd.transverse a
  suffices h : ∀ k (c : SimpleClosedCurve (𝓡 2) F), c.IsGenericTo d → c.IsHomotopicTo a →
      ∑ i, (c.range ∩ (d i).range).ncard = k →
      ∃ a' : SimpleClosedCurve (𝓡 2) F, a'.IsGenericTo d ∧ a'.IsHomotopicTo a ∧
        ∀ i, a'.IsMinimalWith (d i) ∧ (d i).IsMinimalWith a' from h _ a₀ ha₀d ha₀ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro c hc hca hk
    by_cases hall : ∀ i, c.IsMinimalWith (d i) ∧ (d i).IsMinimalWith c
    · exact ⟨c, hc, hca, hall⟩
    rw [not_forall] at hall
    obtain ⟨i, hi⟩ := hall
    obtain ⟨c', hc', hcc, hlt⟩ := exists_fewer_crossings_fixed o hd hc (hca.not_null ha) hi
    exact ih _ (hk ▸ hlt) c' hc' (hcc.trans hca) rfl

omit [ConnectedSpace F] in
/-- Curves in minimal position are disjoint as soon as some curves homotopic to them are. -/
theorem disjoint_of_isMinimalWith [CompactSpace F] (o : ManifoldOrientation (𝓡 2) F)
    {a b x y : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse b) (hab : a.IsMinimalWith b)
    (ha : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z) (hx : x.IsHomotopicTo a)
    (hy : y.IsHomotopicTo b) (hxy : Disjoint x.range y.range) : Disjoint a.range b.range := by
  obtain ⟨h, hh, him⟩ := exists_isCompactlyIsotopicToId_image_iUnion_eq_of_not_loopHomotopic o
    (x := fun _ : Fin 1 => x) (y := fun _ => a)
    (fun k l hkl => absurd (Subsingleton.elim k l) hkl) (fun _ => hx.not_null ha)
    (fun k l hkl => absurd (Subsingleton.elim k l) hkl) fun _ => hx
  simp only [iUnion_const] at him
  obtain ⟨ε, hε, hyb⟩ := hy.symm
  obtain ⟨Φ, hΦ, -, h0, rfl, -⟩ := hh
  have hyc : Continuous fun t => y (ε * t) := y.contMDiff_toFun.continuous.comp (by fun_prop)
  have hψ : LoopHomotopic b.toFun fun t => Φ 1 (y (ε * t)) :=
    hyb.trans ⟨fun q => Φ q.1 (y (ε * q.2)),
      hΦ.continuous.comp (continuous_fst.prodMk (hyc.comp continuous_snd)), fun t => h0 _,
      fun t => rfl, fun s t => congrArg (Φ s) (by
        rcases hε with rfl | rfl
        · simpa using y.periodic t
        · rw [mul_add, show (-1 : ℝ) * t + -1 * 1 = -1 * t - 1 by ring]
          exact y.periodic.sub_eq _)⟩
  have hempty : Ico (0 : ℝ) 1 ∩ (fun t => Φ 1 (y (ε * t))) ⁻¹' a.range = ∅ := by
    refine eq_empty_of_forall_notMem fun t ht => ?_
    obtain ⟨z, hzx, hz⟩ := him.symm.subset ht.2
    exact disjoint_left.1 hxy hzx ⟨ε * t, ((Φ 1).injective hz).symm⟩
  have := hab _ hψ
  rw [hempty, encard_empty, nonpos_iff_eq_zero, Nat.cast_eq_zero,
    ncard_eq_zero (finite_inter_range o ht)] at this
  exact disjoint_iff_inter_eq_empty.2 this

/-- **Relative disjointness.**  A curve that can be made disjoint from each member of a fixed
minimal family separately is homotopic to a curve disjoint from all of them. -/
theorem exists_homotopic_disjoint [CompactSpace F] (o : ManifoldOrientation (𝓡 2) F) {ι : Type*}
    [Finite ι] {d : ι → SimpleClosedCurve (𝓡 2) F} (hd : SimpleClosedCurve.IsMinimalFamily d)
    {a : SimpleClosedCurve (𝓡 2) F} (ha : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z)
    (hsep : ∀ i, ∃ x y : SimpleClosedCurve (𝓡 2) F, x.IsHomotopicTo a ∧
      y.IsHomotopicTo (d i) ∧ Disjoint x.range y.range) :
    ∃ a' : SimpleClosedCurve (𝓡 2) F, a'.IsHomotopicTo a ∧
      ∀ i, Disjoint a'.range (d i).range := by
  obtain ⟨a', ha', haa, hmin⟩ := exists_homotopic_isMinimalWith o hd ha
  refine ⟨a', haa, fun i => ?_⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := hsep i
  exact disjoint_of_isMinimalWith o (ha'.transverse i) (hmin i).1 (haa.not_null ha)
    (hx.trans haa.symm) hy hxy

end NormalSurfaces.Conjugacy

end
