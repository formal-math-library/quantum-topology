import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FramingAtHit
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.GeneralFamily
import Canon.Other.Proofs.Manifold.Orientation

/-!
# A second framing beside the first

Along a framed closed curve in an oriented three-manifold there is a closed smooth field of
vectors that makes, with the velocity and the framing, a positive frame: frames with given first
two vectors are positive on a convex set of third ones, so local fields can be added up.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Three vectors as a frame of a three-dimensional space. -/
def triple (hE : finrank ℝ E = 3) (a b c : E) (k : Fin (finrank ℝ E)) : E :=
  ![a, b, c] (Fin.cast hE k)

omit [NormedSpace ℝ E] in
lemma triple_update [NormedSpace ℝ E] (hE : finrank ℝ E = 3) (a b c d : E) :
    update (triple hE a b c) (Fin.cast hE.symm 2) d = triple hE a b d := by
  funext k
  obtain ⟨j, rfl⟩ : ∃ j : Fin 3, Fin.cast hE.symm j = k := ⟨Fin.cast hE k, by simp⟩
  fin_cases j <;> simp [triple, Fin.ext_iff]

omit [FiniteDimensional ℝ E] in
lemma linearIndependent_triple_iff (hE : finrank ℝ E = 3) {a b c : E} :
    LinearIndependent ℝ (triple hE a b c) ↔ LinearIndependent ℝ ![a, b, c] :=
  linearIndependent_equiv (finCongr hE) (f := ![a, b, c])

/-- Near a point positivity of a frame is positivity of a determinant in the chart. -/
lemma exists_chart_det (hE : finrank ℝ E = 3) (o : ManifoldOrientation I M) (x : M) :
    ∃ D : E → E → E → ℝ, (Continuous fun z : E × E × E => D z.1 z.2.1 z.2.2) ∧
      (∀ a b c c' : E, ∀ r : ℝ, D a b (c + r • c') = D a b c + r * D a b c') ∧
      (∀ a b : E, LinearIndependent ℝ ![a, b] → ∃ c, 0 < D a b c) ∧
      ∀ᶠ y in 𝓝 x, y ∈ (extChartAt I x).source ∧ ∀ a b c : E,
        IsPositiveFrame (o.orient y) (triple hE a b c) ↔
          0 < D (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y a) (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y b)
            (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y c) := by
  classical
  have : Nonempty (Fin (finrank ℝ E)) := ⟨Fin.cast hE.symm 0⟩
  set B := (o.orient x).someBasis (Fintype.card_fin _)
  have hB : B.orientation = o.orient x := Orientation.someBasis_orientation _ _
  refine ⟨fun a b c => B.det (triple hE a b c), ?_, fun a b c c' r => ?_, fun a b hab => ?_, ?_⟩
  · simp only [Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i k => ?_)
    simp only [Basis.toMatrix_apply]
    refine ((B.coord i).continuous_of_finiteDimensional).comp (f := fun z : E × E × E =>
      triple hE z.1 z.2.1 z.2.2 k) ?_
    obtain ⟨j, rfl⟩ : ∃ j : Fin 3, Fin.cast hE.symm j = k := ⟨Fin.cast hE k, by simp⟩
    fin_cases j <;> simp [triple] <;> fun_prop
  · dsimp only
    rw [← triple_update hE a b c (c + r • c'), AlternatingMap.map_update_add,
      AlternatingMap.map_update_smul, triple_update, triple_update, smul_eq_mul]
  · obtain ⟨c, hc, -⟩ := exists_independent_both hE hab hab
    have hne : B.det (triple hE a b c) ≠ 0 := by
      have hli := (linearIndependent_triple_iff hE).2 hc
      exact ((B.is_basis_iff_det).1
        ⟨hli, hli.span_eq_top_of_card_eq_finrank (Fintype.card_fin _)⟩).ne_zero
    rcases hne.lt_or_gt with h | h
    · refine ⟨(-1 : ℝ) • c, ?_⟩
      dsimp only
      rw [← triple_update hE a b c ((-1 : ℝ) • c), AlternatingMap.map_update_smul, triple_update,
        smul_eq_mul]
      linarith
    · exact ⟨c, h⟩
  · filter_upwards [o.eventually_preserves x,
      (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source (I := I) x)] with y hy hs
    refine ⟨hs, fun a b c => ?_⟩
    obtain ⟨h, hiff⟩ := hy
    have hm : ∀ v : E, (tangentCoordChange I y x y) v =
        mfderiv I 𝓘(ℝ, E) (extChartAt I x) y v := fun v => by
      rw [extChartAt_source] at hs
      rw [(mdifferentiableAt_extChartAt hs).mfderiv, tangentCoordChange_def]
      simp [writtenInExtChartAt]
      rfl
    rw [hiff, ← hB, Basis.isPositiveFrame_orientation]
    refine Iff.of_eq (congrArg (fun v => 0 < B.det v) (funext fun k => ?_))
    obtain ⟨j, rfl⟩ : ∃ j : Fin 3, Fin.cast hE.symm j = k := ⟨Fin.cast hE k, by simp⟩
    show (tangentCoordChange I y x y) (triple hE a b c (Fin.cast h (Fin.cast hE.symm j))) = _
    rw [hm]
    fin_cases j <;> simp [triple] <;> rfl

/-- A framed closed curve carries a second field making a positive frame. -/
theorem exists_positive_normal (hE : finrank ℝ E = 3) (o : ManifoldOrientation I M)
    {b : ℝ → TangentBundle I M} (hb : ContMDiff 𝓘(ℝ) I.tangent ∞ b) (hper : Periodic b 1)
    (hind : ∀ t, LinearIndependent ℝ ![curveVelocity I (fun u => (b u).proj) t, (b t).2]) :
    ∃ q : ℝ → TangentBundle I M, ContMDiff 𝓘(ℝ) I.tangent ∞ q ∧ Periodic q 1 ∧
      (∀ t, (q t).proj = (b t).proj) ∧ ∀ t, IsPositiveFrame (o.orient (b t).proj)
        (triple hE (curveVelocity I (fun u => (b u).proj) t : E) ((b t).2 : E) ((q t).2 : E)) := by
  classical
  set c : ℝ → M := fun u => (b u).proj
  have hc : ContMDiff 𝓘(ℝ) I ∞ c :=
    (Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp hb
  have hcper : Periodic c 1 := fun t => congrArg TotalSpace.proj (hper t)
  have hvel : ∀ {x : M} {t : ℝ}, c t ∈ (extChartAt I x).source →
      mfderiv I 𝓘(ℝ, E) (extChartAt I x) (c t) (curveVelocity I c t) =
        deriv (extChartAt I x ∘ c) t := fun {x t} h =>
    mfderiv_extChartAt_curveVelocity ((hc t).mdifferentiableAt (by simp)) h
  -- a window around each parameter
  have hspot : ∀ a : ℝ, ∃ (r : ℝ) (_ : 0 < r) (D : E → E → E → ℝ) (v : E),
      (∀ p q u u' : E, ∀ l : ℝ, D p q (u + l • u') = D p q u + l * D p q u') ∧
      (Continuous fun z : E × E × E => D z.1 z.2.1 z.2.2) ∧
      ∀ t, |Real.sin (Real.pi * (t - a))| ≤ 2 * r → c t ∈ (extChartAt I (c a)).source ∧
        0 < D (deriv (extChartAt I (c a) ∘ c) t) (tangentCoord I (c a) (b t)).2 v ∧
        ∀ w : E, IsPositiveFrame (o.orient (c t))
          (triple hE (curveVelocity I c t : E) ((b t).2 : E) w) ↔
            0 < D (deriv (extChartAt I (c a) ∘ c) t) (tangentCoord I (c a) (b t)).2
              (mfderiv I 𝓘(ℝ, E) (extChartAt I (c a)) (c t) w) := by
    intro a
    set x := c a
    obtain ⟨D, hDc, hDlin, hDpos, hDev⟩ := exists_chart_det hE o x
    have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
    have hli : LinearIndependent ℝ
        ![deriv (extChartAt I x ∘ c) a, (tangentCoord I x (b a)).2] := by
      have h := (linearIndependent_extChartAt_pair_iff hx (curveVelocity I c a) (b a).2).2 (hind a)
      rw [hvel hx] at h
      exact h
    obtain ⟨v, hv⟩ := hDpos _ _ hli
    have hκ : ContinuousAt (deriv (extChartAt I x ∘ c)) a := by
      have hd : ContDiffAt ℝ ∞ (extChartAt I x ∘ c) a := contMDiffAt_iff_contDiffAt.1
        ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source I])).comp a (hc a))
      rw [show deriv (extChartAt I x ∘ c) = fun u => fderiv ℝ (extChartAt I x ∘ c) u 1 from
        funext fun u => fderiv_apply_one_eq_deriv.symm]
      exact ((hd.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).continuousAt
    have hw : ContinuousAt (fun t => (tangentCoord I x (b t)).2) a :=
      (contDiffAt_tangentCoord (hb a) hx).snd.continuousAt
    have hev : ∀ᶠ t in 𝓝 a, (c t ∈ (extChartAt I x).source ∧
        ∀ p q u : E, IsPositiveFrame (o.orient (c t)) (triple hE p q u) ↔
          0 < D (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (c t) p)
            (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (c t) q)
            (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (c t) u)) ∧
        0 < D (deriv (extChartAt I x ∘ c) t) (tangentCoord I x (b t)).2 v :=
      ((hc.continuous.tendsto a).eventually hDev).and
        (((hDc.continuousAt).comp_of_eq (f := fun t : ℝ => (deriv (extChartAt I x ∘ c) t,
          (tangentCoord I x (b t)).2, v)) (hκ.prodMk (hw.prodMk continuousAt_const)) rfl
          ).eventually_const_lt hv)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ / 4, by positivity, D, v, hDlin, hDc, fun t ht => ?_⟩
    obtain ⟨k, hk⟩ := exists_int_abs_sub_le (r := 2 * (δ / 4)) (a := a) ht
    obtain ⟨⟨hsrc, hfr⟩, hpos⟩ := hball (show dist (t - k) a < δ by
      rw [Real.dist_eq]; linarith)
    have e : b (t - k) = b t := by simpa using hper.sub_int_mul_eq (x := t) k
    have ec : c (t - k) = c t := congrArg TotalSpace.proj e
    have ed : deriv (extChartAt I x ∘ c) (t - k) = deriv (extChartAt I x ∘ c) t := by
      rw [← deriv_comp_sub_const (f := extChartAt I x ∘ c)]
      congr 1
      funext u
      simp only [comp_apply]
      rw [show c (u - k) = c u by simpa using hcper.sub_int_mul_eq (x := u) k]
    rw [ec] at hsrc hfr
    rw [e, ed] at hpos
    refine ⟨hsrc, hpos, fun w => ?_⟩
    refine (hfr _ _ _).trans ?_
    rw [hvel hsrc]
    rfl
  choose r hr D v hlin hDc hspot using hspot
  obtain ⟨all, hall⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_finite_subcover
    (fun a => {t | |Real.sin (Real.pi * (t - a))| < r a})
    (fun a => isOpen_lt (by fun_prop) continuous_const)
    fun t _ => mem_iUnion.2 ⟨t, by simp [hr t]⟩
  let core : ℝ → Set ℝ := fun a => {t | |Real.sin (Real.pi * (t - a))| ≤ r a} ∩ Icc 0 1
  suffices key : ∀ part : Finset ℝ, ∃ q : ℝ → TangentBundle I M,
      ContMDiff 𝓘(ℝ) I.tangent ∞ q ∧ Periodic q 1 ∧ (∀ t, (q t).proj = c t) ∧
      ∀ t ∈ ⋃ a ∈ part, core a, IsPositiveFrame (o.orient (c t))
        (triple hE (curveVelocity I c t : E) ((b t).2 : E) ((q t).2 : E)) by
    obtain ⟨q, hq, hqper, hproj, hpos⟩ := key all
    refine ⟨q, hq, hqper, hproj, fun t => ?_⟩
    obtain ⟨a, ha, ha'⟩ := mem_iUnion₂.1
      (hall ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
    have h := hpos (Int.fract t) (mem_iUnion₂.2
      ⟨a, ha, le_of_lt (α := ℝ) ha', Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
    have e1 := curveVelocity_add_intCast (I := I) hc hcper (Int.fract t) ⌊t⌋
    rw [Int.fract_add_floor] at e1
    have e2 : b (Int.fract t) = b t := by
      have := hper.sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one] at this
      exact this
    have e3 : q (Int.fract t) = q t := by
      have := hqper.sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one] at this
      exact this
    have e4 : c (Int.fract t) = c t := congrArg TotalSpace.proj e2
    rw [e1]
    have h' : IsPositiveFrame (o.orient (c t)) (triple hE (curveVelocity I c (Int.fract t) : E)
        ((b (Int.fract t)).2 : E) ((q (Int.fract t)).2 : E)) := e4 ▸ h
    rw [e2, e3] at h'
    exact h'
  intro part
  induction part using Finset.induction_on with
  | empty =>
    exact ⟨fun t => zeroSection E (TangentSpace I) (c t),
      (Bundle.contMDiff_zeroSection ℝ _).comp hc,
      fun t => congrArg (zeroSection E (TangentSpace I)) (hcper t), fun _ => rfl, by simp⟩
  | insert a part _ ih =>
    obtain ⟨q, hq, hqper, hproj, hpos⟩ := ih
    set x := c a
    let χ : ℝ → ℝ := fun t => squareBump 0 a (r a) (hr a) (0, t)
    have hχ : ContDiff ℝ ∞ χ :=
      (contDiff_squareBump (hr a)).comp (contDiff_const.prodMk contDiff_id)
    have hts : ∀ t ∈ tsupport χ, |Real.sin (Real.pi * (t - a))| ≤ 2 * r a := fun t ht =>
      (tsupport_squareBump_subset (hr a) (tsupport_comp_subset_preimage _
        (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop) ht)).2
    have hsrc : ∀ t ∈ tsupport χ, (q t).proj ∈ (extChartAt I x).source := fun t ht =>
      (hproj t).symm ▸ (hspot a t (hts t ht)).1
    -- the coordinates of the core are bounded from below
    have hcoreK : IsCompact (core a) :=
      isCompact_Icc.inter_left (isClosed_le (by fun_prop) continuous_const)
    have hcore : ∀ t ∈ core a, |Real.sin (Real.pi * (t - a))| ≤ 2 * r a := fun t ht =>
      (show _ ≤ r a from ht.1).trans (by linarith [hr a])
    let d : ℝ → E → ℝ := fun t w => D a (deriv (extChartAt I x ∘ c) t) (tangentCoord I x (b t)).2 w
    have hd : ∀ w : ℝ → E, (∀ t ∈ core a, ContinuousAt w t) →
        ContinuousOn (fun t => d t (w t)) (core a) := fun w hw t ht => by
      have hs := (hspot a t (hcore t ht)).1
      have hd' : ContDiffAt ℝ ∞ (extChartAt I x ∘ c) t := contMDiffAt_iff_contDiffAt.1
        ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source I])).comp t (hc t))
      have h1 : ContinuousAt (deriv (extChartAt I x ∘ c)) t := by
        rw [show deriv (extChartAt I x ∘ c) = fun u => fderiv ℝ (extChartAt I x ∘ c) u 1 from
          funext fun u => fderiv_apply_one_eq_deriv.symm]
        exact ((hd'.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).continuousAt
      exact ((hDc a).continuousAt.comp_of_eq
        (h1.prodMk (((contDiffAt_tangentCoord (hb t) hs).snd.continuousAt).prodMk (hw t ht)))
        rfl).continuousWithinAt
    obtain ⟨l, hl0, hl⟩ : ∃ l : ℝ, 0 ≤ l ∧
        ∀ t ∈ core a, 0 < d t (tangentCoord I x (q t)).2 + l * d t (v a) := by
      rcases (core a).eq_empty_or_nonempty with h | h
      · exact ⟨0, le_rfl, by simp [h]⟩
      obtain ⟨t₁, ht₁, hmin₁⟩ := hcoreK.exists_isMinOn h (hd (fun _ => v a) fun _ _ =>
        continuousAt_const)
      obtain ⟨t₂, ht₂, hmin₂⟩ := hcoreK.exists_isMinOn h (hd (fun t => (tangentCoord I x (q t)).2)
        fun t ht => (contDiffAt_tangentCoord (hq t)
          ((hproj t).symm ▸ (hspot a t (hcore t ht)).1)).snd.continuousAt)
      set m := d t₁ (v a)
      set n := d t₂ (tangentCoord I x (q t₂)).2
      have hm : 0 < m := (hspot a t₁ (hcore t₁ ht₁)).2.1
      refine ⟨(|n| + 1) / m, by positivity, fun t ht => ?_⟩
      have h1 : m ≤ d t (v a) := hmin₁ ht
      have h2 : n ≤ d t (tangentCoord I x (q t)).2 := hmin₂ ht
      have h3 : |n| + 1 ≤ (|n| + 1) / m * d t (v a) := by
        calc |n| + 1 = (|n| + 1) / m * m := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith [neg_abs_le n]
    let q' : ℝ → TangentBundle I M :=
      reframe I x χ (fun t => (tangentCoord I x (q t)).2 + l • v a) q
    have hproj' : ∀ t, (q' t).proj = c t := fun t => (proj_reframe hsrc t).trans (hproj t)
    refine ⟨q', contMDiff_reframe hsrc hq hχ fun t ht =>
      (contDiffAt_tangentCoord (hq t) (hsrc t ht)).snd.add contDiffAt_const, fun t => ?_, hproj',
      fun t ht => ?_⟩
    · have hB : χ (t + 1) = χ t := periodic_squareBump (hr a) 0 t
      simp only [q', reframe, hB, hqper t]
    rw [Finset.set_biUnion_insert] at ht
    by_cases h0 : χ t = 0
    · have e : q' t = q t := if_pos h0
      rw [e]
      rcases ht with ht | ht
      · have hone : χ t = 1 :=
          squareBump_eq_one (hr a) ⟨by simpa using (hr a).le, ht.1⟩
        linarith [hone.symm.trans h0]
      · exact hpos t ht
    have ht' := hts t (subset_closure h0)
    obtain ⟨hs, hv, hiff⟩ := hspot a t ht'
    have hχ01 : χ t ∈ Icc (0 : ℝ) 1 := squareBump_mem_Icc (hr a) _
    have hq' : mfderiv I 𝓘(ℝ, E) (extChartAt I x) (c t) ((q' t).2 : E) =
        (tangentCoord I x (q t)).2 + (χ t * l) • v a := by
      rw [← hproj' t, show mfderiv I 𝓘(ℝ, E) (extChartAt I x) (q' t).proj (q' t).2 =
        (tangentCoord I x (q' t)).2 from rfl]
      rw [show (tangentCoord I x (q' t)).2 = (1 - χ t) • (tangentCoord I x (q t)).2 +
        χ t • ((tangentCoord I x (q t)).2 + l • v a) from
          congrArg Prod.snd (tangentCoord_reframe (hsrc t (subset_closure h0)))]
      exact (show ∀ (w u : E) (k : ℝ), (1 - k) • w + k • (w + l • u) = w + (k * l) • u from
        fun w u k => by module) _ _ _
    refine (hiff _).2 ?_
    rw [hq', hlin]
    rcases ht with ht | ht
    · rw [show χ t = 1 from squareBump_eq_one (hr a) ⟨by simpa using (hr a).le, ht.1⟩, one_mul]
      exact hl t ht
    · have h := (hiff _).1 (hpos t ht)
      rw [show mfderiv I 𝓘(ℝ, E) (extChartAt I x) (c t) ((q t).2 : E) =
        (tangentCoord I x (q t)).2 by rw [← hproj t]; rfl] at h
      nlinarith [mul_nonneg hχ01.1 hl0]

end Canon.Skein
