import Canon.Other.Proofs.Lemmas.Skein.LaminationTriangular
import Canon.Other.Proofs.Lemmas.Skein.Positivity.DiscInvariance
import Canon.Other.Proofs.Lemmas.Skein.Positivity.NullChainsImage

/-!
# Invariance of the signed class under deformations

The signed classes of the diagrams near continuous curves are all equal, and diagrams come as near
as desired to curves that are near those of a diagram. Along a deformation of one diagram into
another the signed class is therefore constant.

## Main results

* `Canon.MarkedSurface.CurveDiagram.Deforms.signedClass_eq`: a deformation keeps the signed
  class.
-/

noncomputable section

open MeasureTheory Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface}

attribute [local instance] carrierMetricSpace

/-- The signed class depends only on the points of a diagram. -/
lemma signedClass_eq_of_image_eq {D D' : CurveDiagram S} (h : D.image = D'.image) :
    D.signedClass = D'.signedClass := by
  rw [signedClass, signedClass, nullCrossings_eq_of_image_eq h,
    ClassicalSkeinAlgebra.mk_eq_of_isIsotopic (IsIsotopic.of_image_eq h)]

variable {D : CurveDiagram S} {δ : ℝ} {c c' : Fin D.numCurves → ℝ → S.carrier}

/-- Short segments of the parameters of every curve are carried into windows. -/
lemma IsTarget.exists_windows (hc : D.IsTarget δ c) (hδ : 0 < δ) (hδ1 : δ < 1 / 8) :
    ∃ ι > (0 : ℝ), 7 * ι < 1 ∧ 4 * ι ≤ δ ∧ ∀ i, ∀ m ∈ Icc (0 : ℝ) 1,
      (D.isArc i = true → δ ≤ m ∧ m + ι ≤ 1 - δ) →
      ∃ φ, IsPlanarWindow S φ ∧ MapsTo (c i) (Icc (m - 3 * ι) (m + 4 * ι)) (range φ) := by
  set K : Fin D.numCurves → Set ℝ := fun i =>
    cond (D.isArc i) (Icc (δ / 4) (1 - δ / 4)) (Icc (-1) 2)
  have hKin : ∀ i, K i ⊆ innerDomain (D.isArc i) := fun i t ht => by
    cases hA : D.isArc i
    · trivial
    · simp only [K, hA] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hι : ∀ i, ∃ ρ > 0, ∀ x ∈ K i, ∃ φ, IsPlanarWindow S φ ∧
      ball x ρ ⊆ innerDomain (D.isArc i) ∩ c i ⁻¹' range φ := fun i => by
    obtain ⟨ρ, hρ, h⟩ := lebesgue_number_lemma_of_metric
      (c := fun φ : {φ // IsPlanarWindow S φ} =>
        innerDomain (D.isArc i) ∩ c i ⁻¹' range φ.1)
      (show IsCompact (K i) by cases hA : D.isArc i <;> simp [K, hA, isCompact_Icc])
      (fun φ => ((hc.continuousOn i).mono (innerDomain_subset _)).isOpen_inter_preimage
        (isOpen_innerDomain _) φ.2.coords.open_source)
      fun t ht => by
        obtain ⟨φ, hφ, hφt⟩ := exists_window_mem_range (hc.free i t (hKin i ht))
        exact mem_iUnion.2 ⟨⟨φ, hφ⟩, hKin i ht, hφt⟩
    exact ⟨ρ, hρ, fun x hx => let ⟨φ, hφ⟩ := h x hx; ⟨φ.1, φ.2, hφ⟩⟩
  choose ρ hρ hball using hι
  obtain ⟨ι, hι0, hι7, hι4, hιρ⟩ : ∃ ι > (0 : ℝ), 7 * ι < 1 ∧ 4 * ι ≤ δ ∧ ∀ i, 5 * ι ≤ ρ i := by
    rcases isEmpty_or_nonempty (Fin D.numCurves) with he | hne
    · exact ⟨δ / 4, by linarith, by linarith, by linarith, fun i => he.elim i⟩
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image _ ρ Finset.univ_nonempty
      refine ⟨min (δ / 4) (ρ i₀ / 5), lt_min (by linarith) (by linarith [hρ i₀]), ?_, ?_,
        fun i => ?_⟩
      · linarith [min_le_left (δ / 4) (ρ i₀ / 5)]
      · linarith [min_le_left (δ / 4) (ρ i₀ / 5)]
      · linarith [min_le_right (δ / 4) (ρ i₀ / 5), hi₀ i (Finset.mem_univ i)]
  refine ⟨ι, hι0, hι7, hι4, fun i m hm harc => ?_⟩
  have hmK : m ∈ K i := by
    cases hA : D.isArc i
    · simp only [K, hA, Bool.cond_false]; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · simp only [K, hA, Bool.cond_true]
      obtain ⟨h1, h2⟩ := harc hA
      exact ⟨by linarith, by linarith⟩
  obtain ⟨φ, hφ, hb⟩ := hball i m hmK
  refine ⟨φ, hφ, fun t ht => (hb ?_).2⟩
  rw [mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2, hιρ i]

/-- Finitely many steps. -/
lemma exists_steps (hc : D.IsTarget δ c) (hδ : 0 < δ) {ι : ℝ}
    (hι : 0 < ι) (hι1 : 7 * ι < 1) (L : List (Fin D.numCurves × ℝ))
    (hL : ∀ p ∈ L, (D.isArc p.1 = true → δ ≤ p.2 ∧ p.2 + ι ≤ 1 - δ ∧ 4 * ι ≤ δ) ∧
      ∃ φ, IsPlanarWindow S φ ∧ MapsTo (c p.1) (Icc (p.2 - 3 * ι) (p.2 + 4 * ι)) (range φ))
    {ε' : ℝ} (hε' : 0 < ε') :
    ∃ ε > 0, ∀ c', D.IsTarget δ c' → D.IsNear ε c c' → ∀ η > 0, ∃ θ > 0,
      ∀ (R : Set (Fin D.numCurves × ℝ)) (v₁ v₂ : ClassicalSkeinAlgebra S)
        (F₁ F₂ : Fin D.numCurves → ℝ → S.carrier), D.HasClass δ v₁ F₁ → D.HasClass δ v₂ F₂ →
        D.IsNear ε c F₁ → D.IsNear ε c F₂ → D.AgreeNear θ R c' F₁ F₂ →
        ∃ G₁ G₂, D.HasClass δ v₁ G₁ ∧ D.HasClass δ v₂ G₂ ∧ D.IsNear ε' c G₁ ∧
          D.IsNear ε' c G₂ ∧ D.AgreeNear η (R ∪ ⋃ p ∈ L, D.pieceSet p.1 p.2 ι) c' G₁ G₂ := by
  induction L generalizing ε' with
  | nil =>
    exact ⟨ε', hε', fun c' _ _ η hη => ⟨η, hη, fun R v₁ v₂ F₁ F₂ h₁ h₂ n₁ n₂ ha =>
      ⟨F₁, F₂, h₁, h₂, n₁, n₂, by simpa using ha⟩⟩⟩
  | cons x L ih =>
    obtain ⟨harc, φ, hφ, hwin⟩ := hL x List.mem_cons_self
    obtain ⟨ε₁, hε₁, hstep⟩ := exists_step (discInvariant S) hc hδ x.1 hι hι1 harc hφ hwin hε'
    obtain ⟨ε, hε, hrest⟩ := ih (fun p hp => hL p (List.mem_cons_of_mem _ hp)) hε₁
    refine ⟨min ε ε₁, lt_min hε hε₁, fun c' hc' hn η hη => ?_⟩
    obtain ⟨θ₁, hθ₁, h1⟩ :=
      hstep c' hc' (fun i t ht => (hn i t ht).trans_le (min_le_right _ _)) η hη
    obtain ⟨θ, hθ, h2⟩ :=
      hrest c' hc' (fun i t ht => (hn i t ht).trans_le (min_le_left _ _)) θ₁ hθ₁
    refine ⟨θ, hθ, fun R v₁ v₂ F₁ F₂ hF₁ hF₂ n₁ n₂ ha => ?_⟩
    obtain ⟨G₁, G₂, g₁, g₂, m₁, m₂, ga⟩ := h2 R v₁ v₂ F₁ F₂ hF₁ hF₂
      (fun i t ht => (n₁ i t ht).trans_le (min_le_left _ _))
      (fun i t ht => (n₂ i t ht).trans_le (min_le_left _ _)) ha
    obtain ⟨K₁, K₂, k₁, k₂, l₁, l₂, ka⟩ := h1 _ v₁ v₂ G₁ G₂ g₁ g₂ m₁ m₂ ga
    refine ⟨K₁, K₂, k₁, k₂, l₁, l₂, fun p hp => ka p ?_⟩
    simp only [List.mem_cons, mem_union, mem_iUnion, exists_prop] at hp ⊢
    obtain hp | ⟨q, rfl | hq, hpq⟩ := hp
    exacts [.inl (.inl hp), .inr hpq, .inl (.inr ⟨q, hq, hpq⟩)]

/-- Diagrams near continuous curves have one class, and there are diagrams of this class as near as
desired to nearby curves. -/
lemma exists_local_class (hc : D.IsTarget δ c) (hδ : 0 < δ) (hδ1 : δ < 1 / 8) :
    ∃ ε > 0, ∀ c', D.IsTarget δ c' → D.IsNear ε c c' → ∀ η > 0,
      ∀ (v₁ v₂ : ClassicalSkeinAlgebra S) (F₁ F₂ : Fin D.numCurves → ℝ → S.carrier),
        D.HasClass δ v₁ F₁ → D.HasClass δ v₂ F₂ → D.IsNear ε c F₁ → D.IsNear ε c F₂ →
        v₁ = v₂ ∧ ∃ G, D.HasClass δ v₁ G ∧ D.IsNear η c' G := by
  classical
  obtain ⟨ι, hι, hι1, hι4, hwin⟩ := hc.exists_windows hδ hδ1
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ι)
  set lo : Fin D.numCurves → ℝ := fun i => cond (D.isArc i) δ 0
  set hi : Fin D.numCurves → ℝ := fun i => cond (D.isArc i) (1 - δ) 1
  have hlo : ∀ i, 0 ≤ lo i ∧ lo i + ι ≤ hi i ∧ hi i ≤ 1 := fun i => by
    cases hA : D.isArc i <;> simp only [lo, hi, hA, Bool.cond_false, Bool.cond_true] <;>
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  set L : List (Fin D.numCurves × ℝ) := (Finset.univ ×ˢ Finset.range (N + 1)).toList.map
    fun p => (p.1, min (lo p.1 + p.2 * ι) (hi p.1 - ι))
  have hL : ∀ p ∈ L, (D.isArc p.1 = true → δ ≤ p.2 ∧ p.2 + ι ≤ 1 - δ ∧ 4 * ι ≤ δ) ∧
      ∃ φ, IsPlanarWindow S φ ∧ MapsTo (c p.1) (Icc (p.2 - 3 * ι) (p.2 + 4 * ι)) (range φ) := by
    intro p hp
    obtain ⟨⟨i, k⟩, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h0, h1, h2⟩ := hlo i
    have hk : (0 : ℝ) ≤ k * ι := by positivity
    have hlb : lo i ≤ min (lo i + k * ι) (hi i - ι) := le_min (by linarith) (by linarith)
    have hub := min_le_right (lo i + k * ι) (hi i - ι)
    have harc : D.isArc i = true → δ ≤ min (lo i + k * ι) (hi i - ι) ∧
        min (lo i + k * ι) (hi i - ι) + ι ≤ 1 - δ := fun hA =>
      ⟨le_trans (by simp [lo, hA]) hlb, by
        have : hi i = 1 - δ := by simp [hi, hA]
        linarith⟩
    exact ⟨fun hA => ⟨(harc hA).1, (harc hA).2, hι4⟩,
      hwin i _ ⟨h0.trans hlb, by linarith⟩ harc⟩
  -- every parameter is at an end of an arc or in a segment
  have hcover : ∀ i, ∀ t ∈ paramDomain (D.isArc i),
      t ∈ D.endZone δ i ∨ (i, t) ∈ ⋃ p ∈ L, D.pieceSet p.1 p.2 ι := by
    intro i t ht
    obtain hz | ⟨s, k, hk, hst, hs⟩ : (t ∈ D.endZone δ i) ∨ ∃ s, ∃ k : ℤ, IsShift (D.isArc i) k ∧
        t + k = s ∧ s ∈ Icc (lo i) (hi i) := by
      cases hA : D.isArc i
      · refine .inr ⟨Int.fract t, -⌊t⌋, fun h => absurd h (by simp), by
          rw [Int.fract]; push_cast; ring, ?_⟩
        simp only [lo, hi, hA, Bool.cond_false]
        exact ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      · rw [hA] at ht
        by_cases hz : t ≤ δ ∨ 1 - δ ≤ t
        · exact .inl ⟨hA, ht, hz⟩
        · rw [not_or, not_le, not_le] at hz
          refine .inr ⟨t, 0, fun _ => rfl, by simp, ?_⟩
          simp only [lo, hi, hA, Bool.cond_true]
          exact ⟨hz.1.le, hz.2.le⟩
    · exact .inl hz
    refine .inr ?_
    obtain ⟨h0, h1, h2⟩ := hlo i
    set j := ⌊(s - lo i) / ι⌋₊
    have hx : 0 ≤ (s - lo i) / ι := div_nonneg (sub_nonneg.2 hs.1) hι.le
    have hj1 : (j : ℝ) * ι ≤ s - lo i := (le_div_iff₀ hι).1 (Nat.floor_le hx)
    have hj2 : s - lo i < (j + 1 : ℝ) * ι := (div_lt_iff₀ hι).1 (Nat.lt_floor_add_one _)
    have hjN : j < N + 1 := by
      refine Nat.lt_succ_of_le (Nat.floor_le_of_le (le_trans ?_ hN.le))
      gcongr
      linarith [hs.2]
    simp only [mem_iUnion, exists_prop]
    refine ⟨(i, min (lo i + j * ι) (hi i - ι)), List.mem_map.2 ⟨(i, j), by simp [hjN], rfl⟩,
      rfl, k, hk, ?_⟩
    show t + k ∈ Icc _ _
    rw [hst, ← min_add_add_right, mem_Icc, le_min_iff, min_le_iff]
    exact ⟨.inl (by linarith), by linarith, by linarith [hs.2]⟩
  obtain ⟨ε, hε, hsteps⟩ := exists_steps hc hδ hι hι1 L hL one_pos
  refine ⟨ε, hε, fun c' hc' hn η hη v₁ v₂ F₁ F₂ hF₁ hF₂ n₁ n₂ => ?_⟩
  obtain ⟨θ, hθ, hmain⟩ := hsteps c' hc' hn η hη
  obtain ⟨G₁, G₂, g₁, g₂, -, -, hga⟩ := hmain {p | p.2 ∈ D.endZone δ p.1} v₁ v₂ F₁ F₂ hF₁ hF₂
    n₁ n₂ fun p hp _ => by
      obtain ⟨_, _, he₁⟩ := hF₁
      obtain ⟨_, _, he₂⟩ := hF₂
      refine ⟨(he₁ p.1 hp).trans (he₂ p.1 hp).symm, ?_⟩
      have hp4 : p.2 ∈ D.endZone (4 * δ) p.1 := by
        obtain ⟨hA, hI, hz⟩ := hp
        exact ⟨hA, hI, hz.imp (fun h => by linarith) fun h => by linarith⟩
      rw [he₁ p.1 hp, hc'.ends p.1 hp4, dist_self]
      exact hθ
  have hall : ∀ i, ∀ t ∈ paramDomain (D.isArc i),
      G₁ i t = G₂ i t ∧ dist (G₁ i t) (c' i t) < η := fun i t ht =>
    hga (i, t) (hcover i t ht) ht
  refine ⟨?_, G₁, g₁, fun i t ht => (hall i t ht).2⟩
  obtain ⟨h₁, e₁, -⟩ := g₁
  obtain ⟨h₂, e₂, -⟩ := g₂
  rw [← e₁, ← e₂]
  exact signedClass_eq_of_image_eq
    (iUnion_congr fun i => EqOn.image_eq fun t ht => (hall i t ht).1)

/-- A deformation keeps the signed class. -/
theorem Deforms.signedClass_eq {D D' : CurveDiagram S} (h : D.Deforms D') :
    D.signedClass = D'.signedClass := by
  classical
  obtain ⟨e, he, H, hcont, hfree, hper, hfix, hH0, hH1⟩ := h
  obtain ⟨δ, hδ, hδ1, hδfix⟩ : ∃ δ > (0 : ℝ), δ < 1 / 8 ∧
      ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, EqOn (H i u) (D.curve i) (D.endZone (4 * δ) i) := by
    have hfix' : ∀ i, ∃ d > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1,
        EqOn (H i u) (D.curve i) (D.endZone d i) := fun i => by
      cases hA : D.isArc i
      · exact ⟨1, one_pos, fun u _ t ht => absurd ht.1 (by simp [hA])⟩
      · obtain ⟨d, hd, h⟩ := hfix i hA
        exact ⟨d, hd, fun u hu t ht => h u hu t ht.2.1 ht.2.2⟩
    choose d hd hdfix using hfix'
    obtain ⟨δ, hδ, hδ1, hδd⟩ : ∃ δ > (0 : ℝ), δ < 1 / 8 ∧ ∀ i, 4 * δ ≤ d i := by
      have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 / 8 ∧ ∀ i, 4 * δ ≤ d i :=
        (eventually_mem_nhdsWithin).and ((eventually_nhdsWithin_of_eventually_nhds
          (eventually_lt_nhds (by norm_num))).and (eventually_all.2 fun i =>
            (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds
              (div_pos (hd i) four_pos))).mono fun δ hδ => by linarith))
      obtain ⟨δ, hδ⟩ := hev.exists
      exact ⟨δ, hδ.1, hδ.2.1, hδ.2.2⟩
    refine ⟨δ, hδ, hδ1, fun i u hu t ht => hdfix i u hu ⟨ht.1, ht.2.1, ?_⟩⟩
    exact ht.2.2.imp (fun h => h.trans (hδd i)) fun h => le_trans (by linarith [hδd i]) h
  set c : ℝ → Fin D.numCurves → ℝ → S.carrier := fun u i => H i u
  have hctarget : ∀ u ∈ Icc (0 : ℝ) 1, D.IsTarget δ (c u) := fun u hu =>
    ⟨fun i => (hcont i).comp (f := fun t => (u, t)) (by fun_prop) fun t ht => ⟨hu, ht⟩,
      fun i hA => hper i hA u hu, fun i => hfree i u hu, fun i => hδfix i u hu⟩
  -- the curves depend uniformly on the time
  have hunif : ∀ ε > (0 : ℝ), ∃ ρ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      dist u u' < ρ → D.IsNear ε (c u) (c u') := by
    intro ε hε
    have hev : ∀ i, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
        dist u u' < ρ → ∀ t ∈ paramDomain (D.isArc i), dist (H i u' t) (H i u t) < ε := by
      intro i
      have hIc : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ Icc 0 1 ×ˢ paramDomain (D.isArc i) :=
        prod_mono subset_rfl (by cases D.isArc i <;> simp [paramDomain])
      obtain ⟨ρ, hρ, h⟩ := Metric.uniformContinuousOn_iff.1
        ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
          ((hcont i).mono hIc)) ε hε
      filter_upwards [Ioo_mem_nhdsGT hρ] with ρ' hρ' u hu u' hu' huu t ht
      have key : ∀ s ∈ Icc (0 : ℝ) 1, dist (H i u' s) (H i u s) < ε := fun s hs =>
        h (u', s) ⟨hu', hs⟩ (u, s) ⟨hu, hs⟩ (by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
          exact huu.trans hρ'.2)
      cases hA : D.isArc i
      · have e : ∀ v ∈ Icc (0 : ℝ) 1, H i v t = H i v (Int.fract t) := fun v hv => by
          have := ((hper i hA v hv).int_mul ⌊t⌋ (Int.fract t))
          rw [mul_one, Int.fract_add_floor] at this
          exact this
        rw [e u hu, e u' hu']
        exact key _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      · rw [hA] at ht
        exact key t ht
    obtain ⟨ρ, h1, hρ⟩ := ((eventually_all.2 hev).and eventually_mem_nhdsWithin).exists
    exact ⟨ρ, hρ, fun u hu u' hu' huu i t ht => h1 i u hu u' hu' huu t ht⟩
  -- the times near which there are diagrams of the class of `D`
  set T : Set ℝ := {u | ∀ ε > 0, ∃ F, D.HasClass δ D.signedClass F ∧ D.IsNear ε (c u) F}
  have hT0 : (0 : ℝ) ∈ T := fun ε hε => ⟨D.curve, ⟨D.isTransverse, rfl, fun i => eqOn_refl _ _⟩,
    fun i t ht => by rw [show c 0 i t = D.curve i t from hH0 i ht, dist_self]; exact hε⟩
  have hTclosed : IsClosed (T ∩ Icc 0 1) := by
    refine isClosed_of_closure_subset fun u hu => ?_
    have huI : u ∈ Icc (0 : ℝ) 1 :=
      (closure_minimal inter_subset_right isClosed_Icc) hu
    refine ⟨fun ε hε => ?_, huI⟩
    obtain ⟨ρ, hρ, hn⟩ := hunif (ε / 2) (half_pos hε)
    obtain ⟨u', ⟨hu'T, hu'I⟩, hd⟩ := Metric.mem_closure_iff.1 hu ρ hρ
    obtain ⟨F, hF, hFn⟩ := hu'T (ε / 2) (half_pos hε)
    refine ⟨F, hF, fun i t ht => ?_⟩
    linarith [dist_triangle (F i t) (c u' i t) (c u i t), hFn i t ht,
      hn u huI u' hu'I hd i t ht]
  have hTall : Icc (0 : ℝ) 1 ⊆ T := by
    refine hTclosed.Icc_subset_of_forall_mem_nhdsWithin hT0 fun u hu => ?_
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.2.1, hu.2.2.le⟩
    obtain ⟨ε, hε, hloc⟩ := exists_local_class (hctarget u huI) hδ hδ1
    obtain ⟨ρ, hρ, hn⟩ := hunif ε hε
    filter_upwards [Ioo_mem_nhdsGT (lt_min hu.2.2 (lt_add_of_pos_right u hρ))] with u' hu' η hη
    have hu'I : u' ∈ Icc (0 : ℝ) 1 :=
      ⟨hu.2.1.trans hu'.1.le, (hu'.2.trans_le (min_le_left _ _)).le⟩
    obtain ⟨F, hF, hFn⟩ := hu.1 ε hε
    exact (hloc (c u') (hctarget u' hu'I) (hn u huI u' hu'I (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu'.1.le)]
      linarith [hu'.2.trans_le (min_le_right _ _)])) η hη _ _ F F hF hF hFn hFn).2
  -- the end of the deformation
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hE : IsTransverseMulticurve S D.isArc fun i => D'.curve (e i) := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := D'.isTransverse
    rw [show D.isArc = fun i => D'.isArc (e i) from funext fun i => (he i).symm]
    refine ⟨fun i => h₁ _, fun i => h₂ _, fun i => h₃ _, fun i => h₄ _, fun i => h₅ _,
      fun i j s hs t ht h hne => h₆ _ _ s hs t ht h fun h' => hne ⟨e.injective h'.1, h'.2⟩,
      fun i j k r hr s hs t ht hrs hst => ?_,
      fun i j hi hj a b hab hne => h₈ _ _ hi hj a b hab fun h => hne ⟨e.injective h.1, h.2⟩⟩
    simpa only [e.injective.eq_iff] using h₇ _ _ _ r hr s hs t ht hrs hst
  have hpar : ∀ i, D.endZone δ i ⊆ paramDomain (D.isArc i) := fun i t ht => by
    rw [ht.1]; exact ht.2.1
  have hF' : D.HasClass δ D'.signedClass fun i => D'.curve (e i) := by
    refine ⟨hE, signedClass_eq_of_image_eq ?_, fun i t ht => ?_⟩
    · show ⋃ i, D'.curve (e i) '' paramDomain (D.isArc i) = ⋃ j, D'.component j
      exact (iUnion_congr fun i => by rw [component, he i]).trans
        (e.surjective.iUnion_comp fun j => D'.component j)
    · refine (hH1 i (hpar i ht)).symm.trans (hδfix i 1 h1 ⟨ht.1, ht.2.1, ?_⟩)
      exact ht.2.2.imp (fun h => h.trans (by linarith)) fun h => le_trans (by linarith) h
  obtain ⟨ε, hε, hloc⟩ := exists_local_class (hctarget 1 h1) hδ hδ1
  obtain ⟨F, hF, hFn⟩ := hTall h1 ε hε
  exact (hloc (c 1) (hctarget 1 h1) (fun i t _ => by rw [dist_self]; exact hε) ε hε _ _ F _ hF
    hF' hFn fun i t ht => by rw [show c 1 i t = D'.curve (e i) t from hH1 i ht, dist_self];
                              exact hε).1

end Canon.MarkedSurface.CurveDiagram

end
