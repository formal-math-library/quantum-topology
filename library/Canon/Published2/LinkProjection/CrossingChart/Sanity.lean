/-
Tests for the standard picture of a crossing.
-/
import Canon.Published2.LinkProjection.CrossingChart
import Canon.Published2.LinkProjection.Crossings.Sanity
import Canon.Lemmas.Skein.Fibred.ChartShrink

/-!
# Tests for the standard picture of a crossing

* Two skew lines of space, one over the first axis and one over the second axis, have the standard
  picture of a crossing exactly if the first line is higher.
* In a standard picture the projection has exactly one crossing point, at the origin; so a link with
  an embedded projection has no such picture.
* A link whose diagram has a crossing has the standard picture of a crossing in suitable
  coordinates.
-/

namespace Published2.LinkProjection.CrossingChartSanity

open Set Skein Skein.Fibred Skein.SurfaceDiagram Export.BracketWitness
open scoped Manifold ContDiff Topology

/-- The line over the first axis at the height `a` and the line over the second axis at the height
`b` have the standard picture of a crossing exactly if the first line is higher. -/
theorem isCrossingChart_skewLines {a b : ℝ} :
    IsCrossingChart spaceOrientation proj
      ({q | q 1 = 0 ∧ q 2 = a} ∪ {q | q 0 = 0 ∧ q 2 = b}) logChart id ↔ b < a := by
  have hvec : ∀ q : Space, q = !₂[q 0, q 1, q 2] := fun q => by
    ext i
    fin_cases i <;> simp
  constructor
  · rintro ⟨-, f, g, hf, hg, hfg, h⟩
    have hfa : f = fun _ => a := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hf.continuous
      continuous_const fun x hx => by
        rcases (h.superset (Or.inl ⟨x, rfl⟩)).1 with h1 | h1
        · simpa using h1.2
        · exact absurd (by simpa using h1.1) hx
    have hgb : g = fun _ => b := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hg.continuous
      continuous_const fun y hy => by
        rcases (h.superset (Or.inr ⟨y, rfl⟩)).1 with h1 | h1
        · exact absurd (by simpa using h1.1) hy
        · simpa using h1.2
    rwa [hfa, hgb] at hfg
  · intro hab
    refine ⟨Export.ShadowDiagramSanity.isVerticalChart_iff.2 isFibreChart_id, fun _ => a,
      fun _ => b, contDiff_const, contDiff_const, hab, ?_⟩
    ext q
    constructor
    · rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, -⟩
      · exact Or.inl ⟨q 0, by rw [hvec q, h1, h2]; simp⟩
      · exact Or.inr ⟨q 1, by rw [hvec q, h1, h2]; simp⟩
    · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
      · exact ⟨Or.inl ⟨by simp, by simp⟩, proj_mem_source _⟩
      · exact ⟨Or.inr ⟨by simp, by simp⟩, proj_mem_source _⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- In a standard picture the projection of the link has exactly one crossing point, at the
origin. -/
theorem crossings_inter_source {o : Manifold.Orientation I M} {p : M → F} {K : Set M}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsCrossingChart o p K e ψ) : crossings p K ∩ e.source = {e.symm 0} := by
  obtain ⟨⟨htgt, -, -, hψ, -, hp, -⟩, f, g, -, -, hfg, hK⟩ := h
  have hinj : ∀ {v w : EuclideanSpace ℝ (Fin 2)}, e.symm v = e.symm w → v = w := fun {v w} hvw =>
    e.symm.injOn (by simp [htgt]) (by simp [htgt]) hvw
  have h0 : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i
    fin_cases i <;> rfl
  have hmix : ∀ {x y : ℝ}, p (ψ !₂[x, 0, f x]) = p (ψ !₂[0, y, g y]) →
      p (ψ !₂[x, 0, f x]) = e.symm 0 := fun {x y} hxy => by
    rw [hp, hp] at hxy
    have h1 : x = 0 := by simpa using congrFun (congrArg WithLp.ofLp (hinj hxy)) 0
    rw [hp, h1, ← h0]
    simp
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨?_, ?_⟩)
  · rintro _ ⟨⟨a, ha, b, hb, hne, rfl, hab⟩, hsrc⟩
    have ha' : a ∈ K ∩ p ⁻¹' e.source := ⟨ha, hsrc⟩
    have hb' : b ∈ K ∩ p ⁻¹' e.source := ⟨hb, by rwa [mem_preimage, hab]⟩
    rw [hK] at ha' hb'
    rcases ha' with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases hb' with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [hp, hp] at hab
      have h1 : y = x := by simpa using congrFun (congrArg WithLp.ofLp (hinj hab)) 0
      exact absurd (by rw [h1]) hne
    · exact hmix hab.symm
    · exact hab.symm.trans (hmix hab)
    · rw [hp, hp] at hab
      have h1 : y = x := by simpa using congrFun (congrArg WithLp.ofLp (hinj hab)) 1
      exact absurd (by rw [h1]) hne
  · have ha : ψ !₂[0, 0, f 0] ∈ K ∩ p ⁻¹' e.source := hK ▸ Or.inl ⟨0, rfl⟩
    have hb : ψ !₂[0, 0, g 0] ∈ K ∩ p ⁻¹' e.source := hK ▸ Or.inr ⟨0, rfl⟩
    refine ⟨_, ha.1, _, hb.1, fun hab => hfg.ne' ?_, ?_, ?_⟩
    · simpa using congrFun (congrArg WithLp.ofLp (hψ hab)) 2
    · rw [hp, ← h0]
      simp
    · rw [hp, ← h0]
      simp
  · exact e.map_target (by simp [htgt])

/-- A link with an embedded projection has no standard picture of a crossing. -/
theorem not_isCrossingChart_of_injOn {o : Manifold.Orientation I M} {p : M → F} {K : Set M}
    (hK : InjOn p K) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → M) : ¬ IsCrossingChart o p K e ψ := fun h => by
  have h1 := crossings_inter_source h
  rw [CrossingsSanity.crossings_eq_empty_iff.2 hK, empty_inter] at h1
  exact singleton_ne_empty _ h1.symm

/-- A link whose diagram on a surface has a crossing has the standard picture of a crossing in
suitable coordinates. -/
theorem exists_isCrossingChart [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}
    {c : Fin n → ℝ → M} {D : SurfaceDiagram (∅ : Set F)} (h : Export.IsLinkDiagramOver o p c D)
    (hD : D.crossings.Nonempty) : ∃ e ψ, IsCrossingChart o p {x | ∃ i s, c i s = x} e ψ := by
  have hcr := CrossingsSanity.crossings_of_isLinkDiagramOver h
  obtain ⟨hp, hc, hreg, -⟩ := Export.ShadowDiagramSanity.isLinkDiagramOver_iff.1 h
  have hne : (crossingSet p c).Nonempty := by
    rw [← hcr] at hD
    obtain ⟨y, _, ⟨i, s, rfl⟩, _, ⟨j, t, rfl⟩, hst, h1, h2⟩ := hD
    refine ⟨y, i, j, s, t, h1, h2, ?_⟩
    rintro ⟨rfl, k, rfl⟩
    exact hst (hc.apply_add_intCast i s k).symm
  obtain ⟨e, φ, i₁, i₂, t₁, c₁, t₂, c₂, hst⟩ := exists_isStandardCores hp.1 hc hreg hne
  let K : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    OpenPartialHomeomorph.univBall 0 4
  have hK : ∀ v, ∃ r : ℝ, 0 < r ∧ K v = r • v := fun v =>
    ⟨_, by positivity, univBall_zero_apply (by norm_num) v⟩
  have hKs : K.source = univ := OpenPartialHomeomorph.univBall_source 0 4
  have hKt : K.target = Metric.ball 0 4 := OpenPartialHomeomorph.univBall_target 0 (by norm_num)
  have hKc : ContDiff ℝ ∞ K := OpenPartialHomeomorph.contDiff_univBall
  have hchart := hst.chart.comp_fibreShift_openPartialHomeomorph K hKs hKc
    (hKt ▸ OpenPartialHomeomorph.contDiffOn_univBall_symm) (by norm_num)
    (hasFDerivAt_univBall_zero (by norm_num : (0 : ℝ) < 4))
  have hle : ∀ v k, |K v k| ≤ 4 := fun v k => by
    have h1 : K v ∈ Metric.ball 0 4 := hKt ▸ K.map_source (hKs ▸ mem_univ v)
    rw [mem_ball_zero_iff] at h1
    exact (PiLp.norm_apply_le (K v) k).trans h1.le
  have hx : ∀ x, K !₂[x, 0] 1 = 0 := fun x => by
    obtain ⟨r, -, hr⟩ := hK !₂[x, 0]
    simp [hr]
  have hy : ∀ y, K !₂[0, y] 0 = 0 := fun y => by
    obtain ⟨r, -, hr⟩ := hK !₂[0, y]
    simp [hr]
  have hover : ∀ x z, fibreShift K (fun _ => 0) 1 !₂[x, 0, z] = !₂[K !₂[x, 0] 0, 0, z] :=
    fun x z => by simp [fibreShift, hx]
  have hunder : ∀ y z, fibreShift K (fun _ => 0) 1 !₂[0, y, z] = !₂[0, K !₂[0, y] 1, z] :=
    fun y z => by simp [fibreShift, hy]
  refine ⟨e.trans K.symm, fun q => φ (fibreShift K (fun _ => 0) 1 q),
    Export.ShadowDiagramSanity.isVerticalChart_iff.2 hchart, fun x => hill (K !₂[x, 0] 0),
    fun y => -hill (K !₂[0, y] 1), ?_, ?_, ?_, ?_⟩
  · refine contDiff_hill.comp ((contDiff_euclidean.1 hKc 0).comp (contDiff_euclidean.2 fun k => ?_))
    fin_cases k
    exacts [contDiff_id, contDiff_const]
  · refine (contDiff_hill.comp ((contDiff_euclidean.1 hKc 1).comp
      (contDiff_euclidean.2 fun k => ?_))).neg
    fin_cases k
    exacts [contDiff_const, contDiff_id]
  · simp [hx, hy, hill]
  · ext x
    constructor
    · rintro ⟨⟨i, s, rfl⟩, hsrc⟩
      obtain ⟨q, hq⟩ := hchart.mem_range _ (hc.2.2.2.2 i s) hsrc
      obtain ⟨r, hr, hKq⟩ := hK !₂[q 0, q 1]
      have h0 : fibreShift K (fun _ => 0) 1 q 0 = K !₂[q 0, q 1] 0 := by simp [fibreShift]
      have h1 : fibreShift K (fun _ => 0) 1 q 1 = K !₂[q 0, q 1] 1 := by simp [fibreShift]
      rcases hst.column i s (fibreShift K (fun _ => 0) 1 q) (h0 ▸ hle _ _) (h1 ▸ hle _ _)
        (congrArg p hq.symm) with ⟨hz, hcs⟩ | ⟨hz, hcs⟩
      · have hq1 : q 1 = 0 := by simpa [h1, hKq, hr.ne'] using hz
        refine Or.inl ⟨q 0, ?_⟩
        dsimp only
        rw [hover, hcs, h0, hq1]
      · have hq0 : q 0 = 0 := by simpa [h0, hKq, hr.ne'] using hz
        refine Or.inr ⟨q 1, ?_⟩
        dsimp only
        rw [hunder, hcs, h1, hq0]
    · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
      · refine ⟨⟨i₁, t₁ + c₁ * K !₂[x, 0] 0, ?_⟩, hchart.proj_mem_source _⟩
        dsimp only
        rw [hover]
        exact hst.strand_over _ (abs_le.1 (hle _ _))
      · refine ⟨⟨i₂, t₂ + c₂ * K !₂[0, y] 1, ?_⟩, hchart.proj_mem_source _⟩
        dsimp only
        rw [hunder]
        exact hst.strand_under _ (abs_le.1 (hle _ _))

end Published2.LinkProjection.CrossingChartSanity
