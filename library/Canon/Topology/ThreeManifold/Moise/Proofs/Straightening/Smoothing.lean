import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Basic
import Canon.Lemmas.Manifold.CurvePairChart
import Canon.Topology.ThreeManifold.Moise.Proofs.Straightening.VertexMaps
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# A smooth structure in which a link of a triangulation is straight

A triangulated closed 3-manifold with a link made of edges has a smooth structure in which a
subdivision is of class `C¹` and the link is, in some chart about each of its points, a straight
line.

## Main results

* `Manifold3.exists_smoothStructure_straight`, `Manifold3.exists_straight_charts`
-/

noncomputable section

open Set Filter Topology Function
open Geometry (SimplicialComplex)
open Canon
open scoped Manifold ContDiff

namespace Manifold3

/-- A linear map of space whose kernel is a given line. -/
theorem exists_ker_eq_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : V} (hD : D ≠ 0) :
    ∃ Λ : V →L[ℝ] V, ∀ v, Λ v = 0 ↔ ∃ r : ℝ, v = r • D := by
  obtain ⟨g, -, hg⟩ := exists_dual_vector (𝕜 := ℝ) D (norm_ne_zero_iff.2 hD)
  refine ⟨ContinuousLinearMap.id ℝ V - (‖D‖⁻¹ • g).smulRight D, fun v => ?_⟩
  simp only [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  refine ⟨fun h => ⟨_, h⟩, fun ⟨r, hr⟩ => ?_⟩
  rw [hr, map_smul, smul_eq_mul, hg, RCLike.ofReal_real_eq_id, id, mul_left_comm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hD), mul_one]

section Charts

variable {M : Type*} [TopologicalSpace M]

/-- A chart of the maximal atlas in the place of another changes smoothly. -/
theorem contDiffAt_chartChange [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {φ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    {p : M} (hpφ : p ∈ φ.source) (hpψ : p ∈ ψ.source) : ContDiffAt ℝ ∞ (ψ ∘ φ.symm) (φ p) := by
  have h₁ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ.symm (φ p) :=
    contMDiffAt_symm_of_mem_maximalAtlas hφ (φ.map_source hpφ)
  have h₂ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ (φ.symm (φ p)) :=
    contMDiffAt_of_mem_maximalAtlas hψ (by rwa [φ.left_inv hpφ])
  exact contMDiffAt_iff_contDiffAt.1 (h₂.comp (φ p) h₁)

/-- A set which near a point is a line in a chart is straight in that chart near the point. -/
theorem exists_straight_of_line {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {p : M}
    (hp : p ∈ φ.source) {Z : Set M} {D c₀ : EuclideanSpace ℝ (Fin 3)} (hD : D ≠ 0)
    (h : ∀ᶠ q in 𝓝 p, q ∈ Z ↔ ∃ r : ℝ, φ q = c₀ + r • D) :
    ∃ (O : Set M) (Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (a : EuclideanSpace ℝ (Fin 3)),
      IsOpen O ∧ p ∈ O ∧ O ⊆ φ.source ∧ ∀ q ∈ O, q ∈ Z ↔ Λ (φ q) = a := by
  obtain ⟨Λ, hΛ⟩ := exists_ker_eq_line hD
  obtain ⟨O, hOZ, hO, hpO⟩ := eventually_nhds_iff.1 h
  refine ⟨O ∩ φ.source, Λ, Λ c₀, hO.inter φ.open_source, ⟨hpO, hp⟩, inter_subset_right,
    fun q hq => (hOZ q hq.1).trans ?_⟩
  rw [← sub_eq_zero (a := Λ (φ q)), ← map_sub, hΛ]
  exact exists_congr fun r => sub_eq_iff_eq_add'.symm

/-- A closed set which is a line in a chart near each of its points is straight in a chart near
each point of the manifold. -/
theorem exists_straight_charts [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {Z : Set M} (hZ : IsClosed Z)
    (hline : ∀ p ∈ Z, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ φ.source ∧
      ∃ D c₀ : EuclideanSpace ℝ (Fin 3), D ≠ 0 ∧
        ∀ᶠ q in 𝓝 p, q ∈ Z ↔ ∃ r : ℝ, φ q = c₀ + r • D) (p : M) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, ∃ (O : Set M)
      (Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (a : EuclideanSpace ℝ (Fin 3)),
      IsOpen O ∧ p ∈ O ∧ O ⊆ φ.source ∧ ∀ q ∈ O, q ∈ Z ↔ Λ (φ q) = a := by
  by_cases hp : p ∈ Z
  · obtain ⟨φ, hφ, hpφ, D, c₀, hD, hev⟩ := hline p hp
    exact ⟨φ, hφ, exists_straight_of_line hpφ hD hev⟩
  refine ⟨_, IsManifold.chart_mem_maximalAtlas p, _ ∩ Zᶜ, 0, EuclideanSpace.single 0 1,
    (chartAt (EuclideanSpace ℝ (Fin 3)) p).open_source.inter hZ.isOpen_compl,
    ⟨mem_chart_source _ p, hp⟩, inter_subset_left, fun q hq => ?_⟩
  refine iff_of_false hq.2 fun h => ?_
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  simp at this

end Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] {f : E → M}
  {R : SimplicialComplex ℝ E} {W : Weights M E} {A : Set E}

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- Inside a simplex of the link, away from the vertices, the link is a line in a chart. -/
theorem exists_line_chart_of_segment [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (P : VertexMaps W) (hbij : BijOn f R.space univ)
    (hcont : ContinuousOn f R.space) (hcontinv : Continuous fun p => invFunOn f R.space p)
    (hWf : W.faces = R.faces) (hWw : ∀ u, ∀ x ∈ R.space, W.weight u (f x) = bary R u x)
    (hchart : ∀ p, ∃ φ ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, p ∈ φ.source ∧ W.IsRegularAt φ p)
    (hA : IsCellUnion R A) (hA₂ : IsLocallyTwoRays A) {σ : Finset E} (hσ : σ ∈ R.faces) {x : E}
    (hx : x ∈ openFace σ) (hxA : x ∈ A) (hc : 1 < σ.card) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, f x ∈ φ.source ∧
      ∃ D c₀ : EuclideanSpace ℝ (Fin 3), D ≠ 0 ∧
        ∀ᶠ q in 𝓝 (f x), q ∈ f '' A ↔ ∃ r : ℝ, φ q = c₀ + r • D := by
  classical
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.1 hc
  set d := p₂ - p₁
  have hd : d ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hdσ : d ∈ vectorSpan ℝ (σ : Set E) :=
    vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hp₂) (Finset.mem_coe.2 hp₁)
  have hσA := hA.convexHull_subset σ hσ ⟨x, hx, hxA⟩
  have hline := hA₂.eventually_mem_iff_line hxA hd
    ((eventually_add_smul_mem_openFace hx hdσ).mono fun r hr =>
      hσA (openFace_subset_convexHull σ hr))
  obtain ⟨t, ht', hσt, htc⟩ := P.exists_tetrahedron (hWf.symm ▸ hσ)
  have ht : t ∈ R.faces := hWf ▸ ht'
  obtain ⟨L, hL, hdir⟩ := exists_affineWeights ht
  have hσt' : convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (t : Set E) :=
    convexHull_mono (Finset.coe_subset.2 hσt)
  have hxt := hσt' (openFace_subset_convexHull σ hx)
  have hwt := fun y hy => Weights.wt_eq_affineWeights hWw ht hL (y := y) hy
  obtain ⟨hsum, hrep⟩ := hdir d (vectorSpan_mono ℝ (Finset.coe_subset.2 hσt) hdσ)
  set e := L.contLinear d with he_def
  have he0 : e ≠ 0 := fun h => hd (by rw [← hrep, h]; simp)
  obtain ⟨χ, hχ, hxχ, hreg⟩ := hchart (f x)
  obtain ⟨G, hGev, hGinj, hGe⟩ := hreg t ht' htc (hwt x hxt).2
  rw [(hwt x hxt).1] at hGev hGinj
  have hχx : χ (f x) = G (L x) := by
    have := hGe.self_of_nhdsWithin (hwt x hxt).2
    rwa [(hwt x hxt).1] at this
  set p := f x
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) p
  have hχm := IsManifold.subset_maximalAtlas (I := 𝓡 3) (n := ∞) hχ
  have hcm := IsManifold.chart_mem_maximalAtlas (I := 𝓡 3) (n := ∞) p
  -- the curve of the link, read in the chart at the point
  obtain ⟨V, hVG, hV, hxV⟩ := eventually_nhds_iff.1 hGev
  let α : ℝ → EuclideanSpace ℝ (Fin 3) := fun r => c (χ.symm (G (L x + r • e)))
  set U : Set ℝ := (fun r : ℝ => L x + r • e) ⁻¹'
    (V ∩ G ⁻¹' (χ.target ∩ χ.symm ⁻¹' c.source))
  have hGc : ContinuousOn G V := fun b hb => (hVG b hb).continuousAt.continuousWithinAt
  have hU : IsOpen U := (hGc.isOpen_inter_preimage hV
    (χ.isOpen_inter_preimage_symm c.open_source)).preimage (by fun_prop)
  have h0U : (0 : ℝ) ∈ U := by
    show L x + (0 : ℝ) • e ∈ V ∩ G ⁻¹' (χ.target ∩ χ.symm ⁻¹' c.source)
    rw [zero_smul, add_zero]
    exact ⟨hxV, show G (L x) ∈ χ.target from hχx ▸ χ.map_source hxχ,
      show χ.symm (G (L x)) ∈ c.source by rw [← hχx, χ.left_inv hxχ]; exact mem_chart_source _ p⟩
  have hαat : ∀ r ∈ U, ContDiffAt ℝ ∞ α r := by
    rintro r ⟨hrV, hrT, hrS⟩
    have h₁ : ContDiffAt ℝ ∞ (c ∘ χ.symm) (G (L x + r • e)) := by
      have := contDiffAt_chartChange hχm hcm (χ.map_target hrT) hrS
      rwa [χ.right_inv hrT] at this
    have h₂ : ContDiff ℝ ∞ fun s : ℝ => L x + s • e := by fun_prop
    have h₃ : ContDiffAt ℝ ∞ (G ∘ fun s : ℝ => L x + s • e) r :=
      ContDiffAt.comp r (hVG _ hrV) h₂.contDiffAt
    exact ContDiffAt.comp (g := ⇑c ∘ ⇑χ.symm) (f := G ∘ fun s : ℝ => L x + s • e) r h₁ h₃
  have hα : ContDiffOn ℝ ∞ α U := fun r hr => (hαat r hr).contDiffWithinAt
  have hα0 : α 0 = c p := by
    simp only [α, zero_smul, add_zero, ← hχx, χ.left_inv hxχ]
  obtain ⟨B, hB, hBinj⟩ :=
    (isC1Atlas_maximalAtlas (n := 3)).strict_change χ hχm c hcm p hxχ (mem_chart_source _ p)
  have hderiv : deriv α 0 = B (fderiv ℝ G (L x) e) := by
    have h₁ : HasDerivAt (fun r : ℝ => L x + r • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (L x)
    have h₂ := ((hVG _ hxV).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) h₁ (by simp)
    exact (hB.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h₂ (by simp [hχx])).deriv
  have hv0 : deriv α 0 ≠ 0 := by
    rw [hderiv]
    exact fun h => he0 (hGinj e hsum (hBinj (h.trans (map_zero B).symm)))
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 3), LinearIndependent ℝ ![deriv α 0, w] := by
    obtain ⟨w, hw⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ)
      (M := EuclideanSpace ℝ (Fin 3)) (by simp) hv0
    exact ⟨w, hw⟩
  obtain ⟨φ, hφ, hpφ, hφp, δ, hδ, hcurve⟩ :=
    Manifold.exists_chart_axes p (α := α) (β := fun r => c p + r • w) hU isOpen_univ h0U
      (mem_univ _) hα (by fun_prop) hα0 (by simp [c]) (by
        have : deriv (fun r : ℝ => c p + r • w) 0 = w := by
          have h := (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (c p)).deriv
          simpa using h
        rw [this]
        exact hw)
  refine ⟨φ, hφ, hpφ, EuclideanSpace.single 0 1, 0, by simp, ?_⟩
  -- on the link near the point the chart is the parameter of the segment
  have hseg : ∀ᶠ r : ℝ in 𝓝 0, x + r • d ∈ A ∧ f (x + r • d) ∈ φ.source ∧
      φ (f (x + r • d)) = r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    have hmem := (eventually_add_smul_mem_openFace hx hdσ).mono fun r hr =>
      openFace_subset_convexHull σ hr
    have htend : Tendsto (fun r : ℝ => f (x + r • d)) (𝓝 0) (𝓝[W.closedFace t] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hmem.mono fun r hr => (hwt _ (hσt' hr)).2⟩
      have h : Tendsto (fun r : ℝ => x + r • d) (𝓝 0) (𝓝[R.space] x) :=
        tendsto_nhdsWithin_iff.2 ⟨(by fun_prop : Continuous fun r : ℝ => x + r • d).tendsto' 0 x
          (by simp), hmem.mono fun r hr => R.convexHull_subset_space hσ hr⟩
      exact (hcont x (R.convexHull_subset_space ht hxt)).tendsto.comp h
    have htend' := tendsto_nhdsWithin_iff.1 htend
    filter_upwards [hmem, htend.eventually hGe, hU.mem_nhds h0U,
      htend'.1.eventually (χ.open_source.mem_nhds hxχ), Metric.ball_mem_nhds (0 : ℝ) hδ]
      with r hr hχr hrU hrs hrδ
    rw [(hwt _ (hσt' hr)).1, show L (x + r • d) = L x + r • e from by
      rw [add_comm x, ← vadd_eq_add, L.map_vadd, map_smul, vadd_eq_add, add_comm]] at hχr
    have hfc : χ.symm (G (L x + r • e)) = f (x + r • d) := by rw [← hχr, χ.left_inv hrs]
    obtain ⟨⟨hsrc, hval⟩, -⟩ := hcurve r (by simpa using hrδ)
    have hcs : c.symm (α r) = f (x + r • d) := by
      rw [← hfc]
      exact c.left_inv hrU.2.2
    rw [hcs] at hsrc hval
    refine ⟨hσA hr, hsrc, hval.trans ?_⟩
    ext i
    simp
  obtain ⟨ε, hε, hsegε⟩ := Metric.eventually_nhds_iff.1 hseg
  set gi := fun q => invFunOn f R.space q
  have hgp : gi p = x := hbij.injOn.leftInvOn_invFunOn (R.convexHull_subset_space ht hxt)
  have hev₁ : ∀ᶠ q in 𝓝 p, (gi q ∈ A ↔ ∃ r : ℝ, gi q = x + r • d) ∧ ‖gi q - x‖ < ε * ‖d‖ := by
    refine (hcontinv.tendsto' p x hgp).eventually (p := fun y =>
      (y ∈ A ↔ ∃ r : ℝ, y = x + r • d) ∧ ‖y - x‖ < ε * ‖d‖) (hline.and ?_)
    filter_upwards [Metric.ball_mem_nhds x (mul_pos hε (norm_pos_iff.2 hd))] with y hy
    rwa [← dist_eq_norm]
  have hev₂ : ∀ᶠ q in 𝓝 p, ‖φ q‖ < ε := by
    have h := (φ.continuousAt hpφ).norm.tendsto
    rw [hφp, norm_zero] at h
    exact h.eventually_lt_const hε
  filter_upwards [hev₁, hev₂, φ.open_source.mem_nhds hpφ] with q hq hqε hqs
  have hfq : f (gi q) = q := invFunOn_eq (hbij.surjOn (mem_univ q))
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [show gi (f y) = y from hbij.injOn.leftInvOn_invFunOn (hA.subset hy)] at hq
    obtain ⟨r, rfl⟩ := hq.1.1 hy
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hq
    have hr : |r| < ε := lt_of_mul_lt_mul_right hq.2 (norm_nonneg d)
    exact ⟨r, by rw [(hsegε (show dist r 0 < ε by simpa using hr)).2.2, zero_add]⟩
  · rintro ⟨r, hr⟩
    rw [zero_add] at hr
    rw [hr, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one] at hqε
    obtain ⟨hrA, hrs, hrφ⟩ := hsegε (show dist r 0 < ε by simpa using hqε)
    exact ⟨_, hrA, φ.injOn hrs hqs (hrφ.trans hr.symm)⟩

/-- **Smoothing with a straight link.** A triangulated closed 3-manifold with a link made of edges
has a smooth structure in which a subdivision is of class `C¹` and the link is a line in a chart
near each of its points. -/
theorem exists_smoothStructure_straight [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) (hbij : BijOn f K.space univ)
    (hcont : ContinuousOn f K.space) (hA : IsCellUnion K A) (hA₂ : IsLocallyTwoRays A) :
    ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M,
      letI := cs
      IsManifold (𝓡 3) ∞ M ∧ ∃ R : SimplicialComplex ℝ E, IsSubdivision R K ∧
        IsC1Complex (IsManifold.maximalAtlas (𝓡 3) ∞ M) R f ∧
        ∀ p ∈ f '' A, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ φ.source ∧
          ∃ D c₀ : EuclideanSpace ℝ (Fin 3), D ≠ 0 ∧
            ∀ᶠ q in 𝓝 p, q ∈ f '' A ↔ ∃ r : ℝ, φ q = c₀ + r • D := by
  classical
  have hcont' : ∀ s ∈ K.faces, ContinuousOn f (convexHull ℝ (s : Set E)) := fun s hs =>
    hcont.mono (K.convexHull_subset_space hs)
  have hfin : ∀ C : Set M, IsCompact C →
      {s ∈ K.faces | (f '' convexHull ℝ (s : Set E) ∩ C).Nonempty}.Finite := fun C _ =>
    hK.subset fun s hs => hs.1
  obtain ⟨R₀, W₀, P₀, -, hR₀, hWf₀, hWw₀, -⟩ := exists_vertexMaps hbij hcont' hfin fun p =>
    exists_halfSpace_chart_of_mem_manifoldInterior
      (manifoldInterior_eq_univ_of_chartedSpace (n := 3) (M := M) ▸ mem_univ p)
  have hR₀fin : R₀.faces.Finite :=
    (hK.biUnion fun s hs => hR₀.2.2 s hs).subset fun σ hσ => by
      obtain ⟨s, hs, hσs⟩ := hR₀.2.1 σ hσ
      exact mem_iUnion₂.2 ⟨s, hs, hσ, hσs⟩
  have hsub₀ : IsSubdivision R₀ K := ⟨hR₀.1, fun σ hσ => by
    obtain ⟨s, hs, hσs⟩ := hR₀.2.1 σ hσ
    exact ⟨s, hs, (subset_convexHull ℝ _).trans hσs⟩⟩
  obtain ⟨R, W, P, hRfin, hsub₁, hWf, hWw, hstraight⟩ :=
    exists_straight_vertexMaps hR₀fin (hR₀.1.symm ▸ hbij)
      (fun s hs => hcont.mono (hR₀.1 ▸ R₀.convexHull_subset_space hs)) hWf₀ hWw₀ P₀
      (hA.of_isSubdivision hsub₀) hA₂
  have hsub := hsub₁.trans hsub₀
  have hsp := hsub.space_eq
  have hbijR : BijOn f R.space univ := hsp.symm ▸ hbij
  have hcontR : ContinuousOn f R.space := hsp.symm ▸ hcont
  have hA' := hA.of_isSubdivision hsub
  obtain ⟨cs, hcs, hvert, hchart⟩ := P.exists_smoothStructure fun _ => 1
  let := cs
  have hchart' : ∀ p, ∃ φ ∈ atlas (EuclideanSpace ℝ (Fin 3)) M,
      p ∈ φ.source ∧ W.IsRegularAt φ p :=
    fun p => (hchart p).imp fun φ h => ⟨h.1, h.2.1, h.2.2.1⟩
  refine ⟨cs, hcs, R, hsub, ⟨hRfin, hbijR.injOn, hcontR, fun φ hφ s hs =>
    isRegularOn_of_regularCharts P hWf hWw hchart' hs (hcontR.mono (R.convexHull_subset_space hs))
      φ hφ⟩, fun p hp => ?_⟩
  obtain ⟨x, hxA, rfl⟩ := hp
  obtain ⟨σ, hσ, hxσ⟩ := exists_face_mem_openFace R (hA'.subset hxA)
  rcases (Nat.succ_le_of_lt (R.nonempty_of_mem_faces hσ).card_pos).eq_or_lt with hc | hc
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 hc.symm
    rw [openFace_singleton, mem_singleton_iff] at hxσ
    subst hxσ
    obtain ⟨D, c₀, hD, hev⟩ := hstraight x hσ hxA
    have hcar : W.carrier (f x) = {x} := by
      ext y
      rw [W.mem_carrier, hWw y x (hA'.subset hxA),
          bary_pos_iff hσ (by rw [openFace_singleton]; rfl)]
    obtain ⟨φ, hφ, hxφ, hφf⟩ := hvert x (f x) hcar
    exact ⟨φ, IsManifold.subset_maximalAtlas hφ, hxφ, D, c₀, hD, by rwa [hφf]⟩
  · exact exists_line_chart_of_segment P hbijR hcontR
        (continuous_comp_invFunOn hbijR (fun s hs => hcontR.mono (R.convexHull_subset_space hs))
          (fun C _ => hRfin.subset fun s hs => hs.1) fun s _ => continuousOn_id)
        hWf hWw hchart' hA' hA₂ hσ hxσ hxA hc

end Manifold3
