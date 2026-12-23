/-
The gleams of shadows that differ by a twist of one disc chart.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.Gathering
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.GleamComparison
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.TorusTurn

/-!
# Twisting one disc chart radially

Let the chart `g` straighten a neighbourhood `g(cube)` of a point of a region, let `H₂` carry it to
the target, and let a bijection `H` of neighbouring polyhedra differ from `H₂` on the common solid
torus by a map `v` of the normal squares.  Extending `v` along the radii of the sheet gives a map
off the normal square over the centre that carries pairs with this one singular point to such
pairs.  So two line fields have gleams differing by the turning of `v`.

## Main results

* `HandleCalculus.LineField.radialTurn`: the extension along the radii.
* `HandleCalculus.LineField.exists_gleam_sub_eq_axisTurn`: the gleams differ by the turning.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex Canon Canon.MarkedSphere

open scoped Real

namespace HandleCalculus.LineField

/-- The second coordinates of `v` over the directions of the nonzero planar coordinates. -/
def radialTurn (v : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ)) (w : ℂ × ℂ) : ℂ :=
  toComplex (v (‖toComplex.symm w.1‖⁻¹ • toComplex.symm w.1, toComplex.symm w.2)).2

/-- The direction of a nonzero planar coordinate lies on the circle. -/
theorem direction_mem_plSphere {a : ℂ} (ha : a ≠ 0) :
    ‖toComplex.symm a‖⁻¹ • toComplex.symm a ∈ plSphere 1 := by
  have h0 : toComplex.symm a ≠ 0 := fun e ↦
    ha (toComplex.symm.injective (e.trans (map_zero _).symm))
  have hn : ‖‖toComplex.symm a‖⁻¹ • toComplex.symm a‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  refine ⟨fun i ↦ (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm _ i).trans hn.le), ?_⟩
  by_contra! hne
  have := (pi_norm_lt_iff zero_lt_one).2 fun i ↦
    ((norm_le_pi_norm _ i).trans_eq hn).lt_of_ne (hne i)
  exact this.ne hn

/-- The direction of a positive multiple of a point of the circle is that point. -/
theorem direction_of_mem_plSphere {p : Fin 2 → ℝ} (hp : p ∈ plSphere 1) {c : ℝ} (hc : 0 < c) :
    ‖toComplex.symm (c * toComplex p)‖⁻¹ • toComplex.symm (c * toComplex p) = p := by
  have he : toComplex.symm ((c : ℂ) * toComplex p) = c • p := by
    rw [← Complex.real_smul, map_smul, toComplex.symm_apply_apply]
  have hn : ‖p‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 hp.1) ?_
    obtain ⟨i, hi⟩ := hp.2
    exact hi ▸ norm_le_pi_norm p i
  rw [he, norm_smul, hn, mul_one, Real.norm_of_nonneg hc.le, inv_smul_smul₀ hc.ne']

/-- A planar coordinate inside the unit disc has norm at most one in the square. -/
theorem symm_mem_plBall_of_mem {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) : toComplex.symm a ∈ plBall 2 :=
  symm_mem_plBall (mem_ball_zero_iff.1 ha).le

/-- An embedded cube centred in a flat simple polyhedron covers neighbourhoods of the images of
all points near its centre. -/
theorem exists_radius_image_mem_nhdsWithin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W X : Set E} (hX : IsFlatSimpleSubpolyhedron X W) {g : (Fin 4 → ℝ) → E}
    (hgc : ContinuousOn g (Icc (-1) 1)) (hgi : InjOn g (Icc (-1) 1))
    (hgW : g '' Icc (-1) 1 ⊆ W) (hg0 : g 0 ∈ X) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
      ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, ‖q‖ ≤ r → g '' Icc (-1) 1 ∈ 𝓝[W] g q := by
  obtain ⟨c, m, -, hc, hc0, -, hcn, -⟩ := hX.2 _ hg0
  have hball : ∀ q : Fin 4 → ℝ, ‖q‖ ≤ 1 → q ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun q h ↦
    mem_cube_of_norm_le h
  have hcube : Icc (-1 : Fin 4 → ℝ) 1 ⊆ closedBall 0 1 := fun q hq ↦
    mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ abs_le.2 ⟨hq.1 i, hq.2 i⟩)
  have hcc := Geometry.SimplicialComplex.IsPLEmbeddingOn.continuousOn hc
  have hopen : ∀ V ∈ 𝓝 (0 : Fin 4 → ℝ), c '' V ∈ 𝓝[W] c 0 := fun V hV ↦ by
    refine nhdsWithin_le_of_mem (hc0.symm ▸ hcn) ?_
    exact image_mem_nhdsWithin_image isCompact_Icc hcc hc.1 (hball 0 (by simp))
      (mem_nhdsWithin_of_mem_nhds hV)
  have hsub : ball (0 : Fin 4 → ℝ) 1 ⊆ Icc (-1) 1 := fun q hq ↦
    hball q (mem_ball_zero_iff.1 hq).le
  have hg : g '' ball 0 1 ∈ 𝓝[W] g 0 :=
    plane_image_mem_nhdsWithin (Φ₀ := c) (u₀ := 0) one_pos
      (hcc.mono fun q hq ↦ hball q (mem_closedBall_zero_iff.1 hq))
      (hc.1.mono fun q hq ↦ hball q (mem_closedBall_zero_iff.1 hq)) hopen hc0.symm isOpen_ball
      (mem_ball_self one_pos) (hgc.mono hsub) (hgi.mono hsub)
      fun q hq ↦ hgW (mem_image_of_mem g (hsub hq))
  obtain ⟨O, hO, h0O, hOsub⟩ := mem_nhdsWithin.1 hg
  obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhdsWithin_iff.1
    ((hgc 0 (hball 0 (by simp))).preimage_mem_nhdsWithin (hO.mem_nhds h0O))
  refine ⟨min (δ / 2) (1 / 2), by positivity, min_le_right _ _, fun q hq hqr ↦ ?_⟩
  have hqO : g q ∈ O := hδO ⟨mem_ball_zero_iff.2
    (hqr.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))), hq⟩
  exact mem_nhdsWithin.2 ⟨O, hO, hqO, fun e he ↦ image_mono hsub (hOsub he)⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {W : SimplicialComplex ℝ E} {W' : SimplicialComplex ℝ F} {ω : W.Orientation 4}
  {ω' : W'.Orientation 4} {X : Set E} {X' D' : Set F} {x₀ : E} {k : ℕ}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {fC : (Fin k → ℝ) → E} {f : E → F}
  {g : (Fin 4 → ℝ) → E} {H H₂ : E → F} {M : Set E} {M' : Set F} {q₀ : Fin 2 → ℝ}
  {v : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ)}

/-- **Gleams and the turning of a radial twist.**  Two line fields of corresponding regions have
gleams differing by the turning of `v` per turn of the loop. -/
theorem exists_gleam_sub_eq_axisTurn (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (hX' : IsFlatSimpleSubpolyhedron X' W'.space)
    (hXW : X ⊆ W.space) (hX'W' : X' ⊆ W'.space)
    (hC : IsCutSurface X (regionAt X x₀) C fC) (hD : regionAt X x₀ ⊆ discPoints X)
    (hC' : IsCutSurface X' D' C (f ∘ fC)) (hD' : D' ⊆ discPoints X')
    (hCX : MapsTo fC C.space X) (hf : InjOn f X) (hfX : MapsTo f X X')
    (hg : ω.IsPositiveCube g) (hgW : g '' Icc (-1) 1 ⊆ W.space)
    (hgX : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ X ↔ normalCoord q = 0)
    (hgD : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ X → g q ∈ regionAt X x₀)
    (hH₂ : IsPLEmbeddingOn (Icc (-1 : Fin 4 → ℝ) 1) (H₂ ∘ g)) (hg' : ω'.IsPositiveCube (H₂ ∘ g))
    (hH₂W : (H₂ ∘ g) '' Icc (-1) 1 ⊆ W'.space)
    (hH₂X : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, H₂ (g q) ∈ X' ↔ g q ∈ X)
    (hH₂f : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ X → H₂ (g q) = f (g q))
    (hM : IsCompactPolyhedron M) (hMW : M ⊆ W.space) (hM'W : M' ⊆ W'.space)
    (hH : IsPiecewiseAffineBijOn H M M') (hHX : ∀ a ∈ M, H a ∈ X' ↔ a ∈ X)
    (hHf : EqOn H f (X ∩ M))
    (hcov : ∀ y ∈ C.space, M ∪ g '' Icc (-1) 1 ∈ 𝓝[W.space] fC y)
    (hcov' : ∀ y ∈ C.space, M' ∪ (H₂ ∘ g) '' Icc (-1) 1 ∈ 𝓝[W'.space] f (fC y))
    (hmeet : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ M ↔ ‖toComplex.symm (planeCoord q)‖ = 1)
    (hmeet' : M' ∩ (H₂ ∘ g) '' Icc (-1) 1 ⊆ H '' (M ∩ g '' Icc (-1) 1))
    (hHv : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ M →
      H (g q) = H₂ (g (movedPoint q (radialTurn v (planeCoord q, normalCoord q)))))
    (hvc : ContinuousOn v (plSphere 1 ×ˢ plBall 2))
    (hvm : ∀ p ∈ plSphere 1, MapsTo (fun z ↦ (v (p, z)).2) (plBall 2) (plBall 2))
    (hv0 : ∀ p ∈ plSphere 1, ∀ z ∈ plBall 2, (v (p, z)).2 = 0 ↔ z = 0)
    (hvi : ∀ p ∈ plSphere 1, InjOn (fun z ↦ (v (p, z)).2) (plBall 2))
    (hq₀ : q₀ ∈ plSphere 1) (hvq : ∀ z ∈ plBall 2, (v (q₀, z)).2 = z) :
    ∃ (L : RegionLineField ω X (regionAt X x₀)) (L' : RegionLineField ω' X' D'),
      ∀ γ : ℝ → Fin 2 → ℝ, ContinuousOn γ (Icc 0 1) → MapsTo γ (Icc 0 1) (plSphere 1) →
        γ 1 = γ 0 → ∀ z ∈ plBall 2, z ≠ 0 → axisTurn v γ z =
          ((L'.gleam - L.gleam : ℝ) : ℂ) *
            Complex.logChange (fun t : unitInterval ↦ toComplex (γ t)) := by
  classical
  set B := (C.boundary 2).space
  set I : Set (Fin 4 → ℝ) := Icc (-1) 1
  have hgp : IsPLEmbeddingOn I g := hg.1
  have hgc : ContinuousOn g I := Geometry.SimplicialComplex.IsPLEmbeddingOn.continuousOn hgp
  have hgi : InjOn g I := hgp.1
  have hg'c : ContinuousOn (H₂ ∘ g) I :=
    Geometry.SimplicialComplex.IsPLEmbeddingOn.continuousOn hH₂
  have hB0c : IsClosed (g '' I) := (isCompact_Icc.image_of_continuousOn hgc).isClosed
  have h0 : (0 : Fin 4 → ℝ) ∈ I := mem_cube_of_norm_le (by simp)
  have hn0 : normalCoord (0 : Fin 4 → ℝ) = 0 := by
    apply Complex.ext <;> simp [normalCoord]
  -- the centre of the chart in the surface
  obtain ⟨y₀, hy₀, hy₀g⟩ := hC.interior.surjOn (hgD 0 h0 ((hgX 0 h0).2 hn0))
  have hfCi : InjOn fC (C.space \ B) := hC.interior.injOn
  have hfC'i : InjOn (f ∘ fC) (C.space \ B) := hf.comp hfCi fun y hy ↦ hCX hy.1
  obtain ⟨P, hPB, hP⟩ := exists_pairs_one_singular ω hW hX hC hy₀
  have hg0 : g 0 ∈ X := (hgX 0 h0).2 hn0
  obtain ⟨r₁, hr₁, hr₁h, hgn⟩ := exists_radius_image_mem_nhdsWithin hX hgc hgi hgW hg0
  obtain ⟨r₂, hr₂, -, hH₂n⟩ := exists_radius_image_mem_nhdsWithin hX' hg'c hH₂.1 hH₂W
    (show (H₂ ∘ g) 0 ∈ X' from (hH₂X 0 h0).2 hg0)
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hr1 : r ≤ 1 / 2 := (min_le_left _ _).trans hr₁h
  have hsheet : ∀ u ∈ closedBall (0 : ℂ) r, sheetPoint u ∈ I ∧ g (sheetPoint u) ∈ X := by
    intro u hu
    have hI : sheetPoint u ∈ I :=
      sheetPoint_mem ((mem_closedBall_zero_iff.1 hu).trans (hr1.trans (by norm_num)))
    exact ⟨hI, (hgX _ hI).2 (normalCoord_sheetPoint u)⟩
  have hchart : IsDiscChart W.space X C.space B fC g y₀ r :=
    { continuousOn := hgc, injOn := hgi, image_subset := hgW
      mem_nhds := fun q hq h ↦ hgn q hq (h.trans (min_le_left _ _))
      mem_iff := hgX
      pos := hr, le_one := hr1.trans (by norm_num), center := hy₀g.symm, mem := hy₀
      compact := hC.isCompact_space, continuousOn_map := hC.continuousOn, injOn_map := hfCi
      mapsTo := fun y hy ↦ ⟨hCX hy, hXW (hCX hy)⟩
      avoid := fun y hy u hu e ↦ by
        obtain ⟨hI, huX⟩ := hsheet u hu
        exact (hC.boundary hy).2 (e ▸ hD (hgD _ hI huX))
      cover := fun u hu ↦ by
        obtain ⟨hI, huX⟩ := hsheet u hu
        obtain ⟨y, hy, he⟩ := hC.interior.surjOn (hgD _ hI huX)
        exact ⟨y, hy.1, he⟩ }
  have hchart' : IsDiscChart W'.space X' C.space B (f ∘ fC) (H₂ ∘ g) y₀ r :=
    { continuousOn := hg'c, injOn := hH₂.1, image_subset := hH₂W
      mem_nhds := fun q hq h ↦ hH₂n q hq (h.trans (min_le_right _ _))
      mem_iff := fun q hq ↦ (hH₂X q hq).trans (hgX q hq)
      pos := hr, le_one := hr1.trans (by norm_num)
      center := by
        show H₂ (g 0) = f (fC y₀)
        rw [hH₂f 0 h0 ((hgX 0 h0).2 hn0), hy₀g]
      mem := hy₀, compact := hC.isCompact_space
      continuousOn_map := hC'.continuousOn, injOn_map := hfC'i
      mapsTo := fun y hy ↦ ⟨hfX (hCX hy), hX'W' (hfX (hCX hy))⟩
      avoid := fun y hy u hu e ↦ by
        obtain ⟨hI, huX⟩ := hsheet u hu
        have e' : f (fC y) = f (g (sheetPoint u)) := e.trans (hH₂f _ hI huX)
        exact (hC.boundary hy).2
          (hf (hC.boundary hy).1 huX e' ▸ hD (hgD _ hI huX))
      cover := fun u hu ↦ by
        obtain ⟨hI, huX⟩ := hsheet u hu
        obtain ⟨y, hy, he⟩ := hC.interior.surjOn (hgD _ hI huX)
        exact ⟨y, hy.1, by show f (fC y) = _; rw [he, Function.comp_apply, hH₂f _ hI huX]⟩ }
  -- the twist in the chart
  set R₀ : Set ℂ := {0}ᶜ
  have hρdom : ∀ a : ℂ, a ≠ 0 → ∀ w : ℂ, toComplex.symm w ∈ plBall 2 →
      (‖toComplex.symm a‖⁻¹ • toComplex.symm a, toComplex.symm w) ∈ plSphere 1 ×ˢ plBall 2 :=
    fun a ha w hw ↦ ⟨direction_mem_plSphere ha, hw⟩
  have hρ0 : ∀ a : ℂ, a ≠ 0 → radialTurn v (a, 0) = 0 := fun a ha ↦ by
    rw [radialTurn, map_zero, (hv0 _ (direction_mem_plSphere ha) 0 fun i ↦ by simp).2 rfl, map_zero]
  have hρne : ∀ a : ℂ, a ≠ 0 → ∀ w : ℂ, toComplex.symm w ∈ plBall 2 → w ≠ 0 →
      radialTurn v (a, w) ≠ 0 := fun a ha w hw hw0 e ↦
    hw0 (toComplex.symm.injective (((hv0 _ (direction_mem_plSphere ha) _ hw).1
      (toComplex.injective (e.trans (map_zero _).symm))).trans (map_zero _).symm))
  have hρinj : ∀ a : ℂ, a ≠ 0 → InjOn (fun w ↦ radialTurn v (a, w))
      {w | toComplex.symm w ∈ plBall 2} := fun a ha w hw w' hw' e ↦
    toComplex.symm.injective (hvi _ (direction_mem_plSphere ha) hw hw' (toComplex.injective e))
  have hρb : ∀ a : ℂ, a ≠ 0 → ∀ w : ℂ, toComplex.symm w ∈ plBall 2 →
      |(radialTurn v (a, w)).re| ≤ 1 ∧ |(radialTurn v (a, w)).im| ≤ 1 := fun a ha w hw ↦ by
    have h := hvm _ (direction_mem_plSphere ha) hw
    exact ⟨by simpa [radialTurn, toComplex] using h 0, by simpa [radialTurn, toComplex] using h 1⟩
  have hρc : ContinuousOn (radialTurn v)
      {w : ℂ × ℂ | w.1 ≠ 0 ∧ toComplex.symm w.2 ∈ plBall 2} := by
    have hs : Continuous fun w : ℂ × ℂ ↦ toComplex.symm w.1 :=
      toComplex.symm.continuous.comp continuous_fst
    refine toComplex.continuous.comp_continuousOn (continuous_snd.comp_continuousOn
      (hvc.comp (f := fun w : ℂ × ℂ ↦
        (‖toComplex.symm w.1‖⁻¹ • toComplex.symm w.1, toComplex.symm w.2)) ?_
          fun w hw ↦ hρdom _ hw.1 _ hw.2))
    refine ((hs.norm.continuousOn.inv₀ fun w hw e ↦ hw.1 ?_).smul hs.continuousOn).prodMk
      (toComplex.symm.continuous.comp continuous_snd).continuousOn
    exact toComplex.symm.injective ((norm_eq_zero.1 e).trans (map_zero _).symm)
  have hnb : ∀ q ∈ I, toComplex.symm (normalCoord q) ∈ plBall 2 := fun q hq i ↦ by
    fin_cases i
    · simpa [toComplex, normalCoord] using abs_le.2 ⟨hq.1 2, hq.2 2⟩
    · simpa [toComplex, normalCoord] using abs_le.2 ⟨hq.1 3, hq.2 3⟩
  set μ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun q ↦
    movedPoint q (radialTurn v (planeCoord q, normalCoord q))
  have hμI : ∀ q ∈ I, planeCoord q ≠ 0 → μ q ∈ I := fun q hq hp ↦
    movedPoint_mem hq (hρb _ hp _ (hnb q hq))
  have hμi : InjOn μ {q | q ∈ I ∧ planeCoord q ≠ 0} := by
    rintro q ⟨hq, hp⟩ q' ⟨hq', -⟩ e
    have e0 : q 0 = q' 0 := by simpa [μ, movedPoint] using congrFun e 0
    have e1 : q 1 = q' 1 := by simpa [μ, movedPoint] using congrFun e 1
    have ep : planeCoord q' = planeCoord q := by
      apply Complex.ext <;> simp [planeCoord, e0, e1]
    have en := congrArg normalCoord e
    simp only [μ, normalCoord_movedPoint, ep] at en
    have hw : normalCoord q = normalCoord q' := hρinj _ hp (hnb q hq) (hnb q' hq') en
    funext i
    fin_cases i
    exacts [e0, e1, congrArg Complex.re hw, congrArg Complex.im hw]
  have hμc : ContinuousOn μ {q | q ∈ I ∧ planeCoord q ≠ 0} := by
    have hc := hρc.comp ((continuous_planeCoord.prodMk continuous_normalCoord).continuousOn
      (s := {q | q ∈ I ∧ planeCoord q ≠ 0})) fun q hq ↦ ⟨hq.2, hnb q hq.1⟩
    refine continuousOn_pi.2 fun i ↦ ?_
    fin_cases i <;> simp only [μ, movedPoint, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    exacts [(continuous_apply (0 : Fin 4)).continuousOn,
      (continuous_apply (1 : Fin 4)).continuousOn,
      Complex.continuous_re.comp_continuousOn hc, Complex.continuous_im.comp_continuousOn hc]
  -- the map
  set G : E → F := fun a ↦ if a ∈ M then H a else H₂ (g (μ (cubeCoord g a)))
  have hGM : EqOn G H M := fun a ha ↦ if_pos ha
  have hGg : ∀ q ∈ I, G (g q) = H₂ (g (μ q)) := fun q hq ↦ by
    by_cases h : g q ∈ M
    · rw [hGM h, hHv q hq h]
    · rw [show G (g q) = H₂ (g (μ (cubeCoord g (g q)))) from if_neg h,
        show cubeCoord g (g q) = q from hgi.leftInvOn_invFunOn hq]
  set S : Set E := g '' {q | q ∈ I ∧ planeCoord q = 0}
  have hScl : IsClosed S := by
    refine (IsCompact.image_of_continuousOn ?_ (hgc.mono fun q hq ↦ hq.1)).isClosed
    exact isCompact_Icc.inter_right (isClosed_eq continuous_planeCoord continuous_const)
  have hrest : ∀ a ∈ g '' I, a ∉ S → ∃ q ∈ I, planeCoord q ≠ 0 ∧ g q = a := by
    rintro _ ⟨q, hq, rfl⟩ ha
    exact ⟨q, hq, fun e ↦ ha ⟨q, ⟨hq, e⟩, rfl⟩, rfl⟩
  have hGc : ContinuousOn G ((M ∪ g '' I) \ S) := by
    have h1 : ContinuousOn G (g '' I \ S) := by
      have hinv :=
        Geometry.SimplicialComplex.IsPLEmbeddingOn.continuousOn_invFunOn hgp isCompact_Icc
      have hm : MapsTo (cubeCoord g) (g '' I \ S) {q | q ∈ I ∧ planeCoord q ≠ 0} := fun a ha ↦ by
        obtain ⟨q, hq, hp, rfl⟩ := hrest a ha.1 ha.2
        rw [show cubeCoord g (g q) = q from hgi.leftInvOn_invFunOn hq]
        exact ⟨hq, hp⟩
      refine ((hg'c.comp (hμc.comp (hinv.mono sdiff_subset) hm) fun a ha ↦
        hμI _ (hm ha).1 (hm ha).2)).congr fun a ha ↦ ?_
      obtain ⟨q, hq, hp, rfl⟩ := hrest a ha.1 ha.2
      rw [hGg q hq]
      show _ = H₂ (g (μ (cubeCoord g (g q))))
      rw [show cubeCoord g (g q) = q from hgi.leftInvOn_invFunOn hq]
    have hMc : IsClosed M := (Canon.GluingSpines.isCompact_of_isCompactPolyhedron hM).isClosed
    intro a ha
    rw [union_sdiff_distrib, continuousWithinAt_union]
    constructor
    · by_cases haM : a ∈ M
      · exact ((hH.isPiecewiseAffineOn.1.congr hGM).mono sdiff_subset) a ⟨haM, ha.2⟩
      · exact continuousWithinAt_of_notMem_closure fun hcl ↦
          haM (hMc.closure_eq ▸ closure_mono sdiff_subset hcl)
    · by_cases haB : a ∈ g '' I
      · exact h1 a ⟨haB, ha.2⟩
      · exact continuousWithinAt_of_notMem_closure fun hcl ↦
          haB (hB0c.closure_eq ▸ closure_mono sdiff_subset hcl)
  have hMS : ∀ q ∈ I, g q ∈ M → planeCoord q ≠ 0 := fun q hq hm e ↦ by
    have := (hmeet q hq).1 hm
    simp [e] at this
  have hGi : InjOn G ((M ∪ g '' I) \ S) := by
    -- points of the two pieces with one image
    have hmix : ∀ a ∈ M, ∀ q ∈ I, planeCoord q ≠ 0 → G a = G (g q) → a = g q := by
      intro a ha q hq hp e
      rw [hGM ha, hGg q hq] at e
      obtain ⟨b, ⟨hbM, q', hq', rfl⟩, hbe⟩ :=
        hmeet' ⟨hH.bijOn.mapsTo ha, e.symm ▸ ⟨μ q, hμI q hq hp, rfl⟩⟩
      have hab : g q' = a := hH.bijOn.injOn hbM ha hbe
      subst hab
      rw [hHv q' hq' hbM] at e
      exact congrArg g (hμi ⟨hq', hMS q' hq' hbM⟩ ⟨hq, hp⟩
        (hH₂.1 (hμI q' hq' (hMS q' hq' hbM)) (hμI q hq hp) e))
    rintro a ⟨ha | ha, haS⟩ b ⟨hb | hb, hbS⟩ e
    · rw [hGM ha, hGM hb] at e
      exact hH.bijOn.injOn ha hb e
    · obtain ⟨q, hq, hp, rfl⟩ := hrest b hb hbS
      exact hmix a ha q hq hp e
    · obtain ⟨q, hq, hp, rfl⟩ := hrest a ha haS
      exact (hmix b hb q hq hp e.symm).symm
    · obtain ⟨q, hq, hp, rfl⟩ := hrest a ha haS
      obtain ⟨q', hq', hp', rfl⟩ := hrest b hb hbS
      rw [hGg q hq, hGg q' hq'] at e
      exact congrArg g (hμi ⟨hq, hp⟩ ⟨hq', hp'⟩ (hH₂.1 (hμI q hq hp) (hμI q' hq' hp') e))
  have hGX : ∀ a ∈ ((M ∪ g '' I) \ S), a ∉ X → G a ∈ W'.space \ X' := by
    rintro a ⟨ha | ha, haS⟩ haX
    · rw [hGM ha]
      exact ⟨hM'W (hH.bijOn.mapsTo ha), fun h ↦ haX ((hHX a ha).1 h)⟩
    · obtain ⟨q, hq, hp, rfl⟩ := hrest a ha haS
      rw [hGg q hq]
      refine ⟨hH₂W ⟨μ q, hμI q hq hp, rfl⟩, fun h ↦ ?_⟩
      have h1 := (hgX _ (hμI q hq hp)).1 ((hH₂X _ (hμI q hq hp)).1 h)
      rw [normalCoord_movedPoint] at h1
      exact hρne _ hp _ (hnb q hq) (fun e ↦ haX ((hgX q hq).2 e)) h1
  have hGf : ∀ a ∈ (M ∪ g '' I) \ S, a ∈ X → G a = f a := by
    rintro a ⟨ha | ha, haS⟩ haX
    · rw [hGM ha]
      exact hHf ⟨haX, ha⟩
    · obtain ⟨q, hq, hp, rfl⟩ := hrest a ha haS
      have hn := (hgX q hq).1 haX
      have hfix : μ q = q := by
        simp only [μ, hn, hρ0 _ hp]
        funext i
        fin_cases i
        exacts [rfl, rfl, (congrArg Complex.re hn).symm, (congrArg Complex.im hn).symm]
      rw [hGg q hq, hfix, hH₂f q hq haX]
  -- the boundary of the surface is off the chart
  have hbdB : ∀ y ∈ B, fC y ∉ g '' I := by
    rintro y hy ⟨q, hq, he⟩
    exact (hC.boundary hy).2 (he ▸ hD (hgD q hq (he ▸ (hC.boundary hy).1)))
  have hint : ∀ y ∈ C.space, y ∉ B → y ≠ y₀ → ∃ O, IsOpen O ∧ fC y ∈ O ∧
      ContinuousOn G (O ∩ W.space) ∧ InjOn G (O ∩ W.space) ∧
      (∀ a ∈ O ∩ (W.space \ X), G a ∈ W'.space \ X') ∧
      ∀ z ∈ C.space, fC z ∈ O → G (fC z) = (f ∘ fC) z := by
    intro y hy hyB hne
    have hyS : fC y ∉ S := by
      rintro ⟨q, ⟨hq, hp⟩, he⟩
      have hn := (hgX q hq).1 (he ▸ hCX hy)
      have hq0 : q = 0 := by
        funext i
        fin_cases i
        exacts [congrArg Complex.re hp, congrArg Complex.im hp, congrArg Complex.re hn,
          congrArg Complex.im hn]
      exact hne (hfCi ⟨hy, hyB⟩ hy₀ (by rw [← he, hq0, hy₀g]))
    obtain ⟨O, hO, hyO, hOsub⟩ := mem_nhdsWithin.1 (hcov y hy)
    have hsub : O ∩ Sᶜ ∩ W.space ⊆ (M ∪ g '' I) \ S := fun a ha ↦ ⟨hOsub ⟨ha.1.1, ha.2⟩, ha.1.2⟩
    exact ⟨O ∩ Sᶜ, hO.inter hScl.isOpen_compl, ⟨hyO, hyS⟩, hGc.mono hsub, hGi.mono hsub,
      fun a ha ↦ hGX a (hsub ⟨ha.1, ha.2.1⟩) ha.2.2,
      fun z hz hzO ↦ hGf _ (hsub ⟨hzO, hXW (hCX hz)⟩) (hCX hz)⟩
  have hbd : ∀ y ∈ B, ∃ P₁ P₁', IsPiecewiseAffineBijOn G P₁ P₁' ∧
      IsCompactPolyhedron P₁ ∧ P₁ ⊆ W.space ∧ P₁' ⊆ W'.space ∧ P₁ ∈ 𝓝[W.space] fC y ∧
      P₁' ∈ 𝓝[W'.space] G (fC y) ∧ (∀ a ∈ P₁, G a ∈ X' ↔ a ∈ X) ∧
      ∀ z ∈ C.space, fC z ∈ P₁ → G (fC z) = (f ∘ fC) z := by
    intro y hy
    have hyC : y ∈ C.space := IsCutSurface.boundary_subset hy
    have hMn : M ∈ 𝓝[W.space] fC y := by
      filter_upwards [hcov y hyC, mem_nhdsWithin_of_mem_nhds
        (hB0c.isOpen_compl.mem_nhds (hbdB y hy))] with a ha hna
      exact ha.resolve_right hna
    have hyM : fC y ∈ M := mem_of_mem_nhdsWithin (hXW (hCX hyC)) hMn
    have hGy : G (fC y) = f (fC y) := by rw [hGM hyM, hHf ⟨hCX hyC, hyM⟩]
    refine ⟨M, M', ⟨hH.isPiecewiseAffineOn.congr hGM, hH.bijOn.congr hGM.symm⟩, hM, hMW, hM'W,
      hMn, hGy ▸ ?_, fun a ha ↦ hGM ha ▸ hHX a ha, fun z hz hzM ↦ ?_⟩
    · have hc : IsClosed ((H₂ ∘ g) '' I) := (isCompact_Icc.image_of_continuousOn hg'c).isClosed
      have hno : f (fC y) ∉ (H₂ ∘ g) '' I := by
        rintro ⟨q, hq, he⟩
        have hqX : g q ∈ X := (hH₂X q hq).1 (by
          rw [show H₂ (g q) = f (fC y) from he]
          exact hfX (hCX hyC))
        rw [Function.comp_apply, hH₂f q hq hqX] at he
        exact hbdB y hy ⟨q, hq, hf hqX (hCX hyC) he⟩
      filter_upwards [hcov' y hyC,
        mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hno)] with a ha hna
      exact ha.resolve_right hna
    · rw [hGM hzM, hHf ⟨hCX hz, hzM⟩]
      rfl
  -- the start of the loop
  obtain ⟨c, t₀, hc, ht₀, hct⟩ : ∃ c t₀ : ℝ, 0 < c ∧ t₀ ∈ Icc (0 : ℝ) 1 ∧
      (r : ℂ) * Complex.exp (2 * π * Complex.I * t₀) = c * toComplex q₀ := by
    have hne : toComplex q₀ ≠ 0 := fun e ↦ by
      obtain ⟨i, hi⟩ := hq₀.2
      simp [toComplex.injective (e.trans (map_zero _).symm)] at hi
    have hn : (0 : ℝ) < ‖toComplex q₀‖ := norm_pos_iff.2 hne
    set a := (toComplex q₀).arg / (2 * π)
    refine ⟨r / ‖toComplex q₀‖, Int.fract a, by positivity,
      ⟨Int.fract_nonneg a, (Int.fract_lt_one a).le⟩, ?_⟩
    have he : Complex.exp (2 * π * Complex.I * ((Int.fract a : ℝ) : ℂ)) =
        Complex.exp ((toComplex q₀).arg * Complex.I) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-⌊a⌋, ?_⟩
      have : (toComplex q₀).arg = a * (2 * π) := by
        simp only [a]
        field_simp
      rw [this, Int.fract]
      push_cast
      ring
    have hn' : (‖toComplex q₀‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [he]
    have hpolar := Complex.norm_mul_exp_arg_mul_I (toComplex q₀)
    push_cast
    field_simp
    linear_combination (r : ℂ) * hpolar
  obtain ⟨L, L', hL⟩ := exists_gleam_sub_eq (ω := ω) (ω' := ω') (G := G) (ρ := radialTurn v)
    (R := 1) (δ := 1) hX hX' hXW hX'W' hC hD hC' hD' hPB hP hchart hg hchart' hg' hint hbd
    (by linarith) one_pos
    (hρc.mono fun w hw ↦ ⟨hw.1.2, symm_mem_plBall_of_mem hw.2⟩)
    (fun a ha ↦ (hρinj a ha.2).mono fun w hw ↦ symm_mem_plBall_of_mem hw)
    (fun a ha ↦ hρ0 a ha.2)
    (fun a ha w hw ↦ hρb a ha.2 w (symm_mem_plBall_of_mem hw))
    ⟨t₀, ht₀, fun w hw ↦ by
      rw [radialTurn, hct, direction_of_mem_plSphere hq₀ hc, hvq _ (symm_mem_plBall_of_mem hw),
        toComplex.apply_symm_apply]⟩
    fun q hq _ _ ↦ hGg q hq
  refine ⟨L, L', fun γ hγc hγm hγl z hz hz0 ↦ ?_⟩
  have hu : IsAxisMap (γ 0) v := ⟨hvc, hv0, hvi _ (hγm (left_mem_Icc.2 zero_le_one))⟩
  obtain ⟨s, hs, hsn⟩ : ∃ s ∈ Ioc (0 : ℝ) 1, ‖toComplex (s • z)‖ < 1 := by
    refine ⟨(‖toComplex z‖ + 2)⁻¹, ⟨inv_pos.2 (by positivity),
      inv_le_one_of_one_le₀ (by linarith [norm_nonneg (toComplex z)])⟩, ?_⟩
    rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_lt_iff₀ (by positivity), mul_one]
    linarith
  have hne : ∀ t : unitInterval, toComplex (γ t) ≠ 0 := fun t e ↦ by
    obtain ⟨i, hi⟩ := (hγm t.2).2
    simp [toComplex.injective (e.trans (map_zero _).symm)] at hi
  have hcont : Continuous fun t : unitInterval ↦ toComplex (γ t) :=
    toComplex.continuous.comp (hγc.comp_continuous continuous_subtype_val fun t ↦ t.2)
  have hsmall : ∀ t : unitInterval, ((1 / 4 : ℝ) : ℂ) * toComplex (γ t) ∈ ball (0 : ℂ) 1 \ {0} := by
    refine fun t ↦ ⟨mem_ball_zero_iff.2 ?_, mul_ne_zero (by norm_num) (hne t)⟩
    have h0' : |γ t 0| ≤ 1 := (hγm t.2).1 0
    have h1' : |γ t 1| ≤ 1 := (hγm t.2).1 1
    have := Complex.norm_le_abs_re_add_abs_im (toComplex (γ t))
    simp [toComplex] at this
    rw [norm_mul, Complex.norm_real]
    simp [toComplex]
    linarith
  have key := hL (fun t ↦ ((1 / 4 : ℝ) : ℂ) * toComplex (γ t)) (continuous_const.mul hcont) hsmall
    (by simp [hγl]) (toComplex (s • z)) ⟨mem_ball_zero_iff.2 hsn, fun e ↦
      smul_ne_zero hs.1.ne' hz0 (toComplex.injective ((mem_singleton_iff.1 e).trans
        (map_zero _).symm))⟩
  rw [Complex.logChange_const_mul (by norm_num) hcont hne] at key
  rw [← hu.axisTurn_smul hγc hγm rfl hγl hz hz0 hs, ← key]
  exact congrArg Complex.logChange (funext fun t ↦ by
    rw [radialTurn, direction_of_mem_plSphere (hγm t.2) (by norm_num), toComplex.symm_apply_apply])

end HandleCalculus.LineField

end
