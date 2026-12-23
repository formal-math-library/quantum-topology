import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.LiftExtension
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Bands
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.HalfPlaneCharts
import Canon.Other.Proofs.Lemmas.Skein.TangleMap

/-!
# The two sides of a band along a cut

A band whose zero line lies on the cuts and whose other lines avoid them has two sides in the
pieces of the cut surface: positive half plane charts over its closed halves, whose edges are the
two lifts of the zero line. Nothing else lies over the band.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The interior points of a surface are dense. -/
lemma dense_interiorPoints {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] :
    Dense {x : M | (𝓡∂ 2).IsInteriorPoint x} := by
  intro z
  set e := extChartAt (𝓡∂ 2) z
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  have hc : ∀ᶠ w in 𝓝[range (𝓡∂ 2)] e z, w ∈ e.target ∧ e.symm w ∈ N := by
    refine Filter.Eventually.and (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) z) ?_
    have := (continuousAt_extChartAt_symm (I := 𝓡∂ 2) z).continuousWithinAt (s := range (𝓡∂ 2))
    exact this.preimage_mem_nhdsWithin (by rwa [e.left_inv (mem_extChartAt_source z)])
  obtain ⟨U, hU, hUr⟩ := Filter.eventually_inf_principal.1 hc |>.exists_mem
  obtain ⟨w, hwU, hwi⟩ := mem_closure_iff_nhds.1
    ((𝓡∂ 2).range_subset_closure_interior (extChartAt_target_subset_range z
      (mem_extChartAt_target z))) U hU
  obtain ⟨hw, hwN⟩ := hUr w hwU (interior_subset hwi)
  refine ⟨e.symm w, hwN, ?_⟩
  have hs : e.symm w ∈ (chartAt (EuclideanHalfSpace 2) z).source :=
    extChartAt_source (𝓡∂ 2) (x := z) ▸ e.map_target hw
  refine ((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ z) hs).2 ?_
  rw [show ((chartAt (EuclideanHalfSpace 2) z).extend (𝓡∂ 2)) (e.symm w) = w from e.right_inv hw]
  refine mem_interior_iff_mem_nhds.2 ?_
  rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hwi)]
  exact extChartAt_target_mem_nhdsWithin_of_mem hw

variable {S : MarkedSurface} (G : SurfaceGluing S) (b : LevelBand S.punctured)

/-- The sign of a side of a band. -/
def sideSign (s : Bool) : ℝ := if s then 1 else -1

/-- A sign of a side squares to one. -/
lemma sideSign_mul_self (s : Bool) : sideSign s * sideSign s = 1 := by cases s <;> simp [sideSign]

/-- The coordinates in the band of a point with coordinates on one of its sides. -/
def sideCoord (τ : ℝ) (s : Bool) (v : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (sideSign s * v 0, sideSign s * τ * v 1)

/-- The two closed sides of a band as half plane charts of the pieces of a cut surface. -/
structure BandSides where
  /-- The orientation of the band: `1` or `-1`. -/
  sign : ℝ
  sign_sq : sign * sign = 1
  /-- The pieces of the sides. -/
  piece : Bool → Fin G.numPieces
  /-- The charts of the sides. -/
  chart : ∀ s, EuclideanHalfSpace 2 → (G.piece (piece s)).punctured
  positive : ∀ s, IsPositiveHalfPlaneChart (G.piece (piece s)).puncturedOrientation (chart s)
  proj_chart : ∀ s p, G.proj (piece s) (chart s p) = b.toFun (sideCoord sign s p.1)
  apart : ∀ (s : Bool) (x y : EuclideanHalfSpace 2),
    (⟨piece s, chart s x⟩ : Σ k, (G.piece k).punctured) ≠ ⟨piece !s, chart (!s) y⟩
  exists_chart : ∀ z : Σ k, (G.piece k).punctured, G.proj z.1 z.2 ∈ b.range →
    ∃ s p, z = ⟨piece s, chart s p⟩

/-- The band in the coordinates of the plane, its lines read with the factor `τ`. -/
def bandPlane (τ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : S.punctured := b.toFun (v 0, τ * v 1)

/-- The band in the coordinates of the plane is smooth. -/
lemma contMDiff_bandPlane (τ : ℝ) : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (bandPlane b τ) :=
  b.contMDiff.comp (((contDiff_piLp_apply 2).prodMk
    (contDiff_const.mul (contDiff_piLp_apply 2))).contMDiff)

/-- The band in the coordinates of the plane has invertible differentials. -/
lemma bijective_differential_bandPlane {τ : ℝ} (hτ : τ ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    Bijective (differential (𝓡 2) (𝓡∂ 2) (bandPlane b τ) v) := by
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).prod (τ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hL : Bijective L := by
    refine ⟨fun x y e => PiLp.ext fun i => ?_, fun q => ⟨!₂[q.1, q.2 / τ], ?_⟩⟩
    · obtain ⟨h0, h1⟩ := Prod.mk_inj.1 e
      fin_cases i
      exacts [h0, mul_left_cancel₀ hτ h1]
    · ext <;> simp [L, mul_div_cancel₀ _ hτ]
  show Bijective (mfderiv (𝓡 2) (𝓡∂ 2) (b.toFun ∘ L) v)
  rw [mfderiv_comp v ((b.contMDiff _).mdifferentiableAt (by simp))
    L.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, L.fderiv]
  exact (b.bijective_mfderiv _).comp hL

/-- One of the two readings of a band preserves the orientations. -/
lemma exists_sign_preservesOrientationAt : ∃ τ : ℝ, τ * τ = 1 ∧ ∀ v,
    PreservesOrientationAt (standardOrientation 2) S.puncturedOrientation (bandPlane b τ) v := by
  have hall : ∀ τ : ℝ, τ * τ = 1 →
      PreservesOrientationAt (standardOrientation 2) S.puncturedOrientation (bandPlane b τ) 0 →
      ∀ v, PreservesOrientationAt (standardOrientation 2) S.puncturedOrientation
        (bandPlane b τ) v :=
    fun τ hτ h v => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => ((contMDiff_bandPlane b τ) y).of_le (by simp))
      (fun y _ => bijective_differential_bandPlane b (left_ne_zero_of_mul_eq_one hτ) y)
      (mem_univ _) h (mem_univ v)
  rcases preservesOrientationAt_or_neg (o := standardOrientation 2) (o' := S.puncturedOrientation)
    (bijective_differential_bandPlane b (one_ne_zero (α := ℝ)) (0 : EuclideanSpace ℝ (Fin 2)))
    with h | h
  · exact ⟨1, one_mul 1, hall 1 (one_mul 1) h⟩
  refine ⟨-1, by norm_num, hall _ (by norm_num) ?_⟩
  -- the reflection of the lines reverses the orientation of the plane
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      (Matrix.toLpLin 2 2 (Matrix.diagonal ![(1 : ℝ), -1]))
  have hD : ∀ w : EuclideanSpace ℝ (Fin 2), D w 0 = w 0 ∧ D w 1 = -w 1 := fun w => by
    constructor <;> simp [D, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hdet : LinearMap.det D.toLinearMap = -1 := by simp [D]
  have hne : ¬PreservesOrientation D.toLinearMap (euclideanOrientation 2)
      (euclideanOrientation 2) := by
    rw [preservesOrientation_self_iff_det_pos, hdet]
    norm_num
  have hDo : PreservesOrientationAt (standardOrientation 2) (-standardOrientation 2) D
      (0 : EuclideanSpace ℝ (Fin 2)) := by
    refine (preservesOrientationAt_or_neg ?_).resolve_left fun h' => hne ?_
    · rw [differential, mfderiv_eq_fderiv, D.fderiv]
      have hu : IsUnit D.toLinearMap :=
        D.toLinearMap.isUnit_iff_isUnit_det.2 (by rw [hdet]; norm_num)
      exact (Module.End.isUnit_iff _).1 hu
    · rwa [PreservesOrientationAt, differential, mfderiv_eq_fderiv, D.fderiv] at h'
  rw [show bandPlane b (-1) = bandPlane b 1 ∘ D from funext fun w => by
    simp [bandPlane, hD w]]
  have h' : PreservesOrientationAt (-standardOrientation 2) S.puncturedOrientation (bandPlane b 1)
      (D 0) := by
    rw [map_zero, preservesOrientationAt_neg_left_iff]
    exact h
  exact h'.comp hDo ((contMDiff_bandPlane b 1).mdifferentiableAt (by simp))
    D.differentiableAt.mdifferentiableAt

variable {b}

/-- Off the zero line a band lies over interior points of the pieces only. -/
lemma mem_closure_band_sdiff (hcut : ∀ t, b.toFun (0, t) ∉ G.offCut)
    {z : Σ k, (G.piece k).punctured} (hz : G.proj z.1 z.2 ∈ b.range) :
    z ∈ closure {w : Σ k, (G.piece k).punctured |
      G.proj w.1 w.2 ∈ b.range ∧ b.level (G.proj w.1 w.2) ≠ 0} := by
  obtain ⟨k, z⟩ := z
  have hW : IsOpen (G.proj k ⁻¹' b.range) := b.isOpen_range.preimage (G.proj_contMDiff k).continuous
  have hz' : z ∈ closure (G.proj k ⁻¹' b.range ∩
      {w | (𝓡∂ 2).IsInteriorPoint w}) := by
    refine mem_closure_iff.2 fun U hU hzU => ?_
    obtain ⟨w, ⟨hwU, hwW⟩, hwi⟩ := (dense_interiorPoints (M := (G.piece k).punctured)
      ).inter_open_nonempty _ (hU.inter hW) ⟨z, hzU, hz⟩
    exact ⟨w, hwU, hwW, hwi⟩
  refine map_mem_closure (f := Sigma.mk k) continuous_sigmaMk hz' ?_
  rintro w ⟨⟨q, hq⟩, hi⟩
  refine ⟨⟨q, hq⟩, fun h0 => ?_⟩
  have hc : G.proj k w ∉ G.offCut := by
    rw [show G.proj k w = b.toFun q from hq.symm, show q = (0, q.2) from
      Prod.ext (by rwa [← hq, b.level_toFun] at h0) rfl]
    exact hcut q.2
  obtain ⟨c, hc⟩ : ∃ c, (G.proj k w : S.carrier) ∈ (G.cutArc c).inner := by
    simpa [SurfaceGluing.offCut] using hc
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint w).1 hi
    ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 ((G.fibre_cut _ ⟨c, hc⟩).2 ⟨k, w⟩ rfl))

variable (b)

/-- A band that meets the cuts exactly along its zero line has two sides. -/
theorem exists_bandSides (hoff : ∀ q : ℝ × ℝ, q.1 ≠ 0 → b.toFun q ∈ G.offCut)
    (hcut : ∀ t, b.toFun (0, t) ∉ G.offCut) : Nonempty (BandSides G b) := by
  classical
  obtain ⟨τ, hτ, hor⟩ := exists_sign_preservesOrientationAt b
  have hτ0 : τ ≠ 0 := left_ne_zero_of_mul_eq_one hτ
  set K : Set (EuclideanSpace ℝ (Fin 2)) := {v | 0 ≤ v 0}
  set O : Set (EuclideanSpace ℝ (Fin 2)) := {v | 0 < v 0}
  have hKc : Convex ℝ K := convex_halfSpace_ge (f := fun v : EuclideanSpace ℝ (Fin 2) => v 0)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  have hOc : Convex ℝ O := convex_halfSpace_gt (f := fun v : EuclideanSpace ℝ (Fin 2) => v 0)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  have hKO : K ⊆ closure O := by
    rw [closure_open_halfSpace]
  have hKu : UniqueDiffOn ℝ K := uniqueDiffOn_convex hKc
    ⟨EuclideanSpace.single 0 1, mem_interior_iff_mem_nhds.2 (mem_of_superset
      ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds
        (show (0 : ℝ) < (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 by simp))
      fun v (hv : 0 < v 0) => le_of_lt hv)⟩
  have hscoord : ∀ s (v : EuclideanSpace ℝ (Fin 2)),
      bandPlane b τ (sideSign s • v) = b.toFun (sideCoord τ s v) := fun s v => by
    simp [bandPlane, sideCoord, mul_left_comm τ, mul_assoc]
  have hsmul : ∀ s, ContMDiff (𝓡 2) (𝓡 2) ∞
      fun v : EuclideanSpace ℝ (Fin 2) => sideSign s • v :=
    fun s => (contDiff_id.const_smul (sideSign s)).contMDiff
  have hlift : ∀ s, ∃ k, ∃ g : EuclideanSpace ℝ (Fin 2) → (G.piece k).punctured,
      ContinuousOn g K ∧ ∀ v ∈ K, G.proj k (g v) = bandPlane b τ (sideSign s • v) := fun s => by
    refine G.exists_lift_extend (show O ⊆ K from fun v (hv : 0 < v 0) => hv.le) hKO
      hOc.isPreconnected
      ⟨EuclideanSpace.single 0 1, show (0 : ℝ) < _ by simp⟩ (fun x _ U hU => ?_)
      ((contMDiff_bandPlane b τ).comp (hsmul s)).continuous.continuousOn fun v hv => ?_
    · obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
      exact ⟨_, Metric.ball_mem_nhds x hr, hrU, ((convex_ball x r).inter hOc).isPreconnected⟩
    · show bandPlane b τ (sideSign s • v) ∈ G.offCut
      rw [hscoord]
      exact hoff _ (mul_ne_zero (by cases s <;> simp [sideSign]) (ne_of_gt hv))
  choose piece g hgc hgp using hlift
  set chart : ∀ s, EuclideanHalfSpace 2 → (G.piece (piece s)).punctured := fun s p => g s p.1
  have hpc : ∀ s p, G.proj (piece s) (chart s p) = b.toFun (sideCoord τ s p.1) := fun s p =>
    (hgp s p.1 p.2).trans (hscoord s p.1)
  have hsmooth : ∀ s, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (chart s) := fun s =>
    (G.contMDiffOn_lift hKu ((contMDiff_bandPlane b τ).comp (hsmul s)).contMDiffOn (hgc s)
      (hgp s)).comp_contMDiff (𝓡∂ 2).contMDiff fun p => p.2
  -- the points of a side from their images
  set inj : Bool → EuclideanHalfSpace 2 → Σ k, (G.piece k).punctured :=
    fun s p => ⟨piece s, chart s p⟩
  set pq : Bool → S.punctured → EuclideanHalfSpace 2 := fun s x =>
    planeCoords (sideSign s * (invFun b.toFun x).1) (sideSign s * τ * (invFun b.toFun x).2)
  have hinv : ∀ q, invFun b.toFun (b.toFun q) = q := leftInverse_invFun b.isOpenEmbedding.injective
  have hc : ∀ s p, pq s (b.toFun (sideCoord τ s p.1)) = p := fun s p => by
    have hs := sideSign_mul_self s
    refine Subtype.ext ?_
    simp only [pq, hinv, sideCoord]
    rw [show sideSign s * (sideSign s * p.1 0) = p.1 0 by linear_combination p.1 0 * hs,
      show sideSign s * τ * (sideSign s * τ * p.1 1) = p.1 1 by
        linear_combination (τ * τ * p.1 1) * hs + p.1 1 * hτ]
    exact val_planeCoords p.2
  have hc' : ∀ s q, 0 ≤ sideSign s * q.1 → sideCoord τ s (pq s (b.toFun q)).1 = q := fun s q h => by
    have hs := sideSign_mul_self s
    simp only [pq, hinv, sideCoord, planeCoords_zero h, planeCoords_one h]
    exact Prod.ext (by linear_combination q.1 * hs)
      (by linear_combination (τ * τ * q.2) * hs + q.2 * hτ)
  set Q : (Σ k, (G.piece k).punctured) → S.punctured := fun z => G.proj z.1 z.2
  have hQ : Continuous Q := continuous_sigma fun k => (G.proj_contMDiff k).continuous
  have hQinj : ∀ s p, Q (inj s p) = b.toFun (sideCoord τ s p.1) := hpc
  set W : Set (Σ k, (G.piece k).punctured) := Q ⁻¹' b.range
  have hW : IsOpen W := b.isOpen_range.preimage hQ
  have hFc : ∀ s, ContinuousOn (fun z => inj s (pq s (Q z))) W := fun s => by
    have hi : ContinuousOn (invFun b.toFun) b.range := by
      rintro _ ⟨q, rfl⟩
      exact (contMDiffAt_invFun b.contMDiff b.isOpenEmbedding
        (b.bijective_mfderiv q)).continuousAt.continuousWithinAt
    have hp : Continuous fun q : ℝ × ℝ =>
        planeCoords (sideSign s * q.1) (sideSign s * τ * q.2) := by
      unfold planeCoords halfPlanePoint
      fun_prop
    have h := (continuous_sigmaMk (σ := fun k => (G.piece k).punctured).comp
      (hsmooth s).continuous).comp_continuousOn
      (hp.comp_continuousOn (hi.comp (s := W) hQ.continuousOn fun _ h => h))
    exact h
  have hmiss : ∀ s, IsOpen (W ∩ {z | inj s (pq s (Q z)) ≠ z}) := fun s =>
    ((hFc s).prodMk continuousOn_id).isOpen_inter_preimage hW isClosed_diagonal.isOpen_compl
  -- every point over the band is on one of the sides
  have hside : ∀ z ∈ W, ∃ s, inj s (pq s (Q z)) = z := by
    intro z hz
    by_contra! hne
    obtain ⟨w, ⟨⟨-, h1⟩, ⟨-, h2⟩⟩, ⟨q, hq⟩, hl⟩ := mem_closure_iff.1
      (mem_closure_band_sdiff G hcut hz) _ ((hmiss true).inter (hmiss false))
      ⟨⟨hz, hne true⟩, ⟨hz, hne false⟩⟩
    have hqw : Q w = b.toFun q := hq.symm
    rw [← hq, b.level_toFun] at hl
    obtain ⟨s, hs⟩ : ∃ s, 0 ≤ sideSign s * q.1 := by
      rcases le_total 0 q.1 with h | h
      · exact ⟨true, by simpa [sideSign] using h⟩
      · exact ⟨false, by simpa [sideSign] using h⟩
    have hw : inj s (pq s (Q w)) = w := by
      refine G.eq_of_proj_eq (x := inj s (pq s (Q w))) (y := w) ?_ ?_
      · show Q (inj s (pq s (Q w))) = Q w
        rw [hQinj, hqw, hc' s q hs]
      · show Q (inj s (pq s (Q w))) ∈ G.offCut
        rw [hQinj, hqw, hc' s q hs]
        exact hoff q hl
    cases s
    exacts [h2 hw, h1 hw]
  -- the sides are apart
  have hapart : ∀ s x y, inj s x ≠ inj (!s) y := by
    intro s x y e
    have hxy := b.isOpenEmbedding.injective ((hQinj s x).symm.trans ((congrArg Q e).trans
      (hQinj (!s) y)))
    have h0 : x.1 0 = 0 := by
      have h := congrArg Prod.fst hxy
      have := x.2
      have := y.2
      cases s <;> simp [sideCoord, sideSign] at h <;> linarith
    obtain ⟨c, hc0⟩ : ∃ c, (Q (inj s x) : S.carrier) ∈ (G.cutArc c).inner := by
      have h := hcut (sideCoord τ s x.1).2
      rw [show ((0 : ℝ), (sideCoord τ s x.1).2) = sideCoord τ s x.1 from
        Prod.ext (by simp [sideCoord, h0]) rfl, ← hQinj] at h
      simpa [SurfaceGluing.offCut] using h
    obtain ⟨a, a', haa, hset⟩ := Set.ncard_eq_two.1 (G.fibre_cut _ ⟨c, hc0⟩).1
    have hone : ∀ w, Q w = Q (inj s x) → w = inj s x := fun w hw => by
      obtain ⟨t, ht⟩ := hside w (show Q w ∈ b.range by rw [hw, hQinj]; exact mem_range_self _)
      rw [← ht, hw]
      by_cases hts : t = s
      · rw [hts, hQinj, hc]
      · obtain rfl : t = !s := by cases t <;> cases s <;> simp_all
        rw [hQinj, hxy, hc, e]
    exact haa ((hone a (hset.ge (Or.inl rfl))).trans (hone a' (hset.ge (Or.inr rfl))).symm)
  have hfix : ∀ s p, inj s (pq s (Q (inj s p))) = inj s p := fun s p => by rw [hQinj, hc]
  have hrange : ∀ s, range (inj s) = W ∩ {z | inj (!s) (pq (!s) (Q z)) ≠ z} := fun s => by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨show Q (inj s p) ∈ b.range by rw [hQinj]; exact mem_range_self _,
        (hapart s p _).symm⟩
    · rintro ⟨hz, hne⟩
      obtain ⟨t, ht⟩ := hside z hz
      obtain rfl : t = s := by
        by_contra hts
        obtain rfl : t = !s := by cases t <;> cases s <;> simp_all
        exact hne ht
      exact ⟨_, ht⟩
  refine ⟨⟨τ, hτ, piece, chart, fun s => ⟨?_, hsmooth s, fun p => ?_⟩, hpc, hapart,
    fun z hz => ?_⟩⟩
  · refine ⟨.of_comp (hsmooth s).continuous (G.proj_contMDiff (piece s)).continuous ?_, ?_⟩
    · rw [show G.proj (piece s) ∘ chart s =
        b.toFun ∘ (sideCoord τ s ∘ Subtype.val) from funext (hpc s)]
      refine b.isOpenEmbedding.isEmbedding.comp (Topology.IsEmbedding.of_comp
        (g := fun q => pq s (b.toFun q)) (by unfold sideCoord; fun_prop) ?_ ?_)
      · simp only [pq, hinv]
        unfold planeCoords halfPlanePoint
        fun_prop
      · rw [show (fun q => pq s (b.toFun q)) ∘ (sideCoord τ s ∘ Subtype.val) = id from
          funext (hc s)]
        exact Topology.IsEmbedding.id
    · rw [show range (chart s) = Sigma.mk (piece s) ⁻¹' range (inj s) by
        rw [show range (inj s) = Sigma.mk (piece s) '' range (chart s) from
          range_comp (Sigma.mk (β := fun k => (G.piece k).punctured) (piece s)) (chart s),
          preimage_image_eq _ (sigma_mk_injective (β := fun k => (G.piece k).punctured))]]
      exact ((hrange s).symm ▸ hmiss (!s)).preimage continuous_sigmaMk
  · -- the standard frame is positive
    have hval : PreservesOrientationAt (ManifoldOrientation.halfSpace 2) (standardOrientation 2)
        (fun p : EuclideanHalfSpace 2 => p.1) p := by
      have h : HasMFDerivAt (𝓡∂ 2) (𝓡 2) (fun q : EuclideanHalfSpace 2 => q.1) p
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := (𝓡∂ 2).hasMFDerivAt
      rw [PreservesOrientationAt, differential, h.mfderiv]
      exact preservesOrientation_id _
    have hneg : PreservesOrientationAt (standardOrientation 2) (standardOrientation 2)
        (fun v : EuclideanSpace ℝ (Fin 2) => sideSign s • v) p.1 := by
      rw [PreservesOrientationAt, differential, mfderiv_eq_fderiv,
        fderiv_fun_const_smul differentiableAt_fun_id, fderiv_fun_id]
      refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
      simp [LinearMap.det_smul, sq, sideSign_mul_self]
    have hF : PreservesOrientationAt (ManifoldOrientation.halfSpace 2) S.puncturedOrientation
        (G.proj (piece s) ∘ chart s) p := by
      rw [show G.proj (piece s) ∘ chart s =
        (bandPlane b τ ∘ fun v => sideSign s • v) ∘ fun q : EuclideanHalfSpace 2 => q.1 from
          funext fun q => hgp s q.1 q.2]
      exact ((hor _).comp hneg ((contMDiff_bandPlane b τ).mdifferentiableAt (by simp))
        ((hsmul s).mdifferentiableAt (by simp))).comp hval
          (((contMDiff_bandPlane b τ).comp (hsmul s)).mdifferentiableAt (by simp))
          ((𝓡∂ 2).hasMFDerivAt.mdifferentiableAt)
    obtain ⟨h', hiff⟩ := PreservesOrientationAt.of_comp_left (G.proj_orientation (piece s) _) hF
      ((G.proj_contMDiff (piece s)).mdifferentiableAt (by simp))
      ((hsmooth s).mdifferentiableAt (by simp))
    exact (hiff _).1 ((isPositiveFrame_pair (g := fun j => EuclideanSpace.single j (1 : ℝ)) rfl
      rfl).2 (by simp [SmoothDisc.cross]))
  · obtain ⟨s, hs⟩ := hside z hz
    exact ⟨s, _, hs.symm⟩

namespace BandSides

variable {G b}

/-- A boundary point in the same edge as a point of a side lies on that side. -/
theorem mem_range_of_sameBoundaryEdge (B : BandSides G b) {s : Bool} {p : EuclideanHalfSpace 2}
    {z : (G.piece (B.piece s)).punctured} (h : SameBoundaryEdge (B.chart s p) z) :
    z ∈ Set.range (B.chart s) := by
  let inj : ∀ j, (G.piece j).punctured → Σ k, (G.piece k).punctured := fun j v => ⟨j, v⟩
  set O : Set (G.piece (B.piece s)).punctured :=
    inj (B.piece s) ⁻¹' (inj (B.piece !s) '' Set.range (B.chart !s))
  have hO : IsOpen O := by
    have h1 : IsOpen (inj (B.piece !s) '' Set.range (B.chart !s)) :=
      isOpenMap_sigmaMk _ (B.positive !s).1.isOpen_range
    exact h1.preimage continuous_sigmaMk
  set L : Set (G.piece (B.piece s)).punctured := G.proj (B.piece s) ⁻¹' b.strip 0 0 ∩ Oᶜ
  have hL : IsClosed L :=
    ((b.isClosed_strip 0 0).preimage (G.proj_contMDiff (B.piece s)).continuous).inter
      hO.isClosed_compl
  set C := connectedComponentIn ((𝓡∂ 2).boundary (G.piece (B.piece s)).punctured) (B.chart s p)
  have hLR : L ⊆ Set.range (B.chart s) := fun v hv => by
    obtain ⟨t, q, e⟩ := B.exists_chart ⟨B.piece s, v⟩ (b.strip_subset_range 0 0 hv.1)
    rcases eq_or_ne t s with rfl | ht
    · exact ⟨q, (eq_of_heq (Sigma.mk.inj e).2).symm⟩
    · obtain rfl : t = !s := by cases t <;> cases s <;> simp_all
      exact absurd ⟨_, ⟨q, rfl⟩, e.symm⟩ hv.2
  have hRL : ∀ v ∈ Set.range (B.chart s) ∩ C, v ∈ L := by
    rintro _ ⟨⟨q, rfl⟩, hC⟩
    have h0 : q.1 0 = 0 := (isBoundaryPoint_halfPlane q).1
      ((B.positive s).isBoundaryPoint_iff.1
        (connectedComponentIn_subset ((𝓡∂ 2).boundary (G.piece (B.piece s)).punctured) _ hC :))
    refine ⟨?_, fun ⟨_, ⟨y, rfl⟩, e⟩ => B.apart s q y e.symm⟩
    show G.proj (B.piece s) (B.chart s q) ∈ b.strip 0 0
    rw [B.proj_chart s q, LevelBand.strip]
    exact ⟨_, ⟨by simp [sideCoord, h0], trivial⟩, rfl⟩
  have hp : B.chart s p ∈ C := mem_connectedComponentIn
    (connectedComponentIn_nonempty_iff.1 ⟨z, h⟩)
  by_contra hz
  obtain ⟨w, hwC, hwR, hwL⟩ := isPreconnected_connectedComponentIn _ _
    (B.positive s).1.isOpen_range hL.isOpen_compl
    (fun v _ => (em (v ∈ L)).imp (fun h => hLR h) id) ⟨_, hp, p, rfl⟩
    ⟨z, h, fun hzL => hz (hLR hzL)⟩
  exact hwL (hRL w ⟨hwR, hwC⟩)

end BandSides

end Canon.Skein

end
