/-
The signs of the 4-simplices and the arcs of their blocks.
-/
import Canon.Bridge.Proofs.CraneYetter.Manifold
import Canon.Lemmas.HQFT.StateSum.FrameSigns
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Other.Proofs.Manifold.LinearOrientation
import Canon.Trisection.Proofs.ChainMail.Velocity

/-!
# Signs of the 4-simplices

Where the signs of the 4-simplices give a fundamental cycle the sign of a simplex says whether the
vectors with the edges from its first vertex as velocities in the coordinates form a positive
frame, at every point of the closed simplex.  In the block of a simplex the three vertices of the
triangle of an arc followed by the vertices missed by the faces where the arc enters and leaves
are a permutation of the sign of the simplex.

## Main results

* `HandleCalculus.ChainMail.isPositiveFrame_iff_sign`: the sign is that of the edge velocities;
* `HandleCalculus.ChainMail.isPositiveFrame_iff_combinatorialSign`: the same in the combinatorial
  manifold;
* `HandleCalculus.ChainMail.exists_perm_eq_arcFrame`: the order of the vertices at an arc.
-/

open Set Filter Function Topology Module AbstractSimplicialComplex
open scoped Manifold ContDiff
open Canon (IsPositiveFrame)
open Canon.CraneYetter (arcTriangle fingerFace arcEnd)

noncomputable section

namespace HandleCalculus.ChainMail

/-- The vertices of the triangle of an arc, then those missed by the faces where it enters and
where it leaves. -/
def arcFrame (positive : Bool) (j : Fin 10) : Fin 5 → Fin 5 :=
  ![arcTriangle j 0, arcTriangle j 1, arcTriangle j 2,
    fingerFace positive (arcEnd positive j false).1, fingerFace positive (arcEnd positive j true).1]

/-- The inverse of `arcFrame`. -/
private def arcPlace (positive : Bool) (j : Fin 10) (k : Fin 5) : Fin 5 :=
  ((List.finRange 5).find? fun i => arcFrame positive j i == k).getD 0

private theorem arcPlace_arcFrame : ∀ b j i, arcPlace b j (arcFrame b j i) = i := by decide

private theorem arcFrame_arcPlace : ∀ b j i, arcFrame b j (arcPlace b j i) = i := by decide

/-- The order of the vertices at an arc has the sign of the simplex. -/
theorem exists_perm_eq_arcFrame (positive : Bool) (j : Fin 10) :
    ∃ σ : Equiv.Perm (Fin 5), ⇑σ = arcFrame positive j ∧
      Equiv.Perm.sign σ = if positive then 1 else -1 := by
  refine ⟨⟨arcFrame positive j, arcPlace positive j, arcPlace_arcFrame positive j,
    arcFrame_arcPlace positive j⟩, rfl, ?_⟩
  revert positive j
  decide

section Linear

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {ι : Type*}

/-- A linear equivalence carries positive frames to those of the carried orientation. -/
theorem isPositiveFrame_map_iff (A : E ≃ₗ[ℝ] F) (o : _root_.Orientation ℝ E ι) (v : ι → E) :
    IsPositiveFrame (_root_.Orientation.map ι A o) (fun i => A (v i)) ↔ IsPositiveFrame o v := by
  induction o using Module.Ray.ind with | h f hf =>
  rw [Orientation.map_apply, Canon.isPositiveFrame_rayOfNeZero,
    Canon.isPositiveFrame_rayOfNeZero]
  simp

/-- A linear map of positive determinant keeps positive frames. -/
theorem isPositiveFrame_comp_iff [Finite ι] (b : Basis ι ℝ E) (Φ : E →ₗ[ℝ] E)
    (hΦ : 0 < LinearMap.det Φ) (o : _root_.Orientation ℝ E ι) (v : ι → E) :
    IsPositiveFrame o (fun i => Φ (v i)) ↔ IsPositiveFrame o v := by
  classical
  have := Fintype.ofFinite ι
  induction o using Module.Ray.ind with | h f hf =>
  rw [Canon.isPositiveFrame_rayOfNeZero, Canon.isPositiveFrame_rayOfNeZero,
    f.eq_smul_basis_det b]
  simp only [AlternatingMap.smul_apply, smul_eq_mul]
  rw [show b.det (fun i => Φ (v i)) = LinearMap.det Φ * b.det v from b.det_comp Φ v,
    mul_left_comm, mul_pos_iff_of_pos_left hΦ]

end Linear

/-- The model of four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {T : TriangulationB M} {W : Finset (Fin T.numVertices) → M → E4 →L[ℝ] (Fin T.numVertices → ℝ)}

/-- The derivative of the chart at a point, at the point, is the identity. -/
theorem mfderiv_extChartAt_self_apply (y : M) (v : E4) :
    (mfderiv (𝓡 4) 𝓘(ℝ, E4) (extChartAt (𝓡 4) y) y v : E4) = v := by
  exact (DFunLike.congr_fun
    (Manifold.mfderiv_extChartAt_eq_tangentCoordChange (I := 𝓡 4) (mem_chart_source E4 y)) v).trans
      (tangentCoordChange_self (I := 𝓡 4) (mem_extChartAt_source y))

/-- The differential of a chart read in the coordinates, at a point of a top simplex, inverts the
velocities along the simplex. -/
theorem IsVelocity.apply_differential (hW : IsVelocity T W) {s : Finset (Fin T.numVertices)}
    (hs : IsTop T s) {x : T.complex.stdRealization} (hx : (x : Fin T.numVertices → ℝ) ∈ closedFace s)
    {G : (Fin T.numVertices → ℝ) → E4} {L : (Fin T.numVertices → ℝ) →L[ℝ] E4}
    (hGeq : ∀ z : T.complex.stdRealization, (z : Fin T.numVertices → ℝ) ∈ closedFace s →
      G z = extChartAt (𝓡 4) (T.toHomeomorph x) (T.toHomeomorph z))
    (hGd : HasFDerivWithinAt G L (closedFace s) x) {v : Fin T.numVertices}
    (hv : v ∈ s) :
    W s (T.toHomeomorph x) (L (Pi.single v 1 - (x : Fin T.numVertices → ℝ))) =
      Pi.single v 1 - (x : Fin T.numVertices → ℝ) := by
  classical
  set X : Fin T.numVertices → ℝ := (x : Fin T.numVertices → ℝ)
  set d : Fin T.numVertices → ℝ := Pi.single v 1 - X
  set p := T.toHomeomorph x
  have hcp : coord T p = X := by simp [coord, p, X]
  obtain ⟨A, -, hA, ho⟩ := hW.chart p s hs (hcp.symm ▸ hx)
  have hAp : ∀ V, W s p V = A p V := fun V => by
    have h := mem_of_mem_nhdsWithin
      (show p ∈ {y | coord T y ∈ closedFace s} by simpa [hcp] using hx) hA
    rw [h V]
    exact congrArg (A p) (mfderiv_extChartAt_self_apply p V)
  rw [hAp]
  -- the segment towards the vertex
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, X + t • d ∈ closedFace s := fun t ht => by
    have := (convex_closedFace s) hx (show Pi.single v (1 : ℝ) ∈ closedFace s from
      ⟨single_mem_stdSimplex ℝ v, fun i hi => Pi.single_eq_of_ne (fun e => hi (by exact e ▸ hv)) _⟩)
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    convert this using 1
    simp only [d]
    module
  let γ : ℝ → M := fun t => if h : X + t • d ∈ closedFace s then
    T.toHomeomorph ⟨X + t • d, mem_biUnion hs.1 h⟩ else p
  have hγc : ∀ t ∈ Icc (0 : ℝ) 1, coord T (γ t) = X + t • d := fun t ht => by
    simp only [γ, dif_pos (hseg t ht), coord, Homeomorph.symm_apply_apply]
  have hγG : ∀ t ∈ Icc (0 : ℝ) 1, extChartAt (𝓡 4) p (γ t) = G (X + t • d) := fun t ht => by
    simp only [γ, dif_pos (hseg t ht)]
    exact (hGeq ⟨_, mem_biUnion hs.1 (hseg t ht)⟩ (hseg t ht)).symm
  have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hlim : Tendsto γ (𝓝[>] 0) (𝓝[{y | coord T y ∈ closedFace s}] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hI.mono fun t ht => ?_⟩
    · have hc : Tendsto (fun t : ℝ => X + t • d) (𝓝[>] 0) (𝓝 X) := by
        have : Continuous fun t : ℝ => X + t • d := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      have h : Tendsto (fun t => T.toHomeomorph.symm (γ t)) (𝓝[>] 0) (𝓝 x) :=
        tendsto_subtype_rng.2 (hc.congr' (hI.mono fun t ht => (hγc t ⟨ht.1.le, ht.2.le⟩).symm))
      simpa [p, Function.comp_def] using (T.toHomeomorph.continuous.tendsto x).comp h
    · show coord T (γ t) ∈ closedFace s
      rw [hγc t ⟨ht.1.le, ht.2.le⟩]
      exact hseg t ⟨ht.1.le, ht.2.le⟩
  -- the differential along it
  have hG : Tendsto (fun t : ℝ => t⁻¹ • (G (X + t • d) - G X)) (𝓝[>] 0) (𝓝 (L d)) := by
    have h1 : HasDerivWithinAt (fun t : ℝ => X + t • d) d (Icc 0 1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add X).hasDerivWithinAt
    have h2 : HasFDerivWithinAt G L (closedFace s) (X + (0 : ℝ) • d) := by simpa using hGd
    have h3 := hasDerivWithinAt_iff_tendsto_slope.1 (h2.comp_hasDerivWithinAt 0 h1 hseg)
    refine (h3.mono_left ?_).congr fun t => ?_
    · refine nhdsWithin_le_of_mem ?_
      exact mem_of_superset (Ioo_mem_nhdsGT one_pos) fun t ht => ⟨⟨ht.1.le, ht.2.le⟩, ht.1.ne'⟩
    · simp [slope_def_module]
  have hr : Tendsto (fun t : ℝ => t⁻¹ • (coord T (γ t) - coord T p -
      A p (extChartAt (𝓡 4) p (γ t) - extChartAt (𝓡 4) p p))) (𝓝[>] 0) (𝓝 0) := by
    have hbig : (fun t : ℝ => extChartAt (𝓡 4) p (γ t) - extChartAt (𝓡 4) p p)
        =O[𝓝[>] 0] fun t => t := by
      have h1 : (fun t : ℝ => t • (t⁻¹ • (G (X + t • d) - G X))) =O[𝓝[>] 0]
          fun t => t • (1 : ℝ) := (Asymptotics.isBigO_refl _ _).smul (hG.isBigO_one ℝ)
      refine h1.congr' (hI.mono fun t ht => ?_) (Eventually.of_forall fun t => by simp)
      show t • t⁻¹ • (G (X + t • d) - G X) = extChartAt (𝓡 4) p (γ t) - extChartAt (𝓡 4) p p
      rw [smul_inv_smul₀ ht.1.ne', hγG t ⟨ht.1.le, ht.2.le⟩,
        show extChartAt (𝓡 4) p p = G X from (hGeq x hx).symm]
    refine ((Asymptotics.isLittleO_iff.2 fun η hη => ?_).trans_isBigO
      hbig).tendsto_inv_smul_nhds_zero
    obtain ⟨U, hU, hUe⟩ := ho η hη
    filter_upwards [(hlim.mono_right nhdsWithin_le_nhds).eventually hU,
      hlim.eventually self_mem_nhdsWithin] with t ht htj
    exact hUe _ ht p (mem_of_mem_nhds hU) htj (hcp.symm ▸ hx)
  have hGX : extChartAt (𝓡 4) p p = G X := (hGeq x hx).symm
  have hlim2 := (tendsto_const_nhds (x := d)).sub (((A p).continuous.tendsto _).comp hG)
  have heq := tendsto_nhds_unique hr (hlim2.congr' (hI.mono fun t ht => ?_))
  · exact (sub_eq_zero.1 heq.symm).symm
  · show d - A p (t⁻¹ • (G (X + t • d) - G X)) = t⁻¹ • (coord T (γ t) - coord T p -
      A p (extChartAt (𝓡 4) p (γ t) - extChartAt (𝓡 4) p p))
    rw [hγc t ⟨ht.1.le, ht.2.le⟩, hcp, hγG t ⟨ht.1.le, ht.2.le⟩, hGX, add_sub_cancel_left]
    simp [smul_sub, inv_smul_smul₀ ht.1.ne']

/-- The edges from the first vertex of a simplex. -/
def edgeVector (ξ : T.Simplex 4) (i : Fin 4) : Fin T.numVertices → ℝ :=
  Pi.single (ξ.vertex i.succ) 1 - Pi.single (ξ.vertex 0) 1

omit [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] in
/-- The edges from the first vertex are independent. -/
theorem linearIndependent_edgeVector (ξ : T.Simplex 4) :
    LinearIndependent ℝ (edgeVector ξ) := by
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  have h := congrFun hc (ξ.vertex i.succ)
  simpa [edgeVector, Finset.sum_apply, Pi.single_apply, ξ.vertex.injective.eq_iff,
    Fin.succ_ne_zero] using h

/-- The chart differential at a point of the simplex gives the vectors with the edges as
velocities, and these are the only ones. -/
theorem IsVelocity.eq_differential_edgeVector (hW : IsVelocity T W) {ξ : T.Simplex 4}
    {x : T.complex.stdRealization} (hx : (x : Fin T.numVertices → ℝ) ∈ closedFace ξ.1)
    {G : (Fin T.numVertices → ℝ) → E4} {L : (Fin T.numVertices → ℝ) →L[ℝ] E4}
    (hGeq : ∀ z : T.complex.stdRealization, (z : Fin T.numVertices → ℝ) ∈ closedFace ξ.1 →
      G z = extChartAt (𝓡 4) (T.toHomeomorph x) (T.toHomeomorph z))
    (hGd : HasFDerivWithinAt G L (closedFace ξ.1) x) :
    LinearIndependent ℝ (fun i => L (edgeVector ξ i)) ∧
      ∀ i V, W ξ.1 (T.toHomeomorph x) V = edgeVector ξ i → V = L (edgeVector ξ i) := by
  have hmem : ∀ k, ξ.vertex k ∈ ξ.1 := fun k => Finset.orderEmbOfFin_mem _ _ k
  have hE : ∀ i, W ξ.1 (T.toHomeomorph x) (L (edgeVector ξ i)) = edgeVector ξ i := fun i => by
    have h := fun k => hW.apply_differential ⟨ξ.2.1, ξ.2.2⟩ hx hGeq hGd (hmem k)
    rw [show edgeVector ξ i = (Pi.single (ξ.vertex i.succ) 1 - (x : Fin T.numVertices → ℝ)) -
      (Pi.single (ξ.vertex 0) 1 - (x : Fin T.numVertices → ℝ)) by simp [edgeVector], map_sub,
      map_sub, h, h]
  have hli : LinearIndependent ℝ (fun i => L (edgeVector ξ i)) :=
    LinearIndependent.of_comp (W ξ.1 (T.toHomeomorph x)).toLinearMap (by
      convert linearIndependent_edgeVector ξ using 1
      exact funext hE)
  refine ⟨hli, fun i V hV => ?_⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hinj : Injective (W ξ.1 (T.toHomeomorph x)).toLinearMap :=
    LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun u hu => by
      rw [← b.sum_repr u] at hu ⊢
      simp only [map_sum, map_smul] at hu
      have h0 := Fintype.linearIndependent_iff.1 (linearIndependent_edgeVector ξ) (b.repr u) (by
        simpa [b, hE] using hu)
      simp [h0])
  exact hinj (hV.trans (hE i).symm)

/-- **The sign of a 4-simplex.** At every point of the closed simplex the vectors with the edges
from its first vertex as velocities are a positive frame exactly where its sign is one. -/
theorem isPositiveFrame_iff_sign (hT : T.IsOfClass (𝓡 4) 1) (hW : IsVelocity T W)
    {o : Manifold.Orientation (𝓡 4) M} {oT : T.Orientation 4}
    (hoT : Manifold.IsFundamentalCycle o oT.singularChain) (ξ : T.Simplex 4) {y : M}
    (hy : coord T y ∈ closedFace ξ.1) {V : Fin 4 → E4}
    (hV : ∀ i, W ξ.1 y (V i) = edgeVector ξ i) :
    IsPositiveFrame (o.toFun y) (fun i => V (Fin.cast finrank_euclideanSpace_fin i)) ↔
      oT.sign ξ = 1 := by
  classical
  have : T2Space M := T.toHomeomorph.t2Space
  obtain ⟨A, hAc, hA, -⟩ := hW.chart y ξ.1 ⟨ξ.2.1, ξ.2.2⟩ hy
  have hAy : ∀ i, A y (V i) = edgeVector ξ i := fun i => by
    rw [← hV i, mem_of_mem_nhdsWithin (show y ∈ {z | coord T z ∈ closedFace ξ.1} from hy) hA (V i)]
    exact congrArg (A y) (mfderiv_extChartAt_self_apply y (V i)).symm
  -- a left inverse at the point
  have hVli : LinearIndependent ℝ V := LinearIndependent.of_comp (A y).toLinearMap (by
    convert linearIndependent_edgeVector ξ using 1
    exact funext hAy)
  let bV := basisOfLinearIndependentOfCardEqFinrank hVli (by simp)
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective (A y).toLinearMap
    (LinearMap.ker_eq_bot'.2 fun u hu => by
      rw [← bV.sum_repr u] at hu ⊢
      simp only [map_sum, map_smul] at hu
      have h0 := Fintype.linearIndependent_iff.1 (linearIndependent_edgeVector ξ) (bV.repr u) (by
        simpa [bV, hAy] using hu)
      simp [h0])
  let π := π₀.toContinuousLinearMap
  have hdet : ∀ᶠ z in 𝓝[{z | coord T z ∈ closedFace ξ.1}] y, 0 < (π.comp (A z)).det := by
    refine ((ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
      ((continuous_const.clm_comp continuous_id).continuousAt.comp_continuousWithinAt
        hAc)).eventually_mem (Ioi_mem_nhds ?_))
    show 0 < LinearMap.det (π₀ ∘ₗ (A y).toLinearMap)
    rw [hπ₀, LinearMap.det_id]
    exact one_pos
  -- interior points near the point
  let X := coord T y
  let X₁ : Fin T.numVertices → ℝ := (stdSimplex.map ξ.vertex stdSimplex.barycenter :
    stdSimplex ℝ (Fin T.numVertices))
  have hmem : ∀ k, ξ.vertex k ∈ ξ.1 := fun k => Finset.orderEmbOfFin_mem _ _ k
  have hX₁ : X₁ ∈ closedFace ξ.1 := map_mem_closedFace ξ.vertex hmem _
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • X + t • X₁ ∈ closedFace ξ.1 := fun t ht =>
    convex_closedFace _ hy hX₁ (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  let γ : ℝ → M := fun t => if h : (1 - t) • X + t • X₁ ∈ closedFace ξ.1 then
    T.toHomeomorph ⟨_, mem_biUnion ξ.2.1 h⟩ else y
  have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hγc : ∀ t ∈ Icc (0 : ℝ) 1, coord T (γ t) = (1 - t) • X + t • X₁ := fun t ht => by
    simp only [γ, dif_pos (hseg t ht), coord, Homeomorph.symm_apply_apply]
  have hlim : Tendsto γ (𝓝[>] 0) (𝓝[{z | coord T z ∈ closedFace ξ.1}] y) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hI.mono fun t ht => ?_⟩
    · have hc : Tendsto (fun t : ℝ => (1 - t) • X + t • X₁) (𝓝[>] 0) (𝓝 X) := by
        have : Continuous fun t : ℝ => (1 - t) • X + t • X₁ := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      have h : Tendsto (fun t => T.toHomeomorph.symm (γ t)) (𝓝[>] 0)
          (𝓝 (T.toHomeomorph.symm y)) :=
        tendsto_subtype_rng.2 (hc.congr' (hI.mono fun t ht => (hγc t ⟨ht.1.le, ht.2.le⟩).symm))
      simpa [Function.comp_def] using (T.toHomeomorph.continuous.tendsto _).comp h
    · show coord T (γ t) ∈ closedFace ξ.1
      rw [hγc t ⟨ht.1.le, ht.2.le⟩]
      exact hseg t ⟨ht.1.le, ht.2.le⟩
  obtain ⟨t, ht, ⟨hdt, hAt⟩, hsrc, hex⟩ := (hI.and ((hlim.eventually (hdet.and hA)).and
    ((hlim.mono_right nhdsWithin_le_nhds).eventually (Filter.Eventually.and
      ((chartAt E4 y).open_source.eventually_mem (mem_chart_source _ y))
      (o.locally_const y))))).exists
  set z := γ t with hz
  obtain ⟨C, hC, hCo⟩ := hex
  -- the interior point as a point of the simplex
  have hb : ∃ b : stdSimplex ℝ (Fin 5), (∀ k, b k ≠ 0) ∧ ξ.toSingular b = z ∧
      (stdSimplex.map ξ.vertex b : Fin T.numVertices → ℝ) = coord T z := by
    let b₀ : stdSimplex ℝ (Fin 5) := ⟨fun k => coord T z (ξ.vertex k), fun k =>
      (coord_mem_stdSimplex T z).1 _, by
        rw [← Finset.sum_image (f := fun i => coord T z i) fun a _ b _ h => ξ.vertex.injective h,
          show Finset.univ.image ξ.vertex = ξ.1 from Finset.image_orderEmbOfFin_univ _ _,
          Finset.sum_subset (Finset.subset_univ ξ.1) fun i _ hi =>
            ((hγc t ⟨ht.1.le, ht.2.le⟩).symm ▸ hseg t ⟨ht.1.le, ht.2.le⟩).2 i hi]
        exact (coord_mem_stdSimplex T z).2⟩
    have hmap : (stdSimplex.map ξ.vertex b₀ : Fin T.numVertices → ℝ) = coord T z := funext fun i => by
      by_cases hi : i ∈ ξ.1
      · rw [← Finset.image_orderEmbOfFin_univ ξ.1 ξ.2.2, Finset.mem_image] at hi
        obtain ⟨k, -, rfl⟩ := hi
        exact ξ.map_vertex_apply _ k
      · exact ((map_mem_closedFace ξ.vertex hmem _).2 i hi).trans
          (((hγc t ⟨ht.1.le, ht.2.le⟩).symm ▸ hseg t ⟨ht.1.le, ht.2.le⟩).2 i hi).symm
    refine ⟨b₀, fun k => ?_, ?_, hmap⟩
    · show coord T z (ξ.vertex k) ≠ 0
      rw [hγc t ⟨ht.1.le, ht.2.le⟩]
      have h1 : X₁ (ξ.vertex k) = (5 : ℝ)⁻¹ := by
        show (stdSimplex.map ξ.vertex _ : Fin T.numVertices → ℝ) (ξ.vertex k) = _
        rw [ξ.map_vertex_apply]
        simp [stdSimplex.barycenter]
        rfl
      have h0 : 0 ≤ X (ξ.vertex k) := (coord_mem_stdSimplex T y).1 _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1]
      have := ht.1
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2.le) h0]
    · show T.toHomeomorph _ = z
      rw [← T.toHomeomorph.apply_symm_apply z]
      exact congrArg T.toHomeomorph (Subtype.ext hmap)
  obtain ⟨b, hb, hbz, hbc⟩ := hb
  let x : T.complex.stdRealization := ⟨stdSimplex.map ξ.vertex b,
    T.complex.map_mem_realization ξ.vertex ξ.2.1 hmem b⟩
  have hx : (x : Fin T.numVertices → ℝ) ∈ closedFace ξ.1 := map_mem_closedFace ξ.vertex hmem b
  have hxz : T.toHomeomorph x = z := hbz
  obtain ⟨G, L, -, -, -, hGeq, -, hGd, -⟩ := hT.exists_chartFun x ξ.2.1 hx
  obtain ⟨hli, huniq⟩ := hW.eq_differential_edgeVector hx hGeq hGd
  -- the frame there
  let U : Fin 4 → E4 := fun i => L (edgeVector ξ i)
  let bE : Basis (Fin (finrank ℝ E4)) ℝ E4 :=
    (basisOfLinearIndependentOfCardEqFinrank hli (by simp)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)
  have hbE : ∀ i, bE i = U (Fin.cast finrank_euclideanSpace_fin i) := fun i => by
    simp [bE, U]
  have hsign : IsPositiveFrame (o.toFun z) (fun i => U (Fin.cast finrank_euclideanSpace_fin i)) ↔
      oT.sign ξ = 1 := by
    have hUb : (fun i => U (Fin.cast finrank_euclideanSpace_fin i)) = ⇑bE :=
      funext fun i => (hbE i).symm
    have hframe := fun c hc => hT.sign_eq_of_frame (o := o) (ε := oT.sign) hoT ξ hb hGeq hGd bE
      (fun i k hk => by
        obtain rfl : k = (Fin.cast finrank_euclideanSpace_fin i).succ := Fin.ext (by simpa using hk)
        exact hbE i) c hc
    rw [hUb, ← hbz]
    have hpos := Canon.isPositiveFrame_orientation_self bE
    rcases bE.orientation_eq_or_eq_neg (o.toFun (ξ.toSingular b)) with h | h
    · rw [hframe 1 (.inl ⟨h.symm, rfl⟩)]
      exact iff_of_true (by rw [h]; exact hpos) rfl
    · rw [hframe (-1) (.inr ⟨by rw [h]; exact (neg_neg bE.orientation).symm, rfl⟩)]
      exact iff_of_false (by rw [h]; exact hpos.not_neg) (by decide)
  -- carried to the point
  rw [← hsign]
  have hVU : ∀ i, π.comp (A z) (C (U i)) = V i := fun i => by
    have h1 : W ξ.1 z (U i) = edgeVector ξ i := by
      have h := fun k => hW.apply_differential ⟨ξ.2.1, ξ.2.2⟩ hx hGeq hGd (hmem k)
      rw [← hxz]
      simp only [U]
      rw [show edgeVector ξ i = (Pi.single (ξ.vertex i.succ) 1 - (x : Fin T.numVertices → ℝ)) -
        (Pi.single (ξ.vertex 0) 1 - (x : Fin T.numVertices → ℝ)) by simp [edgeVector], map_sub,
        map_sub, h, h]
    rw [hAt (U i), Manifold.mfderiv_extChartAt_eq_tangentCoordChange hsrc] at h1
    have h2 : A z (C (U i)) = edgeVector ξ i := (congrArg (A z) (hC (U i))).trans h1
    exact (congrArg π (h2.trans (hAy i).symm)).trans (LinearMap.congr_fun hπ₀ (V i))
  have h3 := isPositiveFrame_map_iff C (o.toFun z)
    (fun i => U (Fin.cast finrank_euclideanSpace_fin i))
  rw [hCo] at h3
  refine Iff.trans ?_ h3
  refine Iff.trans ?_ (isPositiveFrame_comp_iff bE (π.comp (A z)).toLinearMap hdt (o.toFun y)
    fun i => C (U (Fin.cast finrank_euclideanSpace_fin i)))
  exact Iff.of_eq (congrArg _ (funext fun i => (hVU _).symm))

/-- **The sign in the combinatorial manifold.** -/
theorem isPositiveFrame_iff_combinatorialSign (hT : T.IsOfClass (𝓡 4) 1) (hW : IsVelocity T W)
    {o : Manifold.Orientation (𝓡 4) M} {oT : T.Orientation 4}
    (hoT : Manifold.IsFundamentalCycle o oT.singularChain)
    (hK : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex)
    (ξ : (CraneYetter.Bridge.combinatorialFourManifold T hK oT).Simplex 4) {y : M}
    (hy : coord T y ∈ closedFace ξ.vertices) {V : Fin 4 → E4}
    (hV : ∀ i, W ξ.vertices y (V i) = Pi.single (ξ.1 i.succ) 1 - Pi.single (ξ.1 0) 1) :
    IsPositiveFrame (o.toFun y) (fun i => V (Fin.cast finrank_euclideanSpace_fin i)) ↔
      (CraneYetter.Bridge.combinatorialFourManifold T hK oT).sign ξ = 1 :=
  isPositiveFrame_iff_sign hT hW hoT (CraneYetter.Bridge.simplexEquiv T 4 ξ) hy fun i => by
    have hv := CraneYetter.Bridge.vertex_simplexEquiv
      (show (CraneYetter.Bridge.orderedComplex T).Simplex 4 from ξ)
    show W ξ.vertices y (V i) = _
    rw [edgeVector]
    erw [hv, hv]
    exact hV i

end HandleCalculus.ChainMail

end
