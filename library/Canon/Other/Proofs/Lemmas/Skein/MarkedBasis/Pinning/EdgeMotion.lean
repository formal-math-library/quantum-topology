import Canon.Other.Proofs.Lemmas.Analysis.MonotoneInterpolation
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart

/-!
# Motions of the surface along its boundary edges

An increasing map of the line that is the identity far out moves the edge of a chart by an isotopy
of the surface with compact support in the chart. So finitely many points on boundary edges in circles with
marked points are moved onto any points that follow each other in the same order, by one smooth
family of diffeomorphisms starting at the identity and fixed outside one compact set; such
families keep the order along the edges.

## Main results

* `Canon.Skein.exists_family_edgePoints`
* `Canon.Skein.boundaryPrecedes_family`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The plane map that moves the second coordinate part of the way to its image under a map of
the line, the whole way along the first axis, and not at all away from it. -/
def edgeShearMap (f : ℝ → ℝ) (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  v + (c * slideBump (v 0) * (f (v 1) - v 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

variable {f : ℝ → ℝ}

@[simp] lemma edgeShearMap_apply_zero (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    edgeShearMap f c v 0 = v 0 := by
  simp [edgeShearMap]

@[simp] lemma edgeShearMap_apply_one (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    edgeShearMap f c v 1 = v 1 + c * slideBump (v 0) * (f (v 1) - v 1) := by
  simp [edgeShearMap]

lemma mapsTo_edgeShearMap (c : ℝ) : MapsTo (edgeShearMap f c) (range (𝓡∂ 2)) (range (𝓡∂ 2)) :=
  fun v hv => by
    rw [range_modelWithCornersEuclideanHalfSpace] at hv ⊢
    simpa using hv

lemma contDiff_edgeShearMap (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 2) => edgeShearMap f z.1 z.2 := by
  have h : ∀ i, ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 2) => z.2 i := fun i =>
    (contDiff_piLp_apply 2).comp contDiff_snd
  exact contDiff_snd.add (((contDiff_fst.mul (slideBump.contDiff.comp (h 0))).mul
    ((hf.comp (h 1)).sub (h 1))).smul contDiff_const)

/-- For an increasing map of the line that is the identity far out, all stages are
diffeomorphisms of the plane. -/
lemma bijective_edgeShearMap (hf : ContDiff ℝ ∞ f) (hpos : ∀ t, 0 < deriv f t) {R : ℝ}
    (hR : ∀ t, R ≤ |t| → f t = t) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    Bijective (edgeShearMap f c) ∧ ∀ v, Bijective (fderiv ℝ (edgeShearMap f c) v) := by
  have hk : ∀ a : ℝ, c * slideBump a ∈ Icc (0 : ℝ) 1 := fun a =>
    ⟨mul_nonneg hc.1 slideBump.nonneg, mul_le_one₀ hc.2 slideBump.nonneg slideBump.le_one⟩
  have hslope : ∀ k ∈ Icc (0 : ℝ) 1, ∀ t, 0 < 1 + k * (deriv f t - 1) := fun k hk t => by
    rcases hk.1.eq_or_lt with h | h
    · simp [← h]
    · nlinarith [mul_pos h (hpos t), hk.2]
  have hd : ∀ k : ℝ, ∀ t, HasDerivAt (fun u => u + k * (f u - u)) (1 + k * (deriv f t - 1)) t :=
    fun k t => (hasDerivAt_id' t).fun_add
      ((((hf.differentiable (by simp)) t).hasDerivAt.fun_sub (hasDerivAt_id' t)).const_mul k)
  have hmono : ∀ k ∈ Icc (0 : ℝ) 1, StrictMono fun u => u + k * (f u - u) := fun k hk =>
    strictMono_of_deriv_pos fun t => (hd k t).deriv ▸ hslope k hk t
  have hsurj : ∀ k : ℝ, Surjective fun u => u + k * (f u - u) := fun k => by
    have := hf.continuous
    refine (show Continuous fun u => u + k * (f u - u) by fun_prop).surjective
      (tendsto_id.congr' ?_) (tendsto_id.congr' ?_)
    · filter_upwards [eventually_ge_atTop |R|] with t ht
      rw [hR t ((le_abs_self R).trans (ht.trans (le_abs_self t))), sub_self, mul_zero, add_zero, id]
    · filter_upwards [eventually_le_atBot (-|R|)] with t ht
      rw [hR t ((le_abs_self R).trans ((le_neg.1 ht).trans (neg_le_abs t))), sub_self, mul_zero,
        add_zero, id]
  refine ⟨⟨fun v w h => ?_, fun w => ?_⟩, fun v => ?_⟩
  · have h0 : v 0 = w 0 := by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h
    simp only [edgeShearMap_apply_one, h0] at h1
    ext i
    fin_cases i
    exacts [h0, (hmono _ (hk (w 0))).injective h1]
  · obtain ⟨y, hy⟩ := hsurj (c * slideBump (w 0)) (w 1)
    refine ⟨!₂[w 0, y], ?_⟩
    ext i
    fin_cases i
    · simp
    · simpa using hy
  · have hp : ∀ i, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => u i)
        (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hb := HasDerivAt.comp_hasFDerivAt (h₂ := ⇑slideBump) v
      ((slideBump.contDiff (n := 1)).differentiable one_ne_zero (v 0)).hasDerivAt (hp 0)
    have hg := (HasDerivAt.comp_hasFDerivAt (h₂ := f) v
      ((hf.differentiable (by simp)) (v 1)).hasDerivAt (hp 1)).fun_sub (hp 1)
    have hD := (hasFDerivAt_id v).fun_add
      (((hb.const_mul c).fun_mul hg).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    have hinj : Injective (fderiv ℝ (edgeShearMap f c) v) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      have hD' : HasFDerivAt (edgeShearMap f c) _ v := hD
      rw [hD'.fderiv] at hw
      have e0 : w 0 = 0 := by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) hw
      have e1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) hw
      simp [e0] at e1
      have e1' : w 1 * (1 + c * slideBump (v 0) * (deriv f (v 1) - 1)) = 0 := by linarith
      ext i
      fin_cases i
      · simpa using e0
      · exact (mul_eq_zero.1 e1').resolve_right (hslope _ (hk (v 0)) (v 1)).ne'
    exact ⟨hinj, LinearMap.surjective_of_injective
      (f := (fderiv ℝ (edgeShearMap f c) v).toLinearMap) hinj⟩

section Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡∂ 2) F}

/-- An increasing map of the line that is the identity far out moves the edge of a chart by a
family of diffeomorphisms that starts at the identity and fixes everything outside a compact set
in the chart. -/
theorem exists_family_chartEdge {ψ : EuclideanHalfSpace 2 → F}
    (hψ : IsPositiveHalfPlaneChart o ψ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ t, 0 < deriv f t)
    {R : ℝ} (hR : ∀ t, R ≤ |t| → f t = t) :
    ∃ Φ : ℝ → F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × F => Φ p.1 p.2) ∧
      (∀ y, Φ 0 y = y) ∧ (∃ K ⊆ range ψ, IsCompact K ∧ ∀ a y, y ∉ K → Φ a y = y) ∧
      ∀ v, Φ 1 (ψ (edgePoint v)) = ψ (edgePoint (f v)) := by
  have : Nonempty (EuclideanHalfSpace 2) := ⟨edgePoint 0⟩
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hgs : ∀ s, ContDiff ℝ ∞ (edgeShearMap f (σ s)) := fun s =>
    (contDiff_edgeShearMap hf).comp ((contDiff_const (c := σ s)).prodMk contDiff_id)
  set g : ℝ → EuclideanHalfSpace 2 → EuclideanHalfSpace 2 :=
    fun s => halfPlaneMap (edgeShearMap f (σ s)) with hg
  have hgv : ∀ s p, (𝓡∂ 2) (g s p) = edgeShearMap f (σ s) ((𝓡∂ 2) p) := fun s p =>
    coe_halfPlaneMap (mapsTo_edgeShearMap _) p
  have hgbij : ∀ s, Bijective (g s) := fun s => by
    have hb := (bijective_edgeShearMap hf hpos hR (hσ s)).1
    refine ⟨fun x y e => (𝓡∂ 2).injective (hb.1 ?_), fun y => ?_⟩
    · rw [← hgv, e, hgv]
    · obtain ⟨v, hv⟩ := hb.2 ((𝓡∂ 2) y)
      have hv0 : 0 ≤ v 0 := by
        rw [(edgeShearMap_apply_zero (σ s) v).symm.trans (congrArg (fun u => u 0) hv)]
        exact y.2
      exact ⟨⟨v, hv0⟩, (𝓡∂ 2).injective ((hgv s _).trans hv)⟩
  set C : Set (EuclideanHalfSpace 2) := (𝓡∂ 2) ⁻¹' Metric.closedBall 0 (|R| + 3)
  have hgC : ∀ s p, p ∉ C → g s p = p := fun s p hp => by
    refine (𝓡∂ 2).injective ((hgv s p).trans ?_)
    set v := (𝓡∂ 2) p
    suffices slideBump (v 0) = 0 ∨ f (v 1) = v 1 by
      rcases this with h | h <;> simp [edgeShearMap, h]
    rw [mem_preimage, Metric.mem_closedBall, dist_zero_right, not_le] at hp
    by_contra hn
    push Not at hn
    have h0 : |v 0| < 2 := lt_of_not_ge fun h =>
      hn.1 (slideBump.zero_of_le_dist (by simpa [slideBump, Real.dist_eq] using h))
    have h1 : |v 1| < R := lt_of_not_ge fun h => hn.2 (hR _ h)
    have := EuclideanSpace.norm_sq_eq v
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs] at this
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), le_abs_self R]
  obtain ⟨Φ, hΦ, hΦψ, hΦid, hΦout⟩ := exists_diffeomorph_extend hψ.1 hψ.2.1
    hψ.bijective_differential (g := g)
    (contMDiff_halfPlaneMap (γ := fun s => edgeShearMap f (σ s))
      ((contDiff_edgeShearMap hf).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        contDiff_snd)) fun s => mapsTo_edgeShearMap _) hgbij
    (fun s x => by
      rw [hg, mfderiv_halfPlaneMap (hgs s) (mapsTo_edgeShearMap _)]
      exact (bijective_edgeShearMap hf hpos hR (hσ s)).2 _)
    ((𝓡∂ 2).isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 _)) hgC
  refine ⟨Φ, hΦ, hΦid 0 ?_, ⟨ψ '' C, image_subset_range _ _,
    ((𝓡∂ 2).isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 _)).image
      hψ.1.continuous, hΦout⟩, fun v => ?_⟩
  · funext p
    refine (𝓡∂ 2).injective ((hgv 0 p).trans ?_)
    simp [σ, edgeShearMap]
  · rw [hΦψ]
    refine congrArg ψ ((𝓡∂ 2).injective ((hgv _ _).trans ?_))
    show edgeShearMap f (σ 1) (edgePoint v).1 = (edgePoint (f v)).1
    have h1 : slideBump (0 : ℝ) = 1 := slideBump.one_of_mem_closedBall (by simp [slideBump])
    ext i
    fin_cases i <;> simp [edgePoint_val, σ, h1]

end Surface

variable {S : MarkedSurface}

/-- A family of diffeomorphisms that starts at the identity keeps points on their boundary
edges. -/
lemma sameBoundaryEdge_family {Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × S.punctured => Φ p.1 p.2)
    (h0 : ∀ y, Φ 0 y = y) (a : ℝ) {x : S.punctured} (hx : (𝓡∂ 2).IsBoundaryPoint x) :
    SameBoundaryEdge x (Φ a x) :=
  (isPreconnected_range (hΦ.continuous.comp (continuous_id.prodMk continuous_const)))
    |>.subset_connectedComponentIn ⟨0, h0 x⟩
      (range_subset_iff.2 fun b => (isBoundaryPoint_diffeomorph (Φ b) x).2 hx) ⟨a, rfl⟩

/-- A family of diffeomorphisms that starts at the identity keeps the order along the boundary
edges. -/
theorem boundaryPrecedes_family {Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × S.punctured => Φ p.1 p.2)
    (h0 : ∀ y, Φ 0 y = y) (a : ℝ) {x y : S.punctured} (hm : HasMarkedCircle x)
    (h : S.BoundaryPrecedes x.1 y.1) : S.BoundaryPrecedes (Φ a x).1 (Φ a y).1 := by
  have hs := sameBoundaryEdge_of_boundaryPrecedes h
  obtain ⟨ψ, hψ, hr⟩ := exists_edgeChart_finite (o := S.puncturedOrientation) hs.mem_boundary
    (finite_singleton y) (by simpa)
  obtain ⟨v, rfl⟩ := hψ.eq_edgePoint hs.mem_boundary (hr (mem_insert _ _))
  obtain ⟨w, rfl⟩ := hψ.eq_edgePoint hs.symm.mem_boundary (hr (mem_insert_of_mem _ rfl))
  exact (hψ.map_family hΦ h0 a).boundaryPrecedes ((hψ.boundaryPrecedes_iff hm).1 h)

/-- Points on boundary edges in circles with marked points are moved onto points in the same
order by one family of diffeomorphisms that starts at the identity and is fixed outside a
compact set. -/
theorem exists_family_edgePoints {ι : Type*} [Finite ι] {x y : ι → S.punctured}
    (hxy : ∀ i, SameBoundaryEdge (x i) (y i)) (hm : ∀ i, HasMarkedCircle (y i))
    (hinj : Injective x)
    (h : ∀ i j, S.BoundaryPrecedes (x i).1 (x j).1 → S.BoundaryPrecedes (y i).1 (y j).1) :
    ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × S.punctured => Φ p.1 p.2) ∧
      (∀ z, Φ 0 z = z) ∧ (∃ K, IsCompact K ∧ ∀ a z, z ∉ K → Φ a z = z) ∧
      ∀ i, Φ 1 (x i) = y i := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices key : ∀ t : Finset ι, ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × S.punctured => Φ p.1 p.2) ∧
      (∀ z, Φ 0 z = z) ∧ (∃ K, IsCompact K ∧ ∀ a z, z ∉ K → Φ a z = z) ∧ ∀ i, Φ 1 (x i) =
        if ∃ j ∈ t, SameBoundaryEdge (y j) (y i) then y i else x i by
    obtain ⟨Φ, hΦ, h0, hK, hv⟩ := key Finset.univ
    exact ⟨Φ, hΦ, h0, hK, fun i => (hv i).trans (if_pos
      ⟨i, Finset.mem_univ i, mem_connectedComponentIn (hxy i).symm.mem_boundary⟩)⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Diffeomorph.refl _ _ _, contMDiff_snd, fun _ => rfl,
      ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩, fun i => by simp⟩
  | @insert a t _ ih =>
    obtain ⟨Φ, hΦ, h0, ⟨K, hK, hΦK⟩, hv⟩ := ih
    by_cases hc : ∃ j ∈ t, SameBoundaryEdge (y j) (y a)
    · refine ⟨Φ, hΦ, h0, ⟨K, hK, hΦK⟩, fun i => (hv i).trans (if_congr ⟨fun ⟨j, hj, hji⟩ =>
        ⟨j, Finset.mem_insert_of_mem hj, hji⟩, fun ⟨j, hj, hji⟩ => ?_⟩ rfl rfl)⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · obtain ⟨j', hj', hja⟩ := hc
        exact ⟨j', hj', hja.trans hji⟩
      · exact ⟨j, hj, hji⟩
    set s := Finset.univ.filter fun i => SameBoundaryEdge (y a) (y i) with hsdef
    obtain ⟨ψ, hψ, hr⟩ := exists_edgeChart_finite (o := S.puncturedOrientation)
      (hxy a).symm.mem_boundary (A := x '' ↑s ∪ y '' ↑s)
      ((s.finite_toSet.image x).union (s.finite_toSet.image y)) (by
        rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;>
          rw [hsdef, Finset.coe_filter] at hi
        exacts [hi.2.trans (hxy i).symm, hi.2])
    have hco : ∀ i, ∃ u v, i ∈ s → ψ (edgePoint u) = x i ∧ ψ (edgePoint v) = y i := fun i => by
      by_cases hi : i ∈ s
      · obtain ⟨u, hu⟩ := hψ.eq_edgePoint (hxy i).mem_boundary
          (hr (mem_insert_of_mem _ (.inl (mem_image_of_mem x hi))))
        obtain ⟨v, hv⟩ := hψ.eq_edgePoint (hxy i).symm.mem_boundary
          (hr (mem_insert_of_mem _ (.inr (mem_image_of_mem y hi))))
        exact ⟨u, v, fun _ => ⟨hu, hv⟩⟩
      · exact ⟨0, 0, fun h => absurd h hi⟩
    choose u v huv using hco
    have hmx : ∀ i, HasMarkedCircle (x i) := fun i => (hm i).of_sameBoundaryEdge (hxy i).symm
    obtain ⟨f, hf, hpos, ⟨R, hR⟩, hfu⟩ := exists_deriv_pos_interpolation s u v
      (fun i hi j hj hij => by
        have hx : S.BoundaryPrecedes (x j).1 (x i).1 := by
          rw [← (huv i hi).1, ← (huv j hj).1]
          exact hψ.boundaryPrecedes hij
        have hy := h j i hx
        rw [← (huv i hi).2, ← (huv j hj).2] at hy
        exact (hψ.boundaryPrecedes_iff ((huv j hj).2 ▸ hm j)).1 hy)
      fun i hi j hj hij => by
        rw [hinj ((huv i hi).1.symm.trans (((congrArg (fun r => ψ (edgePoint r)) hij)).trans
          (huv j hj).1))]
    obtain ⟨Ψ, hΨ, hΨ0, ⟨K', hK'r, hK', hΨout⟩, hΨv⟩ := exists_family_chartEdge hψ hf hpos hR
    have hoff : ∀ i z, SameBoundaryEdge (y i) z → i ∉ s → Ψ 1 z = z := fun i z hz hi => by
      refine hΨout 1 z fun hzr => hi ?_
      obtain ⟨r, hr'⟩ := hψ.eq_edgePoint hz.symm.mem_boundary (hK'r hzr)
      obtain ⟨r₀, hr₀⟩ := hψ.eq_edgePoint (hxy a).symm.mem_boundary (hr (mem_insert _ _))
      have e : SameBoundaryEdge (y a) z := by
        rw [← hr', ← hr₀]
        exact hψ.sameBoundaryEdge_edgePoint r₀ r
      exact Finset.mem_filter.2 ⟨Finset.mem_univ i, e.trans hz.symm⟩
    refine ⟨fun q => (Φ q).trans (Ψ q), hΨ.comp (contMDiff_fst.prodMk hΦ),
      fun z => (congrArg (Ψ 0) (h0 z)).trans (hΨ0 z), ⟨K ∪ K', hK.union hK', fun a z hz => ?_⟩,
      fun i => ?_⟩
    · show Ψ a (Φ a z) = z
      rw [hΦK a z fun h => hz (.inl h), hΨout a z fun h => hz (.inr h)]
    show Ψ 1 (Φ 1 (x i)) = _
    rw [hv i]
    by_cases hi : i ∈ s
    · have hai : SameBoundaryEdge (y a) (y i) := (Finset.mem_filter.1 hi).2
      rw [if_neg fun ⟨j, hj, hji⟩ => hc ⟨j, hj, hji.trans hai.symm⟩,
        if_pos ⟨a, Finset.mem_insert_self a t, hai⟩, ← (huv i hi).1, hΨv, hfu i hi, (huv i hi).2]
    · have hna : ¬SameBoundaryEdge (y a) (y i) := fun h =>
        hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
      have hiff : (∃ j ∈ insert a t, SameBoundaryEdge (y j) (y i)) ↔
          ∃ j ∈ t, SameBoundaryEdge (y j) (y i) := by
        simp [hna]
      simp only [hiff]
      split_ifs with ht
      · exact hoff i _ (mem_connectedComponentIn (hxy i).symm.mem_boundary) hi
      · exact hoff i _ (hxy i).symm hi

end Canon.Skein

end
