/-
The vertices of a gluing of ideal tetrahedra are parabolic fixed points.
-/
import Canon.Hyperbolic.BlochInvariant.Proofs.Cusps
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.CuspBalls
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Uniformization
import Canon.Other.Proofs.Lemmas.Topology.CompactImage

/-!
# The vertices of glued ideal tetrahedra

Towards a vertex of an ideal tetrahedron the pairing of its points with the null form of the
vertex tends to zero.  When the group of the pairings is the group of a structure of finite
volume, these points leave the translates of every compact set, so they enter one horoball of the
cusps, which lies at the vertex: the vertex is a parabolic fixed point.

## Main definitions

* `VolumeConjecture.Expansion.vectorPoint w`: the point at infinity of a vector.
* `VolumeConjecture.Expansion.cellPointUpper v u`: the point of the weights `u`.

## Main results

* `VolumeConjecture.Expansion.exists_vertex_frame`
* `VolumeConjecture.Expansion.tendsto_formPairing_cellPoint`
* `VolumeConjecture.Expansion.isParabolicFixedPoint_vertex`
-/

noncomputable section

open Matrix Set Filter Topology DecoratedSimplex
open scoped MatrixGroups OnePoint Pointwise

namespace VolumeConjecture.Expansion

open Canon Canon.IdealTetrahedron Canon.UpperHalfSpace3
open Hyperbolic (moebiusAtInfinity IsParabolicFixedPoint CompleteStructure horoball otherGroup)

/-- The point at infinity of a vector of `ℂ²`. -/
def vectorPoint (w : Fin 2 → ℂ) : OnePoint ℂ :=
  pointOf (w 0, w 1)

/-- The point of given weights in the half-space with the coordinates `(z, t)`. -/
def cellPointUpper (v : Fin 4 → Fin 2 → ℂ) (u : Fin 4 → ℝ) : Hyperbolic.UpperHalfSpace :=
  Hyperbolic.UpperHalfSpace.toOther.symm (cellPoint v u)

/-- The point in the half-space maps to that in the other model. -/
theorem toOther_cellPointUpper (v : Fin 4 → Fin 2 → ℂ) (u : Fin 4 → ℝ) :
    Hyperbolic.UpperHalfSpace.toOther (cellPointUpper v u) = cellPoint v u :=
  IsometryEquiv.apply_symm_apply _ _

/-- A vector with independent null form is not zero. -/
theorem ne_zero_of_isIndependent {v : Fin 4 → Fin 2 → ℂ} (hv : IsIndependent v) (k : Fin 4) :
    v k ≠ 0 := fun h => hv.ne_zero k (by ext a b; simp [nullForm_apply, h])

/-- A nonzero vector as a nonzero pair. -/
theorem pair_ne_zero {w : Fin 2 → ℂ} (hw : w ≠ 0) : ((w 0, w 1) : ℂ × ℂ) ≠ 0 := fun h => hw (by
  rw [Prod.ext_iff] at h
  funext j
  fin_cases j <;> simp_all)

/-- Two vectors have one point at infinity exactly when their determinant vanishes. -/
theorem vectorPoint_eq_iff {a b : Fin 2 → ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    vectorPoint a = vectorPoint b ↔ vecDet a b = 0 := by
  obtain ⟨r, hr, ea⟩ := exists_smul_coord (pair_ne_zero ha)
  obtain ⟨s, hs, eb⟩ := exists_smul_coord (pair_ne_zero hb)
  have e : CrossRatioCocycle.area ((a 0, a 1) : ℂ × ℂ) (b 0, b 1) = vecDet a b := by
    simp only [CrossRatioCocycle.area, vecDet]
  rw [← e, ea, eb, area_smul_smul, ← det_eq_area, mul_eq_zero,
    or_iff_right (mul_ne_zero hr hs)]
  exact (PreBloch.det_eq_zero_iff _ _).symm

/-- A frame at the point of a vector: in it the height is the reciprocal of the pairing with the
null form. -/
theorem exists_vertex_frame {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    ∃ A : SL(2, ℂ), moebiusAtInfinity A ∞ = vectorPoint w ∧
      ∀ p : Hyperbolic.UpperHalfSpace,
        formPairing (Hyperbolic.UpperHalfSpace.toOther p).toHermitian (nullForm w) *
          (A⁻¹ • p).t = 1 := by
  obtain ⟨g, hg⟩ := exists_mulVec_eq hw
  refine ⟨g⁻¹, ?_, fun p => ?_⟩
  · have hw' : ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0] = w := by
      have e : ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) =
          1 :=
        (Matrix.SpecialLinearGroup.coe_mul g⁻¹ g).symm.trans
          ((congrArg Subtype.val (inv_mul_cancel g)).trans Matrix.SpecialLinearGroup.coe_one)
      rw [← hg, Matrix.mulVec_mulVec, e, Matrix.one_mulVec]
    rw [show (∞ : OnePoint ℂ) = SignedVec.point (.mk (1, 0) (by simp)) by
      rw [SignedVec.point_mk]; simp [pointOf]]
    rw [Hyperbolic.moebiusAtInfinity_point, smul_mk, SignedVec.point_mk, vectorPoint]
    congr 1
    rw [← hw']
    simp [act, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [inv_inv, ← formPairing_congr g, ← toHermitian_smul, ← nullForm_mulVec, hg,
      formPairing_toHermitian, ← Hyperbolic.UpperHalfSpace.toOther_smul]
    simp [(g • p).t_pos.ne']

/-- **Towards a vertex the pairing with its null form tends to zero.** -/
theorem tendsto_formPairing_cellPoint {v : Fin 4 → Fin 2 → ℂ} (hv : IsIndependent v)
    (k : Fin 4) :
    Tendsto (fun u => formPairing (cellPoint v u).toHermitian (nullForm (v k)))
      (𝓝[weightSimplex] (Pi.single k 1)) (𝓝 0) := by
  set num : (Fin 4 → ℝ) → ℝ := fun u => ∑ l, u l * Complex.normSq (vecDet (v l) (v k))
  have hnum : Continuous num := by fun_prop
  have h0 : num (Pi.single k 1) = 0 := by
    simp [num, Pi.single_apply, vecDet_self]
  have hlim : Tendsto (fun u => √(2 * num u / u k)) (𝓝[weightSimplex] (Pi.single k 1)) (𝓝 0) := by
    have h : ContinuousAt (fun u => √(2 * num u / u k)) (Pi.single k 1) :=
      ((continuous_const.mul hnum).continuousAt.div (continuous_apply k).continuousAt
        (by simp)).sqrt
    simpa [h0] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ u in 𝓝[weightSimplex] (Pi.single k (1 : ℝ)), 0 < u k :=
    ((continuous_apply k).tendsto _).eventually_const_lt (by simp) |>.filter_mono
      nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with u _
    exact (formPairing_toHermitian_pos _ (ne_zero_of_isIndependent hv k)).le
  · filter_upwards [self_mem_nhdsWithin, hev] with u hu huk
    obtain ⟨h1, h2⟩ := nullSum_pos_of_mem hv hu
    have hn : 0 ≤ num u :=
      Finset.sum_nonneg fun l _ => mul_nonneg (hu.1.1 l) (Complex.normSq_nonneg _)
    have e : formPairing (cellPoint v u).toHermitian (nullForm (v k)) =
        num u / √(nullSum v u).det.re := by
      rw [cellPoint, toHermitian_formPoint (isHermitian_nullSum v u) h1 h2, LinearMap.map_smul₂,
        formPairing_nullSum, smul_eq_mul, inv_mul_eq_div]
    have hle : u k * num u ≤ 2 * (nullSum v u).det.re := by
      rw [two_mul_det_re_nullSum, show num u = formPairing (nullSum v u) (nullForm (v k)) from
        (formPairing_nullSum v u (v k)).symm]
      refine Finset.single_le_sum (f := fun l => u l * formPairing (nullSum v u) (nullForm (v l)))
        (fun l _ => mul_nonneg (hu.1.1 l) ?_) (Finset.mem_univ k)
      rw [formPairing_nullSum]
      exact Finset.sum_nonneg fun m _ => mul_nonneg (hu.1.1 m) (Complex.normSq_nonneg _)
    rw [e, Real.le_sqrt (div_nonneg hn (Real.sqrt_nonneg _)) (by positivity), div_pow,
      Real.sq_sqrt h2.le, div_le_div_iff₀ h2 huk]
    nlinarith

/-- Near a vertex the weights form a preconnected set. -/
theorem isPreconnected_nearVertex (k : Fin 4) (a : ℝ) :
    IsPreconnected (weightSimplex ∩ {u : Fin 4 → ℝ | a < u k}) :=
  (convex_weightSimplex.inter (convex_halfSpace_gt
    (LinearMap.isLinear (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k)) a)).isPreconnected

/-- There are weights as near to a vertex as wished. -/
theorem neBot_nhdsWithin_vertex (k : Fin 4) :
    NeBot (𝓝[weightSimplex] (Pi.single k (1 : ℝ))) := by
  obtain ⟨m, hm⟩ := exists_ne k
  refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_of_tendsto
    (f := fun η : ℝ => Pi.single k (1 - η) + Pi.single m η) (b := 𝓝[>] (0 : ℝ)) ?_ ?_)
  · have hc : Continuous fun η : ℝ => (Pi.single k (1 - η) + Pi.single m η : Fin 4 → ℝ) :=
      ((continuous_single (A := fun _ : Fin 4 => ℝ) k).comp
        (continuous_const.sub continuous_id)).add (continuous_single (A := fun _ : Fin 4 => ℝ) m)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with η hη
    refine ⟨⟨fun l => ?_, ?_⟩, fun l => ?_⟩
    · rcases eq_or_ne l k with rfl | hl
      · simp [hm.symm, hη.2.le]
      · rcases eq_or_ne l m with rfl | hlm
        · simp [hl, hη.1.le]
        · simp [hl, hlm]
    · simp [Finset.sum_add_distrib]
    · rcases eq_or_ne l k with rfl | hl
      · simp [hm.symm, hη.1.ne']
      · rcases eq_or_ne l m with rfl | hlm
        · simp [hl, hη.2.ne]
        · simp [hl, hlm]

variable {ι : Type*} [Finite ι] {D : IdealGluing ι}

/-- The translates of a compact set keep away from the vertices: where a tetrahedron meets one,
the pairing with a nonzero null form is bounded below. -/
theorem exists_pos_le_of_smul_mem (hD : D.IsMatched) (hp : D.IsGauge D.pairingIsometry)
    {C : Set UpperHalfSpace3} (hC : IsCompact C) {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (γ : D.group) (i : ι), ∀ q ∈ closedCell (D.vertex i), γ • q ∈ C →
      ε ≤ formPairing q.toHermitian (nullForm w) := by
  have hfin := (IdealGluing.locallyFinite_tile hD hp).finite_nonempty_inter_compact hC
  set P : Set UpperHalfSpace3 :=
    ⋃ t ∈ {t : D.group × ι | (D.tile t ∩ C).Nonempty}, (t.1⁻¹ • ·) '' C
  have hP : IsCompact P := hfin.isCompact_biUnion fun t _ =>
    hC.image (isometry_smul UpperHalfSpace3 t.1⁻¹).continuous
  have hmem : ∀ (γ : D.group) (i : ι), ∀ q ∈ closedCell (D.vertex i), γ • q ∈ C → q ∈ P :=
    fun γ i q hq hγ => mem_iUnion₂.2 ⟨(γ, i), ⟨γ • q, by
      rwa [IdealGluing.mem_tile_iff, inv_smul_smul], hγ⟩, γ • q, hγ, inv_smul_smul _ _⟩
  rcases P.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun γ i q hq hγ => ?_⟩
    have := hmem γ i q hq hγ
    rw [he] at this
    exact this.elim
  · obtain ⟨q₀, -, hq₀⟩ := hP.exists_isMinOn hne
      (f := fun q => formPairing q.toHermitian (nullForm w))
      (((formPairing.flip (nullForm w)).continuous_of_finiteDimensional).comp
        continuous_toHermitian).continuousOn
    exact ⟨_, formPairing_toHermitian_pos q₀ hw, fun γ i q hq hγ => hq₀ (hmem γ i q hq hγ)⟩

/-- Horoballs at two different points at infinity are disjoint when one of them is small. -/
theorem disjoint_horoball_of_ne {A B : SL(2, ℂ)}
    (h : moebiusAtInfinity A ∞ ≠ moebiusAtInfinity B ∞) :
    ∃ c : ℝ, 0 < c ∧ Disjoint (horoball A)
      ((fun p : Hyperbolic.UpperHalfSpace => B • p) '' {p | c < p.t}) := by
  obtain ⟨g, hgA, hgB⟩ := Hyperbolic.exists_moebiusAtInfinity_eq h
  obtain ⟨c, hc, eA⟩ := Hyperbolic.exists_horoball_eq_of_infty_eq (A := A) (B := g) hgA.symm
  set J := g * Hyperbolic.invertCoordinate
  have hJ : moebiusAtInfinity J ∞ = moebiusAtInfinity B ∞ := by
    rw [Hyperbolic.moebiusAtInfinity_mul, Hyperbolic.moebiusAtInfinity_invertCoordinate_infty, hgB]
  obtain ⟨R, hR, eB⟩ := Hyperbolic.exists_horoball_eq_of_infty_eq
    (A := J * Hyperbolic.dilationMatrix c⁻¹ (inv_pos.2 hc)) (B := B) (by
      rw [Hyperbolic.moebiusAtInfinity_mul_dilationMatrix, hJ])
  refine ⟨R, hR, ?_⟩
  rw [eA, ← eB, Hyperbolic.horoball_mul_dilationMatrix]
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  simp only [mem_ofPred_eq] at hp hq
  have e' : (Hyperbolic.invertCoordinate • q).t = p.t :=
    congrArg Hyperbolic.UpperHalfSpace.t
      (smul_left_cancel g ((mul_smul g _ q).symm.trans e))
  rw [Hyperbolic.UpperHalfSpace.smul_t, Hyperbolic.UpperHalfSpace.denom,
    div_eq_iff (ne_of_gt (by
      simpa [Hyperbolic.UpperHalfSpace.denom] using
        Hyperbolic.UpperHalfSpace.denom_pos Hyperbolic.invertCoordinate q))] at e'
  simp [Hyperbolic.invertCoordinate] at e'
  have h1 : 1 < c * q.t := by
    rw [inv_lt_iff_one_lt_mul₀' hc] at hq
    exact hq
  nlinarith [Complex.normSq_nonneg q.z, mul_pos (sub_pos.2 hp) (mul_pos q.t_pos q.t_pos),
    mul_pos (sub_pos.2 h1) q.t_pos]

/-- **The vertices are parabolic fixed points** of the group of a structure of finite volume with
the group of the pairings. -/
theorem isParabolicFixedPoint_vertex {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    (hΓ : S.IsOriented) (hS : S.volume < ⊤) (hD : D.IsMatched)
    (hp : D.IsGauge D.pairingIsometry) (hgroup : otherGroup S.Γ = D.group) (i : ι) (k : Fin 4) :
    IsParabolicFixedPoint S.Γ (vectorPoint (D.vertex i k)) := by
  obtain ⟨n, m, l, g, a, b, h⟩ := CompleteStructure.exists_isCuspCoordinates hΓ hS
  let _ := CompleteStructure.cuspAction hΓ
  set w := D.vertex i k
  have hw : w ≠ 0 := ne_zero_of_isIndependent (hD.independent i) k
  obtain ⟨A, hA, hheight⟩ := exists_vertex_frame hw
  obtain ⟨C, hC, hKC⟩ := Canon.exists_isCompact_subset_image
    S.proj_isCoveringMap.isLocalHomeomorph.isOpenMap (h.isCompact_compl_ends hΓ)
    fun y _ => S.proj_surj y
  obtain ⟨ε, hε, hfar⟩ := exists_pos_le_of_smul_mem hD hp
    (hC.image Hyperbolic.UpperHalfSpace.toOther.continuous) hw
  set v := D.vertex i
  have hsmall : ∀ᶠ u in 𝓝[weightSimplex] (Pi.single k (1 : ℝ)),
      formPairing (cellPoint v u).toHermitian (nullForm w) < ε :=
    (tendsto_formPairing_cellPoint (hD.independent i) k).eventually_lt_const hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hsmall
  -- weights with a large coordinate at the vertex are near it
  set N : Set (Fin 4 → ℝ) := weightSimplex ∩ {u | 1 - δ < u k}
  have hnear : ∀ u ∈ N, formPairing (cellPoint v u).toHermitian (nullForm w) < ε := by
    rintro u ⟨hu, huk⟩
    refine hball ⟨?_, hu⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro q
    have hone := hu.1.2
    have hle : ∀ r, u r ≤ 1 := fun r =>
      hone ▸ Finset.single_le_sum (fun s _ => hu.1.1 s) (Finset.mem_univ r)
    rw [Real.dist_eq, abs_lt]
    rcases eq_or_ne q k with rfl | hq
    · simp only [mem_ofPred_eq, Pi.single_eq_same] at huk ⊢
      constructor <;> linarith [hle q]
    · simp only [mem_ofPred_eq, Pi.single_eq_of_ne hq] at huk ⊢
      have : u q + u k ≤ 1 := by
        rw [← hone, ← Finset.sum_pair hq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ => hu.1.1 s
      constructor <;> linarith [hu.1.1 q]
  -- their points lie in the balls
  have hends : ∀ u ∈ N, cellPointUpper v u ∈ ⋃ p, (h.ballSystem hΓ).ball p := fun u hu => by
    by_contra hn
    have hnot : S.proj (cellPointUpper v u) ∈ ((h.ballSystem hΓ).ends
        (CompleteStructure.IsCuspCoordinates.projMap S))ᶜ := by
      rintro ⟨y, hy, hyx⟩
      obtain ⟨γ, hγ, e⟩ := S.proj_eq_iff_exists_apply_eq.1 hyx
      obtain ⟨p, hp'⟩ := mem_iUnion.1 hy
      refine hn (mem_iUnion.2 ⟨(⟨γ, hγ⟩ : S.Γ)⁻¹ • p, ?_⟩)
      rw [← (h.ballSystem hΓ).smul_mem_ball_iff]
      rwa [show (⟨γ, hγ⟩ : S.Γ) • cellPointUpper v u = y from e]
    obtain ⟨y, hy, hyx⟩ := hKC hnot
    obtain ⟨γ, hγ, e⟩ := S.proj_eq_iff_exists_apply_eq.1 hyx
    have hmem : Hyperbolic.otherGroupEquiv S.Γ ⟨γ, hγ⟩ • cellPoint v u ∈
        Hyperbolic.UpperHalfSpace.toOther '' C := by
      rw [← toOther_cellPointUpper, Hyperbolic.otherGroupEquiv_smul]
      exact ⟨y, hy, congrArg Hyperbolic.UpperHalfSpace.toOther e.symm⟩
    exact (hnear u hu).not_ge (hfar
      ⟨_, hgroup ▸ (Hyperbolic.otherGroupEquiv S.Γ ⟨γ, hγ⟩).2⟩ i _
      (cellPoint_mem (hD.independent i) hu.1) hmem)
  have hcont : ContinuousOn (cellPointUpper v) N :=
    Hyperbolic.UpperHalfSpace.toOther.symm.continuous.comp_continuousOn
      ((continuousOn_cellPoint (hD.independent i)).mono inter_subset_left)
  have hNne : NeBot (𝓝[weightSimplex] (Pi.single k (1 : ℝ))) := neBot_nhdsWithin_vertex k
  have hlim : Tendsto (fun u : Fin 4 → ℝ => u k) (𝓝[weightSimplex] (Pi.single k (1 : ℝ)))
      (𝓝 1) := by
    simpa using ((continuous_apply (A := fun _ : Fin 4 => ℝ) k).tendsto
      (Pi.single k (1 : ℝ))).mono_left nhdsWithin_le_nhds
  have hNev : ∀ᶠ u in 𝓝[weightSimplex] (Pi.single k (1 : ℝ)), u ∈ N := by
    filter_upwards [self_mem_nhdsWithin,
      hlim.eventually_const_lt (show 1 - δ < 1 by linarith)] with u hu huk using ⟨hu, huk⟩
  obtain ⟨u₀, hu₀⟩ := hNev.exists
  obtain ⟨p, hp₀⟩ := mem_iUnion.1 (hends u₀ hu₀)
  have hsub : cellPointUpper v '' N ⊆ (h.ballSystem hΓ).ball p :=
    ((isPreconnected_nearVertex k (1 - δ)).image _ hcont).subset_left_of_subset_union
      ((h.ballSystem hΓ).isOpen_ball p)
      (isOpen_biUnion fun q (_ : q ∈ {q | q ≠ p}) => (h.ballSystem hΓ).isOpen_ball q)
      (Set.disjoint_left.2 fun x hx hx' => by
        obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hx'
        exact hq ((h.ballSystem hΓ).eq_of_mem hxq hx))
      (by
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨q, hq⟩ := mem_iUnion.1 (hends u hu)
        rcases eq_or_ne q p with rfl | hne
        · exact Or.inl hq
        · exact Or.inr (mem_iUnion₂.2 ⟨q, hne, hq⟩))
      ⟨_, ⟨u₀, hu₀, rfl⟩, hp₀⟩
  -- the point of that ball is the point of the vertex
  suffices p.1 = vectorPoint w from this ▸ p.2
  by_contra hne
  obtain ⟨R, hR, hdisj⟩ := disjoint_horoball_of_ne
    (A := h.coord hΓ p * Hyperbolic.dilationMatrix 2 two_pos) (B := A) (by
      rw [Hyperbolic.moebiusAtInfinity_mul_dilationMatrix, h.coord_infty, hA]
      exact hne)
  obtain ⟨u, huN, hsmallu⟩ := (hNev.and
    ((tendsto_formPairing_cellPoint (hD.independent i) k).eventually_lt_const
      (inv_pos.2 hR))).exists
  refine hdisj.le_bot ⟨?_, A⁻¹ • cellPointUpper v u, ?_, smul_inv_smul _ _⟩
  · rw [Hyperbolic.horoball_mul_dilationMatrix]
    exact hsub ⟨u, huN, rfl⟩
  · have e := hheight (cellPointUpper v u)
    rw [toOther_cellPointUpper] at e
    have hpos := formPairing_toHermitian_pos (cellPoint v u) hw
    show R < _
    have h2 : formPairing (cellPoint v u).toHermitian (nullForm w) * R < 1 := by
      rwa [← lt_div_iff₀ hR, one_div]
    exact lt_of_mul_lt_mul_left (h2.trans_le e.ge) hpos.le

end VolumeConjecture.Expansion

end
