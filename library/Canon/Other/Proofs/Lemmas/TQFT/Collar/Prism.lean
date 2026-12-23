import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.ClassTransport
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Prism
import Canon.Other.Proofs.TQFT.Bordism

/-!
# The prism over a fundamental cycle in a collar

The straight prism over a fundamental cycle of a closed manifold has, up to a sign, the
orientation class of the product at the points of the collar below the middle of its height:
there only the last of the simplices over a straight simplex around the point matters, and it is
straight in the product chart.
-/

noncomputable section

open Module Set
open scoped Manifold Topology

namespace Canon

/-- The barycentric coordinates in a non-degenerate straight simplex are unique. -/
theorem eq_of_straightSimplex_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {v : Fin (n + 1) → E} (hind : LinearIndependent ℝ (simplexEdges v))
    {t u : stdSimplex ℝ (Fin (n + 1))} (h : straightSimplex v t = straightSimplex v u) :
    t = u := by
  rw [straightSimplex_eq_edges, straightSimplex_eq_edges, add_right_inj, ← sub_eq_zero,
    ← Finset.sum_sub_distrib] at h
  simp only [← sub_smul] at h
  have hs : ∀ k : Fin n, t k.succ = u k.succ := fun k ↦
    sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hind _ h k)
  refine DFunLike.coe_injective (funext fun k ↦ ?_)
  cases k using Fin.cases with
  | zero =>
    have h1 := (stdSimplex.sum_eq_one t).trans (stdSimplex.sum_eq_one u).symm
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun k _ ↦ hs k] at h1
    exact add_right_cancel h1
  | succ k => exact hs k

section Local

variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {o : ManifoldOrientation I M}

/-- The local orientation class is carried by a straight simplex in which the point has prescribed
barycentric coordinates. -/
theorem exists_straightSimplex_at {x : M}
    (hx : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x)) {σ : SingularSimplex M (m + 1)} {s : ℤ}
    (hσ : IsLocalOrientationSimplex o x σ s) (w : stdSimplex ℝ (Fin (m + 2)))
    (hw : ∀ k, 0 < w k) :
    ∃ (σ' : SingularSimplex M (m + 1)) (h : finrank ℝ E = m + 1) (v : Fin (m + 2) → E),
      convexHull ℝ (range v) ⊆ (extChartAt I x).target ∧
      straightSimplex v w = extChartAt I x x ∧
      (∀ t, σ' t = (extChartAt I x).symm (straightSimplex v t)) ∧
      LinearIndependent ℝ (simplexEdges v) ∧
      ((s = 1 ∧ IsPositiveFrame (o.orient x) fun k ↦ simplexEdges v (Fin.cast h k)) ∨
        (s = -1 ∧ IsPositiveFrame (-o.orient x) fun k ↦ simplexEdges v (Fin.cast h k))) ∧
      IsNullAway {x} (s • σ.toChain - s • σ'.toChain) := by
  have hσ₀ := hσ
  obtain ⟨hE, v, -, -, -, hs⟩ := hσ
  obtain ⟨b, ε, hε, hsign⟩ := exists_basis_isPositiveFrame (o.orient x) hE
  obtain ⟨ρ, hρ, hB⟩ := Metric.mem_nhds_iff.1 hx
  set p := extChartAt I x x
  obtain ⟨C, hC⟩ := (finite_range fun k ↦ ‖v k - straightSimplex v w‖).bddAbove
  let c := ρ / (|C| + 1)
  have hc : 0 < c := by positivity
  let v' : Fin (m + 2) → E := fun k ↦ p + c • (v k - straightSimplex v w)
  have hv' : ∀ k, v' k ∈ Metric.ball p ρ := fun k ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc]
    calc c * ‖v k - straightSimplex v w‖ ≤ c * |C| :=
          mul_le_mul_of_nonneg_left ((hC ⟨k, rfl⟩).trans (le_abs_self C)) hc.le
      _ < ρ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  have he : simplexEdges v' = fun k ↦ c • simplexEdges v k := by
    funext k
    simp [simplexEdges, v', smul_sub]
  have hdet : b.det (simplexEdges v') = c ^ (m + 1) * b.det (simplexEdges v) := by
    rw [he]
    simpa using b.det.toMultilinearMap.map_smul_univ (fun _ ↦ c) (simplexEdges v)
  have hcm : 0 < c ^ (m + 1) := by positivity
  have hs' : (s = 1 ∧ IsPositiveFrame (o.orient x) fun k ↦ simplexEdges v' (Fin.cast hE k)) ∨
      (s = -1 ∧ IsPositiveFrame (-o.orient x) fun k ↦ simplexEdges v' (Fin.cast hE k)) := by
    rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · refine Or.inl ⟨rfl, (hsign _).1.2 ?_⟩
      rw [hdet, mul_left_comm]
      exact mul_pos hcm ((hsign (simplexEdges v)).1.1 h)
    · refine Or.inr ⟨rfl, (hsign _).2.2 ?_⟩
      rw [hdet, mul_left_comm]
      exact mul_neg_of_pos_of_neg hcm ((hsign (simplexEdges v)).2.1 h)
  have hv'0 : b.det (simplexEdges v') ≠ 0 := fun h0 ↦ by
    rcases hs' with ⟨-, h1⟩ | ⟨-, h1⟩
    · simpa [h0] using (hsign (simplexEdges v')).1.1 h1
    · simpa [h0] using (hsign (simplexEdges v')).2.1 h1
  have hp : straightSimplex v' w = p := by
    rw [straightSimplex_apply]
    simp only [v', smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, stdSimplex.sum_eq_one,
      one_smul, smul_comm _ c, ← Finset.smul_sum, smul_sub (w _ : ℝ), Finset.sum_sub_distrib]
    rw [← straightSimplex_apply, sub_self, smul_zero, add_zero]
  have hhull := (convexHull_min (range_subset_iff.2 hv') (convex_ball _ _)).trans hB
  refine ⟨(chartInverse x hB).comp (straightSimplexIn (convex_ball _ _) v' hv'), hE, v', hhull,
    hp, fun _ ↦ rfl, linearIndependent_of_det_ne_zero b hv'0, hs', ?_⟩
  exact hσ₀.isNullAway_sub' hx ⟨hE, v', hhull, ⟨w, hw, hp⟩, fun _ ↦ rfl, hs'⟩

end Local

/-- A positive frame of a space, lifted to a product with a line as the edges of the last
simplex of a prism, is positive. -/
theorem isPositiveFrame_prod_prism {m : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {o : Orientation ℝ E (Fin (finrank ℝ E))} {o' : Orientation ℝ F (Fin (finrank ℝ F))}
    (h : finrank ℝ E = m + 1) (h' : finrank ℝ F = 1) (h₃ : finrank ℝ (E × F) = m + 2)
    {e : Fin (m + 1) → E} {w : F} (he : IsPositiveFrame o fun k ↦ e (Fin.cast h k))
    (hw : IsPositiveFrame o' fun _ ↦ w) :
    IsPositiveFrame (prodOrientation o o') fun k ↦
      (Fin.snoc (fun j ↦ (e j, 0)) (e (Fin.last m), w) : Fin (m + 2) → E × F) (Fin.cast h₃ k) := by
  set u : Fin (m + 2) → E × F := Fin.snoc (fun j ↦ (e j, 0)) (0, w) with hu
  have hF : prodFrame (fun k ↦ e (Fin.cast h k)) (fun _ ↦ w) = fun k ↦ u (Fin.cast h₃ k) := by
    funext i
    obtain ⟨k, rfl⟩ := (prodFrameEquiv E F).surjective i
    rw [prodFrame, Function.comp_apply, Equiv.symm_apply_apply]
    rcases k with j | j
    · have hj : Fin.cast h₃ (prodFrameEquiv E F (Sum.inl j)) = (Fin.cast h j).castSucc :=
        Fin.ext (by simp [prodFrameEquiv])
      rw [hj, hu, Fin.snoc_castSucc]
      rfl
    · have hj : Fin.cast h₃ (prodFrameEquiv E F (Sum.inr j)) = Fin.last (m + 1) :=
        Fin.ext (by
          have := j.isLt
          simp [prodFrameEquiv]
          omega)
      rw [hj, hu, Fin.snoc_last]
      rfl
  have hpos := (isPositiveFrame_prodOrientation_iff o o' (fun k ↦ e (Fin.cast h k))
    fun _ ↦ w).2 (Or.inl ⟨he, hw⟩)
  rw [hF] at hpos
  obtain ⟨b, ε, -, hsign⟩ := exists_basis_isPositiveFrame (prodOrientation o o') h₃
  rw [(hsign _).1] at hpos ⊢
  have h0 := b.det.map_update_self u (i := Fin.last (m + 1)) (j := (Fin.last m).castSucc)
    (Fin.castSucc_lt_last _).ne'
  rw [hu, Fin.snoc_castSucc, Fin.update_snoc_last] at h0
  have hadd := b.det.map_update_add u (Fin.last (m + 1)) (e (Fin.last m), 0) (0, w)
  rw [hu, Fin.update_snoc_last, Fin.update_snoc_last, Fin.update_snoc_last, Prod.mk_add_mk,
    add_zero, zero_add] at hadd
  rw [hadd, h0, zero_add]
  exact hpos

/-- A positive vector of the line is a positive frame. -/
theorem isPositiveFrame_euclideanOrientation_single {r : ℝ} (hr : 0 < r) :
    IsPositiveFrame (euclideanOrientation 1) fun _ ↦ EuclideanSpace.single (0 : Fin 1) r := by
  rw [euclideanOrientation, Basis.isPositiveFrame_orientation]
  generalize hb : (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex _ = b
  have e : (fun _ ↦ EuclideanSpace.single (0 : Fin 1) r) = fun k ↦ r • b k := by
    funext k
    ext l
    simp [← hb, Subsingleton.elim (α := Fin 1) _ (0 : Fin 1)]
  rw [e, show b.det (fun k ↦ r • b k) = (∏ _k, r) • b.det b from
    b.det.toMultilinearMap.map_smul_univ (fun _ ↦ r) b, b.det_self, smul_eq_mul, mul_one]
  exact Finset.prod_pos fun _ _ ↦ hr

namespace ClosedOrientedManifold

open Canon.Manifold (halfLineCoord halfLineMk)
open FiniteGauge (prismVertices prismSum)

variable {m : ℕ}

/-- The projection of `X × ℝ` to the collar, negative heights going to the boundary. -/
def collarProjection (X : ClosedOrientedManifold (m + 1)) : C(X.carrier × ℝ, X.Collar) :=
  ⟨Prod.map id halfLineMk, continuous_id.prodMap Canon.Manifold.continuous_halfLineMk⟩

variable {X : ClosedOrientedManifold (m + 1)} {x : X.carrier} {y : EuclideanHalfSpace 1}
  {σ : SingularSimplex X.carrier (m + 1)}
  {v : Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 1))}

/-- The barycentric coordinates used for the straight simplex: two thirds at the last vertex. -/
def prismWeights (m : ℕ) : stdSimplex ℝ (Fin (m + 2)) :=
  ⟨Fin.snoc (fun _ ↦ 1 / (3 * (m + 1))) (2 / 3), fun k ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp <;> positivity,
    by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
      norm_num⟩

theorem prismWeights_last : prismWeights m (Fin.last (m + 1)) = 2 / 3 := by
  show (Fin.snoc (fun _ ↦ 1 / (3 * (m + 1))) (2 / 3) : Fin (m + 2) → ℝ) _ = _
  rw [Fin.snoc_last]

theorem prismWeights_castSucc (j : Fin (m + 1)) :
    prismWeights m j.castSucc = 1 / (3 * (m + 1)) := by
  show (Fin.snoc (fun _ ↦ 1 / (3 * (m + 1))) (2 / 3) : Fin (m + 2) → ℝ) _ = _
  rw [Fin.snoc_castSucc]

/-- Below the middle, all but the last simplex of the prism over a straight simplex around a
point miss the segment over it. -/
theorem prismVertices_mem_chainsWithin
    (hv : convexHull ℝ (range v) ⊆ (extChartAt (𝓡 (m + 1)) x).target)
    (hp : straightSimplex v (prismWeights m) = extChartAt (𝓡 (m + 1)) x x)
    (hσ : ∀ t, σ t = (extChartAt (𝓡 (m + 1)) x).symm (straightSimplex v t))
    (hind : LinearIndependent ℝ (simplexEdges v)) (hy : halfLineCoord y ≤ 1) {i : Fin (m + 2)}
    (hi : i ≠ Fin.last (m + 1)) :
    pushChain X.collarProjection (m + 2) (prismSimplex σ
        (prismVertices (levelVertices 0 (m + 1)) (levelVertices 2 (m + 1)) i)).toChain ∈
      chainsWithin ({(x, y)}ᶜ : Set X.Collar) (m + 2) := by
  rw [pushChain_toChain]
  refine toChain_mem_chainsOf ?_
  rintro _ ⟨t, rfl⟩ h
  set V := prismVertices (levelVertices 0 (m + 1)) (levelVertices 2 (m + 1)) i
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (show ((σ (affineSimplex (Prod.fst ∘ V) t),
    halfLineMk (straightSimplex (Prod.snd ∘ V) t)) : X.Collar) = (x, y) from h)
  set μ := affineSimplex (Prod.fst ∘ V) t
  have hμ : μ = prismWeights m := by
    refine eq_of_straightSimplex_eq hind ?_
    rw [hp, ← (extChartAt (𝓡 (m + 1)) x).right_inv
      (hv (straightSimplex_mem (convex_convexHull ℝ _)
        (fun k ↦ subset_convexHull ℝ _ (mem_range_self k)) μ)), ← hσ, h₁]
  have hH : ∑ l : Fin (m + 3), t l * (V l).2 ≤ 1 := by
    have := congrArg halfLineCoord h₂
    rw [Canon.Manifold.halfLineCoord_mk] at this
    exact (le_max_left _ 0).trans (this.trans_le hy)
  have hcoord : ∑ l : Fin (m + 3), t l * (V l).1 (Fin.last (m + 1)) = 2 / 3 := by
    rw [← prismWeights_last, ← hμ]
    show _ = (μ : Fin (m + 2) → ℝ) _
    simp [μ, coe_affineSimplex]
  have hi' : (i : ℕ) < m + 1 := Fin.val_lt_last hi
  have hVlast : V (Fin.last (m + 2)) = (simplexVertex (Fin.last (m + 1)), 2) := by
    simp only [V, prismVertices, Fin.val_last, levelVertices]
    rw [dif_neg (by omega)]
    rfl
  have hVne : ∀ l : Fin (m + 3), l ≠ Fin.last (m + 2) → (V l).1 (Fin.last (m + 1)) = 0 := by
    intro l hl
    have hl' : (l : ℕ) < m + 2 := Fin.val_lt_last hl
    simp only [V, prismVertices, levelVertices]
    split_ifs with hli <;>
      simp [simplexVertex, Fin.ext_iff, Pi.single_apply, stdSimplex.vertex] <;> omega
  rw [Finset.sum_eq_single (Fin.last (m + 2)) (fun l _ hl ↦ by rw [hVne l hl, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h), hVlast] at hcoord
  have hnn : ∀ l, 0 ≤ t l * (V l).2 := fun l ↦ mul_nonneg (t.2.1 l) (by
    simp only [V, prismVertices, levelVertices]
    split_ifs <;> norm_num)
  have := (Finset.single_le_sum (fun l _ ↦ hnn l) (Finset.mem_univ (Fin.last (m + 2)))).trans hH
  rw [hVlast] at this
  simp [simplexVertex] at hcoord this
  linarith

/-- Below the middle, the last simplex of the prism over a straight simplex around a point is a
straight simplex with the product orientation around each point over it. -/
theorem isLocalOrientationSimplex_prism {s : ℤ}
    (hv : convexHull ℝ (range v) ⊆ (extChartAt (𝓡 (m + 1)) x).target)
    (hp : straightSimplex v (prismWeights m) = extChartAt (𝓡 (m + 1)) x x)
    (hσ : ∀ t, σ t = (extChartAt (𝓡 (m + 1)) x).symm (straightSimplex v t))
    (h : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1)
    (hs : (s = 1 ∧ IsPositiveFrame (X.orientation.orient x)
        fun k ↦ simplexEdges v (Fin.cast h k)) ∨
      (s = -1 ∧ IsPositiveFrame (-X.orientation.orient x)
        fun k ↦ simplexEdges v (Fin.cast h k)))
    (hy : halfLineCoord y ∈ Ioc (0 : ℝ) 1) :
    IsLocalOrientationSimplex X.collarOrientation (x, y)
      (X.collarProjection.comp (prismSimplex σ
        (prismVertices (levelVertices 0 (m + 1)) (levelVertices 2 (m + 1)) (Fin.last (m + 1)))))
      s := by
  let f : Fin (m + 3) → Fin (m + 2) := Fin.snoc id (Fin.last (m + 1))
  let g : Fin (m + 3) → ℝ := Fin.snoc (fun _ ↦ 0) 2
  let u : Fin (m + 3) → EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ (v (f k), EuclideanSpace.single (0 : Fin 1) (g k))
  have hV : ∀ k, prismVertices (levelVertices 0 (m + 1)) (levelVertices 2 (m + 1))
      (Fin.last (m + 1)) k = (simplexVertex (f k), g k) := fun k ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [prismVertices, levelVertices, f, g]
      rfl
    · simp [prismVertices, levelVertices, f, g, show (j : ℕ) ≤ m + 1 from Nat.lt_succ_iff.1 j.isLt]
  have hedge : simplexEdges u = Fin.snoc (fun j ↦ (simplexEdges v j, 0))
      (simplexEdges v (Fin.last m), EuclideanSpace.single (0 : Fin 1) (2 : ℝ)) := by
    have hf0 : f 0 = 0 := Fin.snoc_castSucc (α := fun _ ↦ Fin (m + 2)) _ _ (0 : Fin (m + 2))
    have hg0 : g 0 = 0 := Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ (0 : Fin (m + 2))
    funext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [Fin.snoc_last]
      simp only [simplexEdges, u, hf0, hg0, Fin.succ_last, f, g, Fin.snoc_last]
      simp
    · rw [Fin.snoc_castSucc]
      simp only [simplexEdges, u, hf0, hg0, Fin.succ_castSucc j, f, g, Fin.snoc_castSucc]
      simp
  have h₃ : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin 1)) = m + 2 := by
    simp
  have htwo := isPositiveFrame_euclideanOrientation_single (r := 2) two_pos
  let a' : Fin (m + 3) → ℝ := Fin.snoc
    (Fin.snoc (fun _ ↦ 1 / (3 * (m + 1))) (2 / 3 - halfLineCoord y / 2)) (halfLineCoord y / 2)
  have hnn : ∀ k, 0 < a' k := by
    have := hy.1
    have := hy.2
    intro k
    refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun l ↦ ?_) j) k <;> simp [a'] <;>
      first | linarith | positivity
  have hsplit : ∀ {M : Type} [AddCommGroup M] [Module ℝ M] (z : Fin (m + 2) → M) (z₀ : M),
      ∑ k, a' k • (Fin.snoc z z₀ : Fin (m + 3) → M) k =
        (∑ j, prismWeights m j • z j) + (halfLineCoord y / 2) • (z₀ - z (Fin.last (m + 1))) :=
    fun {M} _ _ z z₀ ↦ by
      simp only [Fin.sum_univ_castSucc, a', Fin.snoc_castSucc, Fin.snoc_last,
        prismWeights_castSucc, prismWeights_last, sub_smul, smul_sub]
      abel
  have hsum : ∑ k, a' k = 1 := by
    have := hsplit (fun _ ↦ (1 : ℝ)) 1
    simp only [smul_eq_mul, mul_one, sub_self, mul_zero, add_zero,
      stdSimplex.sum_eq_one] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp
  let a : stdSimplex ℝ (Fin (m + 3)) := ⟨a', fun k ↦ (hnn k).le, hsum⟩
  refine ⟨h₃, u, ?_, ⟨a, hnn, ?_⟩, fun t ↦ ?_, ?_⟩
  · rw [extChartAt_prod, PartialEquiv.prod_target]
    refine (convexHull_min (t := convexHull ℝ (range v) ×ˢ (extChartAt (𝓡∂ 1) y).target)
      (range_subset_iff.2 fun k ↦ ⟨subset_convexHull ℝ _ (mem_range_self _), ?_⟩) ?_).trans
      (prod_mono hv subset_rfl)
    · have hg : 0 ≤ g k := by refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp [g]
      simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
        OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_trans,
        ModelWithCorners.target_eq, range_modelWithCornersEuclideanHalfSpace]
      simpa [u] using hg
    · refine (convex_convexHull ℝ _).prod ?_
      simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
        OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_trans,
        ModelWithCorners.target_eq]
      exact (𝓡∂ 1).convex_range
  · rw [extChartAt_prod]
    refine Prod.ext ?_ ?_
    · show (∑ k, a' k • u k).1 = extChartAt (𝓡 (m + 1)) x x
      have hu : (fun k ↦ (u k).1) = Fin.snoc v (v (Fin.last (m + 1))) := by
        funext k
        refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp [u, f]
      rw [Prod.fst_sum, ← hp, straightSimplex_apply]
      simp only [Prod.smul_fst]
      rw [Finset.sum_congr rfl fun k _ ↦ congrArg (a' k • ·) (congrFun hu k), hsplit, sub_self,
        smul_zero, add_zero]
    · show (∑ k, a' k • u k).2 = extChartAt (𝓡∂ 1) y y
      rw [Prod.snd_sum]
      refine PiLp.ext fun l ↦ ?_
      rw [Subsingleton.elim l 0, Fin.sum_univ_castSucc]
      simp [u, g, a', halfLineCoord, extChartAt, chartAt_self_eq]
  · show _ = (extChartAt (collarModel (m + 1)) (x, y)).symm (straightSimplex u t)
    rw [extChartAt_prod]
    refine Prod.ext ?_ ?_
    · show σ (affineSimplex _ t) = (extChartAt (𝓡 (m + 1)) x).symm (straightSimplex u t).1
      have e : (Prod.fst ∘ prismVertices (levelVertices 0 (m + 1)) (levelVertices 2 (m + 1))
          (Fin.last (m + 1))) = simplexVertex ∘ f := funext fun k ↦ congrArg Prod.fst (hV k)
      rw [hσ, e, ← map_eq_affineSimplex, ← straightSimplex_comp]
      exact congrArg _ (Prod.fst_sum (s := Finset.univ) (f := fun k ↦ t k • u k)).symm
    · show halfLineMk (straightSimplex _ t) = (extChartAt (𝓡∂ 1) y).symm (straightSimplex u t).2
      refine Canon.Manifold.halfLineCoord_injective ?_
      simp [extChartAt, chartAt_self_eq, halfLineCoord, halfLineMk,
        modelWithCornersEuclideanHalfSpace_symm_apply,
        straightSimplex_apply, Prod.snd_sum, hV, u]
  · show (s = 1 ∧ IsPositiveFrame
        (prodOrientation (X.orientation.orient x) (euclideanOrientation 1))
        fun k ↦ simplexEdges u (Fin.cast h₃ k)) ∨
      (s = -1 ∧ IsPositiveFrame (-prodOrientation (X.orientation.orient x) (euclideanOrientation 1))
        fun k ↦ simplexEdges u (Fin.cast h₃ k))
    rw [hedge]
    refine hs.imp (And.imp_right fun he ↦ ?_) (And.imp_right fun he ↦ ?_)
    · exact isPositiveFrame_prod_prism h finrank_euclideanSpace_fin h₃ he htwo
    · rw [← prodOrientation_neg_left]
      exact isPositiveFrame_prod_prism h finrank_euclideanSpace_fin h₃ he htwo

/-- The prism over a fundamental cycle: a chain of the collar, bounded up to the sign
`(-1)^(m+1)` by the cycle at height two minus the cycle at height zero, with the orientation
class of the collar below height one. -/
theorem exists_collarPrism (X : ClosedOrientedManifold (m + 1))
    {z : singularChains X.carrier (m + 1)} (hz : IsFundamentalCycle X.orientation z) :
    ∃ p : singularChains X.Collar (m + 2),
      singularBoundary X.Collar (m + 1) p = (-1 : ℤ) ^ (m + 1) •
          (pushChain ((ContinuousMap.id X.carrier).prodMk
            (ContinuousMap.const _ (Canon.Manifold.halfLineMk 2))) (m + 1) z -
          pushChain ((ContinuousMap.id X.carrier).prodMk
            (ContinuousMap.const _ (0 : EuclideanHalfSpace 1))) (m + 1) z) ∧
        ∀ q : X.Collar, Canon.Manifold.halfLineCoord q.2 ∈ Ioc (0 : ℝ) 1 →
          HasLocalOrientationClass X.collarOrientation q p := by
  let π := X.collarProjection
  have htop : π.comp ((ContinuousMap.id X.carrier).prodMk (ContinuousMap.const _ (2 : ℝ))) =
      (ContinuousMap.id X.carrier).prodMk (ContinuousMap.const _ (halfLineMk 2)) :=
    ContinuousMap.ext fun _ ↦ rfl
  have hbot : π.comp ((ContinuousMap.id X.carrier).prodMk (ContinuousMap.const _ (0 : ℝ))) =
      (ContinuousMap.id X.carrier).prodMk (ContinuousMap.const _ (0 : EuclideanHalfSpace 1)) :=
    ContinuousMap.ext fun _ ↦ Prod.ext rfl (Canon.Manifold.halfLineMk_of_nonpos le_rfl)
  set ε : ℤ := (-1 : ℤ) ^ (m + 1) with hε
  have hεε : ε * ε = 1 := by rw [hε, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  refine ⟨ε • pushChain π (m + 2) (prismChain X.carrier 2 (m + 1) z), ?_, ?_⟩
  · rw [map_zsmul, ← pushChain_singularBoundary, singularBoundary_prismChain,
      isSingularCycle_succ.1 hz.isSingularCycle, map_zero, sub_zero, map_sub, ← pushChain_comp,
      ← pushChain_comp, htop, hbot]
  rintro ⟨x, y⟩ hy
  obtain ⟨σ₀, s, b₀, hσ₀, hb₀⟩ := hz.2 x BoundarylessManifold.isInteriorPoint
  have hw : ∀ k, 0 < prismWeights m k := fun k ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) k <;>
      simp [prismWeights_last, prismWeights_castSucc] <;> positivity
  obtain ⟨σ, hE, v, hv, hp, hσ, hind, hs, hnull⟩ :=
    exists_straightSimplex_at (extChartAt_target_mem_nhds x) hσ₀ (prismWeights m) hw
  obtain ⟨b, hb⟩ : IsNullAway {x} (z - s • σ.toChain) := by
    convert (show IsNullAway {x} (z - s • σ₀.toChain) from ⟨b₀, hb₀⟩).add hnull using 1
    abel
  refine ⟨π.comp (prismSimplex σ (prismVertices (levelVertices 0 (m + 1))
      (levelVertices 2 (m + 1)) (Fin.last (m + 1)))), s,
    isLocalOrientationSimplex_prism hv hp hσ hE hs hy, ?_⟩
  have hmiss : ∀ r : ℝ, halfLineMk r ≠ y → IsNullAway ({(x, y)} : Set X.Collar)
      (pushChain π (m + 2) (pushChain ((ContinuousMap.id X.carrier).prodMk
        (ContinuousMap.const _ r)) (m + 2) b)) := fun r hr ↦ by
    rw [← pushChain_comp]
    exact isNullAway_of_mem (pushChain_mem _
      (B := ({(x, y)}ᶜ : Set X.Collar)) (fun a h ↦ hr (congrArg Prod.snd h)) _)
  have h2 : halfLineMk 2 ≠ y := fun h ↦ by
    have := hy.2
    rw [← h, Canon.Manifold.halfLineCoord_mk] at this
    norm_num at this
  have h0 : halfLineMk 0 ≠ y := fun h ↦ by
    have := hy.1
    rw [← h, Canon.Manifold.halfLineCoord_mk] at this
    norm_num at this
  have hr : IsNullAway ({(x, y)} : Set X.Collar) (pushChain π (m + 2)
      (prismChain X.carrier 2 (m + 1)
      (z - s • σ.toChain - singularBoundary X.carrier (m + 1) b))) :=
    isNullAway_of_mem (pushChain_mem_chainsWithin π (A := {x}ᶜ ×ˢ univ)
      (B := ({(x, y)}ᶜ : Set X.Collar)) (fun a ha h ↦ ha.1 (congrArg Prod.fst h))
      (prismChain_mem_chainsWithin 2 hb))
  let T : Fin (m + 2) → singularChains X.Collar (m + 2) := fun i ↦
    pushChain π (m + 2) (prismSimplex σ
      (prismVertices (levelVertices 0 (m + 1)) (levelVertices 2 (m + 1)) i)).toChain
  have hT : IsNullAway ({(x, y)} : Set X.Collar)
      (∑ j : Fin (m + 1), (ε * s * (-1) ^ (j : ℕ)) • T j.castSucc) :=
    isNullAway_of_mem (sum_mem fun j _ ↦ zsmul_mem
      (prismVertices_mem_chainsWithin hv hp hσ hind hy.2 (Fin.castSucc_lt_last j).ne) _)
  obtain ⟨a₁, ha₁⟩ := (hr.add ((hmiss 2 h2).sub (hmiss 0 h0))).sub
    (isNullAway_boundary (pushChain π (m + 3) (prismChain X.carrier 2 (m + 2) b)))
  have key := hT.add (show IsNullAway ({(x, y)} : Set X.Collar) (ε • _) from
    ⟨ε • a₁, by rw [map_zsmul, ← zsmul_sub]; exact zsmul_mem ha₁ ε⟩)
  convert key using 1
  have hzsum : ∀ (c : ℤ) (f : Fin (m + 1) → singularChains X.Collar (m + 2)),
      c • ∑ j, f j = ∑ j, c • f j :=
    fun c f ↦ map_sum (zsmulAddGroupHom (α := singularChains X.Collar (m + 2)) c) f Finset.univ
  have hsum : pushChain π (m + 2) (prismChain X.carrier 2 (m + 1) (s • σ.toChain)) =
      (∑ j : Fin (m + 1), (s * (-1) ^ (j : ℕ)) • T j.castSucc) +
        (s * ε) • T (Fin.last (m + 1)) := by
    rw [map_zsmul, map_zsmul, prismChain_toChain, prismSum, Fin.sum_univ_castSucc, map_add,
      map_sum, zsmul_add, hzsum]
    simp only [map_zsmul, smul_smul, Fin.coe_castSucc, Fin.val_last, T, hε]
  have hlast : (s • T (Fin.last (m + 1))) = (ε * (s * ε)) • T (Fin.last (m + 1)) := by
    rw [mul_left_comm, hεε, mul_one]
  rw [show pushChain π (m + 2) (prismChain X.carrier 2 (m + 1)
      (z - s • σ.toChain - singularBoundary X.carrier (m + 1) b)) =
      pushChain π (m + 2) (prismChain X.carrier 2 (m + 1) z) -
        pushChain π (m + 2) (prismChain X.carrier 2 (m + 1) (s • σ.toChain)) -
        pushChain π (m + 2) (prismChain X.carrier 2 (m + 1)
          (singularBoundary X.carrier (m + 1) b)) by simp only [map_sub], hsum,
    ← pushChain_singularBoundary, singularBoundary_prismChain,
    show SingularSimplex.toChain (π.comp (prismSimplex σ (prismVertices (levelVertices 0 (m + 1))
      (levelVertices 2 (m + 1)) (Fin.last (m + 1)))) : SingularSimplex X.Collar (m + 2)) =
      T (Fin.last (m + 1)) from
      (pushChain_toChain _ _).symm, hlast]
  simp only [map_sub, zsmul_add, zsmul_sub, hzsum, smul_smul, mul_assoc]
  abel

end ClosedOrientedManifold

end Canon

end
