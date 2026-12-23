import Canon.Published3.Topology.FlatChart

/-!
# Tests of flat charts and their transport

* a subset is locally flat at a point, in the sense of the submanifolds of the library, exactly when
  a flat chart has the point in its domain;
* the graph of a continuous function of one variable is flat in the plane, by a shear, also where
  the function is not differentiable; a closed half-line has no flat chart at its end point;
* the transport has the expected domain, image and values, is determined by them, is the composite
  with the inverse for a homeomorphism, and respects composites of embeddings;
* the image of a locally flat subset under an open embedding is locally flat.
-/

namespace Published3

open Set Topology TopManifold

variable {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] {n k : ℕ}
  {S : Set M}

/-- Property. A subset is flat at a point in the sense of `TopManifold.HasFlatChartAt` exactly when
one of its flat charts has the point in its domain. -/
theorem hasFlatChartAt_iff (x : M) :
    HasFlatChartAt n k S x ↔ ∃ Φ : FlatChart n k S, x ∈ Φ.source :=
  ⟨fun ⟨Φ, hx, h⟩ => ⟨⟨Φ, h⟩, hx⟩, fun ⟨Φ, hx⟩ => ⟨Φ.toOpenPartialHomeomorph, hx, Φ.isFlatChart⟩⟩

/-- Property. A point of the domain lies in `S` exactly when its coordinates of index `≥ k` all
vanish. -/
theorem FlatChart.mem_iff (Φ : FlatChart n k S) {x : M} (hx : x ∈ Φ.source) :
    x ∈ S ↔ ∀ i : Fin n, k ≤ i → Φ.toOpenPartialHomeomorph x i = 0 := by
  have e : Φ.toFun '' (Φ.source ∩ S) = Φ.target ∩ coordPlane n k := Φ.isFlatChart
  constructor
  · intro hS
    exact (e ▸ mem_image_of_mem Φ.toFun ⟨hx, hS⟩ : Φ.toFun x ∈ Φ.target ∩ coordPlane n k).2
  · intro h
    have h' : Φ.toFun x ∈ Φ.toFun '' (Φ.source ∩ S) := e ▸ ⟨Φ.map_source' hx, h⟩
    obtain ⟨y, hy, hyx⟩ := h'
    exact Φ.toOpenPartialHomeomorph.injOn hy.1 hx hyx ▸ hy.2

/-- The shear `(x, y) ↦ (x, y - g x)` of the plane, for a continuous function `g`. -/
noncomputable def shear (g : ℝ → ℝ) (hg : Continuous g) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[p 0, p 1 - g (p 0)]
  invFun q := !₂[q 0, q 1 + g (q 0)]
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv q := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Example. The graph of a continuous function `g` of one variable is flat in the plane: the shear
`(x, y) ↦ (x, y - g x)` carries it onto the first axis. -/
noncomputable def graphChart (g : ℝ → ℝ) (hg : Continuous g) :
    FlatChart 2 1 {p : EuclideanSpace ℝ (Fin 2) | p 1 = g (p 0)} where
  toOpenPartialHomeomorph := (shear g hg).toOpenPartialHomeomorph
  isFlatChart := by
    change shear g hg '' (univ ∩ _) = univ ∩ _
    rw [univ_inter, univ_inter, (shear g hg).image_eq_preimage_symm]
    ext q
    have h : q ∈ coordPlane 2 1 ↔ q 1 = 0 := by
      simp [coordPlane, Fin.forall_fin_two]
    rw [h]
    change q 1 + g (q 0) = g (q 0) ↔ q 1 = 0
    rw [add_eq_right]

/-- Example. The graph of the absolute value is locally flat at every point, its corner included. -/
theorem hasFlatChartAt_graph_abs (x : EuclideanSpace ℝ (Fin 2)) :
    HasFlatChartAt 2 1 {p : EuclideanSpace ℝ (Fin 2) | p 1 = |p 0|} x :=
  (hasFlatChartAt_iff x).2 ⟨graphChart _ continuous_abs, mem_univ x⟩

/-- Non-example. The closed half-line `x ≥ 0` is not flat in the line at its end point: no flat
chart has the end point in its domain. -/
theorem notMem_source_of_halfLine
    (Φ : FlatChart 1 1 {p : EuclideanSpace ℝ (Fin 1) | 0 ≤ p 0}) : 0 ∉ Φ.source := by
  intro h
  have hsub : Φ.source ⊆ {p | 0 ≤ p 0} := fun p hp =>
    (Φ.mem_iff hp).2 fun i hi => absurd i.2 (by omega)
  have hc : Continuous fun t : ℝ => (!₂[t] : EuclideanSpace ℝ (Fin 1)) := by fun_prop
  have h0 : (fun t : ℝ => (!₂[t] : EuclideanSpace ℝ (Fin 1))) ⁻¹' Φ.source ∈ 𝓝 (0 : ℝ) := by
    have e : (!₂[0] : EuclideanSpace ℝ (Fin 1)) = 0 := by
      ext i
      fin_cases i
      rfl
    exact hc.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds (e ▸ h))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h0
  have h1 := hsub (hball (show -(ε / 2) ∈ Metric.ball 0 ε by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, Real.norm_of_nonneg (by positivity)]
    linarith))
  have h2 : (0 : ℝ) ≤ -(ε / 2) := h1
  linarith

variable (Φ : FlatChart n k S) {f : M → N} (hf : IsOpenEmbedding f)

/-- Property. The transported chart has the image of the domain as its domain. -/
theorem FlatChart.source_map : (Φ.map hf).source = f '' Φ.source :=
  rfl

/-- Property. The transported chart has the image of the chart as its image. -/
theorem FlatChart.target_map : (Φ.map hf).target = Φ.target :=
  rfl

/-- Property. At the image of a point the transported chart has the value of the chart at the
point. -/
theorem FlatChart.map_apply (x : M) :
    (Φ.map hf).toOpenPartialHomeomorph (f x) = Φ.toOpenPartialHomeomorph x :=
  Φ.toOpenPartialHomeomorph.lift_openEmbedding_apply hf

/-- Property. The inverse of the transported chart is the inverse of the chart followed by the
embedding. -/
theorem FlatChart.map_symm_apply (y : EuclideanSpace ℝ (Fin n)) :
    (Φ.map hf).toOpenPartialHomeomorph.symm y = f (Φ.toOpenPartialHomeomorph.symm y) :=
  rfl

/-- Property. The domain and the values at the images of points determine the transported chart. -/
theorem FlatChart.eqOnSource_map (Ψ : FlatChart n k (f '' S)) (hs : Ψ.source = f '' Φ.source)
    (h : ∀ x ∈ Φ.source, Ψ.toOpenPartialHomeomorph (f x) = Φ.toOpenPartialHomeomorph x) :
    Ψ.toOpenPartialHomeomorph ≈ (Φ.map hf).toOpenPartialHomeomorph := by
  refine ⟨hs, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hs ▸ hy
  exact (h x hx).trans (Φ.map_apply hf x).symm

/-- Property. Transport along a composite of two open embeddings is transport along the first and
then along the second. -/
theorem FlatChart.map_map {g : N → P} (hg : IsOpenEmbedding g) :
    ((Φ.map hf).map hg).toOpenPartialHomeomorph ≈
      (Φ.map (hg.comp hf)).toOpenPartialHomeomorph := by
  refine ⟨(image_comp g f Φ.source).symm, fun y hy => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
  exact ((Φ.map hf).map_apply hg (f x)).trans ((Φ.map_apply hf x).trans
    (Φ.map_apply (hg.comp hf) x).symm)

/-- Property. The image of a subset under an open embedding is locally flat at the image of every
point at which the subset is. -/
theorem hasFlatChartAt_image (hf : IsOpenEmbedding f) {x : M} (h : HasFlatChartAt n k S x) :
    HasFlatChartAt n k (f '' S) (f x) := by
  obtain ⟨Φ, hx⟩ := (hasFlatChartAt_iff x).1 h
  exact (hasFlatChartAt_iff (f x)).2 ⟨Φ.map hf, mem_image_of_mem f hx⟩

/-- Value. The chart of the graph of `g`, transported along the translation by a vector `v`, sends
the point `p` to `(p 0 - v 0, p 1 - v 1 - g (p 0 - v 0))`. -/
theorem graphChart_map_translation (g : ℝ → ℝ) (hg : Continuous g)
    (v p : EuclideanSpace ℝ (Fin 2)) :
    ((graphChart g hg).map (Homeomorph.addLeft v).isOpenEmbedding).toOpenPartialHomeomorph p =
      !₂[p 0 - v 0, p 1 - v 1 - g (p 0 - v 0)] := by
  have e : p = Homeomorph.addLeft v (p - v) := (add_sub_cancel v p).symm
  nth_rw 1 [e]
  exact (graphChart g hg).map_apply (Homeomorph.addLeft v).isOpenEmbedding (p - v)

end Published3
