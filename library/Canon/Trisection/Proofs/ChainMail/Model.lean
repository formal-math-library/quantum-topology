/-
The level of a triangulation is the model of the chain mail.
-/
import Canon.Manifold.OrientedManifold
import Canon.Trisection.Proofs.ChainMail.ArcSign
import Canon.Trisection.Proofs.ChainMail.Cap
import Canon.Trisection.Proofs.ChainMail.Field
import Canon.Trisection.Proofs.ChainMail.Gap
import Canon.Trisection.Proofs.ChainMail.NodeTubes

/-!
# The level of a node of a triangulation

The zero set of the defect is the part of the level set beside no triangle, carried to other
heights, with the caps at the triangles.  The flow of the field carries it onto the level of the
node that has the boxes of the triangles, and so the level is a level model, with the framed cores
of the tori as the bands of the node.

## Main results

* `HandleCalculus.ChainMail.exists_levelModel_of_caps`: body and tori in a copy of the level;
* `HandleCalculus.ChainMail.exists_levelModel`: a node whose level is a level model.
-/

open Set Filter Function Topology Metric AbstractSimplicialComplex
open Canon (ClosedOrientedManifold IsMorseFunction IsPositiveFrame IsFlowOf IsFlowCut IsLinearZero
  differential)
open Canon.FlowHandle (boxFlow boxDomain IsFlowBox boxFlow_apply)
open Canon.CraneYetter (ranked height drop levelSet level corner levelPart meridian triangleVector
  fingerSide fingerFace arcEnd arcSimplex isPositive exists_ranking le_ranked_iff ranked_le_iff
  drop_nonneg exists_arcSimplex_eq fingerSide_eq level_pos)
open CraneYetter.Bridge (combinatorialFourManifold simplexEquiv)
open HandleCalculus.Cerf (crossPoint crossPoint_eq_iff IsFieldNode)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.ChainMail

/-- The model of four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

section Leading

variable {ι : Type*} [Fintype ι] {x : ι → ℝ} {s : Finset ι}

/-- Three places that lead the others by `d` make the drop at least `d` and hold the three
greatest coordinates. -/
theorem le_drop_of_leading (hι : 4 ≤ Fintype.card ι) {d : ℝ} (hd : 0 ≤ d) (hs : s.card = 3)
    (h : ∀ p ∈ s, ∀ v ∉ s, x v + d ≤ x p) : d ≤ drop x ∧ ∀ p ∈ s, ranked 2 x ≤ x p := by
  classical
  obtain ⟨p₀, hp₀, hmin⟩ := s.exists_min_image x (Finset.card_pos.1 (by omega))
  have h2 : x p₀ ≤ ranked 2 x := (le_ranked_iff (by omega)).2 ⟨s, hs, hmin⟩
  have h3 : ranked 3 x ≤ x p₀ - d := (ranked_le_iff hι).2 fun t ht => by
    obtain ⟨w, hw, hws⟩ := Finset.not_subset.1 fun hts : t ⊆ s => by
      have := Finset.card_le_card hts
      omega
    exact ⟨w, hw, by linarith [h p₀ hp₀ w hws]⟩
  refine ⟨by rw [drop]; linarith, fun p hp => (ranked_le_iff (by omega)).2 fun t ht => ?_⟩
  by_cases hts : t ⊆ s
  · exact ⟨p, (Finset.eq_of_subset_of_card_le hts (by omega)).symm ▸ hp, le_rfl⟩
  · obtain ⟨w, hw, hws⟩ := Finset.not_subset.1 hts
    exact ⟨w, hw, by linarith [h p hp w hws]⟩

omit [Fintype ι] in
/-- Two sets of three places that lead the others are the same. -/
theorem eq_of_leading {s' : Finset ι} (hs : s.card = 3) (hs' : s'.card = 3)
    (h : ∀ p ∈ s, ∀ v ∉ s, x v < x p) (h' : ∀ p ∈ s', ∀ v ∉ s', x v < x p) : s = s' := by
  classical
  refine Finset.eq_of_subset_of_card_le (fun p hp => by_contra fun hp' => ?_) (by omega)
  obtain ⟨w, hw, hws⟩ := Finset.not_subset.1 fun hsub : s' ⊆ s =>
    hp' ((Finset.eq_of_subset_of_card_le hsub (by omega)) ▸ hp)
  exact (h p hp w hws).asymm (h' w hw p hp')

end Leading

variable {M : Type} [TopologicalSpace M] {T : TriangulationB M}
  {hK : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex} {oT : T.Orientation 4}

/-- A face is the set of vertices of a simplex of the combinatorial manifold. -/
theorem exists_simplex_vertices {n : ℕ} {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
    (hc : s.card = n + 1) : ∃ Δ : (combinatorialFourManifold T hK oT).Simplex n, Δ.vertices = s :=
  ⟨(simplexEquiv T n).symm ⟨s, hs, hc⟩,
    congrArg Subtype.val ((simplexEquiv T n).apply_symm_apply ⟨s, hs, hc⟩)⟩

/-- Where the drop is positive the three greatest coordinates are those of a triangle. -/
theorem exists_leading_triangle (hι : 4 ≤ Fintype.card (Fin T.numVertices)) {y : M}
    (hd : 0 < drop (coord T y)) : ∃ Δ : (combinatorialFourManifold T hK oT).Simplex 2,
      ∀ i, ∀ v, v ∉ range Δ.1 → coord T y v < coord T y (Δ.1 i) := by
  classical
  obtain ⟨p, hp, hanti, htop, hr⟩ := exists_ranking (coord T y) hι
  have h3 : coord T y (p 3) < coord T y (p 2) := by
    have e2 : ranked 2 (coord T y) = coord T y (p 2) := hr 2
    have e3 : ranked 3 (coord T y) = coord T y (p 3) := hr 3
    rw [drop, e2, e3] at hd
    linarith
  obtain ⟨g, hg, hyg⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm y).2
  set s : Finset (Fin T.numVertices) := Finset.univ.image fun i : Fin 3 => p i.castSucc
  have hsp : ∀ v ∈ s, coord T y (p 2) ≤ coord T y v := fun v hv => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact hanti (show i.castSucc ≤ 2 by fin_cases i <;> decide)
  have hsub : s ⊆ g := fun v hv => by_contra fun hvg => by
    have h0 : coord T y v = 0 := hyg.2 v hvg
    linarith [hsp v hv, (coord_mem_stdSimplex T y).1 (p 3)]
  have hcard : s.card = 3 := by
    rw [Finset.card_image_of_injective _ fun a b h => Fin.castSucc_injective 3 (hp h),
      Finset.card_univ,
      Fintype.card_fin]
  obtain ⟨Δ, hΔ⟩ := exists_simplex_vertices (hK := hK) (oT := oT) (n := 2)
    ((T.complex.isRelLowerSet_faces hg).2 hsub (Finset.card_pos.1 (by omega))) hcard
  refine ⟨Δ, fun i v hv => lt_of_le_of_lt ?_ (lt_of_lt_of_le h3 (hsp _ ?_))⟩
  · by_cases hvp : v ∈ range p
    · obtain ⟨k, rfl⟩ := hvp
      have hk : k = 3 := by
        by_contra hk
        have hmem : p k ∈ Δ.vertices := hΔ ▸ Finset.mem_image.2
          ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩
        obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hmem
        exact hv ⟨l, hl⟩
      rw [hk]
    · exact htop v hvp 3
  · exact hΔ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {W : Finset (Fin T.numVertices) → M → E4 →L[ℝ] (Fin T.numVertices → ℝ)}

/-- A point of a cap is on the zero set, on the orbit of its point on the side of the box. -/
theorem IsCapMap.crossPoint_eq {p : Fin 3 → Fin T.numVertices} {q : M}
    {ψ : (ℂ × ℂ) ≃L[ℝ] E4} {a b l c κ : ℝ} {F : Circle × ℂ → ℂ} {R : Circle × ℂ → ℝ}
    (hcap : IsCapMap T W p q ψ a b l c κ F R) {φ : ℝ → M → M} {X : M → E4} {h : M → ℝ}
    (hφ : IsFlowOf φ X) (hh : IsFlowCut X h) (hbox : IsFlowBox φ (triangleBox q ψ a b))
    (hZ : {y | defect l c (coord T y) = 0} ⊆ IsFlowCut.crossed φ h) {z : Circle × ℂ}
    (hz : ‖z.2‖ ≤ 1) :
    defect l c (coord T (capPoint (triangleBox q ψ a b) F R z)) = 0 ∧
      ((R z • (z.1 : ℂ), (R z)⁻¹ • F z) : ℂ × ℂ) ∈ boxDomain ∧
      triangleBox q ψ a b ((z.1 : ℂ), F z) ∈ IsFlowCut.crossed φ h ∧
      crossPoint φ h (capPoint (triangleBox q ψ a b) F R z) =
        crossPoint φ h (triangleBox q ψ a b ((z.1 : ℂ), F z)) := by
  obtain ⟨hF, hR, hFR⟩ := hcap.inside z hz
  obtain ⟨hc, hl, -⟩ := hcap.mem_cap z hz
  have h0 : defect l c (coord T (capPoint (triangleBox q ψ a b) F R z)) = 0 := by
    rw [defect, hc, sub_self, max_eq_right (sub_nonpos.2 hl)]
  have hdom : ((R z • (z.1 : ℂ), (R z)⁻¹ • F z) : ℂ × ℂ) ∈ boxDomain := by
    refine ⟨?_, ?_⟩
    · simp [norm_smul, Circle.norm_coe, abs_of_pos hR.1, hR.2, -Complex.real_smul]
    · show ‖(R z)⁻¹ • F z‖ < 2
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.1.le, inv_mul_lt_iff₀ hR.1]
      linarith
  have he : boxFlow (Real.log (R z)) ((R z • (z.1 : ℂ), (R z)⁻¹ • F z) : ℂ × ℂ) =
      ((z.1 : ℂ), F z) := by
    rw [boxFlow_apply, Real.exp_neg, Real.exp_log hR.1, smul_smul, smul_smul,
      inv_mul_cancel₀ hR.1.ne', mul_inv_cancel₀ hR.1.ne', one_smul, one_smul]
  have hdom' : ((z.1 : ℂ), F z) ∈ (boxDomain : Set (ℂ × ℂ)) :=
    ⟨by simp [Circle.norm_coe], hF.trans one_lt_two⟩
  refine ⟨h0, hdom, (crossPoint_eq_iff hh hφ (hZ h0)).2 ⟨Real.log (R z), ?_⟩⟩
  rw [capPoint, hbox.flow_eq _ hdom _ (he ▸ hdom'), he]

variable [T2Space M] [CompactSpace M]

omit [T2Space M] [CompactSpace M] in
/-- **Body and tori.** Where the flow carries the zero set of the defect onto the level, the part
of the level set beside no triangle and the caps at the triangles make a copy of the level a
level model, if the tori of the caps are positive near their cores. -/
theorem exists_levelModel_of_caps (hT : T.IsOfClass (𝓡 4) 1) (hW : IsVelocity T W)
    {o : Manifold.Orientation (𝓡 4) M}
    (hoT : Manifold.IsFundamentalCycle o oT.singularChain) {l c κ : ℝ} (hl : 0 < l)
    (hlc : l < 3 * c) (hc1 : 3 * c < 1) {φ : ℝ → M → M} {X : M → E4} {h : M → ℝ}
    (hφ : IsFlowOf φ X) (hh : IsFlowCut X h)
    (hZ : {y | defect l c (coord T y) = 0} ⊆ IsFlowCut.crossed φ h)
    (hZc : ContinuousOn (crossPoint φ h) {y | defect l c (coord T y) = 0})
    (hZi : InjOn (crossPoint φ h) {y | defect l c (coord T y) = 0})
    (hZs : crossPoint φ h '' {y | defect l c (coord T y) = 0} = {y | h y = 0})
    (q : (combinatorialFourManifold T hK oT).Simplex 2 → M)
    (ψ : (combinatorialFourManifold T hK oT).Simplex 2 → (ℂ × ℂ) ≃L[ℝ] E4)
    (a b : (combinatorialFourManifold T hK oT).Simplex 2 → ℝ)
    (hχ : ∀ Δ, IsTriangleChart T W Δ.1 (q Δ) (ψ Δ))
    (hneg : ∀ Δ, IsPositiveFrame (-o.toFun (q Δ))
      (fun i => ψ Δ (planeAxes (Fin.cast finrank_euclideanSpace_fin i))))
    (hbox : ∀ Δ, IsFlowBox φ (triangleBox (q Δ) (ψ Δ) (a Δ) (b Δ)))
    (F : (combinatorialFourManifold T hK oT).Simplex 2 → Circle × ℂ → ℂ)
    (R : (combinatorialFourManifold T hK oT).Simplex 2 → Circle × ℂ → ℝ)
    (hcap : ∀ Δ, IsCapMap T W Δ.1 (q Δ) (ψ Δ) (a Δ) (b Δ) l c κ (F Δ) (R Δ))
    {Y : ClosedOrientedManifold 3} {j : Y.carrier → M} (hjc : IsEmbedding j)
    (hjr : range j = {y | h y = 0})
    (hcore : ∀ Δ, ∀ τ : Circle × ℂ → Y.carrier,
      (∀ θ : Circle, ∀ w, ‖w‖ ≤ 1 → j (τ (θ, w)) =
        crossPoint φ h (triangleBox (q Δ) (ψ Δ) (a Δ) (b Δ) ((θ : ℂ), F Δ (θ, w)))) →
      ∃ r : ℝ, 0 < r ∧ ∀ z : ℝ × ℂ, ‖z.2‖ < r →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (τ ∘ Canon.Link.tubeCover) z ∧
          IsPositiveFrame (Y.orientation.orient (τ (Canon.Link.tubeCover z))) fun i =>
            differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ ∘ Canon.Link.tubeCover) z
              (![(1, 0), (0, 1), (0, Complex.I)] (Fin.cast finrank_euclideanSpace_fin i))) :
    ∃ β torus, IsLevelModel (combinatorialFourManifold T hK oT) Y β torus ∧
      ∀ Δ (θ : Circle) w, ‖w‖ ≤ 1 → j (torus Δ (θ, w)) =
        crossPoint φ h (triangleBox (q Δ) (ψ Δ) (a Δ) (b Δ) ((θ : ℂ), F Δ (θ, w))) := by
  classical
  set Z := {y | defect l c (coord T y) = 0}
  have hc : 0 < c := by linarith
  set P := fun Δ => capPoint (triangleBox (q Δ) (ψ Δ) (a Δ) (b Δ)) (F Δ) (R Δ)
  have hP : ∀ Δ z, ‖z.2‖ ≤ 1 → P Δ z ∈ Z ∧
      ((R Δ z • (z.1 : ℂ), (R Δ z)⁻¹ • F Δ z) : ℂ × ℂ) ∈ boxDomain ∧
      triangleBox (q Δ) (ψ Δ) (a Δ) (b Δ) ((z.1 : ℂ), F Δ z) ∈ IsFlowCut.crossed φ h ∧
      crossPoint φ h (P Δ z) =
        crossPoint φ h (triangleBox (q Δ) (ψ Δ) (a Δ) (b Δ) ((z.1 : ℂ), F Δ z)) :=
    fun Δ z hz => (hcap Δ).crossPoint_eq hφ hh (hbox Δ) hZ hz
  have hne : M → Nonempty Y.carrier := fun x => by
    obtain ⟨g, hg, -⟩ := exists_isTop_coord hT x
    obtain ⟨s, hsg, hs3⟩ := Finset.exists_subset_card_eq (s := g) (n := 3) (by rw [hg.2]; omega)
    obtain ⟨Δ, -⟩ := exists_simplex_vertices (hK := hK) (oT := oT) (n := 2)
      ((T.complex.isRelLowerSet_faces hg.1).2 hsg (Finset.card_pos.1 (by omega))) hs3
    have hmem : crossPoint φ h (P Δ (1, 0)) ∈ range j := by
      rw [hjr, ← hZs]
      exact mem_image_of_mem _ (hP Δ (1, 0) (by simp)).1
    exact ⟨hmem.choose⟩
  let lift : M → Y.carrier := fun x => @Function.invFun _ _ (hne x) j (crossPoint φ h x)
  have hlift : ∀ x ∈ Z, j (lift x) = crossPoint φ h x := fun x hx =>
    @Function.invFun_eq _ _ (hne x) j _
      (mem_range.1 (hjr ▸ hZs ▸ mem_image_of_mem _ hx))
  have hlinj : InjOn lift Z := fun x hx y hy e =>
    hZi hx hy ((hlift x hx).symm.trans ((congrArg j e).trans (hlift y hy)))
  have hlc' : ContinuousOn lift Z := hjc.continuousOn_iff.2 (hZc.congr hlift)
  -- the body
  let G : levelSet (combinatorialFourManifold T hK oT).toAbstractSimplicialComplex level → M :=
    fun y => if hy : gapMap l c y.1 ∈ T.complex.stdRealization then T.toHomeomorph ⟨_, hy⟩
      else T.toHomeomorph ⟨y.1, y.2.1⟩
  have hbody : ∀ y ∈ levelBody (combinatorialFourManifold T hK oT),
      ∃ hy : gapMap l c y.1 ∈ T.complex.stdRealization, G y = T.toHomeomorph ⟨_, hy⟩ ∧
        coord T (G y) = gapMap l c y.1 ∧ y.1 ∈ stdSimplex ℝ (Fin T.numVertices) ∧
        4 ≤ Fintype.card (Fin T.numVertices) := by
    intro y hy
    obtain ⟨g, hg, hyg⟩ := mem_iUnion₂.1 y.2.1
    have hι := (card_carrier_le hT (T.toHomeomorph ⟨y.1, y.2.1⟩)).1
    obtain ⟨h1, -⟩ := gapMap_spec hι hl hlc hc1 hyg.1 y.2.2 hy
    have hmem : gapMap l c y.1 ∈ T.complex.stdRealization := mem_iUnion₂.2 ⟨g, hg, h1,
      fun v hv => (gapMap_eq_zero_iff hι hl hlc hc1 hyg.1 y.2.2 hy v).2 (hyg.2 v hv)⟩
    refine ⟨hmem, dif_pos hmem, ?_, hyg.1, hι⟩
    rw [show G y = T.toHomeomorph ⟨_, hmem⟩ from dif_pos hmem]
    simp [coord]
  have hGZ : ∀ y ∈ levelBody (combinatorialFourManifold T hK oT), G y ∈ Z ∧
      height (coord T (G y)) = l ∧ topMean (coord T (G y)) ≤ c := by
    intro y hy
    obtain ⟨-, -, e, hs, hι⟩ := hbody y hy
    obtain ⟨-, h2, -, h4⟩ := gapMap_spec hι hl hlc hc1 hs y.2.2 hy
    rw [← e] at h2 h4
    exact ⟨show max _ _ = 0 by rw [h2, sub_self, max_eq_left (sub_nonpos.2 h4)], h2, h4⟩
  have hGc : ContinuousOn G (levelBody (combinatorialFourManifold T hK oT)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun y : levelBody (combinatorialFourManifold T hK oT) =>
        T.toHomeomorph ⟨_, (hbody y.1 y.2).1⟩ :=
      T.toHomeomorph.continuous.comp (Continuous.subtype_mk
        (((continuousOn_gapMap (l := l) (c := c)).comp continuous_subtype_val.continuousOn
          fun y hy => hy).domRestrict) _)
    exact this.congr fun y => (hbody y.1 y.2).2.1.symm
  have hGi : InjOn G (levelBody (combinatorialFourManifold T hK oT)) := by
    intro y hy y' hy' e
    obtain ⟨-, -, e1, hs, hι⟩ := hbody y hy
    obtain ⟨-, -, e2, hs', -⟩ := hbody y' hy'
    exact Subtype.ext ((bijOn_gapMap hι hl hlc hc1).injOn ⟨hs, y.2.2, hy⟩ ⟨hs', y'.2.2, hy'⟩
      (e1.symm.trans ((congrArg (coord T) e).trans e2)))
  have hPi : ∀ Δ Δ' z z', ‖z.2‖ ≤ 1 → ‖z'.2‖ ≤ 1 → P Δ z = P Δ' z' → Δ = Δ' ∧ z = z' := by
    intro Δ Δ' z z' hz hz' e
    have h1 := ((hcap Δ).mem_cap z hz).2.2
    have h2 := ((hcap Δ').mem_cap z' hz').2.2
    have hΔ : Δ = Δ' := by
      refine Canon.OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (eq_of_leading
        (x := coord T (P Δ z)) Δ.card_vertices Δ'.card_vertices (fun u hu v hv => ?_)
        fun u hu v hv => ?_)
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
        exact h1 i v fun ⟨k, hk⟩ => hv (hk ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
        rw [e]
        exact h2 i v fun ⟨k, hk⟩ => hv (hk ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
    subst hΔ
    have e' := (hbox Δ).injOn (hP Δ z hz).2.1 (hP Δ z' hz').2.1 e
    obtain ⟨hR, hR'⟩ := ((hcap Δ).inside z hz).2.1.1, ((hcap Δ).inside z' hz').2.1.1
    have hn := congrArg (fun u : ℂ × ℂ => ‖u.1‖) e'
    simp only [norm_smul, Real.norm_of_nonneg hR.le, Real.norm_of_nonneg hR'.le,
      Circle.norm_coe, mul_one] at hn
    simp only [Prod.mk.injEq, hn] at e'
    have hθ : z.1 = z'.1 := Subtype.ext (smul_right_injective ℂ hR'.ne' e'.1)
    have hFF : F Δ (z.1, z.2) = F Δ (z.1, z'.2) := by
      have := smul_right_injective ℂ (inv_ne_zero hR'.ne') e'.2
      rw [Prod.mk.eta, hθ]
      exact this
    exact ⟨rfl, Prod.ext hθ ((hcap Δ).injOn z.1 (by simpa using hz) (by simpa using hz') hFF)⟩
  have hG_eq : ∀ y ∈ levelBody (combinatorialFourManifold T hK oT), ∀ Δ z, ‖z.2‖ ≤ 1 →
      (lift (G y) = lift (P Δ z) ↔ G y = P Δ z) := fun y hy Δ z hz =>
    ⟨hlinj (hGZ y hy).1 (hP Δ z hz).1, congrArg lift⟩
  have hrim : ∀ Δ, ∀ y ∈ levelBody (combinatorialFourManifold T hK oT),
      y ∈ levelRim (combinatorialFourManifold T hK oT) Δ ↔
        topMean (coord T (G y)) = c ∧
          ∀ i, ∀ v, v ∉ range Δ.1 → coord T (G y) v < coord T (G y) (Δ.1 i) := by
    intro Δ y hy
    obtain ⟨-, -, e, hs, hι⟩ := hbody y hy
    have hiff := rim_gapMap_iff hι hl hlc hc1 hs y.2.2 hy Δ.card_vertices
    have hr : ∀ v, v ∉ Δ.vertices ↔ v ∉ range Δ.1 := fun v => by
      simp [Canon.OrderedSimplicialComplex.Simplex.vertices, eq_comm]
    rw [e]
    constructor
    · rintro ⟨-, -, hlead⟩
      obtain ⟨hge, -⟩ := le_drop_of_leading hι Canon.CraneYetter.corner_pos.le Δ.card_vertices
        hlead
      obtain ⟨h1, h2⟩ := hiff.1 ⟨le_antisymm hy hge, hlead⟩
      exact ⟨h1, fun i v hv => h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) v
        ((hr v).2 hv)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨hy, y.2, (hiff.2 ⟨h1, fun u hu v hv => ?_⟩).2⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      exact h2 i v ((hr v).1 hv)
  refine ⟨fun y => lift (G y), fun Δ z => lift (P Δ z), ?_, fun Δ θ w hw => ?_⟩
  swap
  · exact (hlift _ (hP Δ (θ, w) hw).1).trans (hP Δ (θ, w) hw).2.2.2
  refine
    { continuousOn_body := hlc'.comp hGc fun y hy => (hGZ y hy).1
      injOn_body := fun y hy y' hy' e => hGi hy hy' (hlinj (hGZ y hy).1 (hGZ y' hy').1 e)
      continuousOn_torus := fun Δ => ?_
      torus_inj := fun Δ Δ' z hz z' hz' e =>
        hPi Δ Δ' z z' hz hz' (hlinj (hP Δ z hz).1 (hP Δ' z' hz').1 e)
      cover := fun z => ?_
      body_ne := fun y hy Δ z hz e => ?_
      rim_iff := fun Δ y hy => ?_
      angle := fun Δ y hy z hz e => ?_
      core := fun Δ => hcore Δ _ fun θ w hw =>
        (hlift _ (hP Δ (θ, w) hw).1).trans (hP Δ (θ, w) hw).2.2.2
      sector := fun Δ => ?_ }
  · refine hjc.continuousOn_iff.2 (ContinuousOn.congr ?_ fun z hz =>
      (hlift _ (hP Δ z hz).1).trans (hP Δ z hz).2.2.2)
    refine ContinuousOn.comp (g := crossPoint φ h)
      (f := fun z : Circle × ℂ => triangleBox (q Δ) (ψ Δ) (a Δ) (b Δ) ((z.1 : ℂ), F Δ z))
      (t := IsFlowCut.crossed φ h)
      (fun x hx => (Cerf.contMDiffAt_crossPoint hh hφ hx).continuousAt.continuousWithinAt) ?_ ?_
    · exact (fun x hx => ((hbox Δ).isLocalDiffeomorphAt _
          ⟨by simp [Circle.norm_coe],
            (((hcap Δ).inside x hx).1).trans one_lt_two⟩).contMDiffAt.continuousAt
        |>.comp_continuousWithinAt (f := fun z : Circle × ℂ => ((z.1 : ℂ), F Δ z))
          (((continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
            (hcap Δ).continuousOn) x hx) : ContinuousOn _ _)
    · exact fun z hz => (hP Δ z hz).2.2.1
  · obtain ⟨x, hx, hxz⟩ : ∃ x ∈ Z, crossPoint φ h x = j z := by
      have : j z ∈ crossPoint φ h '' Z := hZs ▸ hjr ▸ mem_range_self z
      exact this
    have hz' : lift x = z := hjc.injective ((hlift x hx).trans hxz)
    have hι := (card_carrier_le hT x).1
    have hcases : (height (coord T x) = l ∧ topMean (coord T x) ≤ c) ∨
        (topMean (coord T x) = c ∧ height (coord T x) < l) := by
      have hm : max (height (coord T x) - l) (topMean (coord T x) - c) = 0 := hx
      rcases max_choice (height (coord T x) - l) (topMean (coord T x) - c) with e | e <;>
        rw [e] at hm
      · exact .inl ⟨by linarith, by
          linarith [le_max_right (height (coord T x) - l) (topMean (coord T x) - c)]⟩
      · rcases lt_or_eq_of_le (show height (coord T x) ≤ l by
          linarith [le_max_left (height (coord T x) - l) (topMean (coord T x) - c)]) with h' | h'
        exacts [.inr ⟨by linarith, h'⟩, .inl ⟨h', by linarith⟩]
    rcases hcases with hbd | ⟨hcx, hlx⟩
    · obtain ⟨u, hu, hux⟩ := (bijOn_gapMap hι hl hlc hc1).surjOn
        ⟨coord_mem_stdSimplex T x, hbd⟩
      obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
      have hur : u ∈ T.complex.stdRealization := mem_iUnion₂.2 ⟨g, hg, hu.1, fun v hv =>
        (gapMap_eq_zero_iff hι hl hlc hc1 hu.1 hu.2.1 hu.2.2 v).1
          ((congrFun hux v).trans (hxg.2 v hv))⟩
      refine .inl ⟨⟨u, hur, hu.2.1⟩, hu.2.2, ?_⟩
      rw [← hz']
      refine congrArg lift (injective_coord T ?_)
      rw [(hbody ⟨u, hur, hu.2.1⟩ hu.2.2).2.2.1]
      exact hux
    · obtain ⟨Δ, hΔ⟩ := exists_leading_triangle (hK := hK) (oT := oT) hι (y := x) (by
        rw [topMean] at hcx
        linarith)
      obtain ⟨w, hw, hwx⟩ := (hcap Δ).exists_eq x hcx hlx.le hΔ
      refine .inr ⟨Δ, w, lt_of_le_of_ne hw fun h1 => ?_, by rw [← hz', ← hwx]⟩
      rw [← hwx] at hlx
      exact hlx.ne ((hcap Δ).boundary w h1).1
  · have := (hG_eq y hy Δ z hz.le).1 e
    exact ((hcap Δ).height_lt z hz).ne (by rw [← (hGZ y hy).2.1, this])
  · refine (hrim Δ y hy).trans ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨z, hz, e⟩ => ?_⟩
    · obtain ⟨w, hw, hwy⟩ := (hcap Δ).exists_eq _ h1 (hGZ y hy).2.1.le h2
      exact ⟨w, le_antisymm hw (not_lt.1 fun hlt =>
        ((hcap Δ).height_lt w hlt).ne (hwy.symm ▸ (hGZ y hy).2.1)), congrArg lift hwy.symm⟩
    · rw [(hG_eq y hy Δ z hz.le).1 e]
      exact ⟨((hcap Δ).mem_cap z hz.le).1, ((hcap Δ).mem_cap z hz.le).2.2⟩
  · have e' := (hG_eq y hy Δ z hz.le).1 e
    obtain ⟨-, -, hco, hs, hι⟩ := hbody y hy
    have hlead := ((hrim Δ y hy).2 (e' ▸ ⟨((hcap Δ).mem_cap z hz.le).1,
      ((hcap Δ).mem_cap z hz.le).2.2⟩)).2.2
    obtain ⟨-, htop⟩ := le_drop_of_leading hι Canon.CraneYetter.corner_pos.le Δ.card_vertices
      hlead
    have e2 : coord T (capPoint (triangleBox (q Δ) (ψ Δ) (a Δ) (b Δ)) (F Δ) (R Δ) z) =
        gapMap l c y.1 := (congrArg (coord T) e'.symm).trans hco
    rw [((hcap Δ).boundary z hz).2, e2]
    refine congrArg Subtype.val ?_
    rw [meridian, meridian, triangleVector_gapMap (by
        have := drop_nonneg hι y.1
        rw [drop] at this
        linarith) fun i => htop _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      Complex.real_smul, Complex.arg_real_mul _ (div_pos hl level_pos)]
  · obtain ⟨g, hg, hqg⟩ := exists_isTop_coord hT (q Δ)
    obtain ⟨ξ, hξ⟩ := exists_simplex_vertices (hK := hK) (oT := oT) (n := 4) hg.1 hg.2
    subst hξ
    have hsub : Δ.vertices ⊆ ξ.vertices := fun v hv => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      by_contra hn
      have := (hχ Δ).coord_apply i
      rw [hqg.2 _ hn] at this
      norm_num at this
    obtain ⟨k, hk⟩ := exists_arcSimplex_eq hsub
    subst hk
    obtain ⟨-, hva, hvb, hdet⟩ := (hχ (arcSimplex ξ k)).arc_det_pos hT hW hoT hK
      (hneg (arcSimplex ξ k)) ξ k rfl
    obtain ⟨t, t₀, t₁, h0, h1, h2, hall, harc, hz0, hz1⟩ := (hcap (arcSimplex ξ k)).sector
      ξ.vertices _ _ hg hqg (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hva hvb hdet
    have hpart : ∀ y ∈ levelBody (combinatorialFourManifold T hK oT), ∀ z : Circle × ℂ,
        ‖z.2‖ = 1 → lift (G y) = lift (P (arcSimplex ξ k) z) → ∀ f : Finset (Fin T.numVertices),
          (∀ v ∉ f, coord T (P (arcSimplex ξ k) z) v = 0) →
            y ∈ levelPart (combinatorialFourManifold T hK oT) f := by
      intro y hy z hz e f hf
      obtain ⟨-, -, hco, hs, hι⟩ := hbody y hy
      refine ⟨y.2, hy, fun v hv => (gapMap_eq_zero_iff hι hl hlc hc1 hs y.2.2 hy v).1 ?_⟩
      rw [← hco, (hG_eq y hy _ z hz.le).1 e]
      exact hf v hv
    have hside : ∀ e : Bool, (fingerSide (combinatorialFourManifold T hK oT) ξ
        (arcEnd (isPositive (combinatorialFourManifold T hK oT) ξ) k e).1).1.vertices =
          ξ.vertices.erase (ξ.1 (fingerFace (isPositive (combinatorialFourManifold T hK oT) ξ)
            (arcEnd (isPositive (combinatorialFourManifold T hK oT) ξ) k e).1)) := fun e => by
      rw [fingerSide_eq]
      exact Canon.OrderedSimplicialComplex.Simplex.vertices_face ξ _
    refine ⟨ξ, k, t, rfl, fun y hy w hw e => hpart y hy _ hw e _ (hall w hw).2, 1, t₀, t₁,
      norm_one, h0, h1, h2, fun y hy s hs e => hpart y hy _ norm_one e _ (harc s hs).2,
      fun y hy e => hpart y hy _ norm_one e _ fun v hv => ?_,
      fun y hy e => hpart y hy _ norm_one e _ fun v hv => ?_⟩
    · rw [hside, Finset.mem_erase] at hv
      by_cases hvξ : v ∈ ξ.vertices
      · rw [show v = _ from not_ne_iff.1 fun hne => hv ⟨hne, hvξ⟩]
        exact hz0
      · exact (harc t₀ (left_mem_Icc.2 (h0.trans h1).le)).2 v hvξ
    · rw [hside, Finset.mem_erase] at hv
      by_cases hvξ : v ∈ ξ.vertices
      · rw [show v = _ from not_ne_iff.1 fun hne => hv ⟨hne, hvξ⟩]
        exact hz1
      · exact (harc t₁ (right_mem_Icc.2 (h0.trans h1).le)).2 v hvξ

omit [T2Space M] [CompactSpace M] in
/-- The axes of a box at its middle are those of its coordinates, multiplied by the scales. -/
theorem differential_triangleBox_zero (q : M) (ψ : (ℂ × ℂ) ≃L[ℝ] E4) (a b : ℝ) (v : ℂ × ℂ) :
    differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (triangleBox q ψ a b) 0 v = ψ (a • v.1, b • v.2) := by
  set L : ℂ × ℂ →L[ℝ] E4 := (ψ : ℂ × ℂ →L[ℝ] E4).comp
    ((a • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (b • ContinuousLinearMap.snd ℝ ℂ ℂ))
  set u : ℂ × ℂ → E4 := fun z => extChartAt (𝓡 4) q q + L z
  have hu : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) u 0 L :=
    (L.hasFDerivAt.const_add _).hasMFDerivAt
  have hat := IsManifold.chart_mem_maximalAtlas (I := 𝓡 4) (n := ∞) q
  have hmd : (chartAt E4 q).MDifferentiable (𝓡 4) (𝓡 4) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hat).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hat).mdifferentiableOn (by simp)⟩
  have hu0 : u 0 = chartAt E4 q q := by simp [u]
  have hs : HasMFDerivAt (𝓡 4) (𝓡 4) (chartAt E4 q).symm (u 0)
      (mfderiv (𝓡 4) (𝓡 4) (chartAt E4 q).symm (u 0)) := by
    rw [hu0]
    exact (hmd.mdifferentiableAt_symm
      ((chartAt E4 q).map_source (mem_chart_source E4 q))).hasMFDerivAt
  show mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ((chartAt E4 q).symm ∘ u) 0 v = _
  rw [(hs.comp 0 hu).mfderiv, hu0]
  have h1 := DFunLike.congr_fun (hmd.symm_comp_deriv (mem_chart_source E4 q)) (L v : E4)
  have h2 : mfderiv (𝓡 4) (𝓡 4) (chartAt E4 q) q (L v : E4) = (L v : E4) :=
    mfderiv_extChartAt_self_apply q (L v)
  refine ((congrArg (mfderiv (𝓡 4) (𝓡 4) (chartAt E4 q).symm (chartAt E4 q q)) h2.symm).trans
    h1).trans ?_
  rfl

/-- **The node of a triangulation.** A triangulation of class `C¹` gives a Morse function and a
node whose level is a level model of the triangulation, with the framed cores of the tori as the
bands of the node. -/
theorem exists_levelModel {X : Manifold.OrientedManifold.{0} (𝓡 4)} [CompactSpace X.carrier]
    (T : TriangulationB X.carrier) (hT : T.IsOfClass (𝓡 4) 1)
    (hK : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex) (oT : T.Orientation 4)
    (hoT : Manifold.IsFundamentalCycle X.orientation oT.singularChain) :
    ∃ (f : X.carrier → ℝ) (N : Cerf.Node X.carrier) (Y : ClosedOrientedManifold 3)
      (j : Y.carrier → X.carrier)
      (β : levelSet (combinatorialFourManifold T hK oT).toAbstractSimplicialComplex level →
        Y.carrier)
      (torus : (combinatorialFourManifold T hK oT).Simplex 2 → Circle × ℂ → Y.carrier)
      (e : (combinatorialFourManifold T hK oT).Simplex 2 ≃ Fin N.count),
      IsMorseFunction (𝓡 4) f ∧ Cerf.IsNodeOf f N ∧ N.IsRegular ∧
        IsLevelCopy N X.orientation Y j ∧
        IsLevelModel (combinatorialFourManifold T hK oT) Y β torus ∧
        ∀ i t, tangentMap (𝓡 3) (𝓡 4) j
          (torusBand (combinatorialFourManifold T hK oT) torus (e.symm i) t) = nodeBand N i t := by
  classical
  obtain ⟨W, hW⟩ := exists_isVelocity hT
  let q : (combinatorialFourManifold T hK oT).Simplex 2 → X.carrier := fun Δ =>
    T.toHomeomorph ⟨fun v => if v ∈ Δ.vertices then 1 / 3 else 0,
      mem_iUnion₂.2 ⟨Δ.vertices, Δ.2.2,
        ⟨fun v => by dsimp only; split_ifs <;> norm_num, by
          simp [Finset.sum_ite_mem, Δ.card_vertices]⟩,
        fun v hv => if_neg hv⟩⟩
  have hq : ∀ Δ v, coord T (q Δ) v = if v ∈ Δ.vertices then 1 / 3 else 0 := fun Δ v => by
    simp [q, coord]
  have hqi : Injective q := fun Δ Δ' e => by
    refine Canon.OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (Finset.ext fun v => ?_)
    have hv := (hq Δ v).symm.trans ((congrFun (congrArg (coord T) e) v).trans (hq Δ' v))
    by_cases h1 : v ∈ Δ.vertices <;> by_cases h2 : v ∈ Δ'.vertices <;> simp [h1, h2] at hv ⊢
  choose ψ hχ hneg using fun Δ : (combinatorialFourManifold T hK oT).Simplex 2 =>
    exists_triangleChart hT hW X.orientation Δ.injective (q := q Δ)
      (fun i => (hq Δ _).trans (if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      (fun v hv => by
        rw [hq, if_neg fun h => ?_]
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
        exact hv ⟨i, hi⟩)
  have hall : ∀ y, coord T y = carrierCentre (coord T y) → (carrier (coord T y)).card = 3 →
      ∃ Δ, q Δ = y := fun y hy h3 => by
    obtain ⟨g, hg, hyg⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm y).2
    obtain ⟨Δ, hΔ⟩ := exists_simplex_vertices (hK := hK) (oT := oT) (n := 2)
      ((T.complex.isRelLowerSet_faces hg).2 (fun v hv => by_contra fun hn => by
        have h0 : coord T y v = 0 := hyg.2 v hn
        simp [carrier, h0] at hv) (Finset.card_pos.1 (by rw [h3]; omega))) h3
    refine ⟨Δ, injective_coord T (funext fun v => ?_)⟩
    rw [hq, hy, carrierCentre, hΔ, show Finset.univ.filter (fun i => 0 < coord T y i) =
      carrier (coord T y) from rfl, h3]
    simp [carrier]
  choose α hα β hβ K₀ hK₀ hcapK using fun Δ => exists_capMap hT hW (hχ Δ)
  obtain ⟨ε, hε, hfield⟩ := exists_field hT hW (fun Δ => Δ.1) q ψ hχ hqi hall α β hα hβ
  obtain ⟨K, hKf, hKc, hK0⟩ := (hfield.and ((eventually_all.2 fun Δ =>
    eventually_ge_atTop (K₀ Δ)).and (eventually_gt_atTop (0 : ℝ)))).exists
  choose s₀ hs₀ hcaps using fun Δ => hcapK Δ K (hKc Δ)
  obtain ⟨s, hsf, hss, hs, hs3, hsK⟩ := (hKf.and ((eventually_all.2 fun Δ =>
    eventually_of_mem (Ioc_mem_nhdsGT (hs₀ Δ)) fun x hx => hx).and
    ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (((eventually_lt_nhds (show (0 : ℝ) < 1 / 6 by norm_num)).filter_mono
          nhdsWithin_le_nhds).and
        ((((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero K)).eventually
          (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).filter_mono
            nhdsWithin_le_nhds))))).exists
  replace hs : 0 < s := hs
  replace hsK : K * s < 1 / 2 := hsK
  have hl : 0 < K * s := mul_pos hK0 hs
  have hlc : K * s < 3 * (1 / 3 - s) := by linarith
  choose κ₀ hκ₀ hcapκ using fun Δ => hcaps Δ s (hss Δ)
  obtain ⟨V, hV, hVbox⟩ := hsf fun Δ θ => by
    obtain ⟨F, R, hFR⟩ := hcapκ Δ (κ₀ Δ) ⟨hκ₀ Δ, le_rfl⟩
    exact hFR.low θ
  obtain ⟨f, h, φ, hfM, hfV, hφ, hcut, hneg1, hno, hZ, hZc, hZi, hZs⟩ :=
    hV.exists_morse_cut hT hW hε.le hl (by linarith) (by linarith) (by linarith)
  obtain ⟨hbox, hdis⟩ := hVbox φ hφ
  have hcen : ∀ p, IsLinearZero V p 2 ↔ ∃ Δ : (combinatorialFourManifold T hK oT).Simplex 2,
      triangleBox (q Δ) (ψ Δ) (α Δ * s) (β Δ * K * s) 0 = p := by
    simp only [triangleBox_zero]
    intro p
    constructor
    · intro hp
      obtain ⟨e, he⟩ := hp.exists_chart
      have hp0 := hV.eq_centre p ((he.eq_zero_iff he.mem_source).2 rfl)
      refine hall p hp0 ?_
      have := hp.unique (hV.linear p hp0)
      omega
    · rintro ⟨Δ, rfl⟩
      obtain ⟨h3, hc⟩ := (hχ Δ).carrier_eq
      simpa [h3] using hV.linear (q Δ) hc
  obtain ⟨δ₀, hδ₀, hnode⟩ := exists_boxNode hfV hfM hφ
    (fun p hp => ⟨_, hV.linear p (hV.eq_centre p hp)⟩) hcut hneg1 hno hbox hdis hcen
  obtain ⟨κ, hκ, hκle⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ δ₀ ∧ ∀ Δ, κ ≤ κ₀ Δ := by
    have h1 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ≤ δ₀ ∧ ∀ Δ, κ ≤ κ₀ Δ :=
      (eventually_of_mem (Ioc_mem_nhdsGT hδ₀) fun x hx => hx.2).and
        (eventually_all.2 fun Δ => eventually_of_mem (Ioc_mem_nhdsGT (hκ₀ Δ)) fun x hx => hx.2)
    obtain ⟨κ, hκ0, hκ⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and h1).exists
    exact ⟨κ, hκ0, hκ⟩
  choose F R hFR using fun Δ => hcapκ Δ κ ⟨hκ, hκle.2 Δ⟩
  obtain ⟨N, e, rfl, hNf, hNo, hNr, htube⟩ := hnode κ ⟨hκ, hκle.1⟩
  obtain ⟨Y, j, hj⟩ := exists_isLevelCopy hNr X.orientation
  have hframe : ∀ Δ, ¬IsPositiveFrame
      (X.orientation.toFun (triangleBox (q Δ) (ψ Δ) (α Δ * s) (β Δ * K * s) 0)) fun k =>
      differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (triangleBox (q Δ) (ψ Δ) (α Δ * s) (β Δ * K * s)) 0
        (![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)]
          (Fin.cast finrank_euclideanSpace_fin k)) := by
    intro Δ
    rw [show (fun k => differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4)
        (triangleBox (q Δ) (ψ Δ) (α Δ * s) (β Δ * K * s)) 0
        (![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)]
          (Fin.cast finrank_euclideanSpace_fin k))) = fun k =>
        (![α Δ * s, α Δ * s, β Δ * K * s, β Δ * K * s] (Fin.cast finrank_euclideanSpace_fin k)) •
          ψ Δ (planeAxes (Fin.cast finrank_euclideanSpace_fin k)) from funext fun k => by
      rw [differential_triangleBox_zero, ← map_smul]
      generalize Fin.cast finrank_euclideanSpace_fin k = k'
      fin_cases k' <;> simp [planeAxes, -Complex.real_smul]]
    have hq0 := triangleBox_zero (q Δ) (ψ Δ) (α Δ * s) (β Δ * K * s)
    have hflip : ∀ (r : Orientation ℝ E4 (Fin (Module.finrank ℝ E4)))
        (u : Fin (Module.finrank ℝ E4) → E4) (g : Fin (Module.finrank ℝ E4) → ℝ),
        (∀ k, 0 < g k) → IsPositiveFrame (-r) u → ¬IsPositiveFrame r fun k => g k • u k := by
      intro r u g hg hr
      induction r using Module.Ray.ind with | h w hw =>
      rw [Canon.isPositiveFrame_neg_rayOfNeZero] at hr
      rw [Canon.isPositiveFrame_rayOfNeZero, AlternatingMap.map_smul_univ, smul_eq_mul, not_lt]
      exact mul_nonpos_of_nonneg_of_nonpos (Finset.prod_nonneg fun k _ => (hg k).le) hr.le
    rw [hq0]
    refine hflip _ _ _ (fun k => ?_) (hneg Δ)
    have := hα Δ
    have := hβ Δ
    generalize Fin.cast finrank_euclideanSpace_fin k = k'
    fin_cases k' <;> simp <;> positivity
  have hband := fun Δ (τ : Circle × ℂ → Y.carrier)
      (hτ : ∀ θ : Circle, ∀ w, ‖w‖ ≤ 1 → j (τ (θ, w)) = crossPoint φ N.cut
        (triangleBox (q Δ) (ψ Δ) (α Δ * s) (β Δ * K * s) ((θ : ℂ), F Δ (θ, w)))) =>
    core_of_boxTube hNf hj (hbox Δ) hκ (htube Δ) (hframe Δ) (τ := τ)
      (lt_min (hFR Δ).linear.choose_spec.1 one_pos) fun θ w hw => by
        rw [← (hFR Δ).linear.choose_spec.2 θ w (hw.trans_le (min_le_left _ _))]
        exact hτ θ w (hw.le.trans (min_le_right _ _))
  obtain ⟨βY, torus, hmodel, hformula⟩ := exists_levelModel_of_caps hT hW hoT hl hlc
    (by linarith) hφ hcut hZ hZc hZi hZs q ψ (fun Δ => α Δ * s) (fun Δ => β Δ * K * s) hχ hneg hbox
    F R hFR hj.2.1 hj.2.2.1 fun Δ τ hτ => (hband Δ τ hτ).1
  refine ⟨f, N, Y, j, βY, torus, e, hfM, hNo, hNr, hj, hmodel, fun i t => ?_⟩
  have := (hband (e.symm i) (torus (e.symm i)) (hformula (e.symm i))).2 t
  rwa [e.apply_symm_apply] at this

end HandleCalculus.ChainMail

end
