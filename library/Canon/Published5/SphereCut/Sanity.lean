/-
Tests for cutting decorated cobordisms along spheres.
-/
import Canon.CGP.DecoratedCobordism.Sanity
import Canon.Lemmas.AlgebraicTopology.RelativeForget
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.CGP.Union.Exists
import Canon.Lemmas.CGP.UnitBall.Model.Core
import Canon.Lemmas.Manifold.ComplementCurvesBalls
import Canon.Lemmas.Published5.SphereCrossing
import Canon.Lemmas.Published5.SphereCutArc
import Canon.Lemmas.Published5.SphereCutUnion
import Canon.Models.Published5.SphereCutCylinder
import Canon.Models.Published5.SphereCutUnknot

/-!
# Tests for `Published5.DecoratedCobordism.IsSphereCut`
-/

namespace Published5.SphereCutTest

open AlgebraicTopology BordismB CategoryTheory CGP CGP.DecoratedCobordism.Sanity Metric
  QuantumGroup.UnrolledSl2 RibbonGraphB Set Published5.DecoratedCobordism IsSphereSum
open scoped Manifold ContDiff

variable {r : ℕ} [NeZero r]

section Properties

variable {S S' : DecoratedSurface r} {M M' N N' : DecoratedCobordism S S'} {α : ℂ}

/-- Property. Whether `M` is cut to `M'` depends on their diffeomorphism classes only. -/
theorem isSphereCut_congr (hM : M.IsDiffeomorphic N) (hM' : M'.IsDiffeomorphic N') :
    IsSphereCut α M M' ↔ IsSphereCut α N N' :=
  ⟨fun h => (h.congr_left hM).congr_right hM', fun h =>
    (h.congr_left (CGP.DecoratedCobordism.IsDiffeomorphic.symm hM)).congr_right
      (CGP.DecoratedCobordism.IsDiffeomorphic.symm hM')⟩

/-- Property. `M` contains the sphere `S_α` of the source: a 2-sphere, the image of the unit sphere
under an embedding `s` of a neighbourhood, which the graph of `M` crosses exactly twice, in opposite
points `e` and `-e`, with ribbons of the colour `V_α`.  One of them leaves the unit ball and the
other one enters it, and no coupon meets the sphere. -/
theorem exists_sphere (h : IsSphereCut α M M') : ∃ (s : EuclideanSpace ℝ (Fin 3) →
      M.toBordismB.carrier) (e v : EuclideanSpace ℝ (Fin 3)), ‖e‖ = 1 ∧
    IsLocalDiffeomorphOn (𝓡 3) (𝓡∂ (2 + 1)) ∞ s {0}ᶜ ∧ InjOn s {0}ᶜ ∧
    {z ∈ M.graph.figure.1 | z.1 ∈ s '' sphere 0 1} = move (𝓡∂ (2 + 1)) (𝓡 3) s
      {z ∈ line (some (typicalModule r α)) e v | z.1 = e ∨ z.1 = -e} ∧
    ∀ w ∈ M.graph.figure.2, Disjoint (range w.1) (s '' sphere 0 1) := by
  obtain ⟨i₁, i₂, f, p, v, hg, -, hc₁, hc₂, hfig, -, -⟩ := h
  have hp : 0 < ‖p‖ := norm_pos_iff.2 hc₁.direction_ne_zero
  have hinv : ∀ {x : EuclideanSpace ℝ (Fin 3)}, ‖x‖ = 1 → EuclideanGeometry.inversion 0 1 x = x :=
    fun {x} hx => by simp [EuclideanGeometry.inversion, hx]
  have hne : ∀ {x : EuclideanSpace ℝ (Fin 3)}, ‖x‖ = 1 → x ≠ 0 := fun {x} hx h0 => by
    simp [h0] at hx
  -- the points over the sphere
  have hpre : ∀ y ∉ i₁ '' ball 0 1 ∪ i₂ '' ball 0 1, ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 →
      f y = f (i₁ x) → y = i₁ x ∨ y = i₂ x := by
    intro y hy x hx hyx
    have hy' : y ∈ ({i₁ 0, i₂ 0}ᶜ : Set M'.toBordismB.carrier) := fun h0 =>
      hy (h0.imp (fun h => ⟨0, by simp, h.symm⟩) fun h =>
        ⟨0, by simp, (mem_singleton_iff.1 h).symm⟩)
    rcases (hg.2.2.2.2.2.2 y hy' _ (hg.fst_mem_compl (hne hx))).1 hyx with h | ⟨a, -, h | h⟩
    · exact Or.inl h
    · exact absurd ⟨_, h.2.symm⟩ (disjoint_left.1 hg.2.2.1 ⟨x, rfl⟩)
    · obtain rfl := hg.1.2.1 h.1
      exact Or.inr (hinv hx ▸ h.2)
  -- the points of the arc on the unit sphere
  have hline : {z ∈ line (some (typicalModule r α)) (‖p‖⁻¹ • p) v |
      z.1 = ‖p‖⁻¹ • p ∨ z.1 = -(‖p‖⁻¹ • p)} =
        {z ∈ line (some (typicalModule r α)) p v | ‖z.1‖ = 1} := by
    rw [line_smul _ (inv_pos.2 hp)]
    refine Set.ext fun z => and_congr_right ?_
    rintro ⟨Y, -, t, a, -, b, -, c, rfl⟩
    have h1 : ‖t • p‖ = |t| * ‖p‖ := norm_smul t p
    show t • p = ‖p‖⁻¹ • p ∨ t • p = -(‖p‖⁻¹ • p) ↔ ‖t • p‖ = 1
    rw [h1, ← neg_smul, smul_left_inj hc₁.direction_ne_zero, smul_left_inj hc₁.direction_ne_zero,
      ← abs_eq (inv_pos.2 hp).le, ← mul_eq_one_iff_eq_inv₀ hp.ne']
  refine ⟨f ∘ i₁, ‖p‖⁻¹ • p, v, norm_smul_inv_norm hc₁.direction_ne_zero, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact (hg.1.1 x).comp _ _ (hg.2.2.2.1 ⟨_, hg.fst_mem_compl hx⟩)
  · intro x hx y hy hxy
    rcases (hg.2.2.2.2.2.2 _ (hg.fst_mem_compl hx) _ (hg.fst_mem_compl hy)).1 hxy with
      h | ⟨a, -, h | h⟩
    · exact hg.1.2.1 h
    · exact absurd ⟨_, h.2.symm⟩ (disjoint_left.1 hg.2.2.1 ⟨y, rfl⟩)
    · exact absurd ⟨_, h.2.symm⟩ (disjoint_left.1 hg.2.2.1 ⟨x, rfl⟩)
  · have hfd : ∀ y ∈ ({i₁ 0, i₂ 0}ᶜ : Set M'.toBordismB.carrier),
        MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f y := fun y hy =>
      (hg.2.2.2.1 ⟨y, hy⟩).mdifferentiableAt (by simp)
    rw [hline]
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨hz, x, hx, hxz⟩
      have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
      rw [← hfig.1] at hz
      obtain ⟨z₀, ⟨hz₀, hK⟩, rfl⟩ := hz
      rcases hpre z₀.1 hK x hx1 hxz.symm with h | h
      · rw [← move_move (fun z _ => (hg.1.1 z.1).mdifferentiableAt (by simp))
          fun z hz => hfd _ (hg.fst_mem_compl (hne hz.2))]
        obtain ⟨z₁, hz₁, rfl⟩ := hc₁.1.subset ⟨hz₀, x, h.symm⟩
        exact ⟨_, ⟨z₁, ⟨hz₁, hg.1.2.1 h ▸ hx1⟩, rfl⟩, rfl⟩
      · rw [← hg.move_line, ← move_move (fun z _ => (hg.2.1.1 z.1).mdifferentiableAt (by simp))
          fun z hz => hfd _ (hg.snd_mem_compl (hne hz.2))]
        obtain ⟨z₁, hz₁, rfl⟩ := hc₂.1.subset ⟨hz₀, x, h.symm⟩
        exact ⟨_, ⟨z₁, ⟨hz₁, hg.2.1.2.1 h ▸ hx1⟩, rfl⟩, rfl⟩
    · rintro z hz
      refine ⟨hfig.1.subset (hg.move_line_subset (Or.inl rfl) hc₁ hz), ?_⟩
      obtain ⟨z, hz, rfl⟩ := hz
      exact ⟨z.1, mem_sphere_zero_iff_norm.2 hz.2, rfl⟩
  · intro w hw
    obtain ⟨_, ⟨w₀, ⟨hw₀, hK⟩, rfl⟩, -, hs⟩ := hfig.2.2 w hw
    rw [hs.range_eq, disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨x, hx, hxq⟩
    rcases hpre _ (disjoint_left.1 hK ⟨q, rfl⟩) x (mem_sphere_zero_iff_norm.1 hx) hxq.symm with
      h | h
    · exact disjoint_left.1 (hc₁.2 w₀ hw₀) ⟨q, rfl⟩ ⟨x, h.symm⟩
    · exact disjoint_left.1 (hc₂.2 w₀ hw₀) ⟨q, rfl⟩ ⟨x, h.symm⟩

/-- Property. This is the 1-surgery of the source: `M` is `M'` without two balls, with the boundary
spheres glued, and each of the balls holds exactly one unknotted arc, a diameter, of the colour
`V_α`. -/
theorem exists_diameters (h : IsSphereCut α M M') :
    ∃ (i : Bool → EuclideanSpace ℝ (Fin 3) → M'.toBordismB.carrier)
      (f : M'.toBordismB.carrier → M.toBordismB.carrier),
      IsSelfSum.IsGluing M'.toBordismB.orientation M.toBordismB.orientation (i false) (i true) f ∧
        ∀ a, ∃ e ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          {x ∈ closedBall 0 1 | i a x ∈ M'.graph.support} = segment ℝ (-e) e ∧
            ∀ z ∈ M'.graph.figure.1, z.1 ∈ i a '' closedBall 0 1 → z.2.2.2 = typicalModule r α := by
  obtain ⟨i₁, i₂, f, p, v, hg, -, hc₁, hc₂, -⟩ := h
  exact ⟨fun a => cond a i₂ i₁, f, hg, Bool.rec (hc₁.exists_diameter hg.1.1 hg.1.2.1)
    (hc₂.exists_diameter hg.2.1.1 hg.2.1.2.1)⟩

/-- Non-example. A decorated cobordism without ribbons of the colour `V_α` cannot be cut. -/
theorem not_isSphereCut (hM : ∀ z ∈ M.graph.figure.1, z.2.2.2 ≠ typicalModule r α) :
    ¬ IsSphereCut α M M' := fun h => by
  obtain ⟨s, e, v, -, -, -, hs, -⟩ := exists_sphere h
  exact hM _ (hs.superset ⟨_, ⟨⟨_, rfl, 1, 1, one_pos, 1, one_pos, 0, rfl⟩,
    Or.inl (one_smul ℝ e)⟩, rfl⟩).1 rfl

/-- Property. Cutting joins no ends: two points of the boundary which lie in one component of the
result `M'` lie in one component of `M`. -/
theorem mem_connectedComponent_ends (h : IsSphereCut α M M')
    (y y' : S.surface.carrier ⊕ S'.surface.carrier)
    (hy : Sum.elim M'.toBordismB.inEnd M'.toBordismB.outEnd y ∈
      connectedComponent (Sum.elim M'.toBordismB.inEnd M'.toBordismB.outEnd y')) :
    Sum.elim M.toBordismB.inEnd M.toBordismB.outEnd y ∈
      connectedComponent (Sum.elim M.toBordismB.inEnd M.toBordismB.outEnd y') := by
  obtain ⟨i₁, i₂, f, p, v, hg, hcol, -⟩ := h
  have h0 : Manifold.halfLineMk 0 = 0 := Subtype.ext <| by
    ext i
    simp [Manifold.halfLineMk]
    rfl
  have hcol0 := h0 ▸ hcol.self_of_nhds
  have hends : ∀ y, f (Sum.elim M'.toBordismB.inEnd M'.toBordismB.outEnd y) =
      Sum.elim M.toBordismB.inEnd M.toBordismB.outEnd y := Sum.rec hcol0.1 hcol0.2
  have hbd : ∀ y, Sum.elim M'.toBordismB.inEnd M'.toBordismB.outEnd y ∈
      (𝓡∂ (2 + 1)).boundary M'.toBordismB.carrier :=
    Sum.rec (inEnd_mem_boundary _) (outEnd_mem_boundary _)
  have hball : ∀ b, IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ (cond b i₂ i₁) :=
    Bool.rec hg.1.1 hg.2.1.1
  have hint : ∀ b, cond b i₂ i₁ 0 ∉ (𝓡∂ (2 + 1)).boundary M'.toBordismB.carrier := fun b hb =>
    (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
      (((hball b 0).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
  set C := connectedComponent (Sum.elim M'.toBordismB.inEnd M'.toBordismB.outEnd y') with hC
  have hpre := isPreconnected_connectedComponent.sdiff_iUnion_of_shell (U := C)
    (κ := {b : Bool // cond b i₂ i₁ 0 ∈ C}) (A := fun b => {cond b.1 i₂ i₁ 0})
    (N := fun b => range (cond b.1 i₂ i₁)) (isClosed_iUnion_of_finite fun _ => isClosed_singleton)
    (fun b => (hball b.1).isOpen_range) (fun b => singleton_subset_iff.2 ⟨0, rfl⟩) (fun b => ?_)
    (fun b b' hb => ?_) fun b => ?_
  · have hout : ∀ z, Sum.elim M'.toBordismB.inEnd M'.toBordismB.outEnd z ∉
        ⋃ b : {b : Bool // cond b i₂ i₁ 0 ∈ C}, {cond b.1 i₂ i₁ 0} := fun z hz => by
      obtain ⟨b, hb⟩ := mem_iUnion.1 hz
      exact hint b.1 (mem_singleton_iff.1 hb ▸ hbd z)
    have hcont : ContinuousOn f (C \ ⋃ b : {b : Bool // cond b i₂ i₁ 0 ∈ C}, {cond b.1 i₂ i₁ 0}) :=
      fun x hx => (hg.2.2.2.1 ⟨x, fun h => ?_⟩).contMDiffAt.continuousAt.continuousWithinAt
    · rw [← hends, ← hends]
      exact (hpre.image f hcont).subset_connectedComponent
        ⟨_, ⟨mem_connectedComponent, hout _⟩, rfl⟩ ⟨_, ⟨hy, hout _⟩, rfl⟩
    · rcases h with rfl | h
      · exact hx.2 (mem_iUnion.2 ⟨⟨false, hx.1⟩, rfl⟩)
      · obtain rfl := mem_singleton_iff.1 h
        exact hx.2 (mem_iUnion.2 ⟨⟨true, hx.1⟩, rfl⟩)
  · exact ((isPreconnected_range (hball b.1).contMDiff.continuous).subset_connectedComponent
      ⟨0, rfl⟩).trans (connectedComponent_eq b.2).ge
  · obtain ⟨b, hb1⟩ := b
    obtain ⟨b', hb2⟩ := b'
    rw [Function.onFun]
    cases b <;> cases b'
    · exact absurd rfl hb
    · exact hg.2.2.1
    · exact hg.2.2.1.symm
    · exact absurd rfl hb
  · have hinj : Function.Injective (cond b.1 i₂ i₁) := by
      obtain ⟨b, -⟩ := b
      cases b
      exacts [hg.1.2.1, hg.2.1.2.1]
    rw [← image_singleton, ← image_compl_eq_range_sdiff_image hinj]
    exact (isConnected_compl_singleton_of_one_lt_rank (by simp [← Module.finrank_eq_rank]) _)
      |>.isPreconnected.image _ (hball b.1).contMDiff.continuous.continuousOn

end Properties

section Unknot

open UnknotBalls

/-- The figure of the unknot graph. -/
theorem figure_unknotGraph (X : WeightModuleB r) (d : Bool) : (unknotGraph X d).figure =
    ManifoldFigure.ofChart SphereUnknot.chart (Diagram.roundAnnulus X d).figure := by
  have h : ({z ∈ (Diagram.roundAnnulus X d).figure.1 | z.1 ∈ openCube},
      (Diagram.roundAnnulus X d).figure.2) = (Diagram.roundAnnulus X d).figure := by
    refine Prod.ext (Set.ext fun z => ⟨fun hz => hz.1, fun hz => ⟨hz, ?_⟩⟩) rfl
    obtain ⟨ρ, s, hs, a, -, b, -, c, rfl⟩ := hz
    exact (Diagram.roundAnnulus X d).support_subset_openCube
      (Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩))
  refine (iSup_pos (f := fun h' => ManifoldFigure.ofChart ((unknotGraph X d).chart h')
    ({z ∈ (Diagram.roundAnnulus X d).figure.1 | z.1 ∈ openCube},
      (Diagram.roundAnnulus X d).figure.2)) univ_nonempty).trans ?_
  exact congrArg (ManifoldFigure.ofChart SphereUnknot.chart) h

/-- Example. The 3-sphere with an unknot is cut, along a sphere which crosses the unknot twice, to
two 3-spheres with one unknot each, provided that the weights agree. -/
theorem isSphereCut_unknot {α : ℂ} {d : Bool}
    {w : relativeCohomology ℤ ↥((unknotGraph (typicalModule r α) d).support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (unknotGraph (typicalModule r α) d).basePoints 1}
    {K K' I : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    (hK : data K = ⟨sphereThree r, unknotGraph (typicalModule r α) d, w⟩)
    (hK' : data K' = ⟨sphereThree r, unknotGraph (typicalModule r α) d, w⟩)
    (hI : IsEmpty I.toBordismB.carrier)
    {Y Y' : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
      ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))}
    (hY : K.IsDisjointUnion I Y) (hY' : K.IsDisjointUnion K' Y') (hw : Y.weight = Y'.weight) :
    IsSphereCut α Y Y' := by
  obtain ⟨W, T, c, hin, hout, hcomp, n, hadm⟩ := K
  simp only [data] at hK
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj hK
  obtain ⟨rfl, h3⟩ := Sigma.mk.inj (eq_of_heq h2)
  obtain rfl := eq_of_heq h3
  obtain ⟨W, T, c', hin', hout', hcomp', n', hadm'⟩ := K'
  simp only [data] at hK'
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj hK'
  obtain ⟨rfl, h3⟩ := Sigma.mk.inj (eq_of_heq h2)
  obtain rfl := eq_of_heq h3
  clear hK hK' h2 h3
  obtain ⟨φ, hφ, hf₁, hf₂, hp, -, hwY⟩ := hY
  have hwY' : Y'.weight = n + n' := by
    obtain ⟨-, -, -, -, -, -, h⟩ := hY'
    exact h
  refine isSphereCut_of_isDisjointUnion hY' (i₁ := halfChart false) (i₂ := halfChart true)
    (j₁ := φ ∘ Sum.inl) (j₂ := φ ∘ Sum.inl) (p := -sign d • EuclideanSpace.single 0 1)
    (v := EuclideanSpace.single 1 1)
    (isGluing_halfChart ?_ ?_ ?_)
    (.of_forall fun _ => ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩)
    (.of_forall fun _ => ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩) ?_ ?_ ?_ ?_ ?_
    (hw.trans hwY')
  · exact fun x => isLocalDiffeomorphAt_comp_inl_iff.2 (φ.isLocalDiffeomorph _)
  · refine ⟨φ.injective.comp Sum.inl_injective, fun y => ?_⟩
    obtain ⟨x | x, rfl⟩ := φ.surjective y
    · exact ⟨x, rfl⟩
    · exact hI.elim x
  · exact ((Manifold.Orientation.preserves_sum_iff _ _ _ _).1 hφ.1).1
  · have h := isArc_halfChart (typicalModule r α) d false
    rw [← figure_unknotGraph, Bool.false_xor] at h
    exact h
  · have h := isArc_halfChart (typicalModule r α) d true
    rw [← figure_unknotGraph, show sign (true ^^ d) = -sign d by cases d <;> simp [sign],
      neg_smul] at h
    exact h
  · have hF : (unknotGraph (typicalModule r α) d).figure.2 = ∅ :=
      congrArg Prod.snd ((figure_unknotGraph _ d).trans (ofChart_figure_roundAnnulus _ d))
    have hI₁ : I.graph.figure.1 = ∅ := eq_empty_of_forall_notMem fun z => hI.elim z.1
    have hI₂ : I.graph.figure.2 = ∅ := eq_empty_of_forall_notMem fun w =>
      hI.elim (w.1 ⟨(0, 0), by simp [unitSquare]⟩)
    refine ManifoldFigure.IsSame.of_eq (Prod.ext ?_ ?_)
    · rw [hf₁]
      show move _ _ _ _ ∪ move _ _ _ _ = move _ _ (φ ∘ Sum.inl) _ ∪ move _ _ _ I.graph.figure.1
      rw [hI₁, move, move, move, move, image_empty, union_empty, ← image_union]
      refine congrArg _ (Set.ext fun z => ⟨fun h => h.elim And.left And.left, fun hz => ?_⟩)
      by_cases h : z.1 ∈ halfChart false '' ball 0 1
      · exact Or.inr ⟨hz, disjoint_left.1 disjoint_halfChart_image_ball h⟩
      · exact Or.inl ⟨hz, h⟩
    · rw [hf₂]
      show (fun w => _) '' _ ∪ (fun w => _) '' _ =
        (fun w => _) '' _ ∪ (fun w => _) '' I.graph.figure.2
      rw [hI₂, image_empty, union_empty, ← image_union]
      refine congrArg _ (Set.ext fun w => ⟨fun h => h.elim And.left And.left, fun hw => ?_⟩)
      exact absurd (hF.subset hw) (notMem_empty w)
  · obtain ⟨c, hc⟩ := exists_isPullbackOn_id (r := r) _ _
    exact ⟨c, hc, hc.trans hp⟩
  · obtain ⟨c, hc⟩ := exists_isPullbackOn_id (r := r) _ _
    exact ⟨c, hc, hc.trans hp⟩

/-- Example and non-example. For `α` not an integer there are an unknot and two unknots coloured by
`V_α`, with any given weights `m` and `n`, such that the first is cut to the second exactly when
`m = n`. -/
theorem exists_isSphereCut_iff {α : ℂ} (hα : ∀ k : ℤ, α ≠ k) (m n : ℤ) :
    ∃ Y Y' : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
      ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)),
      Y.weight = m ∧ Y'.weight = n ∧
        (IsSphereCut α Y Y' ↔ m = n) := by
  obtain ⟨K, w, hK, hKm, hKw⟩ := exists_unknot_typical (r := r) α hα true m
  let K' : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r) :=
    { K with weight := n - m }
  obtain ⟨Y, hY⟩ := K.exists_isDisjointUnion (DecoratedCobordism.empty 0)
  obtain ⟨Y', hY'⟩ := K.exists_isDisjointUnion K'
  have hYm : Y.weight = m := by
    obtain ⟨-, -, -, -, -, -, h⟩ := hY
    rw [h, hKm, DecoratedCobordism.weight_empty, add_zero]
  have hYn : Y'.weight = n := by
    obtain ⟨-, -, -, -, -, -, h⟩ := hY'
    exact h.trans (hKm ▸ add_sub_cancel m n)
  refine ⟨Y, Y', hYm, hYn, fun h => ?_, fun h => isSphereCut_unknot (K' := K') hK hK ?_ hY hY' ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ := h
    exact hYm.symm.trans (h.trans hYn)
  · exact inferInstanceAs (IsEmpty (DecoratedCobordism.empty (r := r) 0).toBordismB.carrier)
  · rw [hYm, hYn, h]

end Unknot

/-- Example, that of the source. The cylinder over the 2-sphere with two marked points of opposite
signs is cut, along a sphere which crosses both of its ribbons, to two balls with one unknotted arc
each. -/
theorem exists_isSphereCut_cylinder (hr : Odd r) :
    ∃ (B : UnitBall.Model) (M M' : DecoratedCobordism
        ((CGP.sphere r 0).sum (DecoratedSurface.empty r))
        ((DecoratedSurface.empty r).sum (CGP.sphere r 0))),
      M.IsMappingCylinder (ClosedOrientedManifold.sumComm (CGP.sphere r 0).surface
        (DecoratedSurface.empty r).surface) ∧
      (B.coCobordism r hr 0).IsDisjointUnion (B.cobordism r 0) M' ∧
      IsSphereCut 0 M M' := by
  obtain ⟨B⟩ := UnitBall.nonempty_model
  obtain ⟨M, hM⟩ := CGP.DecoratedCobordism.exists_isMappingCylinder_sumComm (CGP.sphere r 0)
    (DecoratedSurface.empty r)
  obtain ⟨M', hM'⟩ := (B.coCobordism r hr 0).exists_isDisjointUnion (B.cobordism r 0)
  exact ⟨B, M, M', hM, hM', CylinderBalls.isSphereCut_mappingCylinder B hr (add_zero 0)
    (fun _ => rfl) hM hM'⟩

section Classes

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G]

/-- Two classes of the complement of one set which agree everywhere are equal. -/
theorem eq_of_agreeOutside {P : Set X} {w w' : singularCohomologyB ℤ ↥Pᶜ G 1}
    (h : AgreeOutside ∅ id w w') : w = w' := by
  obtain ⟨ι, κ, hι, hκ, h⟩ := h
  obtain rfl : ι = κ := ContinuousMap.ext fun x => Subtype.ext ((hι x).trans (hκ x).symm)
  let σ : C(↥Pᶜ, ↥(P ∪ ∅)ᶜ) := ⟨fun x => ⟨x, fun hx => hx.elim x.2 id⟩, by fun_prop⟩
  have hσ : ι.comp σ = ContinuousMap.id _ := ContinuousMap.ext fun x => Subtype.ext (hι _)
  have key : ∀ c, singularCohomologyB.map ℤ G 1 σ (singularCohomologyB.map ℤ G 1 ι c) = c :=
    fun c => by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hσ, singularCohomologyB.map_id]
      rfl
  rw [← key w, h, key]

/-- Whether two classes agree outside a set does not change when each of them is replaced by a
class which agrees with it everywhere. -/
theorem agreeOutside_congr {P P₀ : Set X} {Q Q₀ : Set Y} {w' : singularCohomologyB ℤ ↥Pᶜ G 1}
    {w₀' : singularCohomologyB ℤ ↥P₀ᶜ G 1} {w : singularCohomologyB ℤ ↥Qᶜ G 1}
    {w₀ : singularCohomologyB ℤ ↥Q₀ᶜ G 1} (hP : P = P₀) (hQ : Q = Q₀)
    (h' : AgreeOutside ∅ id w' w₀') (h : AgreeOutside ∅ id w w₀) (K : Set X) (f : X → Y) :
    AgreeOutside K f w' w ↔ AgreeOutside K f w₀' w₀ := by
  subst hP hQ
  rw [eq_of_agreeOutside h, eq_of_agreeOutside h']

/-- Relative to no points, two classes restrict to one class outside a set exactly when they agree
there. -/
theorem exists_isPullbackOn_iff {P K : Set X} {Q : Set Y} {S : Set ↥Pᶜ} {S' : Set ↥(P ∪ K)ᶜ}
    {T : Set ↥Qᶜ} (hS : S = ∅) (hS' : S' = ∅) (hT : T = ∅) (f : X → Y)
    (w' : relativeCohomology ℤ ↥Pᶜ G S 1) (w : relativeCohomology ℤ ↥Qᶜ G T 1) :
    (∃ c : relativeCohomology ℤ ↥(P ∪ K)ᶜ G S' 1, relativeCohomology.IsPullbackOn ℤ G 1 id c w' ∧
      relativeCohomology.IsPullbackOn ℤ G 1 f c w) ↔
        AgreeOutside K f (relativeCohomology.forget ℤ _ G S 1 w')
          (relativeCohomology.forget ℤ _ G T 1 w) := by
  subst hS hS' hT
  have key : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (ι : C(A, B))
      (hι : MapsTo ι ∅ ∅) (c : relativeCohomology ℤ B G ∅ 1),
      relativeCohomology.forget ℤ A G ∅ 1 (relativeCohomology.map ℤ G 1 ι hι c) =
        singularCohomologyB.map ℤ G 1 ι (relativeCohomology.forget ℤ B G ∅ 1 c) := by
    intro A B _ _ ι hι c
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rfl
  constructor
  · rintro ⟨c, ⟨ι, hι, hιv, hc⟩, κ, hκ, hκv, hc'⟩
    exact ⟨ι, κ, hιv, hκv, by rw [← key ι hι, ← key κ hκ, hc, hc']⟩
  · rintro ⟨ι, κ, hιv, hκv, h⟩
    refine ⟨_, ⟨ι, mapsTo_empty _ _, hιv, rfl⟩, κ, mapsTo_empty _ _, hκv, ?_⟩
    refine relativeCohomology.forget_injective ℤ G ∅ (fun x hx => hx.elim) ?_
    rw [key, key, h]

end Classes

section Closed

/-- The triple `(M, T, w)` of a decorated cobordism `M` without boundary: the graph `T` is that of
`M` up to the parametrisations of the coupons, and the class `w` is that of `M`. -/
def IsTriple (M : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
    (T : InManifold (WeightModuleB r) M.toBordismB.orientation)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) : Prop :=
  T.support = M.graph.support ∧ M.graph.figure.IsSame T.figure ∧
    AgreeOutside ∅ id w (relativeCohomology.forget ℤ _ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      M.graph.basePoints 1 M.cohomologyClass)

/-- Every decorated cobordism without boundary has a triple. -/
theorem exists_isTriple
    (M : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)) :
    ∃ T w, IsTriple M T w := by
  obtain ⟨-, T, hT, hfig⟩ := exists_inManifold_of_cobordismGraph rfl rfl M.graph
  let κ : C(↥(T.support)ᶜ, ↥(M.graph.support)ᶜ) :=
    ⟨fun x => ⟨x, fun h => x.2 (hT.superset h)⟩, by fun_prop⟩
  let ι : C(↥(T.support ∪ ∅)ᶜ, ↥(T.support)ᶜ) :=
    ⟨fun x => ⟨x, fun h => x.2 (Or.inl h)⟩, by fun_prop⟩
  refine ⟨T, singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 κ
    (relativeCohomology.forget ℤ _ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) M.graph.basePoints 1
      M.cohomologyClass), hT, hfig, ι, κ.comp ι, fun _ => rfl, fun _ => rfl, ?_⟩
  rw [singularCohomologyB.map_comp]
  rfl

/-- Link. For decorated cobordisms without boundary, cutting along a sphere is the inverse of the
sum of a triple with itself, `Published5.IsSelfSum`, with equal weights. -/
theorem isSphereCut_iff_isSelfSum
    {M M' : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    {T : InManifold (WeightModuleB r) M.toBordismB.orientation}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {T' : InManifold (WeightModuleB r) M'.toBordismB.orientation}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsTriple M T w) (h' : IsTriple M' T' w') {α : ℂ} :
    IsSphereCut α M M' ↔
      IsSelfSum (some (typicalModule r α)) T' w' T w ∧ M.weight = M'.weight := by
  have hb : ∀ (N : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
      (P : Set N.toBordismB.carrier), (Subtype.val ⁻¹' (N.toBordismB.inEnd '' range
        (DecoratedSurface.empty r).base ∪ N.toBordismB.outEnd '' range
          (DecoratedSurface.empty r).base) : Set ↥P) = ∅ := fun N P =>
    eq_empty_of_forall_notMem fun x hx => hx.elim (fun ⟨y, _⟩ => isEmptyElim y) fun ⟨y, _⟩ =>
      isEmptyElim y
  constructor
  · rintro ⟨i₁, i₂, f, p, v, hg, -, hc₁, hc₂, hfig, hcl, hw⟩
    refine ⟨⟨i₁, i₂, f, p, v, hg, hc₁.of_isSame h'.2.1, hc₂.of_isSame h'.2.1,
      eq_outside_of_isSame ((outside_isSame h'.2.1.symm _ f).trans (hfig.trans h.2.1)), ?_⟩, hw⟩
    exact (agreeOutside_congr h'.1 h.1 h'.2.2 h.2.2 _ f).2
      ((exists_isPullbackOn_iff (hb _ _) (hb _ _) (hb _ _) f _ _).1 hcl)
  · rintro ⟨⟨i₁, i₂, f, p, v, hg, hc₁, hc₂, hfig, hcl⟩, hw⟩
    refine ⟨i₁, i₂, f, p, v, hg,
      .of_forall fun _ => ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩,
      hc₁.of_isSame h'.2.1.symm, hc₂.of_isSame h'.2.1.symm,
      (outside_isSame h'.2.1 _ f).trans ((ManifoldFigure.IsSame.of_eq hfig.symm).trans h.2.1.symm),
      ?_, hw⟩
    exact (exists_isPullbackOn_iff (hb _ _) (hb _ _) (hb _ _) f _ _).2
      ((agreeOutside_congr h'.1 h.1 h'.2.2 h.2.2 _ f).1 hcl)

end Closed

end Published5.SphereCutTest
