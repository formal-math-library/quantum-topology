/-
The map of a handle does not depend on its discs.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.HandleUnique.Lift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommSeams
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.DiscChange
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.HandleFigureMotion
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Recognition.Smooth

/-!
# The map of a handle

Two cobordisms of the handle of one glueing are carried into one another along a motion which
takes the discs of the first to those of the second.  The comparison is the identity at the
bottom, at the top it ends a path of homeomorphisms which is constant near the marked points, and
it keeps the graphs, so the cobordisms are diffeomorphic and a graph functor gives them one map.

## Main results

* `FarTopology.ConformalBlocks.IsHandleCobordism.isDiffeomorphic`: handle cobordisms of one
  glueing are diffeomorphic.
* `FarTopology.ConformalBlocks.IsHandleCobordism.map_eq`: they have one map.
-/

open BordismB BordismB.MarkedSurface CategoryTheory DGGPR Filter Function Manifold Metric
  MonoidalCategory Set
open scoped ContDiff Topology unitInterval

noncomputable section

universe u

namespace FarTopology.ConformalBlocks

open FarTopology.ConformalBlocks.Skein

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} {W W' : BordismB S.surface S'.surface}
  {P Q P' Q' : ℂ → S.surface.carrier} {j : ℝ → S.surface.carrier → W.carrier}
  {j' : ℝ → S.surface.carrier → W'.carrier} {H : ℝ → S.surface.carrier → S.surface.carrier}

/-- The comparison along a motion is the identity near the bottom. -/
theorem IsHandleMap.exists_comparison_inCollar (hj : IsHandleMap G W P Q j)
    (hj' : IsHandleMap G W' P' Q' j') (hH : IsGlueingMotion c H) {F : W.carrier → W'.carrier}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F (j t x) = j' t (H (timeProfile t) x)) :
    ∃ δ > (0 : ℝ), ∀ v : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord v.1 < δ →
      F (W.inCollar v) = W'.inCollar v := by
  obtain ⟨-, -, -, -, -, -, ⟨ε, hε, hin⟩, -, -⟩ := hj
  obtain ⟨-, -, -, -, -, -, ⟨ε', hε', hin'⟩, -, -⟩ := hj'
  refine ⟨min (min ε ε') (1 / 8), lt_min (lt_min hε hε') (by norm_num), fun ⟨a, x⟩ ha => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := (lt_min_iff.1 ha).imp lt_min_iff.1 id
  have h0 := halfLineCoord_nonneg a
  have e := hin _ ⟨h0, h1⟩ x
  have e' := hin' _ ⟨h0, h2⟩ x
  rw [halfLineMk_coord] at e e'
  rw [← e, ← e', hF _ ⟨h0, by linarith⟩, timeProfile_of_le h3.le, hH.zero]

/-- At the top the comparison ends the lifted path. -/
theorem IsHandleMap.comparison_outEnd (hj : IsHandleMap G W P Q j)
    (hj' : IsHandleMap G W' P' Q' j') (hH : IsGlueingMotion c H)
    (hH2 : ∀ z ∈ closedBall (0 : ℂ) 2, H 1 (P z) = P' z ∧ H 1 (Q z) = Q' z)
    {K : C(I × S'.surface.carrier, S'.surface.carrier)}
    (hK : ∀ (s : I), ∀ y ∉ range G.seam, K (s, y) ∉ range G.seam ∧
      G.collapse (K (s, y)) = H s (G.collapse y))
    {F : W.carrier → W'.carrier} (hFc : Continuous F)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F (j t x) = j' t (H (timeProfile t) x))
    (y : S'.surface.carrier) : F (W.outEnd y) = W'.outEnd (K (1, y)) := by
  obtain ⟨⟨hP, hQ, -, -⟩, -, -, -, -, -, -, ⟨ε, hε, hout⟩, hopen⟩ := hj
  obtain ⟨⟨hP', hQ', -, -⟩, -, -, -, -, -, -, ⟨ε', hε', hout'⟩, hopen'⟩ := hj'
  revert y
  refine fun y => congrFun (Continuous.ext_on G.dense_compl_range_seam
    (hFc.comp W.outEnd.continuous)
    (W'.outEnd.continuous.comp (K.continuous.comp (continuous_const.prodMk continuous_id)))
    fun y hy => ?_) y
  obtain ⟨hy', e⟩ := hK 1 y hy
  rw [show ((1 : I) : ℝ) = 1 from rfl] at e
  show F (W.outEnd y) = W'.outEnd (K (1, y))
  have h1 : ∀ x, F (j 1 x) = j' 1 (H 1 x) := fun x => by
    rw [hF 1 (right_mem_Icc.2 zero_le_one), timeProfile_of_ge (by norm_num)]
  obtain ⟨hc₁, hc₂⟩ : G.collapse y ≠ p ∧ G.collapse y ≠ q := by
    simpa using G.bijOn_collapse.mapsTo hy
  have hdisc : ∀ z : ℂ, z ∈ ball (0 : ℂ) 2 → z ≠ 0 → openDisc z ∈ closedBall (0 : ℂ) 2 := by
    intro z hz hz0
    rw [mem_closedBall_zero_iff, openDisc, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz0)]
    linarith [mem_ball_zero_iff.1 hz]
  by_cases hmem : G.collapse y ∈ P '' ball 0 2 ∪ Q '' ball 0 2
  · rcases hmem with ⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩
    · have hz0 : z ≠ 0 := fun h => hc₁ (by rw [← hzy, h, hP.1])
      rw [(hopen y hy z hz hz0).1 hzy.symm, h1, (hH2 _ (hdisc z hz hz0)).1,
        (hopen' _ hy' z hz hz0).1 (by rw [e, ← hzy, (hH2 _ (ball_subset_closedBall hz)).1])]
    · have hz0 : z ≠ 0 := fun h => hc₂ (by rw [← hzy, h, hQ.1])
      rw [(hopen y hy z hz hz0).2 hzy.symm, h1, (hH2 _ (hdisc z hz hz0)).2,
        (hopen' _ hy' z hz hz0).2 (by rw [e, ← hzy, (hH2 _ (ball_subset_closedBall hz)).2])]
  · have hinj : Injective (H 1) := by
      obtain ⟨H', -, hinv⟩ := hH.exists_inverse
      exact LeftInverse.injective (g := H' 1) fun x => (hinv 1 x).1
    have hmem' : G.collapse (K (1, y)) ∉ P' '' ball 0 2 ∪ Q' '' ball 0 2 := by
      rw [e]
      rintro (⟨z, hz, h⟩ | ⟨z, hz, h⟩)
      · exact hmem (Or.inl ⟨z, hz, hinj ((hH2 z (ball_subset_closedBall hz)).1.trans h)⟩)
      · exact hmem (Or.inr ⟨z, hz, hinj ((hH2 z (ball_subset_closedBall hz)).2.trans h)⟩)
    show F (W.outCollar (halfLineMk 0, y)) = W'.outCollar (halfLineMk 0, K (1, y))
    rw [hout 0 ⟨le_rfl, hε⟩ y hy hmem, hout' 0 ⟨le_rfl, hε'⟩ _ hy' hmem', sub_zero, h1, e]

/-- Near the marked points of the top the comparison respects the collars. -/
theorem IsHandleMap.exists_comparison_outCollar (hj : IsHandleMap G W P Q j)
    (hj' : IsHandleMap G W' P' Q' j') (hH : IsGlueingMotion c H)
    {K : C(I × S'.surface.carrier, S'.surface.carrier)}
    (hK : ∀ (s : I), ∀ y ∉ range G.seam, K (s, y) ∉ range G.seam ∧
      G.collapse (K (s, y)) = H s (G.collapse y))
    {F : W.carrier → W'.carrier}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F (j t x) = j' t (H (timeProfile t) x)) :
    ∃ U : Set S'.surface.carrier, IsOpen U ∧ (∀ x : S'.points, (x : S'.surface.carrier) ∈ U) ∧
      (∀ s, ∀ y ∈ U, K (s, y) = y) ∧ ∃ δ > (0 : ℝ), ∀ v : EuclideanHalfSpace 1 ×
        S'.surface.carrier, halfLineCoord v.1 < δ → v.2 ∈ U →
          F (W.outCollar v) = W'.outCollar v := by
  obtain ⟨⟨hP, hQ, -, -⟩, -, -, -, -, -, -, ⟨ε, hε, hout⟩, -⟩ := hj
  obtain ⟨⟨hP', hQ', -, -⟩, -, -, -, -, -, -, ⟨ε', hε', hout'⟩, -⟩ := hj'
  set D : Set S.surface.carrier := P '' closedBall 0 2 ∪ Q '' closedBall 0 2 ∪
    (P' '' closedBall 0 2 ∪ Q' '' closedBall 0 2) with hD
  have hDc : IsClosed D := by
    have h : ∀ {x : S.points} {R : ℂ → S.surface.carrier}, IsMarkedDisc S x R →
        IsClosed (R '' closedBall 0 2) := fun hR =>
      ((isCompact_closedBall _ _).image hR.continuous).isClosed
    exact ((h hP).union (h hQ)).union ((h hP').union (h hQ'))
  set O : Set S.surface.carrier :=
    interior {a | ∀ s, H s a = a} ∩ Dᶜ with hO
  refine ⟨(range G.seam)ᶜ ∩ G.collapse ⁻¹' O, ?_, fun x => ?_, fun s y hy => ?_,
    min (min ε ε') 1, lt_min (lt_min hε hε') one_pos, fun ⟨a, y⟩ ha hy => ?_⟩
  · exact G.contMDiffOn_collapse.continuousOn.isOpen_inter_preimage
      G.isClosed_range_seam.isOpen_compl (isOpen_interior.inter hDc.isOpen_compl)
  · obtain ⟨hx, hx'⟩ := (G.mem_points_iff x).1 x.2
    obtain ⟨hp, hq⟩ := G.ne_left_and_ne_right (y := x) (x := ⟨_, hx'⟩) rfl
    refine ⟨hx, mem_interior_iff_mem_nhds.2 (hH.eventually_fix _ hp hq), ?_⟩
    have h : ∀ {x₀ : S.points} {R : ℂ → S.surface.carrier}, IsMarkedDisc S x₀ R →
        (⟨_, hx'⟩ : S.points) ≠ x₀ → G.collapse x ∉ R '' closedBall 0 2 :=
      fun hR hne ⟨z, _, hz⟩ => hne (hR.2.2.2.2.2 ⟨_, hx'⟩ ⟨z, hz⟩)
    rintro ((hm | hm) | (hm | hm))
    exacts [h hP hp hm, h hQ hq hm, h hP' hp hm, h hQ' hq hm]
  · obtain ⟨hys, hya, -⟩ := hy
    obtain ⟨hy', e⟩ := hK s y hys
    exact G.bijOn_collapse.injOn hy' hys (e.trans (interior_subset hya s))
  · obtain ⟨hys, hya, hyD⟩ := hy
    obtain ⟨⟨h1, h2⟩, h3⟩ := (lt_min_iff.1 ha).imp lt_min_iff.1 id
    have h0 := halfLineCoord_nonneg a
    have e := hout _ ⟨h0, h1⟩ y hys fun hm => hyD (Or.inl (hm.imp
      (fun h => image_mono ball_subset_closedBall h) fun h => image_mono ball_subset_closedBall h))
    have e' := hout' _ ⟨h0, h2⟩ y hys fun hm => hyD (Or.inr (hm.imp
      (fun h => image_mono ball_subset_closedBall h) fun h => image_mono ball_subset_closedBall h))
    rw [halfLineMk_coord] at e e'
    rw [e, e', hF _ ⟨by linarith, by linarith⟩, interior_subset hya]

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  {δ : SurfaceDecoration S} {δ' : SurfaceDecoration S'} {col : S.points → C}
  {col' : S'.points → C} {φ : col p ⟶ (col q)ᘁ}
  {M M' : DecoratedCobordism (δ.decorate col univ) (δ'.decorate col' univ)}

/-- **Two cobordisms of the handle of a glueing are diffeomorphic.** -/
theorem IsHandleCobordism.isDiffeomorphic (hM : IsHandleCobordism G φ M)
    (hM' : IsHandleCobordism G φ M') : M.IsDiffeomorphic M' := by
  obtain ⟨hw, P, Q, j, hj, hfig⟩ := hM
  obtain ⟨hw', P', Q', j', hj', hfig'⟩ := hM'
  obtain ⟨H, hH, hH2⟩ := exists_glueingMotion hj.1 hj'.1
  obtain ⟨K, hKbij, hK0, hK⟩ := hH.exists_lift G
  obtain ⟨F, hF, hreg⟩ := hj.exists_comparison hj' hH
    fun z hz => hH2 z (closedBall_subset_closedBall one_le_two hz)
  obtain ⟨d₀, hd₀, hin⟩ := hj.exists_comparison_inCollar hj' hH (F := F) hF
  obtain ⟨U, hUo, hUP, hUfix, d₁, hd₁, hout⟩ :=
    hj.exists_comparison_outCollar hj' hH hK (F := F) hF
  obtain ⟨ψ, hψ, hψin, hψout, hψfig⟩ :=
    BordismPresentation.ModularFunctor.exists_diffeomorph_over_ends M M' F
      (f := Diffeomorph.refl _ _ _) (g := Diffeomorph.refl _ _ _)
      (Orientation.preservesAt_id _) (Orientation.preservesAt_id _)
      ⟨⟨fun v => v.2, continuous_snd⟩, univ, d₀, fun _ => bijective_id, fun _ => rfl,
        fun x => hin (halfLineMk 0, x) (by rwa [halfLineCoord_mk_of_nonneg le_rfl]),
        isOpen_univ, subset_univ _, fun _ _ _ => rfl, hd₀, fun v hv _ => hin v hv⟩
      ⟨K, U, d₁, hKbij, hK0,
        fun y => hj.comparison_outEnd hj' hH hH2 hK F.continuous hF y, hUo,
        by
          rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
          exact hUP x,
        fun s y hy => (hUfix s y hy).trans (hUfix 1 y hy).symm, hd₁,
        fun v hv hvU => (hout v hv hvU).trans
          (congrArg M'.toBordismB.outCollar (Prod.ext rfl (hUfix 1 _ hvU).symm))⟩
      (fun x _ hx => hreg x hx)
      (by rw [hfig, hfig']; exact hj.map_handleFigure hj' hH hH2 hF hreg φ)
      fun w hd => by
        obtain ⟨x, hx⟩ := hj.exists_inEnd_mem_connectedComponent w
        exact Set.disjoint_left.1 hd hx (Or.inl ⟨x, rfl⟩)
  exact ⟨ψ, ⟨hψ, hψin, hψout⟩, hψfig, hw.trans hw'.symm⟩

/-- **A graph functor gives the cobordisms of a handle one map.** -/
theorem IsHandleCobordism.map_eq {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {ε : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty} (hZ : IsGraphFunctor obj map μ ε)
    (hM : IsHandleCobordism G φ M) (hM' : IsHandleCobordism G φ M') : map M = map M' :=
  hZ.map_congr M M' (hM.isDiffeomorphic hM')

end FarTopology.ConformalBlocks

end
