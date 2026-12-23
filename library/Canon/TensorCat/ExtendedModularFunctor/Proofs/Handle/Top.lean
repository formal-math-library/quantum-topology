/-
The top of the space of a handle as the glued surface.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.TopPoint

/-!
# The top of the space of a handle

Outside the two glued open discs the top of the cylinder goes onto the top of the space of the
handle, with the identifications of the gluing.  So the top is the glued surface.  The
homeomorphism preserves orientation, as is seen where the top is flat, and it is smooth on the
discs which stay.

## Main results

* `BordismPresentation.ModularFunctor.DiscPlanes.exists_topHomeo`.
* `BordismPresentation.ModularFunctor.DiscPlanes.homeomorphPreserves_top`.
* `BordismPresentation.ModularFunctor.DiscPlanes.isLocalDiffeomorphAt_top_disc`.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Filter Metric Topology BordismB BordismB.ParametrizedSurface
open Surface.CircleDomain (planeEquiv)

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index} {X : SmoothModel S}

namespace DiscPlanes

variable (P : DiscPlanes X) (G : Gluing S a b T)

/-- Over a disc which stays the cylinder reaches the top at the height `-1/2`. -/
theorem toAmbient_top_keep (j : T.index) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    P.toAmbient G.ne (X.disc (G.keep j) z, 1) =
      (P.site G.ne).slabMap (-(1 / 2), P.plane (G.keep j) z) := by
  obtain ⟨ha, hb⟩ := keep_ne_glued G j
  rw [P.toAmbient_top_of_flat G.ne, ← P.plane_eq _ z hz, P.moved_plane_of_ne ha hb]
  rw [← P.plane_eq _ z hz, P.moved_plane_of_ne ha hb, P.footSq_plane_of_ne G.ne ha hb]
  norm_num

variable (sp : (P.site G.ne).SpaceBordism)

/-- The top is the glued surface. -/
theorem exists_topHomeo : ∃ F : T.surface.carrier ≃ₜ sp.top.carrier,
    (∀ x ∈ S.body, sp.topMap (F (G.toFun x)) = P.toAmbient G.ne (X.homeo x, 1)) ∧
    ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      sp.topMap (F (T.disc j z)) = P.toAmbient G.ne (X.disc (G.keep j) z, 1) := by
  classical
  set A : Set X.surface.carrier := (X.disc a '' ball 0 1 ∪ X.disc b '' ball 0 1)ᶜ
  have hopen : ∀ i, IsOpen (X.disc i '' ball 0 1) := fun i => by
    rw [← image_congr fun z hz => P.plane_eq i z (ball_subset_closedBall hz)]
    exact (P.isOpenEmbedding_plane i).isOpenMap _ isOpen_ball
  have hAb : ∀ x ∈ S.body, X.homeo x ∈ A := by
    rintro x hx (⟨z, hz, he⟩ | ⟨z, hz, he⟩) <;>
      exact hx (mem_iUnion.2 ⟨_, z, hz, X.homeo.injective he⟩)
  have hAd : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, X.disc (G.keep j) z ∈ A := by
    rintro j z hz (⟨w, hw, he⟩ | ⟨w, hw, he⟩)
    · exact (keep_ne_glued G j).1 ((X.disc_eq_iff (ball_subset_closedBall hw) hz).1 he).1.symm
    · exact (keep_ne_glued G j).2 ((X.disc_eq_iff (ball_subset_closedBall hw) hz).1 he).1.symm
  have hcases : ∀ x ∈ A, (∃ x₀ ∈ S.body, X.homeo x₀ = x) ∨
      ∃ j, ∃ z ∈ ball (0 : ℂ) 1, X.disc (G.keep j) z = x := by
    intro x hx
    obtain ⟨x₀, rfl⟩ := X.homeo.surjective x
    by_cases h : x₀ ∈ S.body
    · exact Or.inl ⟨x₀, h, rfl⟩
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 h)
    have hi : i ∈ range G.keep := by
      rw [G.range_keep]
      rintro (rfl | rfl)
      · exact hx (Or.inl ⟨z, hz, rfl⟩)
      · exact hx (Or.inr ⟨z, hz, rfl⟩)
    obtain ⟨j, rfl⟩ := hi
    exact Or.inr ⟨j, z, hz, rfl⟩
  -- the map onto the glued surface
  let g : X.surface.carrier → T.surface.carrier := fun x =>
    if h : ∃ j, ∃ z ∈ closedBall (0 : ℂ) 1, X.disc (G.keep j) z = x then
      T.disc h.choose h.choose_spec.choose
    else G.toFun (X.homeo.symm x)
  have hgd : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, g (X.disc (G.keep j) z) = T.disc j z := by
    intro j z hz
    have h : ∃ j', ∃ z' ∈ closedBall (0 : ℂ) 1,
        X.disc (G.keep j') z' = X.disc (G.keep j) z := ⟨j, z, hz, rfl⟩
    obtain ⟨hz', he⟩ := h.choose_spec.choose_spec
    obtain ⟨h1, h2⟩ := (X.disc_eq_iff hz' hz).1 he
    simp only [g, dif_pos h]
    rw [h2, G.injective_keep h1]
  have hgb : ∀ x ∈ S.body, g (X.homeo x) = G.toFun x := by
    intro x hx
    by_cases h : ∃ j, ∃ z ∈ closedBall (0 : ℂ) 1, X.disc (G.keep j) z = X.homeo x
    · obtain ⟨j, z, hz, he⟩ := h
      obtain rfl : S.disc (G.keep j) z = x := X.homeo.injective he
      exact (hgd j z hz).trans (G.toFun_disc j z (mem_sphere_of_disc_mem_body _ hz hx)).symm
    · simp only [g, dif_neg h, X.homeo.symm_apply_apply]
  have : Finite T.index := Finite.of_injective _ G.injective_keep
  have hgc : ContinuousOn g A := by
    have h1 : ContinuousOn g (X.homeo '' S.body) := by
      refine (G.continuousOn_toFun.comp X.homeo.symm.continuous.continuousOn ?_).congr ?_
      · rintro _ ⟨x, hx, rfl⟩
        rwa [X.homeo.symm_apply_apply]
      · rintro _ ⟨x, hx, rfl⟩
        rw [hgb x hx, Function.comp_apply, X.homeo.symm_apply_apply]
    have h2 : ∀ j, ContinuousOn g (X.disc (G.keep j) '' closedBall 0 1) := fun j => by
      let Φ := (P.isOpenEmbedding_plane (G.keep j)).toOpenPartialHomeomorph (P.plane (G.keep j))
      have hsub : X.disc (G.keep j) '' closedBall 0 1 ⊆ Φ.target := by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨z, trivial, P.plane_eq _ z hz⟩
      have hinv : ∀ z ∈ closedBall (0 : ℂ) 1, Φ.symm (X.disc (G.keep j) z) = z := fun z hz => by
        rw [← P.plane_eq _ z hz]
        exact Φ.left_inv trivial
      refine ((T.continuousOn_disc j).comp (Φ.symm.continuousOn.mono hsub) ?_).congr ?_
      · rintro _ ⟨z, hz, rfl⟩
        rwa [hinv z hz]
      · rintro _ ⟨z, hz, rfl⟩
        rw [hgd j z hz, Function.comp_apply, hinv z hz]
    have hclosed : IsClosed (X.homeo '' S.body) := by
      refine X.homeo.isClosedMap _ (isOpen_iUnion fun i => ?_).isClosed_compl
      have := (hopen i).preimage X.homeo.continuous
      rwa [show X.disc i '' ball 0 1 = X.homeo '' (S.disc i '' ball 0 1) from image_comp _ _ _,
        X.homeo.injective.preimage_image] at this
    refine ((h1.union_of_isClosed ((locallyFinite_of_finite _).continuousOn_iUnion
      (fun j => ((isCompact_closedBall 0 1).image_of_continuousOn
        (X.homeo.continuous.comp_continuousOn (S.continuousOn_disc _))).isClosed) h2)
      hclosed (isClosed_iUnion_of_finite fun j => ((isCompact_closedBall 0 1).image_of_continuousOn
        (X.homeo.continuous.comp_continuousOn (S.continuousOn_disc _))).isClosed))).mono ?_
    intro x hx
    rcases hcases x hx with ⟨x₀, h, rfl⟩ | ⟨j, z, hz, rfl⟩
    · exact Or.inl ⟨x₀, h, rfl⟩
    · exact Or.inr (mem_iUnion.2 ⟨j, z, ball_subset_closedBall hz, rfl⟩)
  -- the map onto the top
  obtain ⟨p, hp, hpc, hps, hpi⟩ := P.exists_topPoint G.ne sp
  have : CompactSpace A :=
    isCompact_iff_compactSpace.1 ((hopen a).union (hopen b)).isClosed_compl.isCompact
  have hiff : ∀ x y : A, g x = g y ↔ p x = p y := by
    intro x y
    rw [hpi x x.2 y y.2]
    constructor
    · intro h
      rcases hcases x.1 x.2 with ⟨x₀, hx, ex⟩ | ⟨j, z, hz, ex⟩ <;>
        rcases hcases y.1 y.2 with ⟨y₀, hy, ey⟩ | ⟨j', z', hz', ey⟩
      · rw [← ex, ← ey, hgb _ hx, hgb _ hy] at h
        rcases (G.toFun_eq_iff _ hx _ hy).1 h with h' | ⟨w, hw, h1, h2⟩ | ⟨w, hw, h1, h2⟩
        · exact Or.inl (ex.symm.trans ((congrArg X.homeo h').trans ey))
        · exact Or.inr (Or.inl ⟨w, sphere_subset_closedBall hw,
            ex.symm.trans (congrArg X.homeo h1), ey.symm.trans (congrArg X.homeo h2)⟩)
        · exact Or.inr (Or.inr ⟨w, sphere_subset_closedBall hw,
            ey.symm.trans (congrArg X.homeo h1), ex.symm.trans (congrArg X.homeo h2)⟩)
      · rw [← ex, ← ey, hgb _ hx, hgd _ _ (ball_subset_closedBall hz')] at h
        have hb : T.disc j' z' ∈ T.body := h ▸ G.image_body ▸ mem_image_of_mem _ hx
        exact absurd (show T.disc j' z' ∈ ⋃ i, T.disc i '' ball 0 1 from
          mem_iUnion.2 ⟨j', z', hz', rfl⟩) hb
      · rw [← ex, ← ey, hgb _ hy, hgd _ _ (ball_subset_closedBall hz)] at h
        have hb : T.disc j z ∈ T.body := h ▸ G.image_body ▸ mem_image_of_mem _ hy
        exact absurd (show T.disc j z ∈ ⋃ i, T.disc i '' ball 0 1 from
          mem_iUnion.2 ⟨j, z, hz, rfl⟩) hb
      · rw [← ex, ← ey, hgd _ _ (ball_subset_closedBall hz),
          hgd _ _ (ball_subset_closedBall hz')] at h
        obtain ⟨rfl, rfl⟩ :=
          disc_eq_disc_imp (ball_subset_closedBall hz) (ball_subset_closedBall hz') h
        exact Or.inl (ex.symm.trans ey)
    · have cap : ∀ {u v : A}, CapPair X a b u v → g u = g v := by
        rintro u v ⟨z, hz, hu, hv⟩
        have hs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 <|
          ((mem_closedBall_zero_iff.1 hz).lt_or_eq).resolve_left fun h =>
            u.2 (Or.inl ⟨z, mem_ball_zero_iff.2 h, hu.symm⟩)
        have hs' : seamReflection z ∈ sphere (0 : ℂ) 1 := by
          rwa [mem_sphere_zero_iff_norm, norm_seamReflection, ← mem_sphere_zero_iff_norm]
        have hua : S.disc a z ∈ S.body := disc_mem_body_of_mem_sphere a hs
        have hvb : S.disc b (seamReflection z) ∈ S.body := disc_mem_body_of_mem_sphere b hs'
        have eu : g u = G.toFun (S.disc a z) := (congrArg g hu).trans (hgb _ hua)
        have ev : g v = G.toFun (S.disc b (seamReflection z)) := (congrArg g hv).trans (hgb _ hvb)
        rw [eu, ev]
        exact (G.toFun_eq_iff _ hua _ hvb).2 (Or.inr (Or.inl ⟨z, hs, rfl, rfl⟩))
      rintro (h | h | h)
      · exact congrArg g h
      · exact cap h
      · exact (cap h).symm
  obtain ⟨F, hF⟩ := exists_homeomorph_of_eq_iff (p := fun x : A => g x)
    (p' := fun x : A => p x) (hgc.domRestrict) (hpc.domRestrict)
    (fun w => by
      by_cases hw : w ∈ T.body
      · obtain ⟨x, hx, rfl⟩ := G.image_body.symm ▸ hw
        exact ⟨⟨_, hAb x hx⟩, hgb x hx⟩
      · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hw)
        exact ⟨⟨_, hAd j z (ball_subset_closedBall hz)⟩, hgd j z (ball_subset_closedBall hz)⟩)
    (fun y => by
      obtain ⟨x, hx, he⟩ := hps (mem_univ y)
      exact ⟨⟨x, hx⟩, he⟩)
    (Homeomorph.refl _) hiff
  refine ⟨F, fun x hx => ?_, fun j z hz => ?_⟩
  · rw [← hgb x hx]
    exact (congrArg sp.topMap (hF ⟨_, hAb x hx⟩)).trans (hp _ (hAb x hx))
  · rw [← hgd j z hz]
    exact (congrArg sp.topMap (hF ⟨_, hAd j z hz⟩)).trans (hp _ (hAd j z hz))

/-- The glued surface has the orientation of the top. -/
theorem homeomorphPreserves_top (F : T.surface.carrier ≃ₜ sp.top.carrier)
    (hF : ∀ x ∈ S.body, sp.topMap (F (G.toFun x)) = P.toAmbient G.ne (X.homeo x, 1)) :
    T.surface.orientation.HomeomorphPreserves sp.top.orientation F := by
  -- a point inside, in the component
  let D : S.index → ℂ → S.surface.carrier := fun i => X.homeo.symm ∘ P.plane i
  have hD : ∀ i, IsOpenEmbedding (D i) := fun i =>
    X.homeo.symm.isOpenEmbedding.comp (P.isOpenEmbedding_plane i)
  have hDe : ∀ i, EqOn (D i) (S.disc i) (closedBall 0 1) := fun i z hz => by
    show X.homeo.symm (P.plane i z) = _
    rw [P.plane_eq i z hz]
    exact X.homeo.symm_apply_apply _
  have hDd : Pairwise fun i j => Disjoint (range (D i)) (range (D j)) := fun i j hij => by
    show Disjoint (range (X.homeo.symm ∘ P.plane i)) (range (X.homeo.symm ∘ P.plane j))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective X.homeo.symm.injective (P.disjoint_plane hij)
  have key : ∀ x ∈ S.body, ∃ x' ∈ S.openBody,
      G.toFun x' ∈ connectedComponent (G.toFun x) := by
    intro x hx
    by_cases hp : ∃ i, X.homeo x ∈ range (P.plane i)
    · obtain ⟨i, z, hz⟩ := hp
      have hxz : D i z = x := by
        show X.homeo.symm (P.plane i z) = x
        rw [hz, X.homeo.symm_apply_apply]
      have h1 : 1 ≤ ‖z‖ := not_lt.1 fun h => hx (mem_iUnion.2
        ⟨i, z, mem_ball_zero_iff.2 h, by rw [← hDe i (mem_closedBall_zero_iff.2 h.le), hxz]⟩)
      have hseg : ∀ s ∈ Icc (1 : ℝ) 3, D i (s • z) ∈ S.body := fun s hs =>
        mem_body_of_one_le_norm hD hDe hDd i (by
          rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.1])]
          nlinarith [hs.1])
      have h3 : ‖(3 : ℝ) • z‖ = 3 * ‖z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      refine ⟨D i ((3 : ℝ) • z), ?_, ?_⟩
      · intro hmem
        obtain ⟨j, u, hu, he⟩ := mem_iUnion.1 hmem
        rw [← hDe j hu] at he
        obtain ⟨rfl, rfl⟩ := P.plane_eq_plane_iff.1 (X.homeo.symm.injective he)
        rw [mem_closedBall_zero_iff] at hu
        linarith
      · refine IsPreconnected.subset_connectedComponent
          ((isPreconnected_Icc (a := (1 : ℝ)) (b := 3)).image
            (fun s : ℝ => G.toFun (D i (s • z))) ?_)
          ⟨1, by norm_num, by simp [hxz]⟩ ⟨3, by norm_num, rfl⟩
        exact G.continuousOn_toFun.comp ((hD i).continuous.comp
          (continuous_id.smul continuous_const)).continuousOn hseg
    · refine ⟨x, ?_, mem_connectedComponent⟩
      intro hmem
      obtain ⟨j, u, hu, he⟩ := mem_iUnion.1 hmem
      exact hp ⟨j, u, (P.plane_eq j u hu).trans (congrArg X.homeo he)⟩
  refine homeomorphPreserves_of_forall_component fun y => ?_
  obtain ⟨x, hx, hxy⟩ : ∃ x ∈ S.body, G.toFun x ∈ connectedComponent y := by
    by_cases hy : y ∈ T.body
    · obtain ⟨x, hx, rfl⟩ := G.image_body.symm ▸ hy
      exact ⟨x, hx, mem_connectedComponent⟩
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hy)
    have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hbody : T.disc j 1 ∈ T.body := disc_mem_body_of_mem_sphere j h1
    obtain ⟨x, hx, he⟩ := G.image_body.symm ▸ hbody
    refine ⟨x, hx, he ▸ ?_⟩
    exact ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _
      (T.continuousOn_disc j)).subset_connectedComponent
      (mem_image_of_mem _ (ball_subset_closedBall hz))
      (mem_image_of_mem _ (sphere_subset_closedBall h1))
  obtain ⟨x', hx', hxx'⟩ := key x hx
  obtain ⟨p, hp, -⟩ := P.exists_topPoint G.ne sp
  obtain ⟨Q, hQ, hQ0, hQU, hQd, hQo⟩ := exists_positive_plane X.surface (x := X.homeo x')
    ((X.homeo.isOpenMap _ (isOpen_openBody S)).mem_nhds (mem_image_of_mem _ hx'))
  have hQb : ∀ v, X.homeo.symm (Q v) ∈ S.openBody := fun v => by
    obtain ⟨w, hw, he⟩ := hQU v
    rw [← he, X.homeo.symm_apply_apply]
    exact hw
  have hout : ∀ v, Q v ∉ X.disc a '' closedBall 0 1 ∪ X.disc b '' closedBall 0 1 := fun v => by
    rintro (⟨w, hw, he⟩ | ⟨w, hw, he⟩) <;>
      exact hQb v (mem_iUnion.2 ⟨_, w, hw, by
        rw [← he]
        exact (X.homeo.symm_apply_apply _).symm⟩)
  have hsub : S.openBody ⊆ S.body := compl_subset_compl.2
    (iUnion_mono fun i => image_mono ball_subset_closedBall)
  let φ : ℂ → S.surface.carrier := X.homeo.symm ∘ Q ∘ planeEquiv
  have hQc : Continuous (Q ∘ planeEquiv) := hQ.continuous.comp planeEquiv.continuous
  have hφc : Continuous φ := X.homeo.symm.continuous.comp hQc
  have hQz : Surface.PreservesOrientationAt X.surface.orientation (Q ∘ planeEquiv) 0 :=
    Surface.preservesOrientationAt_of_preservesAt hQ.continuous
      ((map_zero planeEquiv).symm ▸ hQd.mdifferentiableAt (by simp))
      ((map_zero planeEquiv).symm ▸ hQo)
  have hφo : Surface.PreservesOrientationAt S.surface.orientation φ 0 :=
    hQz.comp_homeomorph hQc.continuousAt
      (X.preserves.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint)
  have hb : ∀ v, φ v ∈ S.body := fun v => hsub (hQb _)
  refine ⟨G.toFun ∘ φ, univ, 0, isOpen_univ, trivial,
    (G.continuousOn_toFun.comp hφc.continuousOn fun v _ => hb v), ?_, ?_,
    G.preserves φ 0 (hQb _) hφc.continuousAt hφo,
    (P.preservesOrientationAt_topPoint G.ne sp hp hQc.continuousAt (hout _) hQz).congr
      (Eventually.of_forall fun v => sp.injective_topMap ?_)⟩
  · intro u _ v _ h
    rcases (G.toFun_eq_iff _ (hb u) _ (hb v)).1 h with h | ⟨w, hw, h1, -⟩ | ⟨w, hw, h1, -⟩
    · exact planeEquiv.injective (hQ.injective (X.homeo.symm.injective h))
    · exact absurd (show φ u ∈ ⋃ i, S.disc i '' closedBall 0 1 from
        mem_iUnion.2 ⟨a, w, sphere_subset_closedBall hw, h1.symm⟩) (hQb _)
    · exact absurd (show φ v ∈ ⋃ i, S.disc i '' closedBall 0 1 from
        mem_iUnion.2 ⟨a, w, sphere_subset_closedBall hw, h1.symm⟩) (hQb _)
  · show G.toFun (X.homeo.symm (Q (planeEquiv 0))) ∈ connectedComponent y
    rw [map_zero, hQ0, X.homeo.symm_apply_apply, connectedComponent_eq hxy]
    exact hxx'
  · show sp.topMap (p (Q (planeEquiv v))) = sp.topMap (F (G.toFun (φ v)))
    rw [hF _ (hb v), show X.homeo (φ v) = Q (planeEquiv v) from X.homeo.apply_symm_apply _,
      hp _ fun h => hout _ (h.imp (fun h => image_mono ball_subset_closedBall h)
        fun h => image_mono ball_subset_closedBall h)]

/-- The discs which stay are smooth in the top. -/
theorem isLocalDiffeomorphAt_top_disc (F : T.surface.carrier ≃ₜ sp.top.carrier)
    (hF : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      sp.topMap (F (T.disc j z)) = P.toAmbient G.ne (X.disc (G.keep j) z, 1))
    (j : T.index) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 2)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (F ∘ T.disc j) z := by
  obtain ⟨ha, hb⟩ := keep_ne_glued G j
  let f : EuclideanSpace ℝ (Fin 2) → sp.top.carrier := F ∘ T.disc j ∘ planeEquiv.symm
  let Q : EuclideanSpace ℝ (Fin 2) → X.surface.carrier := P.plane (G.keep j) ∘ planeEquiv.symm
  have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
  have hev : ∀ᶠ u in 𝓝 (planeEquiv z), planeEquiv.symm u ∈ ball (0 : ℂ) 1 :=
    planeEquiv.symm.continuous.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (by rwa [planeEquiv.symm_apply_apply]))
  have hQd : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ Q (planeEquiv z) :=
    IsLocalDiffeomorphAt.comp (𝓡 2) X.surface.carrier
      (planeEquiv.symm.toDiffeomorph.isLocalDiffeomorph _)
      (P.smooth_plane _ (by
        show planeEquiv.symm (planeEquiv z) ∈ _
        rwa [planeEquiv.symm_apply_apply]))
  have hfd : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f (planeEquiv z) :=
    (P.site G.ne).isLocalDiffeomorphAt_top sp hQd
      (Eventually.of_forall fun u => (show (1 / 8 : ℝ) ≤ 1 by norm_num).trans_eq
        (P.footSq_plane_of_ne G.ne ha hb _).symm)
      (F.continuous.continuousAt.comp (ContinuousAt.comp
        ((T.continuousOn_disc j).continuousAt (mem_of_superset (isOpen_ball.mem_nhds
          (by rwa [planeEquiv.symm_apply_apply])) ball_subset_closedBall))
        planeEquiv.symm.continuous.continuousAt))
      (hev.mono fun u hu => (hF j _ (ball_subset_closedBall hu)).trans
        (P.toAmbient_top_keep G j (ball_subset_closedBall hu)))
  refine IsLocalDiffeomorphAt.congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp (𝓡 2) sp.top.carrier
      (planeEquiv.toDiffeomorph.isLocalDiffeomorph z) hfd) (Eventually.of_forall fun w => ?_)
  show F (T.disc j w) = F (T.disc j (planeEquiv.symm (planeEquiv w)))
  rw [planeEquiv.symm_apply_apply]

end DiscPlanes

end BordismPresentation.ModularFunctor

end
