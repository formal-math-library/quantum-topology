/-
The top of the space of a handle as a quotient of the top of the cylinder.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Cylinder
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.TopPoints

/-!
# The points of the space of a handle and of its top

The space of the handle is a quotient of the cylinder.  Outside the two glued open discs the top
of the cylinder maps onto the top of the space of the handle and identifies just the corresponding
points of the two rims.  Off the closed discs the map is injective; it preserves orientation
there, as is seen where the top is flat and carried along connected sets.

## Main results

* `BordismPresentation.ModularFunctor.DiscPlanes.exists_cylinderMap`: the map of the cylinder.
* `BordismPresentation.ModularFunctor.DiscPlanes.exists_topPoint`: the map of its top.
* `BordismPresentation.ModularFunctor.DiscPlanes.preservesOrientationAt_topPoint`: it preserves
  orientation off the closed discs.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Topology BordismB BordismB.ParametrizedSurface
open Surface.CircleDomain (planeEquiv)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- An injective map on an open set of a surface that preserves orientation on one plane about a
point of a preconnected subset preserves it at every point of the subset. -/
theorem preservesOrientationAt_comp_of_preconnected {M N : ClosedOrientedManifold 2}
    {p : M.carrier → N.carrier} {O : Set M.carrier} (hO : IsOpen O) (hc : ContinuousOn p O)
    (hi : InjOn p O) {K : Set M.carrier} (hK : IsPreconnected K) (hKO : K ⊆ O) {Q : ℂ → M.carrier}
    (hQ : IsOpenEmbedding Q) (hQK : Q 0 ∈ K)
    (hQo : Surface.PreservesOrientationAt M.orientation Q 0)
    (hQp : Surface.PreservesOrientationAt N.orientation (p ∘ Q) 0) {φ : ℂ → M.carrier} {z : ℂ}
    (hφc : ContinuousAt φ z) (hφK : φ z ∈ K)
    (hφ : Surface.PreservesOrientationAt M.orientation φ z) :
    Surface.PreservesOrientationAt N.orientation (p ∘ φ) z := by
  -- a positive plane inside `O` about each of its points
  have plane : ∀ x ∈ O, ∃ D : ℂ → M.carrier, IsOpenEmbedding D ∧ range D ⊆ O ∧ D 0 = x ∧
      ∀ w, Surface.PreservesOrientationAt M.orientation D w := by
    intro x hx
    obtain ⟨P, hP, hP0, hPU, hPd, hPo⟩ := exists_positive_plane M (hO.mem_nhds hx)
    have hD : IsOpenEmbedding (P ∘ planeEquiv) :=
      hP.comp planeEquiv.toHomeomorph.isOpenEmbedding
    have h0 : Surface.PreservesOrientationAt M.orientation (P ∘ planeEquiv) 0 :=
      Surface.preservesOrientationAt_of_preservesAt hP.continuous
        ((map_zero planeEquiv).symm ▸ hPd.mdifferentiableAt (by simp))
        ((map_zero planeEquiv).symm ▸ hPo)
    exact ⟨P ∘ planeEquiv, hD, range_subset_iff.2 fun w => hPU _, by simpa using hP0, fun w =>
      BordismPresentation.preservesOrientationAt_of_isPreconnected finrank_euclideanSpace_fin
        isOpen_univ hD.continuous.continuousOn hD.injective.injOn isPreconnected_univ
        (subset_refl _) (mem_univ 0) h0 (mem_univ w)⟩
  -- one positive map at a point decides for every plane
  have move : ∀ {D : ℂ → M.carrier} {U : Set ℂ} {w : ℂ} {E : ℂ → M.carrier} {v : ℂ},
      IsOpen U → ContinuousOn D U → InjOn D U → w ∈ U → IsOpenEmbedding E →
      D w = E v → Surface.PreservesOrientationAt M.orientation D w →
      Surface.PreservesOrientationAt M.orientation E v →
      Surface.PreservesOrientationAt N.orientation (p ∘ E) v →
      Surface.PreservesOrientationAt N.orientation (p ∘ D) w := by
    intro D U w E v hU hDc hDi hw hE e hDo hEo hEp
    let Φ := hE.toOpenPartialHomeomorph E
    set W : Set ℂ := U ∩ D ⁻¹' range E
    have hW : IsOpen W := hDc.isOpen_inter_preimage hU hE.isOpen_range
    have hwW : w ∈ W := ⟨hw, v, e.symm⟩
    have hsrc : range E ⊆ Φ.target := by simp [Φ]
    set τ : ℂ → ℂ := Φ.symm ∘ D
    have hτ : ∀ u ∈ W, E (τ u) = D u := fun u hu => Φ.right_inv (hsrc hu.2)
    have hτw : τ w = v := hE.injective ((hτ w hwW).trans e)
    have hτc : ContinuousOn τ W :=
      Φ.symm.continuousOn.comp (hDc.mono inter_subset_left) fun u hu => hsrc hu.2
    have hτi : InjOn τ W := fun u hu u' hu' h =>
      hDi hu.1 hu'.1 (by rw [← hτ u hu, ← hτ u' hu', h])
    have hev : E ∘ τ =ᶠ[𝓝 w] D := by
      filter_upwards [hW.mem_nhds hwW] with u hu using hτ u hu
    have hop : IsOrientationPreservingAt τ w :=
      (BordismPresentation.preservesOrientationAt_comp_iff (hτw ▸ hEo) hW hτc hτi hwW).1
        (hDo.congr hev.symm)
    refine ((show Surface.PreservesOrientationAt N.orientation (p ∘ E) (τ w) from
      hτw.symm ▸ hEp).comp_right hop).congr ?_
    filter_upwards [hev] with u hu using congrArg p hu
  choose! D hD hDO hD0 hDo using plane
  have along : ∀ x ∈ O, ∀ u v, Surface.PreservesOrientationAt N.orientation (p ∘ D x) u →
      Surface.PreservesOrientationAt N.orientation (p ∘ D x) v := fun x hx u v h =>
    BordismPresentation.preservesOrientationAt_of_isPreconnected finrank_euclideanSpace_fin
      isOpen_univ (hc.comp (hD x hx).continuous.continuousOn fun w _ => hDO x hx ⟨w, rfl⟩)
      (hi.comp (hD x hx).injective.injOn fun w _ => hDO x hx ⟨w, rfl⟩) isPreconnected_univ
      (subset_refl _) (mem_univ u) h (mem_univ v)
  set A : Set M.carrier :=
    {x | x ∈ O ∧ Surface.PreservesOrientationAt N.orientation (p ∘ D x) 0}
  have same : ∀ x ∈ O, ∀ y ∈ range (D x), y ∈ A ↔ x ∈ A := by
    rintro x hx _ ⟨v, rfl⟩
    have hy : D x v ∈ O := hDO x hx ⟨v, rfl⟩
    constructor
    · rintro ⟨-, h⟩
      exact ⟨hx, along x hx v 0 (move isOpen_univ (hD x hx).continuous.continuousOn
        (hD x hx).injective.injOn (mem_univ v) (hD _ hy) (hD0 _ hy).symm (hDo x hx v)
        (hDo _ hy 0) h)⟩
    · rintro ⟨-, h⟩
      exact ⟨hy, move isOpen_univ (hD _ hy).continuous.continuousOn
        (hD _ hy).injective.injOn (mem_univ 0) (hD x hx) (hD0 _ hy) (hDo _ hy 0) (hDo x hx v)
        (along x hx 0 v h)⟩
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun x hx =>
    mem_of_superset ((hD x hx.1).isOpen_range.mem_nhds ⟨0, hD0 x hx.1⟩)
      fun y hy => (same x hx.1 y hy).2 hx
  have hB : IsOpen (O \ A) := isOpen_iff_mem_nhds.2 fun x hx =>
    mem_of_superset ((hD x hx.1).isOpen_range.mem_nhds ⟨0, hD0 x hx.1⟩)
      fun y hy => ⟨hDO x hx.1 hy, fun h => hx.2 ((same x hx.1 y hy).1 h)⟩
  have hQA : Q 0 ∈ A := ⟨hKO hQK, move isOpen_univ (hD _ (hKO hQK)).continuous.continuousOn
    (hD _ (hKO hQK)).injective.injOn (mem_univ 0) hQ (hD0 _ (hKO hQK)) (hDo _ (hKO hQK) 0)
    hQo hQp⟩
  have hzA : φ z ∈ A := hK.subset_left_of_subset_union hA hB disjoint_sdiff_right
    (fun x hx => by by_cases h : x ∈ A; exacts [Or.inl h, Or.inr ⟨hKO hx, h⟩])
    ⟨Q 0, hQK, hQA⟩ hφK
  -- the map `φ` factors through a chart by a map of local degree one
  obtain ⟨L, hL, hg⟩ := hφ
  let L₁ : ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := L
  let ψ := extChartAt (𝓡 2) (φ z)
  let g : ℂ → ℂ := fun w => L₁.symm (ψ (φ w))
  let E : ℂ → M.carrier := fun u => ψ.symm (L₁ u)
  have hL₁ : Continuous L₁ := L₁.toContinuousLinearEquiv.continuous
  have hsrc : φ z ∈ ψ.source := mem_extChartAt_source (φ z)
  set V : Set ℂ := L₁ ⁻¹' ψ.target
  have hV : IsOpen V := (isOpen_extChartAt_target (φ z)).preimage hL₁
  have hgz : g z ∈ V := by simpa [V, g] using ψ.map_source hsrc
  have hEc : ContinuousOn E V :=
    (continuousOn_extChartAt_symm (φ z)).comp hL₁.continuousOn fun u hu => hu
  have hEi : InjOn E V := fun u hu v hv h => L₁.injective (ψ.symm.injOn hu hv h)
  have hEz : E (g z) = φ z := by simpa [E, g] using ψ.left_inv hsrc
  have hEo : Surface.PreservesOrientationAt M.orientation E (g z) := by
    suffices ∀ q (A : ℂ ≃ₗ[ℝ] TangentSpace (𝓡 2) q), E (g z) = q →
        _root_.Orientation.reindex ℝ (TangentSpace (𝓡 2) q)
            ((finCongr Complex.finrank_real_complex.symm).trans (finCongr A.finrank_eq))
            (_root_.Orientation.map (Fin 2) A Complex.orientation) = M.orientation.toFun q →
        IsOrientationPreservingAt (fun u => A.symm (extChartAt (𝓡 2) q (E u))) (g z) →
        Surface.PreservesOrientationAt M.orientation E (g z) from
      this (φ z) L hEz hL ((isOrientationPreservingAt_id (g z)).congr (by
        filter_upwards [hV.mem_nhds hgz] with u hu
        show u = L₁.symm (ψ (ψ.symm (L₁ u)))
        rw [ψ.right_inv hu, L₁.symm_apply_apply]))
    rintro q A rfl h1 h2
    exact ⟨A, h1, h2⟩
  have hEp : Surface.PreservesOrientationAt N.orientation (p ∘ E) (g z) :=
    move hV hEc hEi hgz (hD _ hzA.1) (hEz.trans (hD0 _ hzA.1).symm) hEo (hDo _ hzA.1 0) hzA.2
  refine (hEp.comp_right hg).congr ?_
  filter_upwards [hφc.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 2) (φ z))] with w hw
  show p (ψ.symm (L₁ (L₁.symm (ψ (φ w))))) = p (φ w)
  rw [L₁.apply_symm_apply, ψ.left_inv hw]

namespace HandleSite

variable {K : HandleSite} (sp : K.SpaceBordism)

/-- The incoming end is the bottom of the slab. -/
theorem SpaceBordism.incl_inEnd (x : K.surface.carrier) :
    sp.incl (sp.bordism.inEnd x) = K.slabMap (-1, x) := by
  refine (sp.incl_inCollar (Manifold.halfLineMk 0, x) ?_).trans ?_
  · simpa [Manifold.halfLineMk] using sp.width_pos
  · simp [bottom, Manifold.halfLineMk]

/-- The outgoing end is the top. -/
theorem SpaceBordism.incl_outEnd (y : sp.top.carrier) :
    sp.incl (sp.bordism.outEnd y) = sp.topMap y := by
  refine (sp.incl_outCollar (Manifold.halfLineMk 0, y) ?_).trans ?_
  · simpa [Manifold.halfLineMk] using sp.width_pos
  · simpa [Manifold.halfLineMk] using K.move_zero (sp.topMap y)

/-- The top is in the space of the handle. -/
theorem SpaceBordism.topMap_mem (y : sp.top.carrier) : sp.topMap y ∈ K.space :=
  sp.range_incl ▸ ⟨_, sp.incl_outEnd y⟩

end HandleSite

variable {S : ParametrizedSurface} {a b : S.index} {X : SmoothModel S}

namespace DiscPlanes

variable (P : DiscPlanes X) (hab : a ≠ b)

/-- Where the top is flat the cylinder reaches it at the height `-1/2`. -/
theorem toAmbient_top_of_flat {x : X.surface.carrier}
    (h : 1 / 8 ≤ (P.site hab).footSq (P.moved a b 1 x)) :
    P.toAmbient hab (x, 1) = (P.site hab).slabMap (-(1 / 2), P.moved a b 1 x) := by
  rw [toAmbient, P.cylinder_top, topLevel_of_ge h]
  exact (P.site hab).place_of_neg (show (-(1 / 2) : ℝ) < 0 by norm_num)

variable (sp : (P.site hab).SpaceBordism)

/-- **The space of the handle is a quotient of the cylinder**, with the incoming end at the
bottom. -/
theorem exists_cylinderMap : ∃ q : X.surface.carrier × ℝ → sp.bordism.carrier,
    (∀ p ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1,
      sp.incl (q p) = P.toAmbient hab p) ∧
    ContinuousOn q (univ ×ˢ Icc 0 1) ∧ SurjOn q (univ ×ˢ Icc 0 1) univ ∧
    (∀ p ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1,
      ∀ p' ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1,
        q p = q p' ↔ p = p' ∨
          p.2 = 1 ∧ p'.2 = 1 ∧ (CapPair X a b p.1 p'.1 ∨ CapPair X a b p'.1 p.1)) ∧
    ∀ x, q (x, 0) = sp.bordism.inEnd x := by
  classical
  let q : X.surface.carrier × ℝ → sp.bordism.carrier := fun p =>
    if h : ∃ w, sp.incl w = P.toAmbient hab p then h.choose else sp.bordism.inEnd p.1
  have hq : ∀ p ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1,
      sp.incl (q p) = P.toAmbient hab p := fun p hp => by
    have h : ∃ w, sp.incl w = P.toAmbient hab p := by
      show P.toAmbient hab p ∈ range sp.incl
      rw [sp.range_incl, ← P.image_toAmbient]
      exact mem_image_of_mem _ hp
    simp only [q, dif_pos h]
    exact h.choose_spec
  refine ⟨q, hq, (sp.continuous_incl.isClosedEmbedding
    sp.injective_incl).isInducing.continuousOn_iff.2 ((P.continuousOn_toAmbient hab).congr hq),
    fun w _ => ?_, fun p hp p' hp' => ?_, fun x => sp.injective_incl ?_⟩
  · obtain ⟨p, hp, he⟩ := (P.image_toAmbient hab).symm ▸ sp.range_incl ▸ mem_range_self w
    exact ⟨p, hp, sp.injective_incl ((hq p hp).trans he)⟩
  · rw [← sp.injective_incl.eq_iff, hq p hp, hq p' hp', P.toAmbient_eq_iff hab hp hp']
  · refine ((hq _ ⟨trivial, left_mem_Icc.2 zero_le_one⟩).trans ?_).trans (sp.incl_inEnd x).symm
    simp only [toAmbient, cylinder, projIcc_left, zero_mul, add_zero]
    refine ((P.site hab).place_of_neg (show (-1 : ℝ) < 0 by norm_num)).trans ?_
    exact congrArg (fun h : X.surface.carrier ≃ₜ X.surface.carrier =>
      (P.site hab).slabMap (-1, h x)) (P.moved_zero a b)

/-- **The top of the cylinder outside the two open discs maps onto the top**, and two points
have one image only if they correspond on the two rims. -/
theorem exists_topPoint : ∃ p : X.surface.carrier → sp.top.carrier,
    (∀ x ∈ (X.disc a '' ball 0 1 ∪ X.disc b '' ball 0 1)ᶜ,
      sp.topMap (p x) = P.toAmbient hab (x, 1)) ∧
    ContinuousOn p (X.disc a '' ball 0 1 ∪ X.disc b '' ball 0 1)ᶜ ∧
    SurjOn p (X.disc a '' ball 0 1 ∪ X.disc b '' ball 0 1)ᶜ univ ∧
    ∀ x ∈ (X.disc a '' ball 0 1 ∪ X.disc b '' ball 0 1)ᶜ,
      ∀ y ∈ (X.disc a '' ball 0 1 ∪ X.disc b '' ball 0 1)ᶜ,
        p x = p y ↔ x = y ∨ CapPair X a b x y ∨ CapPair X a b y x := by
  classical
  set A : Set X.surface.carrier := (X.disc a '' ball 0 1 ∪ X.disc b '' ball 0 1)ᶜ
  have hK : ∀ x : X.surface.carrier,
      (x, (1 : ℝ)) ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1 := fun x =>
    ⟨trivial, right_mem_Icc.2 zero_le_one⟩
  have hrange : ∀ x ∈ A, P.toAmbient hab (x, 1) ∈ range sp.topMap := fun x hx => by
    rw [sp.range_topMap]
    exact (P.level_toAmbient_eq_zero_iff hab (hK x).2).2 ⟨rfl, hx⟩
  have hne : X.disc a 1 ∈ A := by
    rintro (⟨w, hw, he⟩ | ⟨w, hw, he⟩) <;>
      have := ((X.disc_eq_iff (ball_subset_closedBall hw) (by simp)).1 he).2 <;>
      rw [this] at hw <;> simp at hw
  have : Nonempty sp.top.carrier := let ⟨y, _⟩ := hrange _ hne; ⟨y⟩
  refine ⟨fun x => invFun sp.topMap (P.toAmbient hab (x, 1)), ?_, ?_, ?_, ?_⟩
  · exact fun x hx => invFun_eq (hrange x hx)
  · refine (sp.contMDiff_topMap.continuous.isClosedEmbedding
      sp.injective_topMap).isInducing.continuousOn_iff.2
        (((P.continuousOn_toAmbient hab).comp (continuous_id.prodMk continuous_const).continuousOn
          fun x _ => hK x).congr fun x hx => invFun_eq (hrange x hx))
  · rintro y -
    obtain ⟨⟨x, s⟩, hxs, he⟩ := (P.image_toAmbient hab).symm ▸ sp.topMap_mem y
    have h0 : (P.site hab).level (P.toAmbient hab (x, s)) = 0 := by
      rw [he]
      have := mem_range_self (f := sp.topMap) y
      rw [sp.range_topMap] at this
      exact this
    obtain ⟨hs, hx⟩ := (P.level_toAmbient_eq_zero_iff hab hxs.2).1 h0
    obtain rfl : s = 1 := hs
    exact ⟨x, hx, sp.injective_topMap ((invFun_eq (hrange x hx)).trans he)⟩
  · intro x hx y hy
    rw [← sp.injective_topMap.eq_iff, invFun_eq (hrange x hx), invFun_eq (hrange y hy),
      P.toAmbient_eq_iff hab (hK x) (hK y)]
    simp

/-- **Off the two closed discs the top map preserves orientation.** -/
theorem preservesOrientationAt_topPoint {p : X.surface.carrier → sp.top.carrier}
    (hp : ∀ x ∈ (X.disc a '' ball 0 1 ∪ X.disc b '' ball 0 1)ᶜ,
      sp.topMap (p x) = P.toAmbient hab (x, 1)) {φ : ℂ → X.surface.carrier} {z : ℂ}
    (hφc : ContinuousAt φ z)
    (hφz : φ z ∉ X.disc a '' closedBall 0 1 ∪ X.disc b '' closedBall 0 1)
    (hφ : Surface.PreservesOrientationAt X.surface.orientation φ z) :
    Surface.PreservesOrientationAt sp.top.orientation (p ∘ φ) z := by
  let K := P.site hab
  set O : Set X.surface.carrier := (X.disc a '' closedBall 0 1 ∪ X.disc b '' closedBall 0 1)ᶜ
  have hOA : O ⊆ (X.disc a '' ball 0 1 ∪ X.disc b '' ball 0 1)ᶜ :=
    compl_subset_compl.2 (union_subset_union (image_mono ball_subset_closedBall)
      (image_mono ball_subset_closedBall))
  have hclosed : ∀ i, IsClosed (X.disc i '' closedBall 0 1) := fun i =>
    ((isCompact_closedBall 0 1).image_of_continuousOn
      (X.homeo.continuous.comp_continuousOn (S.continuousOn_disc i))).isClosed
  have hO : IsOpen O := ((hclosed a).union (hclosed b)).isOpen_compl
  have hpc : ContinuousOn p O :=
    (sp.contMDiff_topMap.continuous.isClosedEmbedding
      sp.injective_topMap).isInducing.continuousOn_iff.2
        (((P.continuousOn_toAmbient hab).comp (continuous_id.prodMk continuous_const).continuousOn
          fun x _ => ⟨trivial, right_mem_Icc.2 zero_le_one⟩).congr fun x hx => hp x (hOA hx))
  have hpi : InjOn p O := by
    intro x hx y hy h
    have h' := congrArg sp.topMap h
    rw [hp x (hOA hx), hp y (hOA hy), P.toAmbient_eq_iff hab
      ⟨trivial, right_mem_Icc.2 zero_le_one⟩ ⟨trivial, right_mem_Icc.2 zero_le_one⟩] at h'
    rcases h' with h' | ⟨-, -, ⟨w, hw, e, -⟩ | ⟨w, hw, e, -⟩⟩
    · exact congrArg Prod.fst h'
    · exact absurd (Or.inl ⟨w, hw, e.symm⟩) hx
    · exact absurd (Or.inl ⟨w, hw, e.symm⟩) hy
  -- every point is joined in `O` to one over which the top is flat
  obtain ⟨C, hC, hCO, hzC, x₁, hx₁C, hx₁⟩ : ∃ C : Set X.surface.carrier, IsPreconnected C ∧
      C ⊆ O ∧ φ z ∈ C ∧ ∃ x ∈ C, 1 ≤ K.footSq (P.moved a b 1 x) := by
    by_cases h : ∃ i, (i = a ∨ i = b) ∧ φ z ∈ range (P.plane i)
    · obtain ⟨i, hi, u, hu⟩ := h
      have h1 : 1 < ‖u‖ := not_le.1 fun h => hφz <| by
        rw [← hu, P.plane_eq i u (mem_closedBall_zero_iff.2 h)]
        rcases hi with rfl | rfl
        · exact Or.inl ⟨u, mem_closedBall_zero_iff.2 h, rfl⟩
        · exact Or.inr ⟨u, mem_closedBall_zero_iff.2 h, rfl⟩
      have hseg : ∀ s ∈ Icc (1 : ℝ) 3, P.plane i (s • u) ∈ O := by
        intro s hs hmem
        have hn : 1 < ‖s • u‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.1])]
          nlinarith [hs.1]
        rcases hmem with ⟨w, hw, he⟩ | ⟨w, hw, he⟩ <;> rw [← P.plane_eq _ w hw] at he <;>
          rw [← (P.plane_eq_plane_iff.1 he).2] at hn <;>
          linarith [mem_closedBall_zero_iff.1 hw]
      refine ⟨(fun s : ℝ => P.plane i (s • u)) '' Icc 1 3, isPreconnected_Icc.image _
        ((P.isOpenEmbedding_plane i).continuous.comp
          (continuous_id.smul continuous_const)).continuousOn,
        image_subset_iff.2 hseg, ⟨1, by norm_num, by simp [hu]⟩, _,
        ⟨3, by norm_num, rfl⟩, ?_⟩
      have h3 : ‖(3 : ℝ) • u‖ = 3 * ‖u‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      rw [P.moved_plane hi, P.footSq_plane hab hi, shrink,
        shrinkBump_of_ge (show 2 ≤ ‖(3 : ℝ) • u‖ by linarith)]
      simp
      nlinarith
    · have hn : ∀ {i}, i = a ∨ i = b → P.moved a b 1 (φ z) ∉ range (P.plane i) :=
        fun hi ⟨ζ, hζ⟩ => by
          obtain ⟨w, rfl⟩ := (isPlaneMotion_shrink.bijective 1).2 ζ
          exact h ⟨_, hi, w, (P.moved a b 1).injective ((P.moved_plane hi 1 w).trans hζ)⟩
      exact ⟨{φ z}, isPreconnected_singleton, singleton_subset_iff.2 hφz, rfl, _, rfl,
        (P.footSq_of_notMem hab (hn (Or.inl rfl)) (hn (Or.inr rfl))).ge⟩
  -- a positive plane over the flat part
  set U : Set X.surface.carrier := (⋃ c, K.disc c '' closedBall 0 (2 / 5))ᶜ
  have hU : IsOpen U := (isClosed_iUnion_of_finite fun c =>
    ((isCompact_closedBall _ _).image (K.isOpenEmbedding_disc c).continuous).isClosed).isOpen_compl
  have hflat : ∀ x ∈ U, 1 / 8 ≤ K.footSq x := by
    intro x hx
    by_cases h : ∃ c, x ∈ range (K.disc c)
    · obtain ⟨c, v, rfl⟩ := h
      rw [K.footSq_disc]
      have : ¬‖v‖ ≤ 2 / 5 := fun h => hx (mem_iUnion.2 ⟨c, v, mem_closedBall_zero_iff.2 h, rfl⟩)
      nlinarith [not_le.1 this]
    · rw [K.footSq_of_notMem (not_exists.1 h)]
      norm_num
  have hxU : P.moved a b 1 x₁ ∈ U := fun hmem => by
    obtain ⟨c, v, hv, he⟩ := mem_iUnion.1 hmem
    rw [← he, K.footSq_disc] at hx₁
    nlinarith [norm_nonneg v, mem_closedBall_zero_iff.1 hv]
  obtain ⟨R, hR, hR0, hRU, hRd, hRo⟩ := exists_positive_plane X.surface
    ((hU.inter ((P.moved a b 1).isOpenMap _ hO)).mem_nhds
      ⟨hxU, mem_image_of_mem _ (hCO hx₁C)⟩)
  have hRO : ∀ v, (P.moved a b 1).symm (R v) ∈ O := fun v => by
    obtain ⟨w, hw, he⟩ := (hRU v).2
    rw [← he, Homeomorph.symm_apply_apply]
    exact hw
  have hmove : X.surface.orientation.HomeomorphPreserves X.surface.orientation
      (P.moved a b 1).symm :=
    (Manifold.Orientation.homeomorphPreserves_of_family
      (P.continuous_moved a b) (P.moved_zero a b)).symm_of_isInteriorPoint
        fun _ _ => BoundarylessManifold.isInteriorPoint
  refine preservesOrientationAt_comp_of_preconnected hO hpc hpi hC hCO
    (Q := (P.moved a b 1).symm ∘ R ∘ planeEquiv)
    ((P.moved a b 1).symm.isOpenEmbedding.comp
      (hR.comp planeEquiv.toHomeomorph.isOpenEmbedding))
    ?_ ?_ ?_ hφc hzC hφ
  · simpa [hR0] using hx₁C
  · exact (Surface.preservesOrientationAt_of_preservesAt hR.continuous
      ((map_zero planeEquiv).symm ▸ hRd.mdifferentiableAt (by simp))
      ((map_zero planeEquiv).symm ▸ hRo)).comp_homeomorph
        (hR.continuous.comp planeEquiv.continuous).continuousAt hmove
  · refine K.preservesOrientationAt_top sp hRd hRo (fun v => hflat _ (hRU v).1)
      (f := p ∘ (P.moved a b 1).symm ∘ R)
      (hpc.comp_continuous ((P.moved a b 1).symm.continuous.comp hR.continuous) hRO) fun v => ?_
    show sp.topMap (p ((P.moved a b 1).symm (R v))) = _
    rw [hp _ (hOA (hRO v)), P.toAmbient_top_of_flat hab (by
      rw [Homeomorph.apply_symm_apply]
      exact hflat _ (hRU v).1), Homeomorph.apply_symm_apply]

end DiscPlanes

end BordismPresentation.ModularFunctor

end
