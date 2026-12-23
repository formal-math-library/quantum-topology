/-
Gluings are unique, and two glued standard spheres are a standard sphere.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.HoledSphere
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Twist.Orientation
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Existence

/-!
# Glued spheres

A gluing determines the glued surface up to a homeomorphism which respects the discs: the surface
is a quotient of the one which is glued, and each cap is filled in by its parametrisation.  So
standard spheres with `n + 1` and with three holes, glued at the last hole of the first and the
first hole of the second, give a standard sphere with `n + 2` holes which has the halves of the
parts in its halves.

## Main results

* `FarTopology.ConformalBlocks.Separation.exists_isDiscHomeo_of_gluing`: gluings are unique.
* `FarTopology.ConformalBlocks.Separation.exists_standardSphere_of_gluing`: the glued spheres.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface Metric Set Function Filter

noncomputable section

namespace FarTopology.ConformalBlocks.Separation

variable {S S' T T' : ParametrizedSurface}

/-- A point of a disc lies on the surface only on the circle. -/
theorem mem_sphere_of_disc_mem_body {i : S.index} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (h : S.disc i z ∈ S.body) : z ∈ sphere (0 : ℂ) 1 := by
  rw [← sphere_union_ball] at hz
  exact hz.resolve_right fun hb => h (mem_iUnion.2 ⟨i, z, hb, rfl⟩)

/-- The circles lie on the surface. -/
theorem disc_mem_body {i : S.index} {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    S.disc i w ∈ S.body := fun h => by
  obtain ⟨j, v, hv, e⟩ := mem_iUnion.1 h
  obtain rfl : j = i := by
    by_contra hne
    exact (S.disjoint_disc hne).ne_of_mem (mem_image_of_mem _ (ball_subset_closedBall hv))
      (mem_image_of_mem _ (sphere_subset_closedBall hw)) e
  obtain rfl := S.injOn_disc j (ball_subset_closedBall hv) (sphere_subset_closedBall hw) e
  rw [mem_sphere_zero_iff_norm] at hw
  rw [mem_ball_zero_iff] at hv
  exact hv.ne hw

/-- The surface is compact. -/
theorem isCompact_body : IsCompact S.body := by
  obtain ⟨D, hD, hDe, -⟩ := BordismPresentation.ModularFunctor.exists_extendedDiscs S
  exact ((isOpen_iUnion fun i => by
    rw [← image_congr fun z hz => hDe i (ball_subset_closedBall hz)]
    exact (hD i).isOpenMap _ isOpen_ball).isClosed_compl :
      IsClosed (⋃ i, S.disc i '' ball 0 1)ᶜ).isCompact

/-- The inside of the surface is open and reaches every point of the surface. -/
theorem body_subset_closure_openBody : IsOpen S.openBody ∧ S.body ⊆ closure S.openBody := by
  obtain ⟨D, hD, hDe, hdisj⟩ := BordismPresentation.ModularFunctor.exists_extendedDiscs S
  refine ⟨((isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (S.continuousOn_disc i)).isClosed) :
      IsClosed (⋃ i, S.disc i '' closedBall 0 1)).isOpen_compl, fun x hx => ?_⟩
  by_cases h : x ∈ S.openBody
  · exact subset_closure h
  obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 h : x ∈ ⋃ i, S.disc i '' closedBall 0 1)
  have hw := mem_sphere_zero_iff_norm.1 (mem_sphere_of_disc_mem_body hz hx)
  rw [← hDe i hz]
  have hsub : D i '' {v | 1 < ‖v‖} ⊆ S.openBody := by
    rintro _ ⟨v, hv, rfl⟩ hm
    obtain ⟨j, u, hu, e⟩ := mem_iUnion.1 hm
    rw [← hDe j hu] at e
    obtain rfl : j = i := by
      by_contra hne
      exact (hdisj hne).ne_of_mem (mem_range_self u) (mem_range_self v) e
    obtain rfl := (hD j).injective e
    exact (mem_closedBall_zero_iff.1 hu).not_gt hv
  refine closure_mono hsub (image_closure_subset_closure_image (hD i).continuous
    (mem_image_of_mem _ ?_))
  refine mem_closure_of_tendsto (f := fun t : ℝ => t • z) (b := 𝓝[>] (1 : ℝ)) ?_ ?_
  · exact tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.smul continuous_const).tendsto' 1 z (one_smul ℝ z))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [mem_Ioi] at ht
    show 1 < ‖t • z‖
    rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_pos (one_pos.trans ht)]
    exact ht

section Descent

variable {a b : S.index} {a' b' : S'.index} (G : Gluing S a b T) (G' : Gluing S' a' b' T')
  {σ : S.index ≃ S'.index} {h : S.surface.carrier ≃ₜ S'.surface.carrier}

include G G' in
/-- The circles which stay correspond. -/
theorem exists_keep_equiv (ha : σ a = a') (hb : σ b = b') :
    ∃ τ : T.index ≃ T'.index, ∀ j, σ (G.keep j) = G'.keep (τ j) := by
  have hmem : ∀ j, σ (G.keep j) ∈ range G'.keep := fun j => by
    rw [G'.range_keep, ← ha, ← hb]
    have := G.range_keep ▸ mem_range_self j
    simpa using this
  choose τ hτ using hmem
  refine ⟨Equiv.ofBijective τ ⟨fun i j e => G.injective_keep (σ.injective
    ((hτ i).symm.trans ((congrArg G'.keep e).trans (hτ j)))), fun k => ?_⟩, fun j => (hτ j).symm⟩
  obtain ⟨j, hj⟩ : σ.symm (G'.keep k) ∈ range G.keep := by
    rw [G.range_keep]
    have := G'.range_keep ▸ mem_range_self k
    simpa [σ.symm_apply_eq, ha, hb] using this
  exact ⟨j, G'.injective_keep ((hτ j).trans ((congrArg σ hj).trans (σ.apply_symm_apply _)))⟩

/-- A homeomorphism which respects the discs maps the surface into the surface. -/
theorem mem_body_of_isDiscHomeo (hh : IsDiscHomeo σ h) {x : S.surface.carrier}
    (hx : x ∈ S.body) : h x ∈ S'.body := fun hm => by
  obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 hm
  refine hx (mem_iUnion.2 ⟨σ.symm i, z, hz, h.injective ?_⟩)
  rw [hh.2 _ z (ball_subset_closedBall hz), σ.apply_symm_apply, e]

/-- Its inverse respects the discs. -/
theorem isDiscHomeo_symm (hh : IsDiscHomeo σ h) : IsDiscHomeo σ.symm h.symm := by
  refine ⟨hh.1.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint,
    fun i z hz => h.injective ?_⟩
  rw [h.apply_symm_apply, hh.2 _ z hz, σ.apply_symm_apply]

/-- The homeomorphism descends to a continuous map of the glued surfaces which fills in the
caps by the parametrisations. -/
theorem exists_descent (hh : IsDiscHomeo σ h) (ha : σ a = a') (hb : σ b = b')
    (τ : T.index → T'.index) (hτ : ∀ j, σ (G.keep j) = G'.keep (τ j)) :
    ∃ g : T.surface.carrier → T'.surface.carrier, Continuous g ∧
      (∀ x ∈ S.body, g (G.toFun x) = G'.toFun (h x)) ∧
      ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, g (T.disc j z) = T'.disc (τ j) z := by
  classical
  have : CompactSpace S.body := isCompact_iff_compactSpace.1 isCompact_body
  have : ∀ j : T.index, CompactSpace (closedBall (0 : ℂ) 1) := fun _ =>
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let q : S.body ⊕ (Σ _ : T.index, closedBall (0 : ℂ) 1) → T.surface.carrier :=
    Sum.elim (fun x => G.toFun x) fun p => T.disc p.1 p.2
  let q' : S.body ⊕ (Σ _ : T.index, closedBall (0 : ℂ) 1) → T'.surface.carrier :=
    Sum.elim (fun x => G'.toFun (h x)) fun p => T'.disc (τ p.1) p.2
  have hq : Continuous q := (G.continuousOn_toFun.domRestrict).sumElim
    (continuous_sigma fun j => (T.continuousOn_disc j).domRestrict)
  have hq' : Continuous q' := ((G'.continuousOn_toFun.comp h.continuous.continuousOn
      fun x hx => mem_body_of_isDiscHomeo hh hx).domRestrict).sumElim
    (continuous_sigma fun j => (T'.continuousOn_disc (τ j)).domRestrict)
  have hsurj : Surjective q := fun y => by
    by_cases hy : y ∈ T.body
    · obtain ⟨x, hx, rfl⟩ := G.image_body.ge hy
      exact ⟨.inl ⟨x, hx⟩, rfl⟩
    · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hy : y ∈ ⋃ j, T.disc j '' ball 0 1)
      exact ⟨.inr ⟨j, ⟨z, ball_subset_closedBall hz⟩⟩, rfl⟩
  -- a point of the surface over a point of a cap is the point of the kept circle
  have hmix : ∀ x ∈ S.body, ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, G.toFun x = T.disc j z →
      G'.toFun (h x) = T'.disc (τ j) z := fun x hx j z hz e => by
    have hw : z ∈ sphere (0 : ℂ) 1 :=
      mem_sphere_of_disc_mem_body hz (e ▸ G.image_body.le (mem_image_of_mem _ hx))
    have hxe : x = S.disc (G.keep j) z := by
      rcases (G.toFun_eq_iff x hx _ (disc_mem_body hw)).1
          (e.trans (G.toFun_disc j z hw).symm) with h1 | h1 | h1
      · exact h1
      · obtain ⟨w, hw', -, h2⟩ := h1
        exact absurd h2 ((S.disjoint_disc fun e' => (G.range_keep ▸ mem_range_self j :
          G.keep j ∈ ({a, b}ᶜ : Set S.index)) (Or.inr e')).ne_of_mem (mem_image_of_mem _ hz)
            (mem_image_of_mem _ (by
              simpa [mem_closedBall_zero_iff] using (mem_sphere_zero_iff_norm.1 hw').le)))
      · obtain ⟨w, hw', h2, -⟩ := h1
        exact absurd h2 ((S.disjoint_disc fun e' => (G.range_keep ▸ mem_range_self j :
          G.keep j ∈ ({a, b}ᶜ : Set S.index)) (Or.inl e')).ne_of_mem (mem_image_of_mem _ hz)
            (mem_image_of_mem _ (sphere_subset_closedBall hw')))
    rw [hxe, hh.2 _ z hz, hτ, G'.toFun_disc _ z hw]
  have hrel : ∀ u v, q u = q v → q' u = q' v := by
    rintro (⟨x, hx⟩ | ⟨j, z, hz⟩) (⟨y, hy⟩ | ⟨k, v, hv⟩) e
    · refine ((G'.toFun_eq_iff _ (mem_body_of_isDiscHomeo hh hx) _
        (mem_body_of_isDiscHomeo hh hy)).2 ?_)
      have hseam : ∀ {p r}, S.Seam a b p r → S'.Seam a' b' (h p) (h r) := by
        rintro p r ⟨w, hw, rfl, rfl⟩
        exact ⟨w, hw, by rw [hh.2 _ w (sphere_subset_closedBall hw), ha],
          by rw [hh.2 _ _ (by simpa [mem_closedBall_zero_iff] using
            (mem_sphere_zero_iff_norm.1 hw).le), hb]⟩
      rcases (G.toFun_eq_iff x hx y hy).1 e with h1 | h1 | h1
      exacts [Or.inl (congrArg h h1), Or.inr (Or.inl (hseam h1)), Or.inr (Or.inr (hseam h1))]
    · exact hmix x hx k v hv e
    · exact (hmix y hy j z hz e.symm).symm
    · change T.disc j z = T.disc k v at e
      obtain rfl : j = k := by
        by_contra hne
        exact (T.disjoint_disc hne).ne_of_mem (mem_image_of_mem _ hz) (mem_image_of_mem _ hv) e
      obtain rfl := T.injOn_disc j hz hv e
      rfl
  have hquot : Topology.IsQuotientMap q := .of_surjective_continuous hsurj hq
  let g : T.surface.carrier → T'.surface.carrier := fun y => q' (surjInv hsurj y)
  have hg : ∀ u, g (q u) = q' u := fun u => hrel _ _ (surjInv_eq hsurj _)
  exact ⟨g, hquot.continuous_iff.2 (by rwa [show g ∘ q = q' from funext hg]),
    fun x hx => hg (.inl ⟨x, hx⟩), fun j z hz => hg (.inr ⟨j, z, hz⟩)⟩

/-- **Gluings are unique**: a homeomorphism which respects the discs, and takes the glued circles
to the glued circles, descends to one of the glued surfaces. -/
theorem exists_isDiscHomeo_of_gluing (hh : IsDiscHomeo σ h) (ha : σ a = a') (hb : σ b = b') :
    ∃ (τ : T.index ≃ T'.index) (g : T.surface.carrier ≃ₜ T'.surface.carrier),
      IsDiscHomeo τ g ∧ (∀ x ∈ S.body, g (G.toFun x) = G'.toFun (h x)) ∧
        ∀ j, σ (G.keep j) = G'.keep (τ j) := by
  obtain ⟨τ, hτ⟩ := exists_keep_equiv G G' ha hb
  obtain ⟨f, hf, hfG, hfd⟩ := exists_descent G G' hh ha hb τ hτ
  obtain ⟨f', hf', hfG', hfd'⟩ := exists_descent G' G (isDiscHomeo_symm hh)
    (σ.symm_apply_eq.2 ha.symm) (σ.symm_apply_eq.2 hb.symm) τ.symm
    fun k => σ.symm_apply_eq.2 (by rw [hτ, τ.apply_symm_apply])
  have hleft : ∀ y, f' (f y) = y := fun y => by
    by_cases hy : y ∈ T.body
    · obtain ⟨x, hx, rfl⟩ := G.image_body.ge hy
      rw [hfG x hx, hfG' _ (mem_body_of_isDiscHomeo hh hx), h.symm_apply_apply]
    · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hy : y ∈ ⋃ j, T.disc j '' ball 0 1)
      rw [hfd j z (ball_subset_closedBall hz), hfd' _ z (ball_subset_closedBall hz),
        τ.symm_apply_apply]
  have hright : ∀ y, f (f' y) = y := fun y => by
    by_cases hy : y ∈ T'.body
    · obtain ⟨x, hx, rfl⟩ := G'.image_body.ge hy
      rw [hfG' x hx, hfG _ (mem_body_of_isDiscHomeo (isDiscHomeo_symm hh) hx), h.apply_symm_apply]
    · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hy : y ∈ ⋃ j, T'.disc j '' ball 0 1)
      rw [hfd' j z (ball_subset_closedBall hz), hfd _ z (ball_subset_closedBall hz),
        τ.apply_symm_apply]
  let g : T.surface.carrier ≃ₜ T'.surface.carrier :=
    { toEquiv := ⟨f, f', hleft, hright⟩
      continuous_toFun := hf
      continuous_invFun := hf' }
  refine ⟨τ, g, ⟨?_, fun j z hz => hfd j z hz⟩, hfG, hτ⟩
  have : LocallyConnectedSpace T.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) T.surface.carrier
  refine BordismPresentation.ModularFunctor.homeomorphPreserves_of_forall_component fun y => ?_
  by_cases hcap : ∃ j, ∃ z ∈ ball (0 : ℂ) 1, T.disc j z ∈ connectedComponent y
  · obtain ⟨j, z, hz, hzy⟩ := hcap
    refine ⟨T.disc j, ball 0 1, z, isOpen_ball, hz,
      (T.continuousOn_disc j).mono ball_subset_closedBall,
      (T.injOn_disc j).mono ball_subset_closedBall, hzy, T.preserves_disc j z hz,
      (T'.preserves_disc (τ j) z hz).congr ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hz] with v hv
    exact (hfd j v (ball_subset_closedBall hv)).symm
  push Not at hcap
  have hy : y ∈ T.body := fun hm => by
    obtain ⟨j, z, hz, e⟩ := mem_iUnion.1 hm
    exact hcap j z hz (e ▸ mem_connectedComponent)
  obtain ⟨x, hx, rfl⟩ := G.image_body.ge hy
  obtain ⟨hopen, hclos⟩ := body_subset_closure_openBody (S := S)
  have hsub : S.openBody ⊆ S.body := compl_subset_compl.2
    (iUnion_mono fun i => image_mono ball_subset_closedBall)
  have hev := (G.continuousOn_toFun x hx).preimage_mem_nhdsWithin
    (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := G.toFun x)))
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
  obtain ⟨x', hx'V, hx'o⟩ := mem_closure_iff_nhds.1 (hclos hx) V hV
  obtain ⟨φ, U, z, hUo, hz, hφc, hφi, hφz, hφo⟩ :=
    BordismPresentation.ModularFunctor.exists_preservesOrientationAt S.surface.orientation x'
  have hU : IsOpen (U ∩ φ ⁻¹' S.openBody) := hφc.isOpen_inter_preimage hUo hopen
  have hz' : z ∈ U ∩ φ ⁻¹' S.openBody := ⟨hz, show φ z ∈ S.openBody from hφz ▸ hx'o⟩
  refine ⟨G.toFun ∘ φ, U ∩ φ ⁻¹' S.openBody, z, hU, hz',
    G.continuousOn_toFun.comp (hφc.mono inter_subset_left) fun v hv => hsub hv.2, ?_, ?_,
    G.preserves φ z hz'.2 (hφc.continuousAt (hUo.mem_nhds hz)) hφo, ?_⟩
  · intro u hu v hv e
    rcases (G.toFun_eq_iff _ (hsub hu.2) _ (hsub hv.2)).1 e with
      h1 | ⟨w, hw, h1, -⟩ | ⟨w, hw, h1, -⟩
    · exact hφi hu.1 hv.1 h1
    · exact absurd (show φ u ∈ ⋃ i, S.disc i '' closedBall 0 1 from
        mem_iUnion.2 ⟨a, w, sphere_subset_closedBall hw, h1.symm⟩) hu.2
    · exact absurd (show φ v ∈ ⋃ i, S.disc i '' closedBall 0 1 from
        mem_iUnion.2 ⟨a, w, sphere_subset_closedBall hw, h1.symm⟩) hv.2
  · show G.toFun (φ z) ∈ _
    rw [hφz]
    exact hVsub ⟨hx'V, hsub hx'o⟩
  · refine (G'.preserves (h ∘ φ) z ?_
      (h.continuous.continuousAt.comp (hφc.continuousAt (hUo.mem_nhds hz)))
      (hφo.comp_homeomorph (hφc.continuousAt (hUo.mem_nhds hz)) hh.1)).congr ?_
    · intro hm
      obtain ⟨i, u, hu, e⟩ := mem_iUnion.1 hm
      refine hz'.2 (mem_iUnion.2 ⟨σ.symm i, u, hu, h.injective ?_⟩)
      rw [hh.2 _ u hu, σ.apply_symm_apply]
      exact e
    · filter_upwards [hU.mem_nhds hz'] with v hv
      exact (hfG (φ v) (hsub hv.2)).symm

end Descent

/-- Two standard spheres with one number of holes differ by a homeomorphism which respects the
discs. -/
theorem isDiscHomeo_of_standardSphere {n : ℕ} (P : StandardSphere S n) (P' : StandardSphere S' n) :
    IsDiscHomeo (P.order.symm.trans P'.order) (P.model.symm.trans P'.model) := by
  refine ⟨BordismPresentation.ModularFunctor.homeomorphPreserves_of_forall_component fun x => ?_,
    fun i z hz => ?_⟩
  · have : PreconnectedSpace S.surface.carrier :=
      P.model.surjective.denseRange.preconnectedSpace P.model.continuous
    refine ⟨fun v : ℂ => P.model (v : OnePoint ℂ), univ, 0, isOpen_univ, trivial,
      (P.model.continuous.comp OnePoint.continuous_coe).continuousOn,
      (P.model.injective.comp OnePoint.coe_injective).injOn,
      by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _, P.preserves 0,
      (P'.preserves 0).congr (Eventually.of_forall fun v => ?_)⟩
    simp
  · obtain ⟨k, rfl⟩ := P.order.surjective i
    rw [P.disc_eq k z hz, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
      Equiv.trans_apply, Equiv.symm_apply_apply, P'.disc_eq k z hz]

/-- **Standard spheres with `n + 1` and three holes glue to a standard sphere with `n + 2`**,
which has the halves of the parts in its halves and keeps the order of their circles. -/
theorem exists_standardSphere_of_gluing {n : ℕ} {X : ParametrizedSurface}
    (P : StandardSphere S (n + 1)) (P' : StandardSphere S' (2 + 1)) (U : Union S S' X)
    (G : Gluing X (U.indexEquiv.symm (.inr (P'.order 0)))
      (U.indexEquiv.symm (.inl (P.order (Fin.last n)))) T) :
    ∃ Q : StandardSphere T (n + 2),
      G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.lower ∪ Sum.inr '' P'.lower) ∩ X.body) ⊆ Q.lower ∧
      G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.upper ∪ Sum.inr '' P'.upper) ∩ X.body) ⊆ Q.upper ∧
      (∀ k, U.indexEquiv (G.keep (Q.order (Fin.castAdd 2 k))) = .inl (P.order k.castSucc)) ∧
      ∀ k, U.indexEquiv (G.keep (Q.order (Fin.natAdd n k))) = .inr (P'.order k.succ) := by
  obtain ⟨D, ⟨Q₀⟩⟩ := BordismPresentation.GenusZero.exists_standardSphere (n + 2)
  obtain ⟨R, R', B, P₀, P₀', U₀, G₀, hlow, hupp, hleft, hright⟩ :=
    BordismPresentation.ModularFunctor.exists_fusion Q₀
  let σ := U₀.indexEquiv.trans ((Equiv.sumCongr (P₀.order.symm.trans P.order)
    (P₀'.order.symm.trans P'.order)).trans U.indexEquiv.symm)
  have hh := Union.isDiscHomeo_homeoMap U₀ U (isDiscHomeo_of_standardSphere P₀ P)
    (isDiscHomeo_of_standardSphere P₀' P')
  obtain ⟨τ, g, hg, hgG, hτ⟩ := exists_isDiscHomeo_of_gluing G₀ G hh (by simp) (by simp)
  let Q : StandardSphere T (n + 2) :=
    { order := Q₀.order.trans τ
      model := Q₀.model.trans g
      preserves := fun z => (Q₀.preserves z).comp_homeomorph
        (Q₀.model.continuous.comp OnePoint.continuous_coe).continuousAt hg.1
      disc_eq := fun k w hw => by
        rw [Equiv.trans_apply, ← hg.2 _ w hw, Q₀.disc_eq k w hw]
        rfl }
  have hhalf : ∀ (A : Set (OnePoint ℂ)), G₀.toFun '' (U₀.homeo ⁻¹'
      (Sum.inl '' (P₀.model '' A) ∪ Sum.inr '' (P₀'.model '' A)) ∩ B.body) ⊆ Q₀.model '' A →
      G.toFun '' (U.homeo ⁻¹' (Sum.inl '' (P.model '' A) ∪ Sum.inr '' (P'.model '' A)) ∩ X.body) ⊆
        Q.model '' A := by
    rintro A hA _ ⟨x, ⟨hx, hxb⟩, rfl⟩
    set hom := Union.homeoMap U₀ U (P₀.model.symm.trans P.model) (P₀'.model.symm.trans P'.model)
    obtain ⟨x₀, rfl⟩ := hom.surjective x
    have hb : x₀ ∈ B.body := by
      simpa using mem_body_of_isDiscHomeo (isDiscHomeo_symm hh) hxb
    rw [← hgG x₀ hb]
    have e : U.homeo (hom x₀) =
        Sum.map (P₀.model.symm.trans P.model) (P₀'.model.symm.trans P'.model) (U₀.homeo x₀) := by
      exact U.homeo.apply_symm_apply _
    have hx₀ : U₀.homeo x₀ ∈ Sum.inl '' (P₀.model '' A) ∪ Sum.inr '' (P₀'.model '' A) := by
      rw [mem_preimage, e] at hx
      rcases he : U₀.homeo x₀ with y | y <;> rw [he] at hx <;>
        rcases hx with ⟨p, ⟨ξ, hξ, rfl⟩, e'⟩ | ⟨p, ⟨ξ, hξ, rfl⟩, e'⟩
      · refine Or.inl ⟨_, ⟨ξ, hξ, ?_⟩, rfl⟩
        rw [P.model.injective (Sum.inl_injective e')]
        exact P₀.model.apply_symm_apply y
      · exact absurd e' Sum.inr_ne_inl
      · exact absurd e' Sum.inl_ne_inr
      · refine Or.inr ⟨_, ⟨ξ, hξ, ?_⟩, rfl⟩
        rw [P'.model.injective (Sum.inr_injective e')]
        exact P₀'.model.apply_symm_apply y
    obtain ⟨ξ, hξ, e'⟩ := hA ⟨x₀, ⟨hx₀, hb⟩, rfl⟩
    exact ⟨ξ, hξ, congrArg g e'⟩
  refine ⟨Q, hhalf _ hlow, hhalf _ hupp, fun k => ?_, fun k => ?_⟩
  · show U.indexEquiv (G.keep (τ (Q₀.order _))) = _
    rw [← hτ]
    simp [hleft]
  · show U.indexEquiv (G.keep (τ (Q₀.order _))) = _
    rw [← hτ]
    simp [hright]

end FarTopology.ConformalBlocks.Separation

end
