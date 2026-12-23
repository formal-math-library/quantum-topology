/-
Tests for presentations of oriented 3-manifolds by surgery on solid tori.
-/
import Canon.Published2.SurgeryTori.Presentation
import Canon.Published2.SurgeryTori.Cores.Sanity
import Canon.Lemmas.Knot.TubeSqueeze
import Canon.Lemmas.Links2.SurgeryTori.Exchange
import Canon.Lemmas.Links2.SurgeryTori.FromSurgery
import Canon.Lemmas.Links2.SurgeryTori.Tube
import Canon.Lemmas.Manifold.FiniteComplementJoined
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryGroupLink
import Canon.Lemmas.Surgery.UnknotSurgery
import Canon.Manifold3.OrientedSurgery.Sanity

/-!
# Tests for `Published2.SurgeryTori.Presentation`

An oriented 3-manifold obtained from the 3-sphere by surgery on a framed link has a presentation; in
particular the 3-sphere itself has one with no solid torus and one with a solid torus around the
unknot.  The parallels of the solid tori in space bound discs in the manifold, the solid tori in the
manifold and in space have opposite orientations, and a compact manifold has no presentation without
removed points.
-/

noncomputable section

namespace Published2.SurgeryTori.PresentationSanity

open scoped Manifold ContDiff Topology
open Set Metric

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- An oriented 3-manifold obtained from the 3-sphere by surgery on a link of Euclidean 3-space,
framed by the parallels of a tube, has a presentation by the solid tori of the tube in which one
point is removed, the point that corresponds to the point at infinity. -/
theorem exists_presentation {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (S : Knot.Tube K)
    {oN : Manifold.Orientation (𝓡 3) N}
    (h : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) S.toSphere 0 1 oN) :
    ∃ P : Presentation oN n,
      P.spaceTorus = S.toFun ∧ P.points.card = 1 ∧ P.spacePoints = ∅ := by
  obtain ⟨K', T, x, f, h1, h2, h3, h4, h5⟩ := exists_tube_of_isOrientedDehnSurgery S h
  have hT : IsSolidTori T.toFun := ⟨K', T, rfl⟩
  have hS : IsSolidTori S.toFun := ⟨K, S, rfl⟩
  refine ⟨{ torus := T.toFun
            isSolidTori_torus := hT
            spaceTorus := S.toFun
            isSolidTori_spaceTorus := hS
            points := {x}
            torus_notMem_points := fun i t w _ hx => h1 i (t, w) (Finset.mem_singleton.1 hx)
            spacePoints := ∅
            toSpace := f
            source_toSpace := ?_
            target_toSpace := ?_
            preservesAt_toSpace := h4
            toSpace_torus := fun i t θ r hr => h5 i t θ r hr.1 }, rfl, rfl, rfl⟩
  · rw [h2, Finset.coe_singleton, coreLink_eq T]
  · rw [h3, Finset.coe_empty, union_empty, coreLink_eq S]

/-- Every system of disjoint solid tori in space that is parametrized with the orientation occurs in
a presentation of a compact oriented 3-manifold. -/
theorem exists_compact {ν : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hν : IsSolidTori ν)
    (ho : (tube hν).PreservesOrientation (Manifold.Orientation.euclidean 3)) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N) (P : Presentation oN n),
      CompactSpace N ∧ P.spaceTorus = ν := by
  have ho' : (tube hν).toSphere.PreservesOrientation (Manifold.sphereOrientation 3) := fun i x =>
    (Knot.preserves_stereoInv _).comp (ho i x)
      ((Knot.contMDiff_stereoInv _).mdifferentiableAt (by simp))
      (((tube hν).contMDiff_self i x).mdifferentiableAt (by simp))
  obtain ⟨N, _, _, _, oN, h⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere (tube hν).toSphere ho'
    (p := 0) (q := 1) fun i => isCoprime_one_right
  obtain ⟨P, hP, -⟩ := exists_presentation (tube hν) h
  exact ⟨N, _, _, _, oN, P,
    Manifold3.OrientedSurgerySanity.compactSpace_of_isOrientedDehnSurgery h, hP⟩

/-- The 3-sphere has a presentation without solid tori. -/
theorem exists_presentation_sphere :
    ∃ P : Presentation (Manifold.sphereOrientation 3) 0, P.points.card = 1 ∧ P.spacePoints = ∅ := by
  have hν : IsSolidTori fun i : Fin 0 => (i.elim0 : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) :=
    (CoresSanity.isSolidTori_iff _).2 ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨P, -, hP⟩ := exists_presentation (tube hν) (oN := Manifold.sphereOrientation 3) (by
    have h := Manifold3.isOrientedDehnSurgery_one_zero (Manifold.sphereOrientation 3)
      (tube hν).toSphere fun i => i.elim0
    rwa [Subsingleton.elim (0 : Fin 0 → ℤ) fun _ => 1,
      Subsingleton.elim (1 : Fin 0 → ℤ) fun _ => 0])
  exact ⟨P, hP⟩

/-- The 3-sphere has a presentation by a solid torus whose core is the unit circle of three-space:
it is the result of the surgery on the unknot with framing `1`. -/
theorem exists_presentation_unknot :
    ∃ P : Presentation (Manifold.sphereOrientation 3) 1,
      coreLink P.isSolidTori_spaceTorus = Knot.unknot := by
  have hpole : ∀ i p, Knot.SphereTube.tube 1 i p ≠ Knot.spherePole := by
    intro i p h
    have h' : Knot.SphereTube.tubeFun 1 p = EuclideanSpace.single 3 1 := congrArg Subtype.val h
    have hr := (Knot.SphereTube.rho_pos p).ne'
    have h0 : Knot.SphereTube.rho p = 0 ∨ Real.cos p.1 = 0 := by
      simpa [Knot.SphereTube.tubeFun] using congrArg (fun y => y 0) h'
    have h1 : Knot.SphereTube.rho p = 0 ∨ Real.sin p.1 = 0 := by
      simpa [Knot.SphereTube.tubeFun] using congrArg (fun y => y 1) h'
    have h2 := Real.cos_sq_add_sin_sq p.1
    rw [h0.resolve_left hr, h1.resolve_left hr] at h2
    norm_num at h2
  obtain ⟨S, hS⟩ : ∃ S : Knot.Tube Knot.unknot, Manifold3.IsOrientedDehnSurgery
      (Manifold.sphereOrientation 3) S.toSphere 0 1 (Manifold.sphereOrientation 3) := by
    have h := Manifold3.OrientedSurgerySanity.unknot_surgery_twisted 1 0 1 (by norm_num)
    revert h hpole
    generalize Knot.SphereTube.tube 1 = T
    revert T
    rw [Surgery.Unknot.greatCircle_eq_unknot_toSphere]
    intro T hpole h
    obtain ⟨S, rfl⟩ := Knot.Tube.exists_toSphere_eq T hpole
    exact ⟨S, h⟩
  obtain ⟨P, hP, -⟩ := exists_presentation S hS
  exact ⟨P, ((CoresSanity.exists_tube_iff Knot.unknot P.spaceTorus).1 ⟨S, hP.symm⟩).elim
    fun _ h => h⟩

/-- The parallel of a solid torus in space corresponds to the boundary of a disc in the manifold. -/
theorem exists_disc {o : Manifold.Orientation (𝓡 3) N} (P : Presentation o n) (i : Fin n) :
    ∃ d : C(closedBall (0 : ℂ) 1, N), ∀ (w : closedBall (0 : ℂ) 1) (θ : ℝ),
      (w : ℂ) = Complex.exp (θ * Complex.I) → P.toSpace (d w) = P.spaceTorus i (θ, 1) := by
  refine ⟨⟨fun w => P.torus i (0, w), ?_⟩, fun w θ hw => ?_⟩
  · exact ((tube P.isSolidTori_torus).contMDiff i).continuous.comp (by fun_prop)
  · have h := P.toSpace_torus i 0 θ 1 ⟨one_pos, le_rfl⟩
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h
    rw [← h, ← hw]
    rfl

/-- A point of a solid torus in the manifold off the core corresponds to a point in space. -/
theorem torus_mem_source {o : Manifold.Orientation (𝓡 3) N} (P : Presentation o n) (i : Fin n)
    (t : ℝ) {w : ℂ} (hw : w ≠ 0) (hw1 : ‖w‖ ≤ 1) : P.torus i (t, w) ∈ P.toSpace.source := by
  have := (coreLink P.isSolidTori_torus).t2Space
  rw [P.source_toSpace]
  rintro (hc | hp)
  · exact (tube P.isSolidTori_torus).mem_complement i t hw hc
  · exact P.torus_notMem_points i t w hw1 hp

/-- The solid tori in the manifold are parametrized against the orientation if those in space are
parametrized with the orientation. -/
theorem preservesOrientation_neg {o : Manifold.Orientation (𝓡 3) N} (P : Presentation o n)
    (h : (tube P.isSolidTori_spaceTorus).PreservesOrientation (Manifold.Orientation.euclidean 3)) :
    (tube P.isSolidTori_torus).PreservesOrientation (-o) := by
  exact fun i => preserves_neg_of_exchange (tube P.isSolidTori_torus)
    (tube P.isSolidTori_spaceTorus)
    (fun t w hw hw1 => ⟨(P.toSpace.contMDiffOn.contMDiffAt (P.toSpace.open_source.mem_nhds
      (torus_mem_source P i t hw hw1))).mdifferentiableAt (by simp),
      P.preservesAt_toSpace _ (torus_mem_source P i t hw hw1)⟩)
    (P.toSpace_torus i) (h i)

/-- A compact manifold has no presentation without removed points. -/
theorem points_nonempty [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N} (P : Presentation o n) :
    P.points.Nonempty := by
  have := (coreLink P.isSolidTori_torus).t2Space
  rw [Finset.nonempty_iff_ne_empty]
  intro hP
  have hC : (tube P.isSolidTori_torus).openTubeᶜ ⊆ P.toSpace.source := by
    intro y hy
    rw [P.source_toSpace, hP, Finset.coe_empty, union_empty]
    intro hc
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hc
    exact hy (mem_iUnion.2 ⟨i, (t, 0), ⟨mem_univ _, by simp⟩, rfl⟩)
  have h1 : IsCompact (P.toSpace '' (tube P.isSolidTori_torus).openTubeᶜ) :=
    ((tube P.isSolidTori_torus).isOpen_openTube.isClosed_compl.isCompact).image_of_continuousOn
      (P.toSpace.contMDiffOn.continuousOn.mono hC)
  refine noncompact_univ (EuclideanSpace ℝ (Fin 3)) ?_
  convert (h1.union (tube P.isSolidTori_spaceTorus).isCompact_closedTube).union
    P.spacePoints.finite_toSet.isCompact
  symm
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : x ∈ P.toSpace.target
  · left
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ P.toSpace.source, P.toSpace y = x :=
      ⟨P.toSpace.symm x, P.toSpace.map_target' hx, P.toSpace.right_inv' hx⟩
    by_cases hyt : y ∈ (tube P.isSolidTori_torus).openTube
    · right
      obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hyt
      have hw0 : w ≠ 0 := by
        rintro rfl
        rw [P.source_toSpace] at hy
        exact hy (Or.inl (Knot.Link.mem_carrier.2 ⟨i, t, rfl⟩))
      have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.1 hw).le
      have h := P.toSpace_torus i t (Complex.arg w) ‖w‖ ⟨norm_pos_iff.2 hw0, hw1⟩
      rw [Complex.norm_mul_exp_arg_mul_I] at h
      refine mem_iUnion.2 ⟨i, (Complex.arg w, ‖w‖ * Complex.exp (t * Complex.I)), ⟨mem_univ _, ?_⟩,
        h.symm⟩
      simpa [Complex.norm_exp_ofReal_mul_I] using hw1
    · exact Or.inl ⟨y, hyt, rfl⟩
  · rw [P.target_toSpace, notMem_compl_iff] at hx
    rcases hx with hx | hx
    · left
      right
      obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hx
      exact mem_iUnion.2 ⟨i, (t, 0), ⟨mem_univ _, by simp⟩, rfl⟩
    · exact Or.inr hx

/-- A manifold with a presentation is connected. -/
theorem connectedSpace {o : Manifold.Orientation (𝓡 3) N} (P : Presentation o n) :
    ConnectedSpace N := by
  have := (coreLink P.isSolidTori_torus).t2Space
  -- the complement in space is connected
  set K := coreLink P.isSolidTori_spaceTorus with hK
  have hKc : IsPathConnected (K.complement : Set (EuclideanSpace ℝ (Fin 3))) :=
    Manifold3.isPathConnected_complement_of_tube (tube P.isSolidTori_spaceTorus)
  have : PathConnectedSpace K.complement := isPathConnected_iff_pathConnectedSpace.1 hKc
  set F : Set K.complement := Subtype.val ⁻¹' (P.spacePoints : Set (EuclideanSpace ℝ (Fin 3)))
  have hF : F.Finite := P.spacePoints.finite_toSet.preimage Subtype.val_injective.injOn
  have htarget : P.toSpace.target = Subtype.val '' Fᶜ := by
    rw [P.target_toSpace]
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, fun h => hx (Or.inl h)⟩, fun h => hx (Or.inr h), rfl⟩
    · rintro ⟨y, hy, rfl⟩ (h | h)
      · exact y.2 h
      · exact hy h
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    norm_num
  have hpre : IsPreconnected P.toSpace.target := by
    rw [htarget]
    refine IsPreconnected.image ?_ _ continuous_subtype_val.continuousOn
    refine isPreconnected_of_forall_pair fun x hx y hy => ?_
    have h := Manifold.joinedIn_compl_finite hrank hF hx hy
      (isPreconnected_univ.subset_connectedComponent (mem_univ x) (mem_univ y))
    exact ⟨_, range_subset_iff.2 h.somePath_mem, ⟨0, h.somePath.source⟩, ⟨1, h.somePath.target⟩,
      isPreconnected_range h.somePath.continuous⟩
  have hne : P.toSpace.target.Nonempty := by
    obtain ⟨x, hx⟩ := hKc.nonempty
    obtain ⟨y, hy, hy'⟩ := ((infinite_of_mem_nhds x (K.complement.isOpen.mem_nhds hx)).sdiff
      P.spacePoints.finite_toSet).nonempty
    rw [P.target_toSpace]
    exact ⟨y, fun h => h.elim hy hy'⟩
  have hsource : IsConnected P.toSpace.source := by
    have h := (IsConnected.image ⟨hne, hpre⟩ _ P.toSpace.symm.contMDiffOn.continuousOn)
    rwa [show P.toSpace.symm '' P.toSpace.target = P.toSpace.source from
      P.toSpace.toPartialEquiv.symm_image_target_eq_source] at h
  -- and its counterpart is dense in the manifold
  have hdense : Dense P.toSpace.source := by
    intro y
    by_cases hy : y ∈ (coreLink P.isSolidTori_torus).carrier
    · obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hy
      have hlim : Filter.Tendsto (fun r : ℝ => P.torus i (t, (r : ℂ))) (𝓝[>] 0)
          (𝓝 (P.torus i (t, ((0 : ℝ) : ℂ)))) :=
        ((((tube P.isSolidTori_torus).contMDiff i).continuous.comp
          (by fun_prop : Continuous fun r : ℝ => (t, (r : ℂ)))).tendsto 0).mono_left
            nhdsWithin_le_nhds
      rw [Complex.ofReal_zero] at hlim
      refine mem_closure_of_tendsto hlim ?_
      filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr
      exact torus_mem_source P i t (by exact_mod_cast hr.1.ne')
        (by rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2)
    · refine mem_closure_iff.2 fun U hU hyU => ?_
      set e := chartAt (EuclideanSpace ℝ (Fin 3)) y
      have hV : IsOpen (U ∩ (coreLink P.isSolidTori_torus).complement ∩ e.source) :=
        (hU.inter (coreLink P.isSolidTori_torus).complement.isOpen).inter e.open_source
      have hinf := infinite_of_mem_nhds (e y) ((e.isOpen_image_of_subset_source hV
        inter_subset_right).mem_nhds ⟨y, ⟨⟨hyU, hy⟩, mem_chart_source _ y⟩, rfl⟩)
      obtain ⟨z, hz, hz'⟩ := (hinf.of_image.sdiff P.points.finite_toSet).nonempty
      refine ⟨z, hz.1.1, ?_⟩
      rw [P.source_toSpace]
      exact fun h => h.elim hz.1.2 hz'
  have huniv : IsConnected (univ : Set N) := hdense.closure_eq ▸ hsource.closure
  exact connectedSpace_iff_univ.2 huniv

end Published2.SurgeryTori.PresentationSanity

end
