import Canon.Other.Proofs.Lemmas.Algebra.MaslovSum
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DoubledBall.Cobordism
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DoubledBall.Hemispheres
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ReverseCobordism
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnitBallStates
import Canon.Other.Proofs.TQFT.NonSemisimple.CoherenceMaps

/-!
# The ball and its reverse make the sphere with the round circle

The ball with the scaled arc, as a state of the empty surface and the sphere, and the same ball
read backwards are glued to the three-sphere with the round circle: the two halves go onto the
hemispheres, and the arc and its reflection onto the circle with its framing and direction.

## Main definitions

* `Canon.DoubledBall.state`, `Canon.DoubledBall.test`.

## Main results

* `Canon.DoubledBall.isComposite_state_test`.
-/

noncomputable section

open Set Function Module Metric
open scoped Manifold ContDiff

namespace Canon.DoubledBall

open ClosedGreatCircle (toBordism)
open DecoratedSurface (gradingSphere turnDegree)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev E21 := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)

variable (r : ℕ) [r.AtLeastTwo]

/-- The ball as a state of the empty surface and the sphere. -/
def state : DecoratedCobordism (DecoratedSurface.empty r)
    ((DecoratedSurface.empty r).disjointUnion (gradingSphere r (-0))) :=
  have : IsEmpty (DecoratedSurface.empty r).surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  let B : DecoratedCobordism (DecoratedSurface.empty r) (gradingSphere r (-0)) := ball r
  B.relabel (DecoratedSurface.Relabelling.emptySum (gradingSphere r (-0))
    (DecoratedSurface.empty r) (leftUnitor _).symm
    (isOrientationPreserving_leftUnitor _).symm_diffeomorph fun _ ↦ rfl)

/-- Every component of the ball meets the sphere. -/
theorem state_components (x : (state r).Carrier) :
    ¬ Disjoint (connectedComponent x) (state r).bordism.outBoundary := by
  have : PreconnectedSpace (state r).Carrier :=
    Subtype.preconnectedSpace (convex_closedBall (0 : E3) 1).isPreconnected
  rw [PreconnectedSpace.connectedComponent_eq_univ, Set.univ_disjoint]
  exact (range_nonempty_iff_nonempty.2
    ⟨(leftUnitor (gradingSphere r (-0))).symm SphereCurves.southPole⟩).ne_empty

/-- The ball backwards, as a test. -/
def test : DecoratedCobordism ((DecoratedSurface.empty r).disjointUnion (gradingSphere r (-0)))
    (DecoratedSurface.empty r) :=
  (state r).reverse rfl (state_components r)

/-- The first half. -/
def inSouth : (state r).Carrier → (closed r).Carrier := toBordism ∘ south

/-- The second half. -/
def inNorth : (test r).Carrier → (closed r).Carrier := toBordism ∘ mirror ∘ south

/-! ### The strands -/

/-- The derivative of the identification of the sphere. -/
private abbrev dB (q : SphereThree) : E3 →L[ℝ] E21 :=
  differential (𝓡 3) (collarModel 2) toBordism q

/-- The derivative of the inclusion of the sphere. -/
private abbrev dV (q : SphereThree) : E3 →L[ℝ] E4 :=
  differential (𝓡 3) (𝓡 4) (Subtype.val : SphereThree → E4) q

/-- A point of the circle with the colour, the field towards the centre and the direction. -/
def IsMark (s : UnrolledWeightModule r × TangentBundle (collarModel 2) (closed r).Carrier ×
    Set E21) : Prop :=
  ∃ (q : SphereThree) (v u : E3), circleMap q.1 = 0 ∧ dV q v = centring q.1 ∧
    dV q u = heading q.1 ∧
    s = (BallArc.colour r, ⟨toBordism q, dB q v⟩, (fun a : ℝ ↦ a • dB q u) '' Ioi 0)

variable {r}

theorem isMark_intro {q : SphereThree} {v u : E3} {c : ℝ} (h : circleMap q.1 = 0)
    (hv : dV q v = centring q.1) (hc : 0 < c) (hu : dV q u = c • heading q.1)
    {s : UnrolledWeightModule r × TangentBundle (collarModel 2) (closed r).Carrier × Set E21}
    (hs : s = (BallArc.colour r, ⟨toBordism q, dB q v⟩, (fun a : ℝ ↦ a • dB q u) '' Ioi 0)) :
    IsMark r s := by
  refine ⟨q, v, c⁻¹ • u, h, hv, by rw [map_smul, hu, inv_smul_smul₀ hc.ne'], hs.trans ?_⟩
  refine Prod.ext rfl (Prod.ext rfl (Set.ext fun w ↦ ⟨?_, ?_⟩))
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a * c, mul_pos ha hc, ?_⟩
    show (a * c) • dB q (c⁻¹ • u) = a • dB q u
    rw [map_smul, smul_smul, mul_inv_cancel_right₀ hc.ne']
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a * c⁻¹, mul_pos ha (inv_pos.2 hc), ?_⟩
    show (a * c⁻¹) • dB q u = a • dB q (c⁻¹ • u)
    rw [map_smul, smul_smul]

/-- A point carries only one mark. -/
theorem IsMark.eq {s s' : UnrolledWeightModule r ×
    TangentBundle (collarModel 2) (closed r).Carrier × Set E21}
    (h : IsMark r s) (h' : IsMark r s') (e : s.2.1.proj = s'.2.1.proj) : s = s' := by
  obtain ⟨q, v, u, -, hv, hu, rfl⟩ := h
  obtain ⟨q', v', u', -, hv', hu', rfl⟩ := h'
  obtain rfl : q = q' := toBordism.injective e
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain rfl : v = v' := injective_mvfderiv_subtypeVal_sphere q (hv.trans hv'.symm)
  obtain rfl : u = u' := injective_mvfderiv_subtypeVal_sphere q (hu.trans hu'.symm)
  rfl

variable (r)

theorem differential_id (x : (closed r).Carrier) (v : E21) :
    (differential (collarModel 2) (collarModel 2) id x v : E21) = v := by
  rw [differential, mfderiv_id]
  rfl

theorem differential_inSouth (x : BallArc.domain.Space) (w : E21) :
    differential (collarModel 2) (collarModel 2) (inSouth r) x w =
      dB (south x) (differential (collarModel 2) (𝓡 3) south x w) :=
  DFunLike.congr_fun (mfderiv_comp x (toBordism.mdifferentiable (by simp) _)
    (contMDiff_south.mdifferentiableAt (by simp))) w

theorem differential_inNorth (x : BallArc.domain.Space) (w : E21) :
    differential (collarModel 2) (collarModel 2) (inNorth r) x w =
      dB (mirror (south x)) (differential (𝓡 3) (𝓡 3) mirror (south x)
        (differential (collarModel 2) (𝓡 3) south x w)) := by
  have h1 := mfderiv_comp x ((contMDiff_mirror _).mdifferentiableAt (by simp))
    (contMDiff_south.mdifferentiableAt (by simp))
  have h2 := mfderiv_comp x (toBordism.mdifferentiable (by simp) _)
    ((contMDiff_mirror.comp contMDiff_south).mdifferentiableAt (by simp))
  exact (DFunLike.congr_fun h2 w).trans (congrArg (dB _) (DFunLike.congr_fun h1 w))

/-- A point of the scaled arc in the sphere: it is on the circle, its band points to the centre
and its velocity along the circle. -/
theorem south_band {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    circleMap (south (BallArc.band t).proj).1 = 0 ∧
      dV (south (BallArc.band t).proj) (differential (collarModel 2) (𝓡 3) south
          (BallArc.band t).proj (bandScale t • (BallArc.band t).2)) =
        centring (south (BallArc.band t).proj).1 ∧
      dV (south (BallArc.band t).proj) (differential (collarModel 2) (𝓡 3) south
          (BallArc.band t).proj (mfderivWithin 𝓘(ℝ) (collarModel 2)
            (fun s ↦ (BallArc.band s).proj) (Icc 0 1) t (1 : ℝ))) =
        (6 * BallArc.halfAngle / (5 - 4 * Real.cos (BallArc.angle t))) •
          heading (south (BallArc.band t).proj).1 := by
  have hp := BallArc.val_band ht
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_south, circleMap_spherePoint, hp,
      (BallArc.circleFunction_eq_zero (BallArc.norm_point_le ht)).2 ⟨t, ht, rfl⟩, mul_zero]
  · refine (differential_coe_south _ _).trans ?_
    rw [coe_south, hp]
    erw [map_smul, BallArc.differential_val_band ht]
    rw [← pushVector_band t, map_smul]
  · refine (differential_coe_south _ _).trans ?_
    rw [coe_south, hp]
    erw [BallArc.differential_val_velocity ht]
    exact pushVector_tangent t

theorem isMark_south {s} (hs : s ∈ (state r).graph.strandsAlong (collarModel 2) (inSouth r) univ) :
    IsMark r s := by
  obtain ⟨e | i, t, ht, -, rfl⟩ := hs
  · exact e.elim0
  have hc := five_sub_cos_pos t
  have := BallArc.halfAngle_pos
  obtain ⟨h0, h1, h2⟩ := south_band (ht : t ∈ Icc (0 : ℝ) 1)
  refine isMark_intro (r := r) h0 h1 (by positivity) h2 (Prod.ext rfl (Prod.ext ?_ ?_))
  · exact Bundle.TotalSpace.ext rfl (heq_of_eq (differential_inSouth r _ _))
  · exact image_congr fun a _ ↦ congrArg (a • ·) (differential_inSouth r _ _)

theorem isMark_north {s} (hs : s ∈ (test r).graph.strandsAlong (collarModel 2) (inNorth r) univ) :
    IsMark r s := by
  obtain ⟨e | i, t, ht, -, rfl⟩ := hs
  · exact e.elim0
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := EmbeddedRibbonGraph.mapsTo_one_sub ht
  have hc := five_sub_cos_pos (1 - t)
  have := BallArc.halfAngle_pos
  obtain ⟨h0, h1, h2⟩ := south_band ht'
  set x := (BallArc.band (1 - t)).proj
  have hvel : ((test r).graph.velocity (.inr i) t : E21) = -(mfderivWithin 𝓘(ℝ) (collarModel 2)
      (fun s ↦ (BallArc.band s).proj) (Icc 0 1) (1 - t) (1 : ℝ) : E21) :=
    EmbeddedRibbonGraph.mfderivWithin_edge_one_sub (state r).graph i ht
  refine isMark_intro (r := r) (q := mirror (south x))
    (v := differential (𝓡 3) (𝓡 3) mirror (south x) (differential (collarModel 2) (𝓡 3) south x
      (bandScale (1 - t) • (BallArc.band (1 - t)).2)))
    (u := differential (𝓡 3) (𝓡 3) mirror (south x) (differential (collarModel 2) (𝓡 3) south x
      ((test r).graph.velocity (.inr i) t)))
    (c := 6 * BallArc.halfAngle / (5 - 4 * Real.cos (BallArc.angle (1 - t))))
    (by rw [coe_mirror, circleMap_flip, h0]) ?_ (by positivity) ?_ (Prod.ext rfl (Prod.ext ?_ ?_))
  · show dV _ _ = _
    rw [differential_coe_mirror, h1, coe_mirror, centring_flip]
  · show dV _ _ = _
    rw [differential_coe_mirror, hvel]
    erw [map_neg, map_neg, h2]
    rw [coe_mirror, heading_flip, smul_neg]
    ext k
    fin_cases k <;> simp [flip]
  · exact Bundle.TotalSpace.ext rfl (heq_of_eq (differential_inNorth r _ _))
  · exact image_congr fun a _ ↦ congrArg (a • ·) (differential_inNorth r _ _)

theorem isMark_closed {s} (hs : s ∈ (closed r).graph.strandsAlong (collarModel 2) id univ) :
    IsMark r s := by
  obtain ⟨i | e, t, -, -, rfl⟩ := hs
  swap
  · exact e.elim0
  let U := BallArc.colour r
  have hq : (DoubledArc.sphereGraph U).curve (.inl i) t = toSphereThree (DoubledArc.curve t) :=
    DoubledArc.curve_sphereGraph U i t
  have hband : (DoubledArc.sphereGraph U).band (.inl i) t = tangentMap (𝓡 3) (𝓡 3) toSphereThree
      (Skein.RibbonExamples.framedPoint (DoubledArc.curve t) (DoubledArc.frame t)) :=
    congrArg (tangentMap (𝓡 3) (𝓡 3) toSphereThree) (DoubledArc.band_circle i t)
  have hv0 : ((DoubledArc.graph U).velocity (.inl i) t : E3) = DoubledArc.velocity t := by
    have he : (DoubledArc.graph U).curve (.inl i) = DoubledArc.curve :=
      funext fun u ↦ congrArg (fun q : TangentBundle (𝓡 3) E3 ↦ q.proj)
        (DoubledArc.band_circle i u)
    show (mfderivWithin 𝓘(ℝ) (𝓡 3) ((DoubledArc.graph U).curve (.inl i)) univ t (1 : ℝ) : E3) = _
    rw [he, mfderivWithin_univ, mfderiv_eq_fderiv]
    exact (DoubledArc.hasDerivAt_curve t).hasFDerivAt.fderiv ▸ one_smul ℝ _
  obtain ⟨h1, h2⟩ := pushVector_curve t
  refine isMark_intro (r := r) (q := toSphereThree (DoubledArc.curve t))
    (v := differential (𝓡 3) (𝓡 3) toSphereThree (DoubledArc.curve t) (DoubledArc.frame t))
    (u := differential (𝓡 3) (𝓡 3) toSphereThree (DoubledArc.curve t) (DoubledArc.velocity t))
    (c := 2 * Real.pi) ?_ ?_ (by positivity) ?_ (Prod.ext rfl (Prod.ext ?_ ?_))
  · show circleMap (spherePoint (DoubledArc.curve t)) = 0
    rw [spherePoint_curve, circleMap_eq_zero_iff]
    simp
  · exact (differential_coe_toSphereThree _ _).trans h1
  · exact (differential_coe_toSphereThree _ _).trans h2
  · refine Eq.trans (b := (closedGraph r).band (.inl i) t) ?_ ?_
    · exact Bundle.TotalSpace.ext rfl (heq_of_eq (differential_id r _ _))
    · refine ((DoubledArc.sphereGraph U).band_map _ _ _ (.inl i) t).trans ?_
      rw [hband]
      rfl
  · refine image_congr fun a _ ↦ congrArg (a • ·) ((differential_id r _ _).trans ?_)
    refine ((DoubledArc.sphereGraph U).velocity_map (f := toBordism) toBordism.contMDiff
      toBordism.injective (fun x ↦ (toBordism.mfderivToContinuousLinearEquiv (by simp) x).injective)
      (.inl i) (mem_univ t)).trans ?_
    have hvs := (DoubledArc.graph U).velocity_map contMDiff_toSphereThree toSphereThree_injective
      mfderiv_toSphereThree_injective (.inl i) (mem_univ t)
    erw [hq]
    refine congrArg (dB _) (hvs.trans ?_)
    erw [hv0]
    rw [show (DoubledArc.graph U).curve (.inl i) t = DoubledArc.curve t from
      congrArg (fun q : TangentBundle (𝓡 3) E3 ↦ q.proj) (DoubledArc.band_circle i t)]
    rfl

/-! ### The gluing -/

theorem state_image : ((state r).graph.image : Set BallArc.domain.Space) =
    (BallArc.graph r).image :=
  (BallArc.cobordism r).graph.image_rescale _

theorem south_image {x : (state r).Carrier} :
    x ∈ (state r).graph.image ↔ circleMap (south x).1 = 0 := by
  refine (Set.ext_iff.1 (state_image r) x).trans
    ((BallArc.circleFunction_val_eq_zero r).symm.trans ?_)
  show BallArc.circleFunction (BallArc.domain.val x) = 0 ↔
    circleMap (spherePoint (halfTurn (BallArc.domain.val x))) = 0
  rw [circleMap_spherePoint, mul_eq_zero, or_iff_right]
  exact Complex.ofReal_ne_zero.2 (div_ne_zero two_ne_zero (sqLength_add_one_pos _).ne')

theorem test_image {x : (test r).Carrier} :
    x ∈ (test r).graph.image ↔ circleMap (south x).1 = 0 :=
  (Set.ext_iff.1 (EmbeddedRibbonGraph.image_reverseWith _ _ _) x).trans (south_image r)

theorem range_inNorth {q : SphereThree} : toBordism q ∈ range (inNorth r) ↔ 0 ≤ q.1 3 := by
  show toBordism q ∈ range (toBordism ∘ (mirror ∘ south)) ↔ _
  rw [range_comp toBordism]
  refine toBordism.injective.mem_set_image.trans ?_
  rw [range_comp mirror]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [range_south] at hp
    rw [coe_mirror]
    simpa [flip] using hp
  · intro h
    refine ⟨mirror q, ?_, mirror_mirror q⟩
    rw [range_south]
    show (mirror q).1 3 ≤ 0
    rw [coe_mirror]
    simpa [flip] using h

theorem range_inSouth {q : SphereThree} : toBordism q ∈ range (inSouth r) ↔ q.1 3 ≤ 0 := by
  show toBordism q ∈ range (toBordism ∘ south) ↔ _
  rw [range_comp toBordism south]
  refine toBordism.injective.mem_set_image.trans ?_
  rw [range_south]
  rfl

theorem mirror_south_eq {x : BallArc.domain.Space} (h : ‖BallArc.domain.val x‖ = 1) :
    mirror (south x) = south x := by
  refine Subtype.ext ?_
  rw [coe_mirror]
  have h3 := (south_apply_three x).2 h
  ext k
  fin_cases k <;> simp [flip, h3]

theorem outFace_state (y) : ‖BallArc.domain.val ((state r).bordism.outFace y)‖ = 1 :=
  (congrArg norm (BallArc.val_outFace _)).trans (norm_eq_of_mem_sphere _)

theorem subsingleton_baseSet : (Subtype.val ⁻¹' ((closed r).basePoints ∪ inSouth r ''
    ((state r).bordism.outFace '' range ((DecoratedSurface.empty r).disjointUnion
      (gradingSphere r (-0))).basePoint)) : Set (closed r).Complement).Subsingleton := by
  have key : ∀ p : (closed r).Complement, p.1 ∈ (closed r).basePoints ∪ inSouth r ''
      ((state r).bordism.outFace '' range ((DecoratedSurface.empty r).disjointUnion
        (gradingSphere r (-0))).basePoint) →
      p.1 = inSouth r (BallArc.bordism.outFace SphereCurves.southPole) := by
    intro p hp
    rcases hp with (⟨x, -, -⟩ | ⟨x, -, -⟩) | hp
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x
    obtain ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, e⟩ := hp
    rw [← e]
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    · exact j.elim0
    show inSouth r (BallArc.bordism.outFace ((leftUnitor (gradingSphere r (-0)))
      (Sum.map _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j)))))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  exact fun p hp q hq ↦ Subtype.ext ((key p hp).trans (key q hq).symm)

/-- The complement of the graph of the state in that of the arc. -/
def stateComplement : C((state r).Complement, (BallArc.cobordism r).Complement) :=
  ⟨fun p ↦ ⟨p.1, fun h ↦ p.2 ((Set.ext_iff.1 (state_image r) _).2 h)⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem mapsTo_stateComplement : MapsTo (stateComplement r)
    (Subtype.val ⁻¹' (state r).basePoints) (Subtype.val ⁻¹' (BallArc.cobordism r).basePoints) :=
  fun _ hp ↦ (DecoratedCobordism.postcomp_basePoints _ _).subset hp

theorem omega_state : (state r).omega =
    RelativeCohomologyOne.map (stateComplement r) (mapsTo_stateComplement r) (BallArc.omega r) :=
  RelativeCohomologyOne.map_map _ _ _ _ _

/-- The class of a cobordism read backwards, pulled back from elsewhere. -/
theorem omega_reverse {S T : DecoratedSurface r} (M : DecoratedCobordism S T)
    (hc : M.graph.numCoupons = 0)
    (h : ∀ x : M.Carrier, ¬ Disjoint (connectedComponent x) M.bordism.outBoundary)
    {Y : Type} [TopologicalSpace Y] {t : Set Y}
    {c₀ : RelativeCohomologyOne Y (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) t}
    (g : C(M.Complement, Y)) (hg : MapsTo g (Subtype.val ⁻¹' M.basePoints) t)
    (he : M.omega = RelativeCohomologyOne.map g hg c₀) :
    ∃ (k : C((M.reverse hc h).Complement, Y))
      (hk : MapsTo k (Subtype.val ⁻¹' (M.reverse hc h).basePoints) t),
      (∀ p, ∃ p' : M.Complement, p'.1 = p.1 ∧ k p = g p') ∧
      (M.reverse hc h).omega = RelativeCohomologyOne.map k hk c₀ := by
  have : IsEmpty (Fin M.graph.numCoupons) := by rw [hc]; infer_instance
  refine ⟨g.comp (M.reverseComplement (rev := M.graph.label) isEmptyElim isEmptyElim),
    fun p hp ↦ hg (M.reverse_basePoints.subset hp), fun p ↦ ⟨_, rfl, rfl⟩, ?_⟩
  show RelativeCohomologyOne.map (M.reverseComplement (rev := M.graph.label) isEmptyElim
    isEmptyElim) _ M.omega = _
  rw [he]
  exact RelativeCohomologyOne.map_map _ _ _ _ c₀

/-- The class of the test, pulled back from the arc. -/
theorem omega_test :
    ∃ (k : C((test r).Complement, (BallArc.cobordism r).Complement))
      (hk : MapsTo k (Subtype.val ⁻¹' (test r).basePoints)
        (Subtype.val ⁻¹' (BallArc.cobordism r).basePoints)),
      (∀ p, ∃ p' : (state r).Complement, p'.1 = p.1 ∧ k p = stateComplement r p') ∧
      (test r).omega = RelativeCohomologyOne.map k hk (BallArc.omega r) :=
  omega_reverse r (state r) rfl (state_components r) (stateComplement r)
    (mapsTo_stateComplement r) (omega_state r)

/-- Pulled back to a half, the winding about the circle is the winding about the arc. -/
theorem map_unit {X : Type} [TopologicalSpace X] {s : Set X}
    (f : C(X, (closed r).Complement))
    (h : MapsTo f s (Subtype.val ⁻¹' ((closed r).basePoints ∪ inSouth r ''
      ((state r).bordism.outFace '' range ((DecoratedSurface.empty r).disjointUnion
        (gradingSphere r (-0))).basePoint))))
    (g : C(X, (BallArc.cobordism r).Complement))
    (hg : MapsTo g s (Subtype.val ⁻¹' (BallArc.cobordism r).basePoints))
    (hf : ∀ p, circleMap (toBordism.symm (f p).1).1 = circleMap (south (g p).1).1)
    (hs : s.Subsingleton) :
    RelativeCohomologyOne.map f h
        (CircleWinding.logClass (unit r) (subsingleton_baseSet r) (turnDegree r)) =
      RelativeCohomologyOne.map g hg (BallArc.omega r) := by
  refine (CircleWinding.map_logClass _ _ _ f h hs).trans (Eq.trans ?_
    (CircleWinding.map_logClass _ _ _ g hg hs).symm)
  refine CircleWinding.logClass_eq_of_div_mem_slitPlane _ _ _ fun p ↦ Or.inl ?_
  show 0 < (circleMap (toBordism.symm (f p).1).1 /
    BallArc.circleFunction (BallArc.domain.val (g p).1)).re
  rw [hf, coe_south, circleMap_spherePoint, mul_div_cancel_right₀ _ (show
    BallArc.circleFunction (BallArc.domain.val (g p).1) ≠ 0 from
      fun h0 ↦ (g p).2 ((BallArc.circleFunction_val_eq_zero r).1 h0)), Complex.ofReal_re]
  exact div_pos two_pos (sqLength_add_one_pos _)

/-- The two halves cover the circle. -/
theorem image_closed : (closed r).graph.image =
    inSouth r '' (state r).graph.image ∪ inNorth r '' (test r).graph.image := by
  have hvalinj := toBordism.injective
  ext z
  obtain ⟨q, rfl⟩ := toBordism.surjective z
  refine Iff.trans (b := circleMap q.1 = 0)
    ((mem_closedGraph_image r).trans (Iff.of_eq
      (congrArg (fun y : SphereThree ↦ circleMap y.1 = 0) (toBordism.symm_apply_apply q)))) ?_
  constructor
  · intro h
    rcases le_total (q.1 3) 0 with h3 | h3
    · obtain ⟨x, hx⟩ := (range_inSouth r).2 h3
      refine Or.inl ⟨x, (south_image r).2 ?_, hx⟩
      rw [show south x = q from hvalinj hx]
      exact h
    · obtain ⟨x, hx⟩ := (range_inNorth r).2 h3
      refine Or.inr ⟨x, (test_image r).2 ?_, hx⟩
      rw [← circleMap_flip, ← coe_mirror, show mirror (south x) = q from hvalinj hx]
      exact h
  · rintro (⟨x, hx, e⟩ | ⟨x, hx, e⟩)
    · rw [← show south x = q from hvalinj e]
      exact (south_image r).1 hx
    · rw [← show mirror (south x) = q from hvalinj e, coe_mirror, circleMap_flip]
      exact (test_image r).1 hx

/-- The strands of the halves make up the circle. -/
theorem strandsAlong_closed : (closed r).graph.strandsAlong (collarModel 2) id univ =
    (state r).graph.strandsAlong (collarModel 2) (inSouth r) univ ∪
      (test r).graph.strandsAlong (collarModel 2) (inNorth r) univ := by
  refine Subset.antisymm (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · obtain ⟨e, t, ht, -, hse⟩ := hs
    have hmem : s.2.1.proj ∈ (closed r).graph.image := by
      rw [hse]; exact Or.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)
    rw [image_closed r] at hmem
    rcases hmem with ⟨x, hx, hxe⟩ | ⟨x, hx, hxe⟩
    · rcases hx with hx | hx
      · obtain ⟨e', t', ht', rfl⟩ := mem_iUnion.1 hx
        have hm : _ ∈ (state r).graph.strandsAlong (collarModel 2) (inSouth r) univ :=
          ⟨e', t', ht', mem_univ _, rfl⟩
        exact Or.inl ((isMark_closed r ⟨e, t, ht, mem_univ _, hse⟩).eq (isMark_south r hm)
          hxe.symm ▸ hm)
      · exact (mem_iUnion.1 hx).choose.elim0
    · rcases hx with hx | hx
      · obtain ⟨e', t', ht', rfl⟩ := mem_iUnion.1 hx
        have hm : _ ∈ (test r).graph.strandsAlong (collarModel 2) (inNorth r) univ :=
          ⟨e', t', ht', mem_univ _, rfl⟩
        exact Or.inr ((isMark_closed r ⟨e, t, ht, mem_univ _, hse⟩).eq (isMark_north r hm)
          hxe.symm ▸ hm)
      · exact (mem_iUnion.1 hx).choose.elim0
  · have hs' : IsMark r s := hs.elim (isMark_south r) (isMark_north r)
    have hmem : s.2.1.proj ∈ (closed r).graph.image := by
      rw [image_closed r]
      rcases hs with ⟨e, t, ht, -, rfl⟩ | ⟨e, t, ht, -, rfl⟩
      · exact Or.inl ⟨_, Or.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩), rfl⟩
      · exact Or.inr ⟨_, Or.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩), rfl⟩
    rcases hmem with hmem | hmem
    · obtain ⟨e, t, ht, hte⟩ := mem_iUnion.1 hmem
      have hm : _ ∈ (closed r).graph.strandsAlong (collarModel 2) id univ :=
        ⟨e, t, ht, mem_univ _, rfl⟩
      exact hs'.eq (isMark_closed r hm) hte.symm ▸ hm
    · exact (mem_iUnion.1 hmem).choose.elim0

/-- The first half goes in preserving orientation. -/
theorem isOrientationPreserving_inSouth :
    IsOrientationPreserving (state r).bordism.orientation (closed r).bordism.orientation
      (inSouth r) :=
  (isOrientationPreserving_closedBordismDiffeomorph 2 _).comp
    isOrientationPreserving_south (toBordism.mdifferentiable (by simp))
    (contMDiff_south.mdifferentiable (by simp))

/-- The second half goes in preserving orientation. -/
theorem isOrientationPreserving_inNorth :
    IsOrientationPreserving (test r).bordism.orientation (closed r).bordism.orientation
      (inNorth r) := by
  refine (isOrientationPreserving_closedBordismDiffeomorph 2 _).comp ?_
    (toBordism.mdifferentiable (by simp))
    ((contMDiff_mirror.comp contMDiff_south).mdifferentiable (by simp))
  show IsOrientationPreserving (-BallArc.domain.orientation) _ (mirror ∘ south)
  exact IsOrientationPreserving.comp (o' := -ManifoldOrientation.sphere 3)
    (by
      have := isOrientationPreserving_neg_neg_iff.2 isOrientationReversing_mirror
      rwa [neg_neg] at this)
    (isOrientationPreserving_neg_neg_iff.2 isOrientationPreserving_south)
    (contMDiff_mirror.mdifferentiable (by simp)) (contMDiff_south.mdifferentiable (by simp))

/-- The winding about the circle restricts to the class of the first half. -/
theorem exists_map_inSouth : ∃ f h,
    (∀ p : (state r).Complement, (f p : (closed r).Carrier) = inSouth r p.1) ∧
      RelativeCohomologyOne.map (s := Subtype.val ⁻¹' (state r).basePoints)
        (t := Subtype.val ⁻¹' ((closed r).basePoints ∪ inSouth r ''
          ((state r).bordism.outFace '' range ((DecoratedSurface.empty r).disjointUnion
            (gradingSphere r (-0))).basePoint))) f h
        (CircleWinding.logClass (unit r) (subsingleton_baseSet r) (turnDegree r)) =
      (state r).omega := by
  refine ⟨⟨fun p ↦ ⟨inSouth r p.1, fun h ↦ p.2 ((south_image r).2 ?_)⟩,
    ((toBordism.continuous.comp contMDiff_south.continuous).comp
      continuous_subtype_val).subtype_mk _⟩, ?_, fun _ ↦ rfl, ?_⟩
  · rw [← toBordism.symm_apply_apply (south p.1)]
    exact (mem_closedGraph_image r).1 h
  · rintro p (⟨x, -, -⟩ | hp)
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x
    · exact Or.inr ⟨_, hp, rfl⟩
  refine (map_unit r _ _ _ _ (fun p ↦ ?_) fun p hp q hq ↦
    Subtype.ext (congrArg Subtype.val (BallArc.subsingleton_basePoints r
      (mapsTo_stateComplement r hp) (mapsTo_stateComplement r hq)) :)).trans (omega_state r).symm
  exact congrArg (fun q : SphereThree ↦ circleMap q.1) (toBordism.symm_apply_apply (south p.1))

/-- The winding about the circle restricts to the class of the second half. -/
theorem exists_map_inNorth : ∃ f h,
    (∀ p : (test r).Complement, (f p : (closed r).Carrier) = inNorth r p.1) ∧
      RelativeCohomologyOne.map (s := Subtype.val ⁻¹' (test r).basePoints)
        (t := Subtype.val ⁻¹' ((closed r).basePoints ∪ inSouth r ''
          ((state r).bordism.outFace '' range ((DecoratedSurface.empty r).disjointUnion
            (gradingSphere r (-0))).basePoint))) f h
        (CircleWinding.logClass (unit r) (subsingleton_baseSet r) (turnDegree r)) =
      (test r).omega := by
  obtain ⟨k, hk, hkv, hc⟩ := omega_test r
  refine ⟨⟨fun p ↦ ⟨inNorth r p.1, fun h ↦ p.2 ((test_image r).2 ?_)⟩,
    ((toBordism.continuous.comp (contMDiff_mirror.comp contMDiff_south).continuous).comp
      continuous_subtype_val).subtype_mk _⟩, ?_, fun _ ↦ rfl, ?_⟩
  · rw [← circleMap_flip, ← coe_mirror, ← toBordism.symm_apply_apply (mirror (south p.1))]
    exact (mem_closedGraph_image r).1 h
  · rintro p (⟨y, hy, e⟩ | ⟨x, -, -⟩)
    · refine Or.inr ⟨_, ⟨y, hy, rfl⟩, ?_⟩
      show _ = inNorth r p.1
      rw [← e]
      exact congrArg toBordism (mirror_south_eq (outFace_state r y)).symm
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x
  refine (map_unit r _ _ _ _ (fun p ↦ ?_) fun p hp q hq ↦ ?_).trans hc.symm
  · obtain ⟨p', e, he⟩ := hkv p
    rw [he]
    show circleMap (toBordism.symm (toBordism (mirror (south p.1)))).1 = circleMap (south p'.1).1
    rw [toBordism.symm_apply_apply, coe_mirror, circleMap_flip]
    exact congrArg (fun x : BallArc.domain.Space ↦ circleMap (south x).1) e.symm
  · obtain ⟨p', e, hp'⟩ := hkv p
    obtain ⟨q', e', hq'⟩ := hkv q
    have hpq : stateComplement r p' = stateComplement r q' := hp'.symm.trans
      ((BallArc.subsingleton_basePoints r (hk hp) (hk hq)).trans hq')
    exact Subtype.ext (e.symm.trans
      ((congrArg Subtype.val hpq : _).trans e'))

/-- The two balls glue to the sphere with the round circle. -/
theorem isGluing_state_test : DecoratedCobordism.IsGluing (state r) (test r) (closed r) := by
  have : IsEmpty (DecoratedSurface.empty r).surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  have hvalinj := toBordism.injective
  refine ⟨?_, inSouth r, inNorth r,
    ⟨toBordism.contMDiff.comp contMDiff_south, toBordism.injective.comp injective_south,
      fun x v w h ↦ ?_, isOrientationPreserving_inSouth r⟩,
    ⟨toBordism.contMDiff.comp (contMDiff_mirror.comp contMDiff_south),
      toBordism.injective.comp (mirror.injective.comp injective_south), fun x v w h ↦ ?_,
      isOrientationPreserving_inNorth r⟩,
    ?_, ?_, fun y ↦ ?_, fun x ↦ isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x,
    fun x ↦ isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x,
    image_closed r, ?_, strandsAlong_closed r,
    CircleWinding.logClass (unit r) (subsingleton_baseSet r) (turnDegree r),
    exists_map_inSouth r, exists_map_inNorth r, ?_⟩
  · have hω := (((DecoratedSurface.empty r).disjointUnion
      (gradingSphere r (-0))).surface).cupForm_isAlt
    show (0 : ℤ) = 0 + -0 - maslovIndex _ ((state r).bordism.pushLagrangian _) _
      ((state r).bordism.pushLagrangian _)
    rw [maslovIndex_self_outer hω]
    simp
  · exact injective_differential_south x
      ((toBordism.mfderivToContinuousLinearEquiv (by simp) _).injective
        (((differential_inSouth r x v).symm.trans h).trans (differential_inSouth r x w)))
  · exact injective_differential_south x (injective_differential_mirror _
      ((toBordism.mfderivToContinuousLinearEquiv (by simp) _).injective
        (((differential_inNorth r x v).symm.trans h).trans (differential_inNorth r x w))))
  · refine eq_univ_of_forall fun z ↦ ?_
    obtain ⟨q, rfl⟩ := toBordism.surjective z
    exact (le_total (q.1 3) 0).imp (range_inSouth r).2 (range_inNorth r).2
  · ext z
    obtain ⟨q, rfl⟩ := toBordism.surjective z
    constructor
    · rintro ⟨h1, h2⟩
      have hq : q.1 3 = 0 := le_antisymm ((range_inSouth r).1 h1) ((range_inNorth r).1 h2)
      obtain ⟨x, hx⟩ := h1
      have hn : ‖BallArc.domain.val x‖ = 1 :=
        (south_apply_three x).1 (by rw [show south x = q from hvalinj hx]; exact hq)
      exact ⟨x, ⟨(leftUnitor (gradingSphere r (-0))).symm ⟨_, mem_sphere_zero_iff_norm.2 hn⟩,
        BallArc.exists_outFace_eq hn⟩, hx⟩
    · rintro ⟨x, ⟨y, rfl⟩, hx⟩
      refine ⟨⟨_, hx⟩, (state r).bordism.outFace y, Eq.trans ?_ hx⟩
      exact congrArg toBordism (mirror_south_eq (outFace_state r y))
  · exact congrArg toBordism (mirror_south_eq (outFace_state r y)).symm
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨k, -⟩
      exact Fin.elim0 k
    · rintro _ (⟨k, -⟩ | ⟨k, -⟩) <;> exact Fin.elim0 k
  · exact CircleWinding.map_logClass (unit r) _ _ _ _ (subsingleton_basePoints r)

/-- The composite of the ball with its reverse is the sphere with the round circle. -/
theorem isComposite_state_test : DecoratedCobordism.IsComposite (state r) (test r) (closed r) :=
  ⟨_, _, _, DecoratedCobordism.isDiffeomorphic_refl _, DecoratedCobordism.isDiffeomorphic_refl _,
    DecoratedCobordism.isDiffeomorphic_refl _, isGluing_state_test r⟩

end Canon.DoubledBall

end
