import Canon.TangleGeneral.Generation.Proofs.Arc.Framed
import Canon.TangleGeneral.Generation.Proofs.Arc.Tangle
import Canon.TangleGeneral.Generation.Proofs.Classes.Marked
import Canon.TangleGeneral.Generation.Proofs.OpenCurve

/-!
# The marked families of framed arcs

A framed arc is a framed family of curves in its boxes: the turning vectors are its unit vectors,
scaled at the start to the velocity.  So it gives a marked family of curves, whose unit normals
are the unit vectors of the arc and whose marks are its marks, naturally in the parameters.

## Main definitions

* `TangleGeneral.Generation.FramedArc.openCurve`: the curves of a framed arc.
* `TangleGeneral.Generation.FramedArc.toMarked`: its marked family.
* `TangleGeneral.Generation.FramedArc.memberPoint`: its point at a parameter.

## Main results

* `TangleGeneral.Generation.FramedArc.toMarked_spatial`: naturality.
* `TangleGeneral.Generation.FramedArc.tangentLift_toMarked`: the unit normals.
-/

open Set Function Metric HigherBord HigherTangle
open TangleGeneral.Labels (points)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Generation.FramedArc

variable {k l m : ℕ} {K : Fin (k + 1) → ℕ} {c : ∀ i, Fin (K i)} {up : Bool}
  (A : FramedArc K c up l)

/-- The points of an arc on the vector space of parameters. -/
def pathMap (q : ℝ × (Fin (l + 1) → ℝ)) : Fin (k + 1) → ℝ :=
  A.arc.coord (OpenCurve.simplexPoint q.2) q.1

/-- Over the simplex they are the points of the arc. -/
theorem pathMap_val (v : ℝ) (s : ExtSimplex l) : A.pathMap (v, s.1) = A.arc.coord s v := by
  rw [pathMap, OpenCurve.simplexPoint_val]

/-- They are smooth. -/
theorem contDiff_pathMap : ContDiff ℝ ∞ A.pathMap := by
  obtain ⟨G, hG, h⟩ := A.arc.smooth_coord
  rw [show A.pathMap = fun q ↦ G ((OpenCurve.simplexPoint q.2).1, q.1) from
    funext fun q ↦ (h _ _).symm]
  exact hG.comp ((OpenCurve.contDiff_simplexPoint_val.comp contDiff_snd).prodMk contDiff_fst)

/-- Their derivative in the parameter is the velocity of the arc. -/
theorem fderiv_pathMap (v : ℝ) (s : ExtSimplex l) :
    fderiv ℝ A.pathMap (v, s.1) (1, 0) = A.arc.velocity s v := by
  have h := ((A.contDiff_pathMap.differentiable (by simp) (v, s.1)).hasFDerivAt.comp_hasDerivAt v
    ((hasDerivAt_id v).prodMk (hasDerivAt_const v s.1)))
  rw [Arc.velocity, show A.arc.coord s = A.pathMap ∘ fun t ↦ (id t, s.1) from
    funext fun t ↦ (A.pathMap_val t s).symm]
  exact h.deriv.symm

/-- The factor of the turning vectors: the speed at the start, one at the end. -/
def scale (q : ℝ × ExtSimplex l × unitInterval) : ℝ :=
  (1 - (q.2.2 : ℝ)) * ‖boxVector (A.arc.velocity q.2.1 q.1)‖ + (q.2.2 : ℝ)

/-- The factor is positive. -/
theorem scale_pos (q : ℝ × ExtSimplex l × unitInterval) : 0 < A.scale q := by
  have hn : 0 < ‖boxVector (A.arc.velocity q.2.1 q.1)‖ := norm_pos_iff.2 fun e ↦
    A.arc.velocity_ne_zero _ _ (funext fun i ↦ congrArg (fun u ↦ u (Sum.inr i)) e)
  rcases q.2.2.2.2.eq_or_lt with h | h
  · simp [scale, h]
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) hn) q.2.2.2.1

/-- The turning vectors: the unit vectors of the arc times the factor. -/
def turning (q : ℝ × ExtSimplex l × unitInterval) : Fin (k + 1) → ℝ :=
  fun i ↦ A.scale q *
    (A.lift ((q.1, q.2.1), q.2.2) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i)

/-- In Euclidean coordinates they are multiples of the unit vectors. -/
theorem boxVector_turning (q : ℝ × ExtSimplex l × unitInterval) :
    boxVector (A.turning q) =
      A.scale q • (A.lift ((q.1, q.2.1), q.2.2) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) := by
  ext (i | i)
  · exact i.elim0
  · rfl

/-- The turning vectors are continuous. -/
theorem continuous_turning : Continuous A.turning := by
  have hv : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ A.arc.velocity q.2.1 q.1 :=
    A.arc.smooth_coord.deriv.continuous.comp (continuous_snd.fst.prodMk continuous_fst)
  have ht : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ (q.2.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd.snd
  exact continuous_pi fun i ↦
    (((continuous_const.sub ht).mul ((boxVectorL k).continuous.comp hv).norm).add ht).mul
      ((PiLp.continuous_apply 2 _ _).comp (continuous_subtype_val.comp
        (A.lift.continuous.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk
          continuous_snd.snd))))

/-- **The curves of a framed arc.** -/
def openCurve : OpenCurve A.arc.I where
  dom := univ
  isOpen_dom := isOpen_univ
  path := A.pathMap
  smooth_path := A.contDiff_pathMap.contDiffOn
  injective s v w _ _ h := A.arc.coord_injective s (by rwa [← A.pathMap_val, ← A.pathMap_val])
  proper Q hQ hQc := by
    have h : {p : ℝ × ExtSimplex l | (p.1, p.2.1) ∈ univ ∧
        ((A.pathMap (p.1, p.2.1), p.2) : _ × _) ∈ Q} =
        Prod.swap '' {p | (A.arc.coord p.1 p.2, p.1) ∈ Q} := by
      ext ⟨v, s⟩
      rw [image_swap_eq_preimage_swap]
      simp [pathMap_val]
    rw [h]
    exact (A.arc.isCompact_preimage hQc hQ).image continuous_swap
  line := A.turning
  continuousOn_line := A.continuous_turning.continuousOn
  line_ne_zero q _ e := smul_ne_zero (A.scale_pos q).ne'
    (ne_zero_of_mem_unit_sphere (A.lift ((q.1, q.2.1), q.2.2))) (by
      rw [← A.boxVector_turning, e]
      exact map_zero (boxVectorL k))
  line_zero v s _ := by
    funext i
    rw [A.fderiv_pathMap]
    refine Eq.trans ?_ (congrArg (fun u : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) ↦ u (Sum.inr i))
      (A.lift_zero v s).symm)
    simp [turning, scale]
  line_one v s _ := by
    funext i
    simp [turning, scale, A.lift_one, upward, Pi.single_apply]

/-- The velocity of the curves is that of the arc. -/
theorem openCurve_velocity (v : ℝ) (s : ExtSimplex l) :
    A.openCurve.velocity (v, s.1) = A.arc.velocity s v :=
  A.fderiv_pathMap v s

/-- **The curves are placed.** -/
theorem isPlaced_openCurve : A.openCurve.IsPlaced where
  avoid v s _ _ i j h := by
    change (A.arc.I i.castSucc).b j s < A.pathMap (v, s.1) i.castSucc
    change (A.arc.I i.castSucc).a j s ≤ A.pathMap (v, s.1) i.castSucc at h
    rw [pathMap_val] at h ⊢
    exact not_le.1 fun h' ↦
      A.arc.notMem_interval_of_mem_gap (A.arc.coord_castSucc_mem s v i) j ⟨h, h'⟩
  transverse v s _ _ j h h' := by
    change (A.arc.I (Fin.last k)).a j s ≤ A.pathMap (v, s.1) (Fin.last k) at h
    change A.pathMap (v, s.1) (Fin.last k) ≤ (A.arc.I (Fin.last k)).b j s at h'
    rw [pathMap_val, A.arc.coord_last] at h h'
    rw [A.openCurve_velocity]
    intro e
    obtain rfl := (A.arc.velocity_last_eq_zero_iff s v).1 e
    refine A.arc.notMem_interval_of_mem_gap (A.arc.centre_mem s) j ?_
    simpa [profile] using And.intro h h'

/-- The points of the curves are those of the arc. -/
theorem openCurve_carrier : A.openCurve.carrier = A.arc.carrier := by
  ext x
  refine ⟨fun ⟨_, v, _, e⟩ ↦ ⟨v, (A.pathMap_val v x.2.2).symm.trans e.symm⟩, fun ⟨v, e⟩ ↦ ?_⟩
  refine ⟨?_, v, trivial, e.symm.trans (A.pathMap_val v x.2.2).symm⟩
  have h := A.arc.coord_mem_box x.2.2 v
  rwa [e] at h

/-- The parameter of a point. -/
theorem openCurve_coord (v : ℝ) (s : ExtSimplex l) :
    A.openCurve.coord (A.arc.coord s v, s) = v := by
  rw [← A.pathMap_val]
  exact A.openCurve.coord_path (v := v) (s := s) trivial

/-- A point is the point of the arc at its parameter. -/
theorem coord_openCurve_coord {x : Total 0 (k + 1) l} (hx : x ∈ A.openCurve.carrier) :
    A.arc.coord x.2.2 (A.openCurve.coord x.2) = x.2.1 :=
  (A.pathMap_val _ _).symm.trans (A.openCurve.coord_spec hx).2.symm

/-- The parameters of the points, continuously. -/
def paramMap : C(points A.openCurve.carrier, ℝ × ExtSimplex l) where
  toFun q := (A.openCurve.coord ((euclid 0 (k + 1)).symm q.1.1 |>.2, q.1.2), q.1.2)
  continuous_toFun := (A.openCurve.continuousOn_coord.comp_continuous
    ((((euclid 0 (k + 1)).symm.continuous.comp (continuous_subtype_val.fst)).snd).prodMk
      continuous_subtype_val.snd) fun q ↦ ⟨q.2.1, q.2.2⟩).prodMk continuous_subtype_val.snd

/-- **The marked family of a framed arc.** -/
def toMarked : MarkedSimplex K l where
  toTangSimplex := A.openCurve.tangle A.isPlaced_openCurve
  mark := A.mark.comp A.paramMap

/-- The points of the marked family are those of the arc. -/
theorem toMarked_M : A.toMarked.M = A.arc.carrier :=
  A.openCurve_carrier

/-- The point of the arc at a parameter, as a point of the family. -/
def memberPoint (v : ℝ) (s : ExtSimplex l) : MemberPoint A.toMarked.toTangSimplex :=
  ⟨(euclid 0 (k + 1) ((0 : Fin 0 → ℝ), A.arc.coord s v), s), euclid_mem_fibre
    (x := ((0 : Fin 0 → ℝ), A.arc.coord s v, s))
    (by rw [toMarked_M]; exact ⟨v, rfl⟩)⟩

/-- The parameter of a point of the family. -/
def timeOf (p : MemberPoint A.toMarked.toTangSimplex) : ℝ × ExtSimplex l :=
  A.paramMap p

/-- The parameter of the point at a parameter. -/
theorem timeOf_memberPoint (v : ℝ) (s : ExtSimplex l) :
    A.timeOf (A.memberPoint v s) = (v, s) :=
  Prod.ext (A.openCurve_coord v s) rfl

/-- **The unit normals of the family are the vectors of the arc.** -/
theorem tangentLift_toMarked (p : MemberPoint A.toMarked.toTangSimplex) (t : unitInterval) :
    tangentLift A.toMarked.toTangSimplex (p, t) = A.lift (A.timeOf p, t) := by
  refine (DFunLike.congr_fun (eq_normalLift _ (framingPlanes A.toMarked.toTangSimplex)
    (framingPlanes_one A.toMarked.toTangSimplex)
    (A.lift.comp (A.paramMap.prodMap (ContinuousMap.id unitInterval))) (fun q ↦ ?_) fun a ↦ ?_)
      (p, t)).symm
  · refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff
      (orthHyperplane (finrank_curveSpace 0 k) (A.lift (A.timeOf q.1, q.2))).2.1
        (framingPlanes A.toMarked.toTangSimplex q).2.1).2 ?_)
    refine (toSubmodule_orthHyperplane _ _).trans (Eq.trans ?_ (Curve.toSubmodule_normalPlane
      (A.openCurve.boxVector_line_ne_zero (q := q.1.1) q.1.2 q.2)).symm)
    change _ = (ℝ ∙ boxVector (A.turning ((A.timeOf q.1).1, (A.timeOf q.1).2, q.2)))ᗮ
    rw [A.boxVector_turning, Submodule.span_singleton_smul_eq
      (Ne.isUnit (A.scale_pos _).ne')]
  · exact A.lift_one _ _

/-- The mark of the family at the point at a parameter. -/
theorem mark_memberPoint (v : ℝ) (s : ExtSimplex l) :
    A.toMarked.mark (A.memberPoint v s) = A.mark (v, s) :=
  congrArg A.mark (A.timeOf_memberPoint v s)

/-- **The marked families commute with maps of vertices.** -/
theorem toMarked_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (A.spatial f).toMarked = A.toMarked.spatial f := by
  have hc : ∀ s v, (A.spatial f).arc.coord s v = A.arc.coord (ExtSimplex.map f s) v :=
    fun s v ↦ congrFun (A.arc.coord_spatial f s) v
  have hp : ∀ (w : Fin (k + 1) → ℝ) (s : ExtSimplex m),
      ((0 : Fin 0 → ℝ), w, s) ∈ (A.spatial f).openCurve.carrier →
      (A.spatial f).openCurve.coord (w, s) = A.openCurve.coord (w, ExtSimplex.map f s) := by
    intro w s hw
    obtain ⟨v, rfl⟩ : ∃ v, (A.spatial f).arc.coord s v = w := by
      rw [openCurve_carrier] at hw
      exact hw
    rw [openCurve_coord, hc, openCurve_coord]
  have hM : (A.spatial f).openCurve.carrier = Total.map f ⁻¹' A.openCurve.carrier := by
    rw [openCurve_carrier, openCurve_carrier]
    ext x
    exact exists_congr fun v ↦ (congrArg (· = x.2.1) (hc x.2.2 v)).to_iff
  have hI : (A.spatial f).toMarked.I = fun i ↦ (A.toMarked.I i).spatial f := rfl
  refine MarkedSimplex.ext_mark (TangSimplex.ext_framing (PBordSimplex.ext hI hM)
    fun s v hv hv' t ↦ ?_) fun q hq hq' ↦ ?_
  · have e := hp _ s (show ((0 : Fin 0 → ℝ), (fun i ↦ v (Sum.inr i)), s) ∈ _ by
      rw [show (0 : Fin 0 → ℝ) = fun i ↦ v (Sum.inl i) from Subsingleton.elim _ _]
      exact hv)
    refine Curve.normalPlane_congr
      (hv := (A.spatial f).openCurve.boxVector_line_ne_zero (q := (v, s)) hv t)
      (hw := A.openCurve.boxVector_line_ne_zero (q := (v, ExtSimplex.map f s)) hv' t)
      (congrArg boxVector ?_)
    change (A.spatial f).turning ((A.spatial f).openCurve.coord _, s, t) =
      A.turning (A.openCurve.coord _, ExtSimplex.map f s, t)
    rw [e]
    funext i
    simp only [turning, scale, spatial, Arc.velocity_spatial]
    rfl
  · refine congrArg A.mark (Prod.ext ?_ rfl)
    exact hp _ q.2 (show ((0 : Fin 0 → ℝ), ((euclid 0 (k + 1)).symm q.1).2, q.2) ∈ _ by
      rw [show (0 : Fin 0 → ℝ) = ((euclid 0 (k + 1)).symm q.1).1 from Subsingleton.elim _ _]
      exact hq)

end TangleGeneral.Generation.FramedArc
