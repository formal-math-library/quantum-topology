import Canon.TangleGeneral.FramedFunctions.Proofs.CovectorWrite
import Canon.TangleGeneral.FramedFunctions.Proofs.FrameLabels
import Canon.TangleGeneral.FramedFunctions.Proofs.TangFamily

/-!
# Marks on curves read as frames with labels

At a point of a member of tangles of curves a value is a path of planes and a mark, a covector of
`ℝ^k × ℝ`.  It is read as the frame of the path and the value of the mark on its vector, and it
continues along frames and labels by the planes of the frames and by changing the mark along the
vectors alone.  When a condition on marks at points of members is a condition on these data, this
is a reading of marked curves as families with frames and labels.

## Main definitions

* `TangleGeneral.FramedFunctions.frameVelocity v`: the vector of a frame of curves, as times.
* `TangleGeneral.FramedFunctions.MarkedPaths π`: the values.
* `TangleGeneral.FramedFunctions.writeMarked z f r`: the continued value.
* `TangleGeneral.FramedFunctions.markReading`: the reading.

## Main results

* `TangleGeneral.FramedFunctions.frameSpan_pathFrame`: the frame of a path spans its tangent space.
* `TangleGeneral.FramedFunctions.framePlane_pathFrame`: its plane is the start of the path.
-/

open Set Canon Canon.Bordism HigherBord HigherTangle Module CobordismGeneral
open TangleGeneral.Continuous (Plane PlanePath IsPlanePath toEuclid ofEuclid_toEuclid)
open TangleGeneral.Labels (PathSpace)
open scoped unitInterval Matrix

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.FramedFunctions

variable {k n : ℕ}

/-- A space without heights for which a path is admissible has the dimension of the times. -/
theorem finrank_eq_of_isPlanePath {W : Submodule ℝ (Canon.Bordism.Ambient (k + n))}
    {γ : PlanePath k n} (h : IsPlanePath W γ) (h0 : ∀ w ∈ W, w.1 = 0) : finrank ℝ W = n := by
  have hinj : Function.Injective ((toEuclid (k + n)).toLinearMap.domRestrict W) := fun a b hab ↦
    Subtype.ext ((ofEuclid_toEuclid (h0 _ a.2)).symm.trans
      ((congrArg _ hab).trans (ofEuclid_toEuclid (h0 _ b.2))))
  have h1 := Submodule.finrank_add_finrank_orthogonal (W.map (toEuclid (k + n)).toLinearMap)
  rw [← h, show finrank ℝ ↥((γ 0).toSubmodule) = 0 + k from (γ 0).2.2, finrank_euclideanSpace,
    ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin] at h1
  omega

section PathFrame

variable {γ : PlanePath k (n + 1)} (hγ : (γ 1).toSubmodule = basePlane 0 k (n + 1))
  {W : Submodule ℝ (Canon.Bordism.Ambient (k + (n + 1)))}
include hγ

/-- The frame of an admissible path spans the tangent space. -/
theorem frameSpan_pathFrame (h : IsPlanePath W γ) (h0 : ∀ w ∈ W, w.1 = 0) :
    frameSpan k (pathFrame γ) = W := by
  rw [frameSpan, span_eq_of_isAdmissible (isAdmissible_pathFrame hγ h h0)
    ((LinearEquiv.finrank_map_eq _ _).trans (finrank_eq_of_isPlanePath h h0)),
    ← Submodule.map_comp]
  exact (congrArg (Submodule.map · W)
    (LinearMap.ext (prependTimesEquiv k (n + 1)).symm_apply_apply)).trans (Submodule.map_id W)

/-- The plane of the frame of an admissible path is the start of the path. -/
theorem framePlane_pathFrame (h : IsPlanePath W γ) (h0 : ∀ w ∈ W, w.1 = 0) :
    framePlane (pathFrame γ) = γ 0 :=
  RealGrassmannian.eq_of_toSubmodule_eq <|
    (toSubmodule_framePlane (isFrameIn_pathFrame hγ h h0)).trans <|
    (congrArg (fun V : Submodule ℝ _ ↦ (V.map (toEuclid (k + (n + 1))).toLinearMap)ᗮ)
      (frameSpan_pathFrame hγ h h0)).trans h.symm

end PathFrame

/-- The vector of a frame of curves, with the coordinates of space read as times. -/
def frameVelocity (v : Fin 1 → Canon.Bordism.Ambient 1) : Fin (k + 1) → ℝ :=
  ((prependTimesEquiv k 1).symm (v 0)).2

/-- The vector is continuous in the frame. -/
theorem continuous_frameVelocity : Continuous (frameVelocity (k := k)) :=
  continuous_snd.comp ((prependTimesEquiv k 1).symm.continuous.comp (continuous_apply 0))

/-- The vector of a frame in space does not vanish. -/
theorem frameVelocity_ne_zero {v : Fin 1 → Canon.Bordism.Ambient 1} (hv : IsFrameIn k v) :
    frameVelocity (k := k) v ≠ 0 := fun h ↦
  hv.1.ne_zero 0 ((prependTimesEquiv k 1).symm.map_eq_zero_iff.1
    (Prod.ext (funext fun j ↦ hv.2 0 (j + k) (Nat.le_add_left k j)) h))

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k 1)}

/-- The values: a label with a mark and a path of planes to the plane of the label, as the labels
of marked members. -/
abbrev MarkedPaths (π : C(X, Plane k 1)) : Type :=
  PathSpace (π.comp (ContinuousMap.fst : C(X × (Fin (k + 1) → ℝ), X)))

/-- A value continued along frames and labels: the path back along the planes of the frames, the
mark changed along the last vector to the last label. -/
def writeMarked (z : MarkedPaths π)
    (f : I → (Fin 1 → Canon.Bordism.Ambient 1) × ℝ) (r : I) :
    MarkedPaths π :=
  ⟨((z.1.1.1, writeMark z.1.1.2 (frameVelocity (f r).1) (f r).2),
    writePath z.1.2 (fun t ↦ (f t).1) r), (writePath_end z.1.2 _ r).trans z.2⟩

variable (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k 1)
include hπ

/-- The paths of values end at the base plane. -/
theorem markPath_one (z : MarkedPaths π) :
    (z.1.2 1).toSubmodule = basePlane 0 k 1 := by
  rw [z.2]
  exact hπ z.1.1.1

/-- The plane of the frame read off an admissible value is the start of its path. -/
theorem framePlane_markPath {W : Submodule ℝ (Canon.Bordism.Ambient (k + 1))}
    {z : MarkedPaths π}
    {f : I → (Fin 1 → Canon.Bordism.Ambient 1) × ℝ} (hz : IsLabelPlane _ W z)
    (h : (f 0).1 = pathFrame z.1.2) : framePlane (f 0).1 = z.1.2 0 := by
  rw [h]
  exact framePlane_pathFrame (markPath_one hπ z) hz.1 hz.2

/-- **Marked curves read as frames and labels**, when a condition on marks at points of members
is the condition `Q` on the data of the frame and of the value of the mark on its vector. -/
def markReading {Q : CriticalData 1 ℝ → Prop}
    {Good : Set (Canon.Bordism.Ambient (k + 1)) → Canon.Bordism.Ambient (k + 1) →
      (Fin (k + 1) → ℝ) → Prop}
    (hdata : ∀ {K : Fin (k + 1) → ℕ} {μ : FamilyMember (k + 1) 1 K}
      {p : Canon.Bordism.Ambient (k + 1)} {v : Fin 1 → Canon.Bordism.Ambient 1}
      (w : Fin (k + 1) → ℝ),
      IsMemberFamily 1 (fun _ : Canon.TopologicalSimplex 0 ↦ μ) → (∀ q ∈ μ.union, q.1 = 0) →
      p ∈ μ.union → IsFrameIn k v →
      frameSpan k v = Submodule.span ℝ (tangentConeAt ℝ μ.union p) →
        (HasDataAt Q (prependTimesEquiv k 1 '' μ.union) (prependTimesEquiv k 1 p)
          (v, w ⬝ᵥ frameVelocity v) ↔ Good μ.union p w)) :
    FramedReading k 0 ℝ (MarkedPaths π) (IsLabelPlane _)
      (fun U p z ↦ Good U p z.1.1.2) Q where
  read z := (pathFrame z.1.2, z.1.1.2 ⬝ᵥ frameVelocity (pathFrame z.1.2))
  write := writeMarked
  continuous_read {_ _ v} hv _ := by
    have hp := continuous_pathFrame.comp (continuous_snd.comp (continuous_subtype_val.comp hv))
    exact hp.prodMk ((continuous_snd.comp (continuous_fst.comp
      (continuous_subtype_val.comp hv))).dotProduct (continuous_frameVelocity.comp hp))
  isAdmissible_read h _ := isAdmissible_pathFrame (markPath_one hπ _) h.1 h.2
  write_zero {_ v f} h _ hf := by
    refine Subtype.ext (Prod.ext (Prod.ext rfl ?_) ?_)
    · change writeMark v.1.1.2 (frameVelocity (f 0).1) (f 0).2 = _
      rw [hf]
      exact writeMark_dotProduct_self _ _
    · exact writePath_zero (f := fun t ↦ (f t).1)
        (framePlane_markPath hπ h (congrArg Prod.fst hf))
  adm_write r h _ hc hmem hf :=
    ⟨isPlanePath_writePath (continuous_fst.comp hc) hmem
        (framePlane_markPath hπ h (congrArg Prod.fst hf)) r,
      fst_eq_zero_of_mem_frameSpan (hmem r)⟩
  continuous_write {Y _ v f r} hv hf hr hadm hmem h0 := by
    have hz := continuous_subtype_val.comp hv
    have hfr := hf.comp (continuous_id.prodMk hr)
    refine (((continuous_fst.comp (continuous_fst.comp hz)).prodMk
      (continuous_writeMark (continuous_snd.comp (continuous_fst.comp hz))
        (continuous_frameVelocity.comp (continuous_fst.comp hfr)) (continuous_snd.comp hfr)
        fun x ↦ frameVelocity_ne_zero (hmem x (r x)))).prodMk ?_).subtype_mk _
    refine continuous_writePath (continuous_snd.comp hz) (continuous_fst.comp hf) hr hmem fun x ↦ ?_
    obtain ⟨W, hW, -⟩ := hadm x
    exact framePlane_markPath hπ hW (congrArg Prod.fst (h0 x))
  good_read {_ _ _ v} hm h0 hp h hgood :=
    (hdata v.1.1.2 hm h0 hp (isFrameIn_pathFrame (markPath_one hπ v) h.1 h.2)
      (frameSpan_pathFrame (markPath_one hπ v) h.1 h.2)).2 hgood
  good_write {_ μ p _ v f} r hm h0 hp _ _ _ hmem _ hspan hdat := by
    refine (hdata (writeMarked v f r).1.1.2 hm h0 hp (hmem r) hspan).1 ?_
    rwa [show (writeMarked v f r).1.1.2 ⬝ᵥ frameVelocity (f r).1 = (f r).2 from
      writeMark_dotProduct (frameVelocity_ne_zero (hmem r))]

end TangleGeneral.FramedFunctions
