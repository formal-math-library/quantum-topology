import Canon.Lemmas.TangleGeneral.HyperplaneNormal
import Canon.Lemmas.Tangle.Higher.Point
import Canon.Tangle.Higher.Tang
import Canon.Lemmas.TangleGeneral.PlaneTopology
import Mathlib.Topology.CompactOpen

/-!
# The turn of a framed curve at a horizontal point

The framing of a curve in `ℝ^r × ℝ^k × ℝ` is a homotopy of hyperplanes from its normal planes to
the horizontal hyperplane. Its unit normal that ends at the upward vector starts at a unit tangent
vector, which orients the curve: upwards, downwards, or, at a point with horizontal tangent, along
a horizontal direction. At such a point the framing is the same as a path of unit vectors from a
horizontal one to the upward one, the turn of the point.

## Main definitions

* `TangleGeneral.Generation.Turn`: paths of unit vectors from the equator to the upward vector.
* `TangleGeneral.Generation.Turn.plane`: the path of hyperplanes of a turn.
* `TangleGeneral.Generation.tangentLift`: the unit normals of the framings of a family of curves.
* `TangleGeneral.Generation.turnAt`: the turns at the horizontal points of a family of curves.

## Main results

* `TangleGeneral.Generation.tangentSpace_eq_span_tangentLift`: the normals start at tangents.
* `TangleGeneral.Generation.tangentLift_comp`: they commute with maps that keep the framings.
-/

open CategoryTheory Metric Module unitInterval HigherTangle HigherBord

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Generation

variable (r k : ℕ)

/-- The dimension of the space of a curve is one more than its codimension. -/
theorem finrank_curveSpace :
    finrank ℝ (EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) = r + k + 1 := by
  simp [add_assoc]

/-- The upward unit vector, along the last coordinate. -/
def upward : sphere (0 : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) 1 :=
  ⟨EuclideanSpace.single (Sum.inr (Fin.last k)) 1, by simp⟩

/-- The hyperplane orthogonal to the upward vector is the base plane. -/
theorem toSubmodule_orthHyperplane_upward :
    (orthHyperplane (finrank_curveSpace r k) (upward r k)).toSubmodule = basePlane r k 1 := by
  rw [toSubmodule_orthHyperplane]
  ext v
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hj : ∀ j : Fin 1, Fin.natAdd k j = Fin.last k := fun j => Fin.ext (by simp)
  change _ ↔ ∀ j : Fin 1, v (Sum.inr (Fin.natAdd k j)) = 0
  simp [upward, EuclideanSpace.inner_single_left, hj]

/-- **A turn**: a path of unit vectors from a horizontal one to the upward one. -/
abbrev Turn : Type :=
  {γ : C(I, sphere (0 : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) 1) //
    (γ 0 : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) (Sum.inr (Fin.last k)) = 0 ∧
      γ 1 = upward r k}

variable {r k}

/-- **The direction in which a turn starts**: a horizontal unit vector. -/
def Turn.start :
    C(Turn r k, {u : sphere (0 : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) 1 //
      (u : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) (Sum.inr (Fin.last k)) = 0}) :=
  ⟨fun γ => ⟨γ.1 0, γ.2.1⟩,
    ((continuous_eval_const 0).comp continuous_subtype_val).subtype_mk fun γ => γ.2.1⟩

/-- **The path of hyperplanes of a turn**, from the one orthogonal to its start to the base
plane. -/
def Turn.plane :
    C(Turn r k × I, RealGrassmannian (r + k) (EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1)))) :=
  ⟨fun p => orthHyperplane (finrank_curveSpace r k) (p.1.1 p.2),
    (continuous_orthHyperplane _).comp
      ((continuous_subtype_val.comp continuous_fst).eval continuous_snd)⟩

variable {l : ℕ} {K : Fin (k + 1) → ℕ} (z : TangSimplex r k 1 K l)

/-- The points of the members of a family of curves, with their parameters. -/
abbrev MemberPoint : Type :=
  {q : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1)) × ExtSimplex l // q.1 ∈ fibre z.M q.2}

/-- The framings of a family of curves, as one homotopy of hyperplanes. -/
def framingPlanes :
    C(MemberPoint z × I,
      RealGrassmannian (r + k) (EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1)))) :=
  ⟨fun p => (z.framing p.1.1.2).toFun ⟨p.1.1.1, p.1.2⟩ p.2, z.continuous_framing⟩

/-- The homotopy of hyperplanes of a family of curves ends at the base plane. -/
theorem framingPlanes_one (p : MemberPoint z) :
    framingPlanes z (p, 1) = orthHyperplane (finrank_curveSpace r k) (upward r k) :=
  Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff (framingPlanes z (p, 1)).2.1
    (orthHyperplane (finrank_curveSpace r k) (upward r k)).2.1).2
      (((z.framing p.1.2).map_one ⟨p.1.1, p.2⟩).trans
        (toSubmodule_orthHyperplane_upward r k).symm))

/-- **The unit normals of the framings** that end at the upward vector. -/
def tangentLift : C(MemberPoint z × I, sphere (0 : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) 1) :=
  normalLift (finrank_curveSpace r k) (framingPlanes z) (framingPlanes_one z)

/-- The unit normals are normal to the planes of the framing. -/
theorem orthHyperplane_tangentLift (p : MemberPoint z × I) :
    orthHyperplane (finrank_curveSpace r k) (tangentLift z p) = framingPlanes z p :=
  orthHyperplane_normalLift _ _ _ p

/-- The unit normals end at the upward vector. -/
theorem tangentLift_one (p : MemberPoint z) : tangentLift z (p, 1) = upward r k :=
  normalLift_one _ _ _ p

/-- **The unit normals start at unit tangent vectors.** -/
theorem tangentSpace_eq_span_tangentLift (p : MemberPoint z) :
    tangentSpace (fibre z.M p.1.2) p.1.1 =
      ℝ ∙ (tangentLift z (p, 0) : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) := by
  rw [← Submodule.orthogonal_orthogonal (tangentSpace _ _),
    ← Submodule.orthogonal_orthogonal
      (ℝ ∙ (tangentLift z (p, 0) : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))))]
  refine congrArg Submodule.orthogonal ?_
  rw [← toSubmodule_orthHyperplane (finrank_curveSpace r k), orthHyperplane_tangentLift]
  exact ((z.framing p.1.2).map_zero_eq ⟨p.1.1, p.2⟩).symm

/-- The tangent line is horizontal exactly when the unit normal starts horizontal. -/
theorem tangentLift_zero_horizontal_iff (p : MemberPoint z) :
    (tangentLift z (p, 0) : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) (Sum.inr (Fin.last k)) = 0 ↔
      ∀ v ∈ tangentSpace (fibre z.M p.1.2) p.1.1, v (Sum.inr (Fin.last k)) = 0 := by
  rw [tangentSpace_eq_span_tangentLift]
  refine ⟨fun h v hv => ?_, fun h => h _ (Submodule.mem_span_singleton_self _)⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
  simp [h]

/-- The points at which the curves of a family have horizontal tangents. -/
abbrev HorizontalPoint : Type :=
  {p : MemberPoint z //
    ∀ v ∈ tangentSpace (fibre z.M p.1.2) p.1.1, v (Sum.inr (Fin.last k)) = 0}

/-- **The turns at the horizontal points**, continuous in the point and the parameter. -/
def turnAt : C(HorizontalPoint z, Turn r k) :=
  let L : C(HorizontalPoint z, C(I, sphere (0 : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) 1)) :=
    ((tangentLift z).comp ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(HorizontalPoint z, MemberPoint z)).prodMap (ContinuousMap.id I))).curry
  ⟨fun p => ⟨L p, (tangentLift_zero_horizontal_iff z p.1).2 p.2, tangentLift_one z p.1⟩,
    L.continuous.subtype_mk _⟩

variable {l' : ℕ} {K' : Fin (k + 1) → ℕ} {τ : TangSimplex r k 1 K' l'}

/-- **The unit normals commute with maps of points that keep the framings.** -/
theorem tangentLift_comp (g : C(MemberPoint τ, MemberPoint z))
    (h : ∀ p t, framingPlanes z (g p, t) = framingPlanes τ (p, t)) (p : MemberPoint τ) (t : I) :
    tangentLift τ (p, t) = tangentLift z (g p, t) := by
  have e : (tangentLift z).comp (g.prodMap (ContinuousMap.id I)) = tangentLift τ :=
    eq_normalLift _ (framingPlanes τ) (framingPlanes_one τ)
      ((tangentLift z).comp (g.prodMap (ContinuousMap.id I)))
      (fun q => (orthHyperplane_tangentLift z (g q.1, q.2)).trans (h q.1 q.2))
      fun q => tangentLift_one z (g q)
  exact (DFunLike.congr_fun e (p, t)).symm

variable {z} in
/-- The points of a pullback, among those of the family. -/
def spatialPoint {m : ℕ} (f : Fin m.succ → Fin l.succ) :
    C(MemberPoint (z.spatial f), MemberPoint z) :=
  ⟨fun q => ⟨(q.1.1, ExtSimplex.map f q.1.2), q.2⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((ExtSimplex.continuous_map f).comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk fun q => q.2⟩

variable {z} in
/-- The points of a selection of intervals, among those of the family. -/
def reindexPoint (g : ∀ i : Fin (k + 1), Fin (K' i).succ →o Fin (K i).succ) :
    C(MemberPoint (z.reindex g), MemberPoint z) :=
  ⟨fun q => ⟨q.1, q.2.1⟩, continuous_subtype_val.subtype_mk fun q => q.2.1⟩

/-- The unit normals commute with the spatial structure maps. -/
theorem tangentLift_spatial {m : ℕ} (f : Fin m.succ → Fin l.succ)
    (p : MemberPoint (z.spatial f)) (t : I) :
    tangentLift (z.spatial f) (p, t) = tangentLift z (spatialPoint f p, t) :=
  tangentLift_comp z (spatialPoint f) (fun _ _ => rfl) p t

/-- The unit normals commute with the selection of intervals. -/
theorem tangentLift_reindex (g : ∀ i : Fin (k + 1), Fin (K' i).succ →o Fin (K i).succ)
    (p : MemberPoint (z.reindex g)) (t : I) :
    tangentLift (z.reindex g) (p, t) = tangentLift z (reindexPoint g p, t) :=
  tangentLift_comp z (reindexPoint g) (fun _ _ => rfl) p t

end TangleGeneral.Generation
