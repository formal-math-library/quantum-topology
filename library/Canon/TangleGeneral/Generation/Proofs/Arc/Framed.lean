import Canon.TangleGeneral.Generation.Proofs.Arc.Basic
import Canon.TangleGeneral.Generation.Proofs.CurveFamily
import Canon.TangleGeneral.Generation.Proofs.Parameters

/-!
# Framed arcs and their turns

A framed arc is an arc with one extremum in a gap, with unit vectors which turn its unit velocity
to the upward vector and with a mark at every point. The unit vectors are the unit normals of the
framing, so they orient the arc and determine its parameter. At the extremum they are a turn.

## Main definitions

* `TangleGeneral.Generation.FramedArc`: the data.
* `TangleGeneral.Generation.arcSet`: the simplicial set of framed arcs.
* `TangleGeneral.Generation.arcRead`: the turns at the extrema.
-/

open CategoryTheory Opposite Metric Set Function HigherBord HigherTangle HigherCat
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Generation

/-- A smooth family of curves pulled back along the map of a map of vertex sets is smooth. -/
theorem IsSmoothCurves.comp_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {l m : ℕ}
    {f : ExtSimplex l → ℝ → F} (hf : IsSmoothCurves f) (φ : Fin (m + 1) → Fin (l + 1)) :
    IsSmoothCurves fun s => f (ExtSimplex.map φ s) := by
  obtain ⟨G, hG, h⟩ := hf
  exact ⟨fun q => G (ExtSimplex.pushforward φ q.1, q.2), hG.comp
    (((ExtSimplex.pushforward φ).contDiff.comp contDiff_fst).prodMk contDiff_snd),
      fun s v => h (ExtSimplex.map φ s) v⟩

variable {k l m : ℕ} {K : Fin (k + 1) → ℕ} {c : ∀ i, Fin (K i)} {up : Bool}

/-- An arc over a map of vertex sets. -/
def Arc.spatial (φ : Fin (m + 1) → Fin (l + 1)) (A : Arc K c up l) : Arc K c up m where
  I i := (A.I i).spatial φ
  gap_lt i s := A.gap_lt i (ExtSimplex.map φ s)
  height s := A.height (ExtSimplex.map φ s)
  smooth_height := by
    obtain ⟨G, hG, h⟩ := A.smooth_height
    exact ⟨G ∘ ExtSimplex.pushforward φ, hG.comp (ExtSimplex.pushforward φ).contDiff,
      fun s => h (ExtSimplex.map φ s)⟩
  pos s := A.pos (ExtSimplex.map φ s)
  smooth_pos := A.smooth_pos.comp_map φ
  pos_ne s := A.pos_ne (ExtSimplex.map φ s)
  deriv_pos_ne s := A.deriv_pos_ne (ExtSimplex.map φ s)

/-- The points of an arc over a map of vertex sets. -/
theorem Arc.coord_spatial (φ : Fin (m + 1) → Fin (l + 1)) (A : Arc K c up l)
    (s : ExtSimplex m) : (A.spatial φ).coord s = A.coord (ExtSimplex.map φ s) := by
  funext v i
  simp only [Arc.coord, Arc.centre, Arc.edge, Arc.spatial]
  rfl

/-- The velocity of an arc over a map of vertex sets. -/
theorem Arc.velocity_spatial (φ : Fin (m + 1) → Fin (l + 1)) (A : Arc K c up l)
    (s : ExtSimplex m) (v : ℝ) :
    (A.spatial φ).velocity s v = A.velocity (ExtSimplex.map φ s) v := by
  rw [Arc.velocity, Arc.velocity, A.coord_spatial]

/-- Two arcs with equal intervals, heights and coordinates are equal. -/
theorem Arc.ext {A B : Arc K c up l} (hI : A.I = B.I) (hh : A.height = B.height)
    (hp : A.pos = B.pos) : A = B := by
  cases A
  cases B
  cases hI
  cases hh
  cases hp
  rfl

/-- **A framed arc**: an arc, unit vectors which turn its unit velocity to the upward vector,
continuous in the point, the parameter and the time, and a mark at every point. -/
structure FramedArc (K : Fin (k + 1) → ℕ) (c : ∀ i, Fin (K i)) (up : Bool) (l : ℕ) where
  /-- The arc. -/
  arc : Arc K c up l
  /-- The unit vectors. -/
  lift : C((ℝ × ExtSimplex l) × unitInterval, sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1)
  /-- They start at the unit velocity. -/
  lift_zero : ∀ v s, boxVector (arc.velocity s v) = ‖boxVector (arc.velocity s v)‖ •
    (lift ((v, s), 0) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)))
  /-- They end at the upward vector. -/
  lift_one : ∀ v s, lift ((v, s), 1) = upward 0 k
  /-- The marks. -/
  mark : C(ℝ × ExtSimplex l, Fin (k + 1) → ℝ)

namespace FramedArc

/-- Two framed arcs with equal arcs, vectors and marks are equal. -/
theorem ext {A B : FramedArc K c up l} (h : A.arc = B.arc) (hL : ∀ q, A.lift q = B.lift q)
    (hm : ∀ q, A.mark q = B.mark q) : A = B := by
  obtain ⟨A, L, _, _, μ⟩ := A
  obtain ⟨B, L', _, _, ν⟩ := B
  obtain rfl : A = B := h
  obtain rfl : L = L' := ContinuousMap.ext hL
  obtain rfl : μ = ν := ContinuousMap.ext hm
  rfl

/-- At the extremum the vectors start horizontal. -/
theorem lift_zero_last (A : FramedArc K c up l) (s : ExtSimplex l) :
    (A.lift ((0, s), 0) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr (Fin.last k)) = 0 := by
  have h := congrArg (fun u : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) => u (Sum.inr (Fin.last k)))
    (A.lift_zero 0 s)
  simp only [boxVector_inr, PiLp.smul_apply, smul_eq_mul,
    (A.arc.velocity_last_eq_zero_iff s 0).2 rfl] at h
  refine (mul_eq_zero.1 h.symm).resolve_left (norm_ne_zero_iff.2 fun e => ?_)
  exact A.arc.velocity_ne_zero s 0 (funext fun i => congrArg (fun u => u (Sum.inr i)) e)

/-- The turn at the extremum. -/
def turn (A : FramedArc K c up l) : C(ExtSimplex l, Turn 0 k) :=
  let L : C(ExtSimplex l, C(unitInterval, sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1)) :=
    (A.lift.comp (((ContinuousMap.const (ExtSimplex l) (0 : ℝ)).prodMk
      (ContinuousMap.id _)).prodMap (ContinuousMap.id unitInterval))).curry
  ⟨fun s => ⟨L s, A.lift_zero_last s, A.lift_one 0 s⟩, L.continuous.subtype_mk _⟩

/-- The times of a turn are the vectors at the extremum. -/
@[simp]
theorem turn_apply (A : FramedArc K c up l) (s : ExtSimplex l) (t : unitInterval) :
    (A.turn s).1 t = A.lift ((0, s), t) :=
  rfl

/-- A framed arc over a map of vertex sets. -/
def spatial (φ : Fin (m + 1) → Fin (l + 1)) (A : FramedArc K c up l) :
    FramedArc K c up m where
  arc := A.arc.spatial φ
  lift := A.lift.comp (((ContinuousMap.id ℝ).prodMap
    ⟨ExtSimplex.map φ, ExtSimplex.continuous_map φ⟩).prodMap (ContinuousMap.id unitInterval))
  lift_zero v s := by
    rw [A.arc.velocity_spatial]
    exact A.lift_zero v (ExtSimplex.map φ s)
  lift_one v s := A.lift_one v (ExtSimplex.map φ s)
  mark := A.mark.comp ((ContinuousMap.id ℝ).prodMap
    ⟨ExtSimplex.map φ, ExtSimplex.continuous_map φ⟩)

/-- Pulling back along the identity changes nothing. -/
theorem spatial_id (A : FramedArc K c up l) : A.spatial id = A := by
  refine ext (Arc.ext (funext fun i => ?_) (funext fun s => ?_) (funext fun s => ?_))
    (fun q => ?_) fun q => ?_
  · exact IntSimplex.ext (funext fun j => funext fun s =>
      congrArg ((A.arc.I i).a j) (ExtSimplex.map_id s))
      (funext fun j => funext fun s => congrArg ((A.arc.I i).b j) (ExtSimplex.map_id s))
  · exact congrArg A.arc.height (ExtSimplex.map_id s)
  · exact congrArg A.arc.pos (ExtSimplex.map_id s)
  · exact congrArg A.lift (Prod.ext (Prod.ext rfl (ExtSimplex.map_id q.1.2)) rfl)
  · exact congrArg A.mark (Prod.ext rfl (ExtSimplex.map_id q.2))

/-- Pulling back in two steps is pulling back along the composite. -/
theorem spatial_comp {l' : ℕ} (φ : Fin (m + 1) → Fin (l + 1)) (ψ : Fin (l + 1) → Fin (l' + 1))
    (A : FramedArc K c up l') : A.spatial (ψ ∘ φ) = (A.spatial ψ).spatial φ := by
  refine ext (Arc.ext (funext fun i => ?_) (funext fun s => ?_) (funext fun s => ?_))
    (fun q => ?_) fun q => ?_
  · exact IntSimplex.ext (funext fun j => funext fun s =>
      congrArg ((A.arc.I i).a j) (ExtSimplex.map_comp φ ψ s))
      (funext fun j => funext fun s => congrArg ((A.arc.I i).b j) (ExtSimplex.map_comp φ ψ s))
  · exact congrArg A.arc.height (ExtSimplex.map_comp φ ψ s)
  · exact congrArg A.arc.pos (ExtSimplex.map_comp φ ψ s)
  · exact congrArg A.lift (Prod.ext (Prod.ext rfl (ExtSimplex.map_comp φ ψ q.1.2)) rfl)
  · exact congrArg A.mark (Prod.ext rfl (ExtSimplex.map_comp φ ψ q.2))

end FramedArc

/-- **The simplicial set of framed arcs** with their extremum in a given gap. -/
def arcSet (K : Fin (k + 1) → ℕ) (c : ∀ i, Fin (K i)) (up : Bool) : SSet.{0} where
  obj L := FramedArc K c up L.unop.len
  map f := TypeCat.ofHom (FramedArc.spatial f.unop.toOrderHom)
  map_id L := by
    ext A : 3
    exact A.spatial_id
  map_comp f g := by
    ext A : 3
    exact A.spatial_comp g.unop.toOrderHom f.unop.toOrderHom

/-- **The turns at the extrema of framed arcs.** -/
def arcRead (K : Fin (k + 1) → ℕ) (c : ∀ i, Fin (K i)) (up : Bool) :
    arcSet K c up ⟶ turnSet 0 k where
  app L := TypeCat.ofHom fun A => (A : FramedArc K c up L.unop.len).turn
  naturality L L' f := by
    ext A
    rfl

end TangleGeneral.Generation
