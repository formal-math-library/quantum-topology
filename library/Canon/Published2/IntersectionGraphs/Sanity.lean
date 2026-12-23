/-
Tests for the intersection graphs of two punctured spheres.
-/
import Canon.Published2.IntersectionGraphs
import Canon.Lemmas.Links2.SphereGraph.Segment
import Canon.Lemmas.Surface.EmbeddedSphereGraph.Sides
import Canon.Surface.EmbeddedSphereGraph.Sanity

/-!
# Tests for `Published2.IntersectionGraphs`

* A disc and an annulus that meet in one arc: on the sphere of the disc the arc is a loop, on that
  of the annulus it joins two vertices.
* Three arcs between the poles of the sphere are a drawing of the labelled graph with a positive
  vertex at the north pole, and not of the one with a positive vertex at the south pole.
* In a drawing the components of the complement are the faces of the labelled graph.
* If an edge joins vertices of one sign on one sphere, it joins vertices of different signs on the
  other. Both graphs have the same number of endpoints.
-/

namespace Published2.IntersectionGraphs.Sanity

open Knot Surface EmbeddedSphereGraphExamples SphereGraph

variable {V W : Type*} {m n : ℕ}

/-- Example. In a solid torus a meridian disc and an annulus around the core meet in one arc. The
disc has one boundary circle, on which there are two ends of arcs, one on each boundary circle of
the annulus. On the sphere of the disc the arc is a loop, and on the sphere of the annulus it joins
the two vertices. -/
noncomputable def discAnnulus : DrawnPair Unit Bool 2 1 where
  first :=
    { partner := ⟨fun d => (d.1, d.2 + 1), fun d => (d.1, d.2 + 1), by decide, by decide⟩
      partner_partner := by decide
      vertexSign := fun _ => 1
      labelSign := fun i => if i = 0 then 1 else -1
      parity_rule := by decide }
  second :=
    { partner := ⟨fun d => (!d.1, d.2), fun d => (!d.1, d.2), by decide, by decide⟩
      partner_partner := by decide
      vertexSign := fun v => if v then 1 else -1
      labelSign := fun _ => 1
      parity_rule := by decide }
  pairing :=
    { endpoint := ⟨fun d => (decide (d.2 = 0), 0), fun d => ((), if d.1 then 0 else 1),
        by decide, by decide⟩
      endpoint_partner := by decide
      label := fun i => decide (i = 0)
      fst_endpoint := by decide
      vertexSign_label := by decide
      shift := 0
      periodic_label := fun i => by simp
      exists_nsmul_of_label_eq := fun i j h => ⟨0, by revert h; revert i j; decide⟩
      label' := fun _ => ()
      fst_endpoint_symm := by decide
      vertexSign_label' := by decide
      shift' := 0
      periodic_label' := fun _ => rfl
      exists_nsmul_of_label'_eq := fun i j _ => ⟨0, Subsingleton.elim _ _⟩ }
  firstDrawing := rename loop
    ⟨fun d => decide (d.2 = 0), fun b => ((), if b then 0 else 1), by decide, by decide⟩
  secondDrawing := segment
  isDrawing_first := ⟨fun _ => rfl, by decide, by decide⟩
  isDrawing_second := ⟨fun _ => rfl, by decide, by decide⟩

/-- Two vertices of different signs joined by three edges with equal labels at their ends. The
vertex `north` is the positive one. -/
def thetaGraph (north : Bool) : LabelledGraph Bool 3 where
  partner := ⟨fun d => (!d.1, d.2), fun d => (!d.1, d.2), by decide, by decide⟩
  partner_partner := by decide
  vertexSign v := if v = north then 1 else -1
  labelSign _ := 1
  parity_rule := by revert north; decide

/-- Example. Three arcs between the poles, numbered anticlockwise at the north pole, are a drawing
of the labelled graph in which the north pole is positive. -/
theorem isDrawing_theta : IsDrawing (thetaGraph true) theta :=
  ⟨fun _ => rfl, by decide, by decide⟩

/-- Non-example. They are no drawing of the graph in which the south pole is positive: they would
have to be numbered clockwise at the north pole. -/
theorem not_isDrawing_theta : ¬ IsDrawing (thetaGraph false) theta := fun h =>
  absurd (h.rotation_eq (true, 0)) (by decide)

/-- The edge that has one end at the endpoint `(v, i)` is drawn as an arc that starts at the vertex
`v`. -/
theorem arc_zero_of_isDrawing {Γ : LabelledGraph V m} {G : EmbeddedSphereGraph V (V × ZMod m)}
    (h : IsDrawing Γ G) (d : V × ZMod m) : G.arc d 0 = G.chart d.1 0 := by
  rw [G.arc_zero, h.base_eq]

/-- The arc of an edge ends at the vertex of the other endpoint. -/
theorem arc_one_of_isDrawing {Γ : LabelledGraph V m} {G : EmbeddedSphereGraph V (V × ZMod m)}
    (h : IsDrawing Γ G) (d : V × ZMod m) : G.arc d 1 = G.chart (Γ.partner d).1 0 := by
  rw [G.arc_one, h.flip_eq, h.base_eq]

/-- In a drawing the components of the complement of the graph are the faces of the labelled graph:
the two corners on one side of an edge lie in one component. -/
theorem isFaceMap_of_isDrawing [Finite V] [NeZero m] {Γ : LabelledGraph V m}
    {G : EmbeddedSphereGraph V (V × ZMod m)} (h : IsDrawing Γ G) :
    Γ.IsFaceMap fun c => G.face (Γ.cornerEndpoint c) := by
  intro d
  have h1 : Γ.cornerEndpoint (Γ.ccwCorner d) = d := Γ.cornerEndpoint.apply_symm_apply d
  have h2 : Γ.cornerEndpoint (Γ.cwCorner (Γ.partner d)) = G.rotation.symm (G.flip d) := by
    rw [Equiv.eq_symm_apply, h.rotation_eq, h.flip_eq]
    by_cases hs : Γ.vertexSign (Γ.partner d).1 = 1 <;>
      simp [LabelledGraph.cornerEndpoint, LabelledGraph.cwCorner, hs]
  show G.face _ = G.face _
  rw [h1, h2]
  exact (G.face_faceStep d).symm

/-- The edge with an end at the endpoint `(v, i)` of the first graph starts at the vertex `v` on the
first sphere, and on the second sphere at the vertex that is the label of the endpoint. -/
theorem arc_zero (P : DrawnPair V W m n) (v : V) (i : ZMod m) :
    P.firstDrawing.arc (v, i) 0 = P.firstDrawing.chart v 0 ∧
      P.secondDrawing.arc (P.pairing.endpoint (v, i)) 0 =
        P.secondDrawing.chart (P.pairing.label i) 0 :=
  ⟨arc_zero_of_isDrawing P.isDrawing_first _, by
    rw [arc_zero_of_isDrawing P.isDrawing_second, P.pairing.fst_endpoint]⟩

/-- An edge that joins two vertices of one sign on the first sphere joins vertices of different
signs on the second. -/
theorem vertexSign_ne (P : DrawnPair V W m n) (d : V × ZMod m)
    (h : P.first.vertexSign (P.first.partner d).1 = P.first.vertexSign d.1) :
    P.second.vertexSign (P.pairing.endpoint (P.first.partner d)).1 ≠
      P.second.vertexSign (P.pairing.endpoint d).1 := by
  have hp := P.first.parity_rule d
  rw [h, ← mul_neg, mul_right_inj] at hp
  rw [P.pairing.fst_endpoint, P.pairing.fst_endpoint, P.pairing.vertexSign_label,
    P.pairing.vertexSign_label, hp]
  exact fun h' => absurd (Units.ext_iff.1 h') fun h' => (P.first.labelSign d.2).ne_zero (by
    rw [Units.val_neg] at h'
    omega)

/-- The two graphs have the same number of endpoints. -/
theorem card_mul_eq (P : DrawnPair V W m n) : Nat.card V * m = Nat.card W * n := by
  have := Nat.card_congr P.pairing.endpoint
  simpa [Nat.card_prod, Nat.card_zmod] using this

end Published2.IntersectionGraphs.Sanity
