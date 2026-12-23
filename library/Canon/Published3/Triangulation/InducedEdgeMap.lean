/-
The map between the edges of two triangulations induced by a combinatorial isomorphism.
-/
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.Lemmas.TuraevViro.EdgeClasses
import Canon.Published3.Triangulation.Isomorphism

/-!
# The map of edges induced by a combinatorial isomorphism

## Main definition

* `Published3.TriangulationIso.edgeMap`: the image of an edge of a triangulation under a
  combinatorial isomorphism.
-/

open TuraevViro TuraevViro.GluedTetrahedra

namespace Published3.TriangulationIso

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- Glued sides carry the same edges. -/
private theorem edge_neighbourSide (T : GluedTetrahedra M) (t : T.Tet) {b : Fin 4} {s : TetEdge}
    (h : b ∉ s.1) :
    T.edge (T.neighbourSide t b).1 (TetEdge.map (T.gluingPerm t b) s) = T.edge t s := by
  obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [hf]
  cases i
  · rw [neighbourSide_side_false, gluingPerm_side_false]
    exact (Quot.sound ⟨f, rfl, h, rfl, rfl⟩).symm
  · rw [neighbourSide_side_true, gluingPerm_side_true]
    refine Quot.sound ⟨f, rfl, fun h' => h ?_, rfl, ?_⟩
    · obtain ⟨a, ha, h'⟩ := Finset.mem_image.1 h'
      rwa [← T.perm_apex, ← h', Equiv.apply_symm_apply]
    · simp [TetEdge.map, Finset.image_image]

/-- Edges of tetrahedra that are glued correspond to edges that are glued. -/
private theorem edge_eq_of_edgeStep (φ : TriangulationIso T T') {x y : T.Tet × TetEdge}
    (h : T.EdgeStep x y) : T'.edge (φ.tet x.1) (TetEdge.map (φ.vertex x.1) x.2) =
      T'.edge (φ.tet y.1) (TetEdge.map (φ.vertex y.1) y.2) := by
  obtain ⟨t, s⟩ := x
  obtain ⟨t', s'⟩ := y
  obtain ⟨f, rfl, h, rfl, hs⟩ := h
  have h1 := congrArg Prod.fst (φ.facePairing_eq (T.side (f, false)))
  have h2 := φ.gluingMap_eq (T.side (f, false))
  simp only [Published2.FacePairing.facePairing, neighbourSide_side_false,
    gluingPerm_side_false] at h1 h2
  rw [← edge_neighbourSide T' (φ.tet (T.side (f, false)).1)
    (b := φ.vertex (T.side (f, false)).1 (T.side (f, false)).2) (by simpa [TetEdge.map] using h),
    h1, h2]
  refine congrArg (T'.edge _) (Subtype.ext ?_)
  simp only [TetEdge.map, Equiv.coe_fn_mk] at hs ⊢
  rw [hs, Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun a _ => by simp

/-- The map **induced** by a combinatorial isomorphism from the edges of a triangulation to those of
the other one. If an edge of `T` is carried by the edge `s` of the tetrahedron `t`, its image is
carried by the edge of the corresponding tetrahedron `tet t` whose ends correspond to those of `s`.
The map is a bijection.

See more: coward-lackenby-upper-bound p.5 -/
def edgeMap (φ : TriangulationIso T T') : T.Edge → T'.Edge :=
  Quot.lift (fun x => T'.edge (φ.tet x.1) (TetEdge.map (φ.vertex x.1) x.2))
    fun _ _ => φ.edge_eq_of_edgeStep

end Published3.TriangulationIso
