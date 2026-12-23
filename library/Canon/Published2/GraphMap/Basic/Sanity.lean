import Canon.Lemmas.Links2.Graph.ExampleMap
import Canon.Lemmas.Links2.Graph.GraphMap
import Canon.Published2.GraphMap.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Tests for maps of graphs

The self-map of the rose with two petals `a`, `b` that takes `a` to `a b` and `b` to `a` is a map
of graphs, and its images of paths are computed.  A map of graphs takes edge paths to edge paths, so
it cannot pull the ends of an edge into different components.  Maps of a rose are families of
closed paths, and they act on the free group as the substitution of these words.
-/

namespace Published2.GraphMap.BasicSanity

open Graph (rose segment twoPoints)

/-- Value. A map from a rose to a rose is a word for each petal: there is exactly one map that takes
the petals to given words. -/
theorem existsUnique_rose {ι κ : Type*} (w : ι → List (κ × Bool)) :
    ∃! f : GraphMap (rose ι) (rose κ), ∀ i, f.onEdge (i, true) = w i := by
  refine ⟨⟨fun x => x, fun e => if e.2 then w e.1 else Graph.inverse (rose κ) (w e.1),
    fun _ => Graph.isEdgePath_rose _ _ _, fun e => ?_⟩, fun i => by simp, fun g hg => ?_⟩
  · rcases e with ⟨i, _ | _⟩ <;> simp [rose, Graph.inverse, Function.comp_def]
  · refine GraphMap.ext rfl (funext fun e => ?_)
    rcases e with ⟨i, _ | _⟩
    · simpa [rose, hg i] using g.onEdge_reverse (i, true)
    · simpa using hg i

/-- The words `a b` and `a`, for `a` the petal `0` and `b` the petal `1`. -/
def words : Fin 2 → List (Fin 2 × Bool) :=
  ![[(0, true), (1, true)], [(0, true)]]

/-- Example. The self-map of the rose with two petals that takes `a` to `a b` and `b` to `a` takes
the path `b⁻¹ a` to `a⁻¹ a b`, without cancelling, and the path `a b` to `a b a`. -/
theorem exists_fibonacci :
    ∃ f : GraphMap (rose (Fin 2)) (rose (Fin 2)), (∀ i, f.onEdge (i, true) = words i) ∧
      f.mapPath [(1, false), (0, true)] = [(0, false), (0, true), (1, true)] ∧
      f.mapPath [(0, true), (1, true)] = [(0, true), (1, true), (0, true)] := by
  obtain ⟨f, hf, -⟩ := existsUnique_rose words
  have h1 : f.onEdge (1, false) = [(0, false)] := by
    have := f.onEdge_reverse (1, true)
    rw [hf 1] at this
    exact this
  refine ⟨f, hf, ?_, ?_⟩
  · rw [mapPath_cons, mapPath_singleton, h1, hf 0]
    rfl
  · rw [mapPath_cons, mapPath_singleton, hf 0, hf 1]
    rfl

/-- Example. The identity of a segment: every edge is its own path. -/
theorem exists_segment_id :
    ∃ f : GraphMap segment segment, (∀ x, f.onVertex x = x) ∧ ∀ e, f.onEdge e = [e] :=
  ⟨id segment, fun _ => rfl, fun _ => rfl⟩

/-- Non-example. No map of graphs takes the two ends of an edge to two vertices that no path joins,
although the ends can both be taken to either of them. -/
theorem exists_segment_twoPoints_iff (x y : Bool) :
    (∃ f : GraphMap segment twoPoints, f.onVertex false = x ∧ f.onVertex true = y) ↔ x = y := by
  constructor
  · rintro ⟨f, rfl, rfl⟩
    have h := f.isEdgePath_onEdge true
    rcases hp : f.onEdge true with _ | ⟨e, -⟩
    · rwa [hp] at h
    · exact Empty.elim e
  · rintro rfl
    exact ⟨⟨fun _ => x, fun _ => [], fun _ => rfl, fun _ => rfl⟩, rfl, rfl⟩

variable {V L W K U J : Type*} {Γ : LinkGraph V L} {Δ : LinkGraph W K} {Θ : LinkGraph U J}

/-- Property. The image of an edge path is an edge path between the images of its ends. -/
theorem isEdgePath_mapPath_of (f : GraphMap Γ Δ) {x y : V} {p : List L}
    (h : Graph.IsEdgePath Γ x p y) :
    Graph.IsEdgePath Δ (f.onVertex x) (f.mapPath p) (f.onVertex y) :=
  f.isEdgePath_mapPath h

/-- Property. The image of a path is made up of the images of its parts, and the inverse path has
the inverse image. -/
theorem mapPath_spec (f : GraphMap Γ Δ) (p q : List L) (e : L) :
    f.mapPath (p ++ q) = f.mapPath p ++ f.mapPath q ∧ f.mapPath [e] = f.onEdge e ∧
      f.mapPath (Graph.inverse Γ p) = Graph.inverse Δ (f.mapPath p) :=
  ⟨f.mapPath_append p q, f.mapPath_singleton e, f.mapPath_inverse p⟩

/-- Property. Maps of graphs compose: for `f` from `Γ` to `Δ` and `g` from `Δ` to `Θ` there is
exactly one map that takes each vertex and each edge path to the image under `g` of its image under
`f`. -/
theorem existsUnique_comp (g : GraphMap Δ Θ) (f : GraphMap Γ Δ) :
    ∃! h : GraphMap Γ Θ, (∀ x, h.onVertex x = g.onVertex (f.onVertex x)) ∧
      ∀ p, h.mapPath p = g.mapPath (f.mapPath p) :=
  ⟨g.comp f, ⟨fun _ => rfl, g.mapPath_comp f⟩, fun h hh => GraphMap.ext (funext hh.1)
    (funext fun e => by rw [← mapPath_singleton, hh.2, mapPath_singleton]; rfl)⟩

/-- Property. A map of roses acts on words as the homomorphism of free groups that takes the
generators to the words of the petals. -/
theorem mk_mapPath_rose {ι κ : Type*} (f : GraphMap (rose ι) (rose κ)) (p : List (ι × Bool)) :
    FreeGroup.mk (f.mapPath p) =
      FreeGroup.lift (fun i => FreeGroup.mk (f.onEdge (i, true))) (FreeGroup.mk p) := by
  induction p with
  | nil => simp [mapPath_nil, ← FreeGroup.one_eq_mk]
  | cons e p ih =>
    rw [mapPath_cons, ← FreeGroup.mul_mk, ih, ← List.singleton_append, ← FreeGroup.mul_mk,
      map_mul]
    congr 1
    rcases e with ⟨i, _ | _⟩
    · have h := f.onEdge_reverse (i, true)
      have h' : f.onEdge (i, false) = FreeGroup.invRev (f.onEdge (i, true)) := h
      rw [h', ← FreeGroup.inv_mk]
      simp [FreeGroup.lift_mk]
    · simp [FreeGroup.lift_mk]

end Published2.GraphMap.BasicSanity
