/-
Tests for the components of a normal surface.
-/
import Canon.Lemmas.Links3.NormalSurface.Component
import Canon.Lemmas.ThreeDIndex.Examples
import Canon.Published3.NormalSurface.Component
import Canon.Published3.ThreeManifold.Gieseking

/-!
# Tests for the components of a normal surface

* a surface is connected exactly when it has one component, and empty when it has none;
* a surface is the sum of connected normal surfaces, one for each component;
* in a triangulation with one cusp, a surface made of triangles only is as many parallel copies of
  the link of the cusp as there are triangles at a vertex; for the Gieseking manifold two copies of
  the link have two components.
-/

namespace Published3.NormalSurfaceComponentSanity

open Published3.NormalSurface TuraevViro

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (S : T.NormalSurface)

/-- A surface has no component exactly when it has no disc. -/
theorem isEmpty_component_iff : IsEmpty (Component S) ↔ ∀ x, ¬ S.HasDisc x :=
  ⟨fun h x hx => h.false (Quot.mk _ ⟨x, hx⟩), fun h => ⟨by
    rintro ⟨x⟩
    exact h x.1 x.2⟩⟩

/-- A surface is connected exactly when it has one component. -/
theorem isConnected_iff : S.IsConnected ↔ Nat.card (Component S) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    refine ⟨⟨?_⟩, ⟨Quot.mk _ ⟨x, hx⟩⟩⟩
    rintro ⟨a⟩ ⟨b⟩
    exact mk_eq_mk_iff.2 (h _ _ a.2 b.2)
  · rintro ⟨h, ⟨⟨x⟩⟩⟩
    exact ⟨⟨x.1, x.2⟩, fun a b ha hb => (mk_eq_mk_iff (x := ⟨a, ha⟩) (y := ⟨b, hb⟩)).1
      (h.elim _ _)⟩

/-- A surface is the sum of connected normal surfaces, one for each component. -/
theorem sum_components [Fintype (Component S)] :
    ∃ f : Component S → T.NormalSurface, (∀ c, (f c).IsConnected) ∧
      (∀ t a, ∑ c, (f c).tri t a = S.tri t a) ∧ ∀ t j, ∑ c, (f c).quad t j = S.quad t j :=
  exists_sum_components S

/-- In a triangulation with one cusp, a surface without quadrilaterals consists of parallel copies
of the link of the cusp: its components are as many as its triangles at each vertex. -/
theorem card_parallel_links [Subsingleton T.Cusp] (hq : ∀ t j, S.quad t j = 0)
    (t : T.Tet) (a : Fin 4) : Nat.card (Component S) = S.tri t a :=
  card_component_of_quad_eq_zero S hq t a

/-- The surface in the Gieseking manifold that consists of `n` triangles at each vertex. -/
def parallelLinks (n : ℕ) : gieseking.NormalSurface where
  tri _ _ := n
  quad _ _ := 0
  admissible _ _ _ h := absurd rfl h
  matching _ _ _ := rfl

/-- All vertices of the tetrahedron are identified, so there is one cusp. -/
theorem subsingleton_cusp : Subsingleton gieseking.Cusp :=
  (GluedTetrahedra.IndexExamples.quotEquiv (α := Unit × Fin 4) (fun _ => (0 : Fin 1))
    (fun _ _ _ => rfl) (fun _ => ((), 0)) (fun x => x.2)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide)).subsingleton

/-- Two parallel copies of the Klein bottle around the cusp have two components. -/
theorem card_parallelLinks_two : Nat.card (Component (parallelLinks 2)) = 2 :=
  have := subsingleton_cusp
  card_parallel_links (parallelLinks 2) (fun _ _ => rfl) () 0

end Published3.NormalSurfaceComponentSanity
