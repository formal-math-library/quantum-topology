/-
Tests for triangulations obtained by coning the boundary.
-/
import Canon.Published3.Triangulation.ConedGluing
import Canon.Lemmas.Links3.Triangulation.ConedBalls
import Canon.Lemmas.Links3.Triangulation.SimplexBoundary
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.Triangulation.Point

/-!
# Tests for triangulations obtained by coning the boundary

Coning the boundary of two balls, each of four tetrahedra, gives sixteen tetrahedra with two cone
points.  The coned gluing of a triangulated manifold is unique, every triangle lies in two of its
tetrahedra, and different components of the boundary have different cone points.  A closed manifold
is not changed, and a space that is no 3-manifold has no coned gluing.
-/

namespace Published3

namespace ConedGluingChecks

open Links.ConedBalls Set

variable {M τ : Type} [TopologicalSpace M] {T : TriangulationB M} {g g' : TetrahedralGluing τ}
  {v : τ → Fin 4 → Fin T.numVertices ⊕ ConnectedComponents (TopManifold.boundary 3 M)}

/-- The four vertices of a tetrahedron are different. -/
theorem injective (h : IsConedGluing T g v) (t : τ) : Function.Injective (v t) := by
  have h4 : (range (v t)).ncard = 4 := by
    rcases h.bijOn.mapsTo (mem_univ t) with ⟨q, -, h4, hq⟩ | ⟨r, -, C, h3, -, hr⟩
    · refine (congrArg ncard hq).trans ?_
      rw [ncard_image_of_injective _ Sum.inl_injective, ncard_coe_finset, h4]
    · refine (congrArg ncard hr).trans ?_
      rw [ncard_insert_of_notMem (by simp), ncard_image_of_injective _ Sum.inl_injective,
        ncard_coe_finset, h3]
  rw [← image_univ] at h4
  exact injOn_univ.1 (injOn_of_ncard_image_eq (h4.trans (by simp)))

/-- The three vertices of a face are those of the face to which it is glued. -/
theorem image_partner (h : IsConedGluing T g v) (f : τ × Fin 4) :
    v f.1 '' {f.2}ᶜ = v (g.partner f).1 '' {(g.partner f).2}ᶜ := by
  have key : ∀ f : τ × Fin 4,
      v f.1 '' {f.2}ᶜ ⊆ v (g.partner f).1 '' {(g.partner f).2}ᶜ := by
    rintro f _ ⟨a, ha, rfl⟩
    refine ⟨g.vertexMap f a, fun h1 => ha ?_, h.vertexMap_eq f a ha⟩
    exact (g.vertexMap f).injective (h1.trans (g.vertexMap_self f).symm)
  refine (key f).antisymm ?_
  have h2 := key (g.partner f)
  rwa [g.partner_partner] at h2

/-- A triangulated 3-manifold has only one coned gluing with the given tetrahedra and vertices. -/
theorem eq_of_isConedGluing (h : IsConedGluing T g v) (h' : IsConedGluing T g' v) : g = g' := by
  have h1 : g.partner = g'.partner := funext fun f =>
    h.partner_eq f _ (g'.partner_ne f).symm (image_partner h' f)
  have h2 : g.vertexMap = g'.vertexMap := by
    funext f
    ext a : 1
    by_cases ha : a = f.2
    · rw [ha, g.vertexMap_self, g'.vertexMap_self, h1]
    · refine injective h (g.partner f).1 ?_
      rw [h.vertexMap_eq f a ha, h1, h'.vertexMap_eq f a ha]
  cases g
  cases g'
  simp only at h1 h2
  subst h1 h2
  rfl

/-- Every triangle of a tetrahedron lies in exactly two tetrahedra: the pseudo-manifold is closed.
-/
theorem encard_tetrahedra (h : IsConedGluing T g v) (f : τ × Fin 4) :
    {t | v f.1 '' {f.2}ᶜ ⊆ range (v t)}.encard = 2 := by
  have h3 (f : τ × Fin 4) : (v f.1 '' {f.2}ᶜ).ncard = 3 := by
    rw [ncard_image_of_injective _ (injective h f.1), ncard_compl, ncard_singleton]
    simp
  rw [encard_eq_two]
  refine ⟨f.1, (g.partner f).1, fun h1 => g.partner_ne f (Prod.ext h1.symm ?_), Set.ext fun t =>
    ⟨fun ht => ?_, ?_⟩⟩
  · have h2 := image_partner h f
    rw [← h1] at h2
    exact (singleton_injective (compl_injective ((injective h f.1).image_injective h2))).symm
  · obtain ⟨a, ha⟩ : ∃ a, v t a ∉ v f.1 '' {f.2}ᶜ := by
      by_contra! h1
      have h2 := ncard_le_ncard (range_subset_iff.2 h1)
      rw [h3, ← image_univ, ncard_image_of_injective _ (injective h t)] at h2
      simp at h2
    have h4 : v f.1 '' {f.2}ᶜ = v t '' {a}ᶜ := by
      refine eq_of_subset_of_ncard_le (fun x hx => ?_) (by rw [h3, h3 (t, a)])
      obtain ⟨b, rfl⟩ := ht hx
      exact ⟨b, fun hb => ha (hb ▸ hx), rfl⟩
    by_cases h5 : f = (t, a)
    · exact Or.inl (congrArg Prod.fst h5).symm
    · exact Or.inr (congrArg Prod.fst (h.partner_eq f (t, a) h5 h4)).symm
  · rintro (rfl | rfl)
    · exact image_subset_range _ _
    · exact (image_partner h f).trans_subset (image_subset_range _ _)

/-- Different vertices of `M`, and cone points of different components of its boundary, remain
different in the glued space. -/
theorem eq_of_vertex_eq (h : IsConedGluing T g v) {t t' : τ} {a a' : Fin 4}
    (ht : g.vertex t a = g.vertex t' a') : v t a = v t' a' :=
  g.names_eq_of_vertex_eq h.vertexMap_eq ht

/-- For a closed manifold the tetrahedra are those of the triangulation. -/
theorem bijOn_of_boundary_eq_empty (h : IsConedGluing T g v) (hM : TopManifold.boundary 3 M = ∅) :
    BijOn (fun t => range (v t)) univ {s | ∃ q ∈ T.faces, q.card = 4 ∧ s = Sum.inl '' q} := by
  have h1 := h.bijOn
  rwa [union_eq_left.2] at h1
  rintro _ ⟨-, -, C, -⟩
  obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe C
  exact (hM.subset x.2).elim

/-- The coned gluing of two balls, each of four tetrahedra. -/
theorem isConedGluing_twoBalls : IsConedGluing twoBalls gluing vertex where
  isTopologicalManifold := Manifold3.CompactOrientableModels.two_balls.2.1
  bijOn := bijOn_vertex
  partner_eq := partner_eq
  vertexMap_eq := vertexMap_eq

/-- Every coned gluing of these two balls has sixteen tetrahedra. -/
theorem card_eq_sixteen {v : τ → Fin 4 → Fin twoBalls.numVertices ⊕
      ConnectedComponents (TopManifold.boundary 3 (Ball ⊕ Ball))}
    (h : IsConedGluing twoBalls g v) : Nat.card τ = 16 := by
  have e := (h.bijOn.equiv _).trans (bijOn_vertex.equiv _).symm
  rw [Nat.card_congr (((Equiv.Set.univ τ).symm.trans e).trans (Equiv.Set.univ Tetrahedron))]
  simp

/-- The cone points of the two balls are different. -/
theorem vertex_ne : gluing.vertex ((0, false), false) 0 ≠ gluing.vertex ((0, false), true) 0 :=
  fun h => absurd (place_injective (eq_of_vertex_eq isConedGluing_twoBalls h)) (by decide)

/-- A point is no 3-manifold, and no gluing arises from it. -/
theorem not_isConedGluing_punit {v : τ → Fin 4 → Fin TriangulationB.punit.numVertices ⊕
      ConnectedComponents (TopManifold.boundary 3 Unit)} :
    ¬ IsConedGluing TriangulationB.punit g v := fun h =>
  absurd (h.isTopologicalManifold.dim_unique (TopManifold.isTopologicalManifold_zero_iff.2
    ⟨inferInstance, inferInstance⟩)) (by decide)

end ConedGluingChecks

end Published3
