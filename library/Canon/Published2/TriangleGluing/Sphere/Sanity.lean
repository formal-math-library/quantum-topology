/-
Tests for adjacent triangles and for gluings of triangles that form a sphere.
-/
import Canon.Published2.TriangleGluing.Sphere
import Canon.Lemmas.Links2.TriangleGluing.Count
import Canon.Lemmas.Links2.TriangleGluing.Examples

/-!
# Tests for triangulated spheres

* Adjacency is symmetric, and a triangle is adjacent to itself when two of its sides are glued.
* A sphere has two vertices more than half its number of triangles; the differences of the degrees
  from six add up to twelve; the only chains of triangles without boundary are zero and the sum of
  all.
* Spheres: two triangles glued along their boundaries, two cones, the boundary of a tetrahedron.
* Not spheres: the torus, the Klein bottle, the projective plane, and a sphere beside a torus, whose
  Euler characteristic is two.
-/

namespace Published2.TriangleGluingSanity

open TriangleGluing

section General

variable {τ : Type*} (g : TriangleGluing τ)

/-- Adjacency is symmetric. -/
theorem adjacent_comm (t t' : τ) : g.Adjacent t t' ↔ g.Adjacent t' t := by
  suffices h : ∀ t t', g.Adjacent t t' → g.Adjacent t' t from ⟨h _ _, h _ _⟩
  rintro t _ ⟨i, rfl⟩
  exact ⟨(g.partner (t, i)).2, congrArg Prod.fst (g.partner_partner (t, i))⟩

/-- **The number of vertices of a sphere.** A connected gluing of finitely many triangles is a
sphere exactly when twice the number of vertices is the number of triangles plus four. -/
theorem isSphere_iff [Finite τ] :
    g.IsSphere ↔ Nonempty τ ∧ (∀ t t', Relation.ReflTransGen g.Adjacent t t') ∧
      2 * Nat.card g.Vertex = Nat.card τ + 4 := by
  have h := g.two_mul_card_edge
  rw [IsSphere, and_iff_right (inferInstance : Finite τ)]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  omega

/-- The degrees of the vertices of a sphere differ from six by twelve in all. -/
theorem sum_six_sub_degree [Fintype τ] [Fintype g.Vertex] (h : g.IsSphere) :
    ∑ v, (6 - g.degree v : ℤ) = 12 := by
  classical
  have h1 : ∑ v, g.degree v = 3 * Fintype.card τ := by
    simp only [degree, Nat.card_eq_fintype_card]
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv g.vertexAt),
      Fintype.card_prod, Fintype.card_fin, mul_comm]
  have h2 := ((isSphere_iff g).1 h).2.2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h2
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  omega

/-- The chains of triangles of a sphere without boundary are zero and the sum of all triangles. -/
theorem boundary_eq_zero_iff_of_isSphere (h : g.IsSphere) (z : τ → ZMod 2) :
    g.boundary z = 0 ↔ z = 0 ∨ z = 1 := by
  constructor
  · intro hz
    obtain ⟨-, ⟨t⟩, hc, -⟩ := h
    have h1 : ∀ t', z t' = z t := fun t' => by
      induction hc t t' with
      | refl => rfl
      | tail _ hab ih =>
        obtain ⟨i, rfl⟩ := hab
        exact (CharTwo.add_eq_zero.1 (congrFun hz (g.edgeAt (_, i)))).symm.trans ih
    have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact (h2 (z t)).imp (fun h => funext fun t' => (h1 t').trans h)
      fun h => funext fun t' => (h1 t').trans h
  · rintro (rfl | rfl)
    · exact map_zero _
    · refine funext fun e => ?_
      obtain ⟨s, rfl⟩ := g.edgeAt_surjective e
      exact CharTwo.add_self_eq_zero (1 : ZMod 2)

end General

section Examples

/-- In two triangles folded to cones each triangle is adjacent to both; in two triangles glued along
their boundaries it is adjacent to the other only. -/
theorem adjacent_cones_pillow (t t' : Bool) :
    cones.Adjacent t t' ∧ (pillow.Adjacent t t' ↔ t' = !t) := by
  constructor
  · have h : ∀ t t', ∃ i, (cones.partner (t, i)).1 = t' := by decide
    exact h t t'
  · exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

/-- Two triangles glued along their boundaries form a sphere. -/
theorem isSphere_pillow : pillow.IsSphere := by
  refine (isSphere_iff _).2 ⟨inferInstance, fun t t' => ?_, ?_⟩
  · have h : ∀ t t', t = t' ∨ ∃ i, (pillow.partner (t, i)).1 = t' := by decide
    rcases h t t' with rfl | h
    exacts [.refl, .single h]
  · rw [card_vertex_of_label _ _ vertexAt_pillow fun a => ⟨(true, a), rfl⟩]
    simp

/-- Two triangles folded to cones and glued to each other form a sphere. -/
theorem isSphere_cones : cones.IsSphere := by
  refine (isSphere_iff _).2 ⟨inferInstance, fun t t' => .single (adjacent_cones_pillow t t').1, ?_⟩
  rw [card_vertex_of_label _ _ vertexAt_cones (by decide)]
  simp

/-- The boundary of a tetrahedron is a sphere. -/
theorem isSphere_tetrahedron : tetrahedron.IsSphere := by
  refine (isSphere_iff _).2 ⟨inferInstance, fun t t' => ?_, ?_⟩
  · have h : ∀ t t', t = t' ∨ ∃ i, (tetrahedron.partner (t, i)).1 = t' := by decide
    rcases h t t' with rfl | h
    exacts [.refl, .single h]
  · rw [card_vertex_of_label _ _ vertexAt_tetrahedron (by decide)]
    simp

/-- The torus, the Klein bottle and the projective plane are not spheres: they have too few
vertices. -/
theorem not_isSphere : ¬ torus.IsSphere ∧ ¬ kleinBottle.IsSphere ∧ ¬ projectivePlane.IsSphere := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have h1 := ((isSphere_iff _).1 h).2.2
  · rw [card_vertex_of_label _ _ vertexAt_torus fun _ => ⟨(true, 0), rfl⟩] at h1
    simp at h1
  · rw [card_vertex_of_label _ _ vertexAt_kleinBottle fun _ => ⟨(true, 0), rfl⟩] at h1
    simp at h1
  · rw [card_vertex_of_label _ _ vertexAt_projectivePlane (by decide)] at h1
    simp at h1

/-- **A sphere beside a torus is not a sphere**, although its Euler characteristic is two. -/
theorem not_isSphere_sphereAndTorus : ¬ sphereAndTorus.IsSphere ∧
    (Nat.card sphereAndTorus.Vertex : ℤ) - Nat.card sphereAndTorus.Edge +
      Nat.card (Bool × Bool) = 2 := by
  constructor
  · rintro ⟨-, -, h, -⟩
    have h1 : ∀ t, Relation.ReflTransGen sphereAndTorus.Adjacent (true, true) t → t.1 = true := by
      intro t ht
      induction ht with
      | refl => rfl
      | tail _ hab ih =>
        obtain ⟨i, rfl⟩ := hab
        exact ih
    exact Bool.noConfusion (h1 _ (h _ (false, true)))
  · have h := sphereAndTorus.two_mul_card_edge
    rw [card_vertex_of_label _ _ vertexAt_sphereAndTorus (by decide)]
    simp at h ⊢
    omega

end Examples

end Published2.TriangleGluingSanity
