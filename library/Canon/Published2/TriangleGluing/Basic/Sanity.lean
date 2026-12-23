/-
Tests for gluings of triangles, their vertices and degrees.
-/
import Canon.Published2.TriangleGluing.Basic
import Canon.Lemmas.Links2.TriangleGluing.Examples
import Canon.Published2.Triangulation.Vertex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Tests for `Published2.TriangleGluing`

* The vertices are the points of the identification space at the corners: the affine gluing of the
  sides of the triangles identifies two corners exactly when they have the same vertex.
* The number of triangles is even, and the degrees add up to three times this number.
* Two triangles glued along their boundaries have three vertices of degree two; glued like the two
  halves of a square with opposite sides identified they have one vertex, of degree six; the
  projective plane has vertices of degrees two and four; the boundary of a tetrahedron has four
  vertices of degree three; two triangles folded to cones have two vertices of degree one.
* For a combinatorial triangulation without boundary the vertices are those of its gluing.
-/

namespace Published2.TriangleGluingSanity

open TriangleGluing

section General

variable {τ : Type*} (g : TriangleGluing τ)

/-- The gluing relation of corners is symmetric: the partner is glued back. -/
theorem cornerGlued_comm {c d : τ × Fin 3} : g.CornerGlued c d ↔ g.CornerGlued d c := by
  suffices h : ∀ {c d : τ × Fin 3}, g.CornerGlued c d → g.CornerGlued d c from ⟨h, h⟩
  rintro c d ⟨i, hi, rfl⟩
  have h1 : ((g.partner (c.1, i)).1, (g.partner (c.1, i)).2) = g.partner (c.1, i) := rfl
  refine ⟨(g.partner (c.1, i)).2, fun h => hi ?_, ?_⟩
  · rw [← g.vertexMap_self] at h
    exact (g.vertexMap _).injective h
  · simp only [h1]
    rw [g.partner_partner, g.vertexMap_partner, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- The sum of the degrees of the vertices is three times the number of triangles. -/
theorem sum_degree [Fintype τ] [Fintype g.Vertex] : ∑ v, g.degree v = 3 * Fintype.card τ := by
  classical
  simp only [degree, Nat.card_eq_fintype_card]
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv g.vertexAt),
    Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- The number of triangles is even, as their sides are glued in pairs. -/
theorem even_card [Fintype τ] (g : TriangleGluing τ) : Even (Fintype.card τ) := by
  have h : ∑ _s : τ × Fin 3, (1 : ZMod 2) = 0 :=
    Finset.sum_ninvolution g.partner (fun _ => by decide) (fun s _ => g.partner_ne s)
      (fun _ => Finset.mem_univ _) g.partner_partner
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_one,
    ZMod.natCast_eq_zero_iff, Nat.Prime.dvd_mul Nat.prime_two] at h
  exact even_iff_two_dvd.2 (h.resolve_right (by decide))

/-- The gluing of two points by the affine identification of the sides of the triangles: the point
`x` lies on the side `i` of its triangle, and `y` has at the image of each vertex the barycentric
coordinate that `x` has at the vertex. -/
def PointGlued (x y : Σ _ : τ, stdSimplex ℝ (Fin 3)) : Prop :=
  ∃ i, (x.2 : Fin 3 → ℝ) i = 0 ∧ (g.partner (x.1, i)).1 = y.1 ∧
    ∀ a, (y.2 : Fin 3 → ℝ) (g.vertexMap (x.1, i) a) = (x.2 : Fin 3 → ℝ) a

/-- **The vertices are points of the glued space.** Two corners have the same vertex exactly when
they are the same point of the space obtained from the triangles by gluing their sides. -/
theorem vertexAt_eq_iff (c d : τ × Fin 3) :
    g.vertexAt c = g.vertexAt d ↔
      Quot.mk (PointGlued g) ⟨c.1, Pi.single c.2 1, single_mem_stdSimplex ℝ c.2⟩ =
        Quot.mk (PointGlued g) ⟨d.1, Pi.single d.2 1, single_mem_stdSimplex ℝ d.2⟩ := by
  constructor
  · refine fun h => congrArg (Quot.lift (fun c : τ × Fin 3 => Quot.mk (PointGlued g)
      ⟨c.1, Pi.single c.2 1, single_mem_stdSimplex ℝ c.2⟩) ?_) h
    rintro c d ⟨i, hi, rfl⟩
    refine Quot.sound ⟨i, Pi.single_eq_of_ne hi 1, rfl, fun a => ?_⟩
    by_cases ha : a = c.2
    · subst ha
      simp
    · simp [Pi.single_eq_of_ne, ha]
  · -- the points at the corners of the vertex of `c` are a union of classes
    intro h
    let P : (Σ _ : τ, stdSimplex ℝ (Fin 3)) → Prop := fun x =>
      ∃ a, (x.2 : Fin 3 → ℝ) a = 1 ∧ g.vertexAt (x.1, a) = g.vertexAt c
    have hP : ∀ x y, PointGlued g x y → (P x ↔ P y) := by
      rintro x ⟨t, y⟩ ⟨i, hi, rfl, hy⟩
      have key : ∀ a, (x.2 : Fin 3 → ℝ) a = 1 → g.vertexAt (x.1, a) =
          g.vertexAt ((g.partner (x.1, i)).1, g.vertexMap (x.1, i) a) := fun a ha =>
        Quot.sound ⟨i, fun h => zero_ne_one
          ((hi.symm.trans (congrArg (x.2 : Fin 3 → ℝ) h)).trans ha), rfl⟩
      constructor
      · rintro ⟨a, ha, hv⟩
        exact ⟨g.vertexMap (x.1, i) a, (hy a).trans ha, (key a ha).symm.trans hv⟩
      · rintro ⟨b, hb, hv⟩
        obtain ⟨a, rfl⟩ := (g.vertexMap (x.1, i)).surjective b
        exact ⟨a, (hy a).symm.trans hb, (key a ((hy a).symm.trans hb)).trans hv⟩
    have h1 := congrArg (Quot.lift P fun x y h => propext (hP x y h)) h
    obtain ⟨a, ha, hv⟩ : P ⟨d.1, Pi.single d.2 1, single_mem_stdSimplex ℝ d.2⟩ :=
      h1.mp ⟨c.2, Pi.single_eq_same _ _, rfl⟩
    have h2 : a = d.2 := by
      by_contra h2
      simp [Pi.single_eq_of_ne h2] at ha
    subst h2
    exact hv.symm

end General

section Examples

/-- Two triangles glued along their boundaries have three vertices, all of degree two. -/
theorem pillow_vertices :
    Nat.card pillow.Vertex = 3 ∧ ∀ c, pillow.degree (pillow.vertexAt c) = 2 := by
  refine ⟨(card_vertex_of_label _ _ vertexAt_pillow fun a => ⟨(true, a), rfl⟩).trans (by simp),
    fun c => (degree_of_label _ _ vertexAt_pillow c).trans ?_⟩
  rw [Nat.card_eq_fintype_card]
  revert c
  decide

/-- The torus made of two triangles has one vertex, of degree six. -/
theorem torus_vertices :
    Nat.card torus.Vertex = 1 ∧ ∀ c, torus.degree (torus.vertexAt c) = 6 := by
  refine ⟨(card_vertex_of_label _ _ vertexAt_torus fun _ => ⟨(true, 0), rfl⟩).trans (by simp),
    fun c => (degree_of_label _ _ vertexAt_torus c).trans ?_⟩
  rw [Nat.card_eq_fintype_card]
  revert c
  decide

/-- The projective plane made of two triangles has two vertices, of degrees two and four. -/
theorem projectivePlane_vertices : Nat.card projectivePlane.Vertex = 2 ∧
    projectivePlane.degree (projectivePlane.vertexAt (true, 2)) = 2 ∧
      projectivePlane.degree (projectivePlane.vertexAt (true, 0)) = 4 := by
  refine ⟨(card_vertex_of_label _ _ vertexAt_projectivePlane (by decide)).trans (by simp),
    (degree_of_label _ _ vertexAt_projectivePlane _).trans ?_,
    (degree_of_label _ _ vertexAt_projectivePlane _).trans ?_⟩
  all_goals
    rw [Nat.card_eq_fintype_card]
    decide

/-- In two triangles folded to cones and glued to each other, the two tips have degree one, and the
third vertex has degree four. -/
theorem cones_vertices : Nat.card cones.Vertex = 3 ∧
    (∀ t, cones.degree (cones.vertexAt (t, 2)) = 1) ∧
      cones.degree (cones.vertexAt (true, 0)) = 4 := by
  refine ⟨(card_vertex_of_label _ _ vertexAt_cones (by decide)).trans (by simp),
    fun t => (degree_of_label _ _ vertexAt_cones _).trans ?_,
    (degree_of_label _ _ vertexAt_cones _).trans ?_⟩
  · rw [Nat.card_eq_fintype_card]
    revert t
    decide
  · rw [Nat.card_eq_fintype_card]
    decide

/-- The boundary of a tetrahedron has four vertices, all of degree three. -/
theorem tetrahedron_vertices :
    Nat.card tetrahedron.Vertex = 4 ∧ ∀ c, tetrahedron.degree (tetrahedron.vertexAt c) = 3 := by
  refine ⟨(card_vertex_of_label _ _ vertexAt_tetrahedron (by decide)).trans (by simp),
    fun c => (degree_of_label _ _ vertexAt_tetrahedron c).trans ?_⟩
  rw [Nat.card_eq_fintype_card]
  revert c
  decide

end Examples

section Triangulation

variable {Δ : CombinatorialTriangulation} (h : ∀ p, Δ.dualPairing p ≠ p)

/-- The gluing of a combinatorial triangulation without boundary.  The side opposite the vertex `i`
of a triangle is its side `i + 1` in counterclockwise order. -/
noncomputable def ofTriangulation : TriangleGluing Δ.Face where
  partner s := ((Δ.dualPairing (s.1, s.2 + 1)).1, (Δ.dualPairing (s.1, s.2 + 1)).2 - 1)
  vertexMap s := Equiv.subLeft (s.2 + ((Δ.dualPairing (s.1, s.2 + 1)).2 - 1))
  partner_partner s := by
    simp [Triangulation.dualPairing_involutive Δ (s.1, s.2 + 1)]
  partner_ne s hs := h (s.1, s.2 + 1) (Prod.ext (congrArg Prod.fst hs :)
    (sub_eq_iff_eq_add.1 (congrArg Prod.snd hs :)))
  vertexMap_self s := by simp
  vertexMap_partner s := Equiv.ext fun x => by
    simp [Triangulation.dualPairing_involutive Δ (s.1, s.2 + 1), add_comm, sub_eq_neg_add]

/-- Its vertices are those of the triangulation. -/
theorem exists_vertexEquiv : ∃ e : (ofTriangulation h).Vertex ≃ Triangulation.Vertex Δ,
    ∀ c, e ((ofTriangulation h).vertexAt c) = Triangulation.vertex Δ c := by
  have h₁ : ∀ c d, Δ.CornerGlued c d → (ofTriangulation h).CornerGlued c d := by
    rintro _ _ ⟨f, g, i, j, hne, hs, rfl, rfl⟩
    have hp := Triangulation.dualPairing_eq Δ hne.symm hs.symm
    have hij : ∀ i j : Fin 3, j + 1 = i - 1 + (j - 1) - i := by decide
    refine ⟨i - 1, by simp, ?_⟩
    simp [ofTriangulation, hp, ← hij]
  have h₂ : ∀ c d, (ofTriangulation h).CornerGlued c d →
      Triangulation.vertex Δ c = Triangulation.vertex Δ d := by
    rintro ⟨f, a⟩ _ ⟨i, hi, rfl⟩
    have hp := h (f, i + 1)
    have hs := Triangulation.side_dualPairing Δ (f, i + 1)
    simp only [ofTriangulation, Equiv.subLeft_apply]
    generalize Δ.dualPairing (f, i + 1) = q at hp hs
    have hia : ∀ i a j : Fin 3, i ≠ a →
        a = i + 1 ∧ i + (j - 1) - a = j + 1 ∨ a = i + 1 + 1 ∧ i + (j - 1) - a = j := by decide
    rcases hia i a q.2 hi with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · exact Quot.sound ⟨f, q.1, i + 1, q.2, hp.symm, hs.symm, rfl, congrArg _ e⟩
    · exact (Quot.sound ⟨q.1, f, q.2, i + 1, hp, hs, congrArg _ e, rfl⟩).symm
  exact ⟨⟨Quot.lift (Triangulation.vertex Δ) h₂,
    Quot.lift (ofTriangulation h).vertexAt fun c d hcd => Quot.sound (h₁ c d hcd),
    by rintro ⟨c⟩; rfl, by rintro ⟨c⟩; rfl⟩, fun _ => rfl⟩

end Triangulation

end Published2.TriangleGluingSanity
