/-
Tests for triangulations as gluings of polyhedra.
-/
import Canon.Lemmas.Links3.NormalSurface.TwistedTetrahedron
import Canon.Published3.PolyhedralGluing.Triangulation

/-!
# Tests

* The sides of a face form a triangle, and each edge of a tetrahedron is a side of two faces.
* The sides of a face are glued unless the face is free.
* Sides that are glued are the same edge of the glued space, run through in opposite directions.
* In one tetrahedron with two faces glued, two sides of these faces are matched, and a side of
  another face is free.
-/

namespace Published3.PolyhedralGluing.TriangulationSanity

open CombinatorialMap

variable {n : ℕ} {G : PartialGluing n} (hG : IsOrientedGluing G)
  (s : Fin n × (⊤ : SimpleGraph (Fin 4)).Dart)

/-- The **three sides of a face** follow each other. -/
theorem next_next : ((ofTriangulation hG).next s).1 = s.1 ∧
    ((ofTriangulation hG).next s).2.fst = s.2.snd ∧
      ((ofTriangulation hG).next ((ofTriangulation hG).next s)).2.snd = s.2.fst := by
  have h : ∀ d, (tetrahedron.dual.rot d).fst = d.snd ∧
    (tetrahedron.dual.rot (tetrahedron.dual.rot d)).snd = d.fst := by decide +kernel
  exact ⟨rfl, h s.2⟩

/-- The edge of a side is also a side of the other face at it. -/
theorem edge_flip : ((ofTriangulation hG).flip s).1 = s.1 ∧
    ((ofTriangulation hG).flip s).2.edge = s.2.edge :=
  ⟨rfl, s.2.edge_symm⟩

/-- The sides that are not glued are those of the **free faces**. -/
theorem glue_eq_self_iff : (ofTriangulation hG).glue s = s ↔
    ∀ a, a ≠ s.2.fst → a ≠ s.2.snd → a ≠ ((ofTriangulation hG).next s).2.snd →
      G.pairing (s.1, a) = none := by
  have h : ∀ d a, (a ≠ d.fst ∧ a ≠ d.snd ∧ a ≠ (tetrahedron.dual.rot d).snd) ↔
    a = tetrahedron.face d := by decide +kernel
  constructor
  · intro h1 a h2 h3 h4
    rw [(h s.2 a).1 ⟨h2, h3, h4⟩]
    by_contra h5
    obtain ⟨⟨f, σ⟩, h6⟩ := Option.ne_none_iff_exists'.1 h5
    have h7 := (gluedSide_of_eq_some h6).symm.trans h1
    refine G.pairing_ne _ _ _ h6 (Prod.ext (congrArg Prod.fst h7 :) ?_)
    rw [← G.pairing_opposite _ _ _ h6, ← face_glueSide σ (hG _ _ _ h6)]
    exact congrArg (fun x => tetrahedron.face x.2) h7
  · intro h1
    obtain ⟨h2, h3, h4⟩ := (h s.2 _).2 rfl
    exact gluedSide_of_eq_none (h1 _ h2 h3 h4)

/-- A point of the edge between two corners has no other coordinates. -/
theorem eq_zero_of_add_eq_one {y : stdSimplex ℝ (Fin 4)} {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (h : (y : Fin 4 → ℝ) a + (y : Fin 4 → ℝ) b = 1) : (y : Fin 4 → ℝ) c = 0 := by
  have h1 := Finset.sum_le_univ_sum_of_nonneg (s := {a, b, c}) y.2.1
  rw [y.2.2, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simpa using hbc),
    Finset.sum_singleton] at h1
  change (y : Fin 4 → ℝ) a + ((y : Fin 4 → ℝ) b + (y : Fin 4 → ℝ) c) ≤ 1 at h1
  exact le_antisymm (by linarith) (y.2.1 c)

/-- Glued sides are **one edge of the glued space**, with opposite directions. -/
theorem mk_eq_mk_of_glue (hs : (ofTriangulation hG).glue s ≠ s) (y z : stdSimplex ℝ (Fin 4))
    (hy : (y : Fin 4 → ℝ) s.2.fst + (y : Fin 4 → ℝ) s.2.snd = 1)
    (h₁ : (z : Fin 4 → ℝ) ((ofTriangulation hG).glue s).2.fst = (y : Fin 4 → ℝ) s.2.snd)
    (h₂ : (z : Fin 4 → ℝ) ((ofTriangulation hG).glue s).2.snd = (y : Fin 4 → ℝ) s.2.fst) :
    (Quot.mk G.Glued ⟨s.1, y⟩ : G.space) =
      Quot.mk G.Glued ⟨((ofTriangulation hG).glue s).1, z⟩ := by
  obtain h | ⟨⟨f, σ⟩, h⟩ := Option.eq_none_or_eq_some (G.pairing (s.1, tetrahedron.face s.2))
  · exact absurd (gluedSide_of_eq_none h) hs
  have h3 : (ofTriangulation hG).glue s = (f.1, glueSide σ s.2) := gluedSide_of_eq_some h
  rw [h3] at h₁ h₂ ⊢
  change (z : Fin 4 → ℝ) (σ s.2.snd) = _ at h₁
  change (z : Fin 4 → ℝ) (σ s.2.fst) = _ at h₂
  have hz : (z : Fin 4 → ℝ) (σ s.2.fst) + (z : Fin 4 → ℝ) (σ s.2.snd) = 1 := by rw [h₁, h₂, hy]
  have hne : s.2.fst ≠ s.2.snd := s.2.fst_ne_snd
  have hface : ∀ d, d.fst ≠ tetrahedron.face d ∧ d.snd ≠ tetrahedron.face d := by decide +kernel
  refine Quot.sound ⟨_, f, σ, h, eq_zero_of_add_eq_one hne (hface s.2).1 (hface s.2).2 hy, rfl,
    fun c => ?_⟩
  by_cases hc : c = s.2.fst
  · rw [hc, h₂]
  by_cases hc' : c = s.2.snd
  · rw [hc', h₁]
  rw [eq_zero_of_add_eq_one hne (Ne.symm hc) (Ne.symm hc') hy, eq_zero_of_add_eq_one
    (σ.injective.ne hne) (σ.injective.ne (Ne.symm hc)) (σ.injective.ne (Ne.symm hc')) hz]

/-- A tetrahedron with two of its faces glued is an oriented triangulation. -/
theorem isOrientedGluing_twisted : IsOrientedGluing NormalSurface.twistedTetrahedron := by
  unfold IsOrientedGluing
  decide +kernel

/-- Its side from the corner 1 to the corner 2 is **glued to the side** from 1 to 3: the corner 1
goes to the corner 3, and 2 goes to 1. -/
theorem glue_twisted : (ofTriangulation isOrientedGluing_twisted).glue (0, ⟨(1, 2), by decide⟩) =
    (0, ⟨(1, 3), by decide⟩) := by
  decide +kernel

/-- Its sides between the corners 0 and 2 lie in the other two faces, which are free. -/
theorem glue_twisted_free :
    (ofTriangulation isOrientedGluing_twisted).glue (0, ⟨(0, 2), by decide⟩) =
      (0, ⟨(0, 2), by decide⟩) ∧
    (ofTriangulation isOrientedGluing_twisted).glue (0, ⟨(2, 0), by decide⟩) =
      (0, ⟨(2, 0), by decide⟩) := by
  decide +kernel

end Published3.PolyhedralGluing.TriangulationSanity
