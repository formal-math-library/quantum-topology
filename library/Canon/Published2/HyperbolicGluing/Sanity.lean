/-
Tests for the gluings of ideal tetrahedra.
-/
import Canon.Lemmas.Links2.HyperbolicGluing.FigureEight
import Canon.Published2.HyperbolicGluing

/-!
# Tests for the gluings of ideal tetrahedra

The example is the complement of the figure-eight knot, which is glued from two ideal tetrahedra.
For tetrahedra in given places the face pairings exist exactly when the gluing is oriented, and two
positive tetrahedra cannot be glued along all their faces with the vertices in the same order. -/

namespace Published2.HyperbolicGluing.Sanity

open Hyperbolic IdealTetrahedron
open scoped MatrixGroups OnePoint

universe u

variable {τ : Type u}

/-- Existence. Two positive ideal tetrahedra can be glued by isometries as in the complement of the
figure-eight knot. -/
theorem exists_figureEight {v : Fin 2 → Fin 4 → OnePoint ℂ} (hv : ∀ t, Function.Injective (v t))
    (h : ∀ t, 0 < (Hyperbolic.shapeParameter (v t)).im) :
    ∃ G : HyperbolicGluing (Fin 2),
      G.toTetrahedralGluing = FigureEightKnot.gluing ∧ G.idealVertex = v :=
  exists_gluing_figureEight hv h

/-- Property. The isometry of a face carries it onto its partner, and the isometry of the partner is
the inverse. -/
theorem pairing_face (G : HyperbolicGluing τ) (f : τ × Fin 4) :
    moebius (G.pairing f) '' face (G.idealVertex f.1) f.2 =
        face (G.idealVertex (G.partner f).1) (G.partner f).2 ∧
      moebius (G.pairing (G.partner f)) = (moebius (G.pairing f))⁻¹ :=
  ⟨G.image_face f, G.moebius_pairing_partner f⟩

/-- Characterisation. Ideal tetrahedra in given places can be glued by isometries exactly when the
bijections of the vertices of their faces, together with the orientations of the tetrahedra, reverse
the sign. -/
theorem exists_hyperbolicGluing_iff (T : TetrahedralGluing τ) {v : τ → Fin 4 → OnePoint ℂ}
    (hv : ∀ t, IsIdealTetrahedron (idealSimplex (v t))) :
    (∃ G : HyperbolicGluing τ, G.toTetrahedralGluing = T ∧ G.idealVertex = v) ↔
      ∀ f, (Equiv.Perm.sign (T.vertexMap f) : ℤ) * ((Hyperbolic.shapeParameter (v f.1)).im *
        (Hyperbolic.shapeParameter (v (T.partner f).1)).im) < 0 := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    exact G.sign_vertexMap_mul
  · exact exists_hyperbolicGluing T (fun t => ((isIdealTetrahedron_iff_im_ne_zero _).1 (hv t)).1)
      fun t => ((isIdealTetrahedron_iff_im_ne_zero _).1 (hv t)).2

/-- Counterexample. Two copies of a positive ideal tetrahedron cannot be glued by isometries that
pair each face with the same face of the other copy, every vertex with itself. -/
theorem not_exists_double (T : TetrahedralGluing (Fin 2)) (hT : ∀ f, T.vertexMap f = 1)
    {v : Fin 4 → OnePoint ℂ} (hv : IsIdealTetrahedron (idealSimplex v)) :
    ¬ ∃ G : HyperbolicGluing (Fin 2), G.toTetrahedralGluing = T ∧ G.idealVertex = fun _ => v := by
  rw [exists_hyperbolicGluing_iff T fun _ => hv]
  intro h
  have := h (0, 0)
  rw [hT, map_one, Units.val_one, Int.cast_one, one_mul] at this
  exact (mul_self_nonneg _).not_gt this

end Published2.HyperbolicGluing.Sanity
