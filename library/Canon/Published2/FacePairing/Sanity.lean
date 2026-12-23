/-
Tests for the face pairing of a triangulation.
-/
import Canon.Lemmas.SharedLemmasB.TetrahedralGluings
import Canon.Lemmas.TuraevViro.IdealExamples
import Canon.Published2.FacePairing

/-!
# Tests for the face pairing of a triangulation

The two sides of every face are partners, by the gluing map of the face, and this determines the
pairing.  The space glued by the pairing is the triangulated space, and every gluing of finitely
many tetrahedra is the face pairing of a triangulation.  The pairing of the figure-eight knot
complement.
-/

namespace Published2.FacePairingSanity

open FacePairing TuraevViro

variable {M : Type*} [TopologicalSpace M]

/-- Value. The first side of a face is glued to the second by the gluing map of the face. -/
theorem facePairing_side (T : GluedTetrahedra M) (f : T.Face) :
    (facePairing T).partner (T.side (f, false)) = T.side (f, true) ∧
      (facePairing T).vertexMap (T.side (f, false)) = T.perm f :=
  ⟨T.neighbourSide_side_false f, T.gluingPerm_side_false f⟩

/-- Value. The second side of a face is glued to the first by the inverse map. -/
theorem facePairing_side_true (T : GluedTetrahedra M) (f : T.Face) :
    (facePairing T).partner (T.side (f, true)) = T.side (f, false) ∧
      (facePairing T).vertexMap (T.side (f, true)) = (T.perm f)⁻¹ :=
  ⟨T.neighbourSide_side_true f, T.gluingPerm_side_true f⟩

/-- Value. The two sides of a face are partners. -/
theorem partner_side (T : GluedTetrahedra M) (f : T.Face) (b : Bool) :
    (facePairing T).partner (T.side (f, b)) = T.side (f, !b) := by
  cases b
  exacts [(facePairing_side T f).1, (facePairing_side_true T f).1]

/-- The pairing is given by the functions on the sides that the cusp loops use. -/
theorem facePairing_eq (T : GluedTetrahedra M) (t : T.Tet) (a : Fin 4) :
    (facePairing T).partner (t, a) = T.neighbourSide t a ∧
      (facePairing T).vertexMap (t, a) = T.gluingPerm t a :=
  ⟨rfl, rfl⟩

/-- Property. The face pairing is the only gluing of the tetrahedra that glues the two sides of
every face as the triangulation does. -/
theorem eq_facePairing_iff (T : GluedTetrahedra M) (g : TetrahedralGluing T.Tet) :
    g = facePairing T ↔ ∀ f, g.partner (T.side (f, false)) = T.side (f, true) ∧
      g.vertexMap (T.side (f, false)) = T.perm f :=
  ⟨fun h => h ▸ facePairing_side T, fun h =>
    (SharedLemmasB.TetrahedralGluings.existsUnique_hasSamePairings T).unique h (facePairing_side T)⟩

/-- Property. Without ideal vertices the space glued by the face pairing is the triangulated space,
each tetrahedron being mapped to it as by the triangulation. -/
theorem exists_homeomorph (T : GluedTetrahedra M) (h : ∀ t a, ¬T.ideal t a) :
    ∃ φ : (facePairing T).space ≃ₜ M, ∀ (t : T.Tet) (x : stdSimplex ℝ (Fin 4)),
      φ (Quot.mk _ ⟨t, x⟩) = T.homeo (Quot.mk _ ⟨t, x.1, x.2, fun a ha => (h t a ha).elim⟩) :=
  SharedLemmasB.TetrahedralGluings.exists_homeomorph (facePairing_side T) h

/-- Property. A point `x` of a side is the same point of the space as the point of the partner side
with the coordinates of `x` at the glued vertices, also when there are ideal vertices. -/
theorem mk_eq_mk_partner (T : GluedTetrahedra M) (t : T.Tet) (a : Fin 4)
    (x : truncatedTetrahedron (T.ideal t)) (hx : (x : Fin 4 → ℝ) a = 0)
    (y : truncatedTetrahedron (T.ideal ((facePairing T).partner (t, a)).1))
    (hy : (y : Fin 4 → ℝ) = (x : Fin 4 → ℝ) ∘ ((facePairing T).vertexMap (t, a)).symm) :
    T.homeo (Quot.mk _ ⟨t, x⟩) = T.homeo (Quot.mk _ ⟨((facePairing T).partner (t, a)).1, y⟩) := by
  obtain ⟨⟨f, b⟩, hf⟩ := T.side.surjective (t, a)
  have ht : t = (T.side (f, b)).1 := by rw [hf]
  have ha : a = (T.side (f, b)).2 := by rw [hf]
  have hp : (facePairing T).partner (t, a) = T.side (f, !b) := by rw [← hf, partner_side]
  refine congrArg T.homeo ?_
  cases b
  · refine Quot.sound ⟨f, ht, ha ▸ hx, congrArg Prod.fst hp, ?_⟩
    have hg : (facePairing T).vertexMap (t, a) = T.perm f := by rw [← hf, (facePairing_side T f).2]
    rw [hg] at hy
    exact hy
  · have hg : (facePairing T).vertexMap (t, a) = (T.perm f)⁻¹ := by
      rw [← hf, (facePairing_side_true T f).2]
    rw [hg] at hy
    refine (Quot.sound ⟨f, congrArg Prod.fst hp, ?_, ht, ?_⟩).symm
    · change (y : Fin 4 → ℝ) _ = 0
      rw [hy, ← hx, ha, ← T.perm_apex f]
      rfl
    · change (x : Fin 4 → ℝ) = (y : Fin 4 → ℝ) ∘ _
      rw [hy]
      funext i
      exact congrArg x.1 ((T.perm f).apply_symm_apply i).symm

/-- Property. Every gluing of finitely many tetrahedra is the face pairing of a triangulation of its
space. -/
theorem exists_facePairing_eq {τ : Type} [Fintype τ] (g : TetrahedralGluing τ) :
    ∃ (T : GluedTetrahedra g.space) (h : T.Tet = τ), h ▸ facePairing T = g :=
  ⟨SharedLemmasB.TetrahedralGluings.ofGluing g (Homeomorph.refl _), rfl,
    ((eq_facePairing_iff _ _).2 (SharedLemmasB.TetrahedralGluings.hasSamePairings_ofGluing g _)).symm⟩

/-- Example. In the complement of the figure-eight knot the four sides of the first tetrahedron are
glued to those of the second, and the vertices `1`, `2`, `3` of the side opposite to the vertex `0`
go to the vertices `1`, `3`, `2`. -/
theorem facePairing_figureEight :
    (∀ a, (facePairing IdealExamples.figureEight).partner (false, a) = (true, ![0, 2, 1, 3] a)) ∧
      ⇑((facePairing IdealExamples.figureEight).vertexMap (false, 0)) = ![0, 1, 3, 2] := by
  decide

/-- Example. In the rotated tetrahedron the sides of one tetrahedron are glued to each other: the
side opposite to `0` is glued to the side opposite to `1` by the rotation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0`, and
back by the inverse rotation. -/
theorem facePairing_rotatedTetrahedron :
    (facePairing rotatedTetrahedron).partner ((), 0) = ((), 1) ∧
      (facePairing rotatedTetrahedron).vertexMap ((), 0) 1 = 2 ∧
      (facePairing rotatedTetrahedron).vertexMap ((), 1) 2 = 1 :=
  ⟨rfl, rfl, rfl⟩

end Published2.FacePairingSanity
