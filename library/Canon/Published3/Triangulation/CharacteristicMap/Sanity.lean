/-
Tests for the characteristic maps of the tetrahedra in a triangulation.
-/
import Canon.Published3.Triangulation.CharacteristicMap
import Canon.Models.DoubledTetrahedron

/-!
# Tests for `Published3.characteristicMap`

* The images of the tetrahedra cover the space, and a vertex goes to the vertex of the
  triangulation.
* A point of a face has the same image as the point of the partner face that is glued to it.
* The map is injective inside each tetrahedron, and different tetrahedra have disjoint insides.
* In the double of a tetrahedron two points of the two tetrahedra have the same image exactly when
  they are the same point of the boundary.
-/

namespace Published3.CharacteristicMapSanity

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- **Property of the source.** The images of the tetrahedra cover the space. -/
theorem exists_characteristicMap_eq (p : g.space) : ∃ t y, characteristicMap g t y = p := by
  obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep p
  exact ⟨t, y, rfl⟩

/-- **Value.** The vertex `a` of the tetrahedron `t` goes to the vertex of the triangulation that it
gives. -/
theorem characteristicMap_vertex (t : τ) (a : Fin 4) :
    characteristicMap g t ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩ = g.vertex t a :=
  rfl

/-- **Property of the source.** A point of the face `a` of the tetrahedron `t` has the same image as
the point of the partner face whose coordinates are the same at the corresponding vertices. -/
theorem characteristicMap_face (t : τ) (a : Fin 4) (y z : stdSimplex ℝ (Fin 4))
    (hy : (y : Fin 4 → ℝ) a = 0)
    (hz : ∀ c, (z : Fin 4 → ℝ) (g.vertexMap (t, a) c) = (y : Fin 4 → ℝ) c) :
    characteristicMap g (g.partner (t, a)).1 z = characteristicMap g t y :=
  (Quot.sound ⟨a, hy, rfl, hz⟩).symm

/-- **Property of the source.** The map is injective inside each tetrahedron, and the insides of
different tetrahedra have disjoint images. -/
theorem characteristicMap_injective {t u : τ} {y z : stdSimplex ℝ (Fin 4)}
    (hy : ∀ a, (y : Fin 4 → ℝ) a ≠ 0) (h : characteristicMap g t y = characteristicMap g u z) :
    t = u ∧ y = z := by
  have h1 : ∀ p q, Relation.EqvGen g.Glued p q → (p = ⟨t, y⟩ ↔ q = ⟨t, y⟩) := fun p q h => by
    induction h with
    | rel p q h =>
      obtain ⟨a, h0, hu, hc⟩ := h
      constructor
      · rintro rfl
        exact absurd h0 (hy a)
      · rintro rfl
        exact absurd ((hc a).trans h0) (hy _)
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have h2 := (h1 ⟨t, y⟩ ⟨u, z⟩ (Quot.eqvGen_exact h)).1 rfl
  simp only [Sigma.mk.injEq, heq_eq_eq] at h2
  exact ⟨h2.1.symm, h2.2.symm⟩

open Canon.Models.DoubledTetrahedron (doubleGluing)

/-- **Example.** Glue two tetrahedra along their whole boundaries by the identity; the space is a
3-sphere. Two points have the same image exactly when they have the same coordinates and lie in one
tetrahedron or on the boundary. -/
theorem characteristicMap_double (t u : Fin 2) (y z : stdSimplex ℝ (Fin 4)) :
    characteristicMap doubleGluing t y = characteristicMap doubleGluing u z ↔
      y = z ∧ (t = u ∨ ∃ a, (y : Fin 4 → ℝ) a = 0) := by
  constructor
  · intro h
    have h1 : ∀ p q, Relation.EqvGen doubleGluing.Glued p q →
        p.2 = q.2 ∧ (p.1 = q.1 ∨ ∃ a, (p.2 : Fin 4 → ℝ) a = 0) := fun p q h => by
      induction h with
      | rel p q h =>
        obtain ⟨a, h0, -, hc⟩ := h
        exact ⟨Subtype.ext (funext fun c => (hc c).symm), .inr ⟨a, h0⟩⟩
      | refl => exact ⟨rfl, .inl rfl⟩
      | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.imp Eq.symm fun h => ih.1 ▸ h⟩
      | trans _ _ _ _ _ ih ih' =>
        refine ⟨ih.1.trans ih'.1, ?_⟩
        rcases ih.2 with h | h
        · exact ih'.2.imp h.trans fun h => ih.1 ▸ h
        · exact .inr h
    exact h1 _ _ (Quot.eqvGen_exact h)
  · rintro ⟨rfl, rfl | ⟨a, ha⟩⟩
    · rfl
    · rcases eq_or_ne t u with rfl | htu
      · rfl
      · have hu : u = t.rev := by
          fin_cases t <;> fin_cases u <;> simp_all [Fin.rev]
        subst hu
        exact Quot.sound ⟨a, ha, rfl, fun c => rfl⟩

end Published3.CharacteristicMapSanity
