import Canon.Published3.Manifold3.OrientedGluing
import Canon.Published3.Triangulation.OrientableGluing
import Canon.Topology.Triangulation.NormalPath
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tests for oriented gluings of tetrahedra

* Positively oriented tetrahedra of space that meet in common faces are an oriented gluing.
* The signs of the tetrahedra that orient an oriented gluing may all be taken positive.
* Gluings that preserve the order of the vertices.
* A tetrahedron with two faces glued to each other.
-/

namespace Published3.OrientedGluingSanity

open Equiv

/-- **Tetrahedra in space.**  Place the vertices of the tetrahedra in space, so that the order of
the vertices gives every tetrahedron the orientation of space and that two glued faces coincide,
with their tetrahedra on different sides of them.  Then the gluing is oriented. -/
theorem isOriented_of_positions {n : ℕ} {G : PartialGluing n} (p : Fin n → Fin 4 → Fin 3 → ℝ)
    (hp : ∀ t, 0 < (Matrix.of fun c => (Fin.cons 1 (p t c) : Fin 4 → ℝ)).det)
    (hG : ∀ f g σ, G.pairing f = some (g, σ) → (∀ c ≠ f.2, p g.1 (σ c) = p f.1 c) ∧
      ∃ l : Fin 4 → ℝ, l f.2 < 0 ∧ ∑ c, l c = 1 ∧ p g.1 g.2 = ∑ c, l c • p f.1 c) :
    IsOrientedGluing G := by
  intro f g σ h
  obtain ⟨h₁, l, hl, hl₁, h₂⟩ := hG f g σ h
  have e : (Matrix.of fun c => (Fin.cons 1 (p g.1 c) : Fin 4 → ℝ)).submatrix σ id =
      (Matrix.of fun c => (Fin.cons 1 (p f.1 c) : Fin 4 → ℝ)).updateRow f.2
        (∑ c, l c • (Matrix.of fun c => (Fin.cons 1 (p f.1 c) : Fin 4 → ℝ)) c) := by
    ext c k
    by_cases hc : c = f.2
    · subst hc
      rw [Matrix.updateRow_self]
      refine Fin.cases ?_ (fun k => ?_) k
      · simp [Finset.sum_apply, hl₁]
      · simp [Finset.sum_apply, G.pairing_opposite f g σ h, h₂]
    · rw [Matrix.updateRow_ne hc]
      refine Fin.cases ?_ (fun k => ?_) k
      · simp
      · simp [h₁ c hc]
  have hd := congrArg Matrix.det e
  rw [Matrix.det_permute, Matrix.det_updateRow_sum] at hd
  rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs
  · rw [hs] at hd
    have := hp g.1
    have := mul_neg_of_neg_of_pos hl (hp f.1)
    simp at hd
    linarith
  · exact hs

/-- A gluing is oriented if and only if the positive signs of all tetrahedra orient it. -/
theorem isOriented_iff_isGluingOrientation {n : ℕ} (G : PartialGluing n) :
    IsOrientedGluing G ↔ IsGluingOrientation G 1 := by
  have h : ∀ u : ℤˣ, u = -1 ↔ 1 = -u := by decide
  simp only [IsOrientedGluing, IsGluingOrientation, Pi.one_apply, mul_one, h]

/-- **Ordered gluings.**  If the faces are glued by maps that preserve the order of the vertices,
then the gluing is oriented if and only if the signs of the tetrahedra may all be taken positive. -/
theorem isOriented_iff_isOrientation (K : OrderedGluing) {G : PartialGluing K.numTet}
    (hG : ∀ f, ∃ σ, G.pairing f = some (K.partner f, σ) ∧
      ∀ j, σ (f.2.succAbove j) = (K.partner f).2.succAbove j) :
    IsOrientedGluing G ↔ K.IsOrientation fun _ => 1 := by
  have key : ∀ (i j : Fin 4) (σ : Perm (Fin 4)),
      (∀ k, σ (i.succAbove k) = j.succAbove k) → σ i = j →
      (Perm.sign σ = -1 ↔ (1 : ℤ) * (-1) ^ (j : ℕ) = -(1 * (-1) ^ (i : ℕ))) := by
    decide +kernel
  constructor
  · refine fun h => ⟨fun _ => Or.inl rfl, fun f => ?_⟩
    obtain ⟨σ, h₁, h₂⟩ := hG f
    exact (key _ _ σ h₂ (G.pairing_opposite _ _ _ h₁)).1 (h _ _ _ h₁)
  · rintro ⟨-, h⟩ f g σ hf
    obtain ⟨σ', h₁, h₂⟩ := hG f
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hf.symm.trans h₁))
    exact (key _ _ _ h₂ (G.pairing_opposite _ _ _ h₁)).2 (h f)

/-- A tetrahedron with the faces opposite to the vertices `0` and `1` glued. -/
def book (σ : Perm (Fin 4)) (hσ : σ 0 = 1) : PartialGluing 1 where
  pairing f := if f.2 = 0 then some ((0, 1), σ) else if f.2 = 1 then some ((0, 0), σ⁻¹) else none
  pairing_symm := by
    rintro ⟨t, a⟩ ⟨t', b⟩ τ h
    obtain rfl := Subsingleton.elim t' 0
    obtain rfl := Subsingleton.elim t 0
    fin_cases a <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp
  pairing_ne := by
    rintro ⟨t, a⟩ ⟨t', b⟩ τ h
    fin_cases a <;> simp at h <;> obtain ⟨⟨-, rfl⟩, rfl⟩ := h <;> simp
  pairing_opposite := by
    rintro ⟨t, a⟩ ⟨t', b⟩ τ h
    fin_cases a <;> simp at h <;> obtain ⟨⟨-, rfl⟩, rfl⟩ := h
    · exact hσ
    · exact Perm.inv_eq_iff_eq.2 hσ.symm

/-- Two faces closed like a book give an oriented ball. -/
theorem isOriented_book : IsOrientedGluing (book (swap 0 1) (by decide)) := by
  rintro ⟨t, a⟩ g σ h
  fin_cases a <;> simp [book] at h <;> obtain ⟨-, rfl⟩ := h <;> decide

/-- If the edge in which the two faces meet is glued to itself in reverse, then the gluing is not
oriented. -/
theorem not_isOriented_book :
    ¬ IsOrientedGluing (book (swap 0 1 * swap 2 3) (by decide)) := fun h =>
  absurd (h (0, 0) (0, 1) _ rfl) (by decide)

end Published3.OrientedGluingSanity
