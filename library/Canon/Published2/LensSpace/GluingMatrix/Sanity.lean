/-
Tests for gluing matrices of lens spaces.
-/
import Canon.Published2.LensSpace.GluingMatrix
import Canon.Skein.LensSpace.Gluing.Sanity

/-!
# Tests for gluing matrices of lens spaces

* The identity matrix is no gluing matrix.  The exchange of longitude and meridian is one.
* The second column `(p, q)` of a gluing matrix consists of coprime integers, every pair of coprime
  integers occurs, and two gluing matrices with the same second column differ by twists along the
  meridian disc of the first solid torus.
* The gluing map is bijective, and it is the one of the lens space `FurtherNotions.GluedLensSpace`,
  whose fundamental group has `p` elements and which is the 3-sphere for `p = 1`.
-/

namespace Published2.LensSpace.GluingMatrixSanity

open Skein Skein.Lens FurtherNotions
open scoped Manifold ContDiff

/-- The identity matrix is no gluing matrix: it keeps the orientation. -/
theorem toMatrix_ne_one (g : GluingMatrix) : g.toMatrix ≠ 1 := fun h => by
  have := g.det_toMatrix
  rw [h, Matrix.det_one] at this
  omega

/-- The exchange of the longitude and the meridian. -/
def exchange : GluingMatrix := ⟨!![0, 1; 1, 0], by simp [Matrix.det_fin_two_of]⟩

/-- The exchange of longitude and meridian glues `(l, m)` to `(m, l)`. -/
theorem gluingMap_exchange (x : Circle × Circle) : exchange.gluingMap x = x.swap := by
  simp [GluingMatrix.gluingMap, exchange, Prod.swap]

/-- The determinant of a gluing matrix, written with its entries. -/
theorem entries_eq (g : GluingMatrix) :
    g.toMatrix 0 0 * g.toMatrix 1 1 - g.toMatrix 1 0 * g.toMatrix 0 1 = -1 := by
  rw [← g.det_toMatrix, Matrix.det_fin_two, mul_comm (g.toMatrix 1 0)]

/-- The image `(p, q)` of the meridian consists of coprime integers. -/
theorem isCoprime (g : GluingMatrix) : IsCoprime (g.toMatrix 0 1) (g.toMatrix 1 1) :=
  ⟨g.toMatrix 1 0, -g.toMatrix 0 0, by linear_combination -entries_eq g⟩

/-- Every pair of coprime integers `(p, q)` is the second column of a gluing matrix. -/
theorem exists_of_isCoprime {p q : ℤ} (h : IsCoprime p q) :
    ∃ g : GluingMatrix, g.toMatrix 0 1 = p ∧ g.toMatrix 1 1 = q := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨⟨!![-v, p; u, q], by rw [Matrix.det_fin_two_of]; linear_combination -huv⟩, rfl, rfl⟩

/-- Two gluing matrices with the same second column `(p, q)` differ by twists along the meridian
disc of the first solid torus: the first columns differ by a multiple of `(p, q)`. -/
theorem exists_twist (g g' : GluingMatrix) (h₀ : g.toMatrix 0 1 = g'.toMatrix 0 1)
    (h₁ : g.toMatrix 1 1 = g'.toMatrix 1 1) :
    ∃ k : ℤ, g'.toMatrix = g.toMatrix * !![1, 0; k, 1] := by
  have e := entries_eq g
  have e' := entries_eq g'
  rw [← h₀, ← h₁] at e'
  refine ⟨g.toMatrix 1 0 * g'.toMatrix 0 0 - g.toMatrix 0 0 * g'.toMatrix 1 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
  · linear_combination (-g.toMatrix 0 0) * e' + g'.toMatrix 0 0 * e
  · linear_combination -h₀
  · linear_combination (-g.toMatrix 1 0) * e' + g'.toMatrix 1 0 * e
  · linear_combination -h₁

/-- The gluing map identifies the boundary tori of radius `1` of the two solid tori that make up the
lens space. -/
theorem first_eq_second_gluingMap (g : GluingMatrix) (x : Circle × Circle) :
    GluedLensSpace.first (entries_eq g) (shell (x, 0)) =
      GluedLensSpace.second (entries_eq g) (shell (g.gluingMap x, 0)) :=
  LensGluingSanity.first_boundary (entries_eq g) x.1 x.2

/-- The meridian `(1, m)` of the first solid torus becomes the curve of slope `(p, q)`. -/
theorem gluingMap_meridian (g : GluingMatrix) (m : Circle) :
    g.gluingMap (1, m) = (m ^ g.toMatrix 0 1, m ^ g.toMatrix 1 1) := by
  simp [GluingMatrix.gluingMap]

/-- The gluing map is bijective. -/
theorem bijective_gluingMap (g : GluingMatrix) : Function.Bijective g.gluingMap := by
  have hinv : ∀ a b c d : ℤ, a * d - c * b = -1 → ∀ x : Circle × Circle,
      Torus.linMap (-d) b c (-a) (Torus.linMap a b c d x) = x := by
    intro a b c d h x
    have h₁ : -d * a + b * c = 1 := by linarith
    have h₂ : -d * b + b * d = 0 := by ring
    have h₃ : c * a + -a * c = 0 := by ring
    have h₄ : c * b + -a * d = 1 := by linarith
    rw [Torus.linMap_comp, h₁, h₂, h₃, h₄, Torus.linMap_one, id_eq]
  have e := entries_eq g
  refine Function.bijective_iff_has_inverse.2 ⟨Torus.linMap (-g.toMatrix 1 1) (g.toMatrix 0 1)
    (g.toMatrix 1 0) (-g.toMatrix 0 0), hinv _ _ _ _ e, fun x => ?_⟩
  have := hinv (-g.toMatrix 1 1) (g.toMatrix 0 1) (g.toMatrix 1 0) (-g.toMatrix 0 0)
    (by linarith) x
  rwa [neg_neg, neg_neg] at this

/-- The fundamental group of the lens space has `p` elements, `p` the upper right entry. -/
theorem card_fundamentalGroup (g : GluingMatrix) {p : ℕ} (hp : 0 < p) (h : g.toMatrix 0 1 = p)
    (P : GluedLensSpace (entries_eq g)) :
    Nat.card (FundamentalGroup (GluedLensSpace (entries_eq g)) P) = p := by
  have key : ∀ {m : ℤ} (e : g.toMatrix 0 0 * g.toMatrix 1 1 - g.toMatrix 1 0 * m = -1), m = p →
      ∀ P : GluedLensSpace e, Nat.card (FundamentalGroup (GluedLensSpace e) P) = p := by
    rintro m e rfl
    exact LensGluingSanity.card_fundamentalGroup e hp
  exact key (entries_eq g) h P

/-- If the upper right entry is `1`, as for the exchange of longitude and meridian, the two solid
tori make up the oriented 3-sphere. -/
theorem exists_diffeomorph_sphere (g : GluingMatrix) (h : g.toMatrix 0 1 = 1) :
    ∃ Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3,
        ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)⟯ GluedLensSpace (entries_eq g),
      (Manifold.sphereOrientation 3).Preserves (GluedLensSpace.orientation (entries_eq g)) Φ := by
  have key : ∀ {p : ℤ} (e : g.toMatrix 0 0 * g.toMatrix 1 1 - g.toMatrix 1 0 * p = -1), p = 1 →
      ∃ Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3,
          ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)⟯ GluedLensSpace e,
        (Manifold.sphereOrientation 3).Preserves (GluedLensSpace.orientation e) Φ := by
    rintro p e rfl
    exact LensGluingSanity.exists_diffeomorph_sphere e
  exact key (entries_eq g) h

end Published2.LensSpace.GluingMatrixSanity
