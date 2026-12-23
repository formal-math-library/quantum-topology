/-
A test of the integers of the flattenings of a certified gluing.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.ClassCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.LogRelation

/-!
# Certified flattenings

In a certified gluing with certified orders the six half logarithms of squared determinants of an
ordered tetrahedron give `w₀ = Log z + p π i` and `w₁ = -Log (1 - z) + q π i` at the shape
`z = d₀₃ d₁₂ / (d₀₂ d₁₃)`.  The integers are tested as relations between logarithms.

## Main definitions

* `VolumeConjecture.Expansion.GluingData.flatteningTest`: the test of all `p` and `q`.

## Main results

* `VolumeConjecture.Expansion.GluingData.exists_flattening_of_flatteningTest`
-/

noncomputable section

open Complex
open scoped Real

namespace VolumeConjecture.Expansion

open Canon.IdealTetrahedron

namespace GluingData

variable {n : ℕ} (G : GluingData n) (rank : Fin n → Fin 4 → Fin 4)

/-- The determinant of the vectors in two positions. -/
def positionDet (i : Fin n) (a b : Fin 4) : List ℤ :=
  G.eltDet (G.vertex i ((rankPerm rank i).symm a)) (G.vertex i ((rankPerm rank i).symm b))

/-- Its square as a fraction. -/
def positionDetSq (i : Fin n) (a b : Fin 4) : List ℤ × List ℤ :=
  (G.root.mulElt (G.positionDet rank i a b) (G.positionDet rank i a b), [1])

/-- The shape of an ordered tetrahedron as a fraction. -/
def flatShape (i : Fin n) : List ℤ × List ℤ :=
  (G.root.mulElt (G.positionDet rank i 0 3) (G.positionDet rank i 1 2),
    G.root.mulElt (G.positionDet rank i 0 2) (G.positionDet rank i 1 3))

/-- One minus the shape as a fraction. -/
def flatShapeCompl (i : Fin n) : List ℤ × List ℤ :=
  (G.root.mulElt (G.positionDet rank i 0 1) (G.positionDet rank i 2 3),
    G.root.mulElt (G.positionDet rank i 0 2) (G.positionDet rank i 1 3))

/-- The test of the integers `p` and `q` of all flattenings. -/
def flatteningTest (p q : Fin n → ℤ) : Bool :=
  decide (∀ i,
    G.root.logTest ![G.positionDetSq rank i 0 3, G.positionDetSq rank i 1 2,
        G.positionDetSq rank i 0 2, G.positionDetSq rank i 1 3, G.flatShape rank i]
      ![1, 1, -1, -1, -2] (-p i) = true ∧
    G.root.logTest ![G.positionDetSq rank i 0 2, G.positionDetSq rank i 1 3,
        G.positionDetSq rank i 0 1, G.positionDetSq rank i 2 3, G.flatShapeCompl rank i]
      ![1, 1, -1, -1, 2] (-q i) = true)

variable {G rank} {u : ℂ} {p q : Fin n → ℤ}

/-- The value of a determinant of positions. -/
theorem coeffValue_positionDet (hu : G.root.IsRoot u) (i : Fin n) (a b : Fin 4) :
    coeffValue u (G.positionDet rank i a b) =
      vecDet (orderedVertices (G.gluing u) (fun i => (rankPerm rank i).symm) i a)
        (orderedVertices (G.gluing u) (fun i => (rankPerm rank i).symm) i b) := by
  rw [positionDet, ← vecDet_vectorValue hu]
  rfl

/-- The logarithm of the square of a determinant of positions. -/
theorem log_positionDetSq (hu : G.root.IsRoot u) (i : Fin n) (a b : Fin 4) :
    log (fracValue u (G.positionDetSq rank i a b)) =
      2 * halfLogDet (orderedVertices (G.gluing u) (fun i => (rankPerm rank i).symm) i) a b := by
  rw [fracValue, positionDetSq, halfLogDet, hu.coeffValue_mulElt, coeffValue_positionDet hu]
  simp [sq]
  ring

/-- The complement of the shape. -/
theorem one_sub_flatShape (hV : G.IsValid) (hu : G.root.IsRoot u) (i : Fin n) :
    1 - fracValue u (G.flatShape rank i) = fracValue u (G.flatShapeCompl rank i) := by
  have hv := isIndependent_orderedVertices (hV.isMatched hu)
    (fun i => (rankPerm rank i).symm) i
  have h02 := vecDet_ne_zero hv (k := 0) (l := 2) (by decide)
  have h13 := vecDet_ne_zero hv (k := 1) (l := 3) (by decide)
  simp only [fracValue, flatShape, flatShapeCompl, hu.coeffValue_mulElt,
    coeffValue_positionDet hu]
  rw [one_sub_div (mul_ne_zero h02 h13)]
  congr 1
  simp only [vecDet]
  ring

/-- **Certified flattenings.** -/
theorem exists_flattening_of_flatteningTest (hV : G.IsValid) (hu : G.root.IsRoot u)
    (h : G.flatteningTest rank p q = true) :
    ∃ F : Fin n → FlattenedBloch.Flattening, ∀ i,
      let l := halfLogDet (orderedVertices (G.gluing u) (fun i => (rankPerm rank i).symm) i)
      (F i).logParam 0 = l 0 3 + l 1 2 - l 0 2 - l 1 3 ∧
      (F i).logParam 1 = l 0 2 + l 1 3 - l 0 1 - l 2 3 ∧
      (F i).z.1 = fracValue u (G.flatShape rank i) ∧ (F i).p = p i ∧ (F i).q = q i := by
  have hne : ∀ i, fracValue u (G.flatShape rank i) ≠ 0 ∧
      fracValue u (G.flatShape rank i) ≠ 1 := fun i => by
    have hv := isIndependent_orderedVertices (hV.isMatched hu)
      (fun i => (rankPerm rank i).symm) i
    have hd := fun {a b : Fin 4} (hab : a ≠ b) => vecDet_ne_zero hv hab
    refine ⟨?_, fun e => ?_⟩
    · simp only [fracValue, flatShape, hu.coeffValue_mulElt, coeffValue_positionDet hu]
      exact div_ne_zero (mul_ne_zero (hd (by decide)) (hd (by decide)))
        (mul_ne_zero (hd (by decide)) (hd (by decide)))
    · have := (one_sub_flatShape (rank := rank) hV hu i).symm
      rw [e, sub_self] at this
      simp only [fracValue, flatShapeCompl, hu.coeffValue_mulElt,
        coeffValue_positionDet hu] at this
      exact div_ne_zero (mul_ne_zero (hd (by decide)) (hd (by decide)))
        (mul_ne_zero (hd (by decide)) (hd (by decide))) this
  refine ⟨fun i => ⟨⟨_, hne i⟩, p i, q i⟩, fun i => ?_⟩
  intro l
  obtain ⟨h0, h1⟩ := of_decide_eq_true h i
  have e0 := hu.sum_log_eq_zero h0
  have e1 := hu.sum_log_eq_zero h1
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    log_positionDetSq hu, ← one_sub_flatShape hV hu] at e0 e1
  push_cast at e0 e1
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · simp only [FlattenedBloch.Flattening.logParam, Matrix.cons_val_zero, l]
    linear_combination -e0 / 2
  · simp only [FlattenedBloch.Flattening.logParam, Matrix.cons_val_one, Matrix.cons_val_zero, l]
    linear_combination -e1 / 2

end GluingData

end VolumeConjecture.Expansion

end
