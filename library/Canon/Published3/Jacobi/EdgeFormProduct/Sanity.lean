/-
Tests for the product of the area forms pulled back by the directions of the edges.
-/
import Canon.Jacobi.KnotAnomaly
import Canon.Lemmas.Jacobi.Invariance.Renaming
import Canon.Lemmas.Manifold.SolidAngle
import Canon.Published3.Jacobi.EdgeFormProduct

/-!
# Tests for `Canon.Published3.Jacobi.EdgeFormProduct`

* the densities of the integrals on a knot and of the anomaly are values of it;
* the directions of the edges do not matter, and the form is alternating;
* for one chord it is the area form at the direction of the chord, with a value of it;
* for two chords it is the product of the two area forms, without a factor.
-/

noncomputable section

namespace Published3.EdgeFormProductSanity

open Jacobi Jacobi.Diagram Manifold

variable {t s : ℕ}

/-- Space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- Property: the densities of the configuration space integral on a knot are its values. -/
theorem knotConfigurationDensity_eq (D : Diagram (Fin t) (Fin s)) (γ : ℝ → Space)
    (c : (Fin s → ℝ) × (Fin t → Space)) : D.knotConfigurationDensity D.edgeTails γ c =
      edgeFormProduct D (knotPosition γ c) (knotCoordinateVector γ c) := rfl

/-- Property: so is the density of the integral of the anomaly. -/
theorem anomalyDensity_eq {m : ℕ} (D : Diagram (Fin t) (Fin (m + 2)))
    (c : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → Space)) :
    D.anomalyDensity c = edgeFormProduct D (linePosition c) (lineFrame c) := rfl

/-- Property: the directions of the edges do not matter. -/
theorem eq_of_isEdgeDirection (D : Diagram (Fin t) (Fin s)) {T : Finset (HalfEdge (Fin t) (Fin s))}
    (hT : D.IsEdgeDirection T) (p : Fin t ⊕ Fin s → Space)
    (w : HalfEdge (Fin t) (Fin s) → Fin t ⊕ Fin s → Space) :
    D.directionFormValue T p w = edgeFormProduct D p w :=
  Invariance.directionFormValue_tails D hT (Invariance.isEdgeDirection_edgeTails D) p w

/-- Property: the form is alternating: a permutation of the velocities gives its sign. -/
theorem edgeFormProduct_perm (D : Diagram (Fin t) (Fin s)) (p : Fin t ⊕ Fin s → Space)
    (w : HalfEdge (Fin t) (Fin s) → Fin t ⊕ Fin s → Space)
    (σ : Equiv.Perm (HalfEdge (Fin t) (Fin s))) :
    edgeFormProduct D p (w ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * edgeFormProduct D p w :=
  Invariance.directionFormValue_perm D (Invariance.isEdgeDirection_edgeTails D) p w σ

theorem edgeTails_singleChord : singleChord.edgeTails = {Sum.inr 0} := by decide

/-- Value: for one chord it is the area form at the direction from the first point to the second,
on the differences of their velocities. -/
theorem edgeFormProduct_singleChord (p : Fin 0 ⊕ Fin 2 → Space)
    (w : HalfEdge (Fin 0) (Fin 2) → Fin 0 ⊕ Fin 2 → Space) :
    edgeFormProduct singleChord p w = solidAngleForm (p (Sum.inr 1) - p (Sum.inr 0))
      ![w (Sum.inr 0) (Sum.inr 1) - w (Sum.inr 0) (Sum.inr 0),
        w (Sum.inr 1) (Sum.inr 1) - w (Sum.inr 1) (Sum.inr 0)] := by
  have hu : (Finset.univ : Finset (Equiv.Perm (HalfEdge (Fin 0) (Fin 2)))) =
      {1, Equiv.swap (Sum.inr 0) (Sum.inr 1)} := by decide
  rw [edgeFormProduct, directionFormValue, edgeTails_singleChord, hu,
    Finset.sum_pair (by decide), Finset.prod_singleton, Finset.prod_singleton,
    Equiv.Perm.sign_one, Equiv.Perm.sign_swap (by decide)]
  set a := w (Sum.inr 0) (Sum.inr 1) - w (Sum.inr 0) (Sum.inr 0)
  set b := w (Sum.inr 1) (Sum.inr 1) - w (Sum.inr 1) (Sum.inr 0)
  set Ω := solidAngleForm (p (Sum.inr 1) - p (Sum.inr 0))
  have h1 : (2 ^ ({Sum.inr 0} : Finset (HalfEdge (Fin 0) (Fin 2))).card)⁻¹ *
      (((1 : ℤˣ) : ℤ) * Ω ![a, b] + (((-1 : ℤˣ) : ℤ) : ℝ) * Ω ![b, a]) = Ω ![a, b] := by
    have h2 : Ω ![b, a] = -Ω ![a, b] := by
      have h3 := Ω.toAlternatingMap.map_swap ![a, b] (i := 0) (j := 1) (by decide)
      have h4 : ![a, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b, a] := by
        funext i
        fin_cases i <;> rfl
      rw [h4] at h3
      exact h3
    rw [h2, Finset.card_singleton]
    push_cast
    ring
  exact h1

/-- Value: a chord from the origin to the first basis vector whose end moves with the second and
with the third one: one unit of area, out of `4π`. -/
theorem edgeFormProduct_unit : edgeFormProduct singleChord
      (Sum.elim (fun _ => 0) ![0, EuclideanSpace.single 0 1])
      (Sum.elim (fun _ => 0) ![Sum.elim (fun _ => 0) ![0, EuclideanSpace.single 1 1],
        Sum.elim (fun _ => 0) ![0, EuclideanSpace.single 2 1]]) = (4 * Real.pi)⁻¹ := by
  rw [edgeFormProduct_singleChord, SolidAngle.apply_eq_det, Matrix.det_fin_three]
  simp

/-- Two chords, of the first and second and of the third and fourth point. -/
def twoChords : Diagram (Fin 0) (Fin 4) where
  pair := Equiv.swap (Sum.inr 0) (Sum.inr 1) * Equiv.swap (Sum.inr 2) (Sum.inr 3)
  pair_pair := by decide
  pair_ne := by decide

/-- Value: for two chords, on velocities the last two of which fix the ends of the first chord, it
is the product of the area forms of the two chords, without a factor. -/
theorem edgeFormProduct_twoChords (p : Fin 0 ⊕ Fin 4 → Space)
    (w : HalfEdge (Fin 0) (Fin 4) → Fin 0 ⊕ Fin 4 → Space)
    (h1 : ∀ a ∈ ({Sum.inr 2, Sum.inr 3} : Finset (HalfEdge (Fin 0) (Fin 4))),
      w a (Sum.inr 0) = 0 ∧ w a (Sum.inr 1) = 0) :
    edgeFormProduct twoChords p w =
      solidAngleForm (p (Sum.inr 1) - p (Sum.inr 0))
          ![w (Sum.inr 0) (Sum.inr 1) - w (Sum.inr 0) (Sum.inr 0),
            w (Sum.inr 1) (Sum.inr 1) - w (Sum.inr 1) (Sum.inr 0)] *
        solidAngleForm (p (Sum.inr 3) - p (Sum.inr 2))
          ![w (Sum.inr 2) (Sum.inr 3) - w (Sum.inr 2) (Sum.inr 2),
            w (Sum.inr 3) (Sum.inr 3) - w (Sum.inr 3) (Sum.inr 2)] := by
  have hT : twoChords.edgeTails = {Sum.inr 0, Sum.inr 2} := by decide
  set A : HalfEdge (Fin 0) (Fin 4) → HalfEdge (Fin 0) (Fin 4) → ℝ := fun x y =>
    solidAngleForm (p (Sum.inr 1) - p (Sum.inr 0))
      ![w x (Sum.inr 1) - w x (Sum.inr 0), w y (Sum.inr 1) - w y (Sum.inr 0)] with hA
  set B : HalfEdge (Fin 0) (Fin 4) → HalfEdge (Fin 0) (Fin 4) → ℝ := fun x y =>
    solidAngleForm (p (Sum.inr 3) - p (Sum.inr 2))
      ![w x (Sum.inr 3) - w x (Sum.inr 2), w y (Sum.inr 3) - w y (Sum.inr 2)] with hB
  have h2 : edgeFormProduct twoChords p w = (2 ^ 2 : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (HalfEdge (Fin 0) (Fin 4)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (A (σ (Sum.inr 0)) (σ (Sum.inr 1)) * B (σ (Sum.inr 2)) (σ (Sum.inr 3))) := by
    rw [edgeFormProduct, directionFormValue, hT]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
    exact Finset.prod_pair (by decide)
  have hS : (Finset.univ.filter fun σ : Equiv.Perm (HalfEdge (Fin 0) (Fin 4)) =>
      σ (Sum.inr 0) ∈ ({Sum.inr 0, Sum.inr 1} : Finset (HalfEdge (Fin 0) (Fin 4))) ∧
        σ (Sum.inr 1) ∈ ({Sum.inr 0, Sum.inr 1} : Finset (HalfEdge (Fin 0) (Fin 4)))) =
      {1, Equiv.swap (Sum.inr 0) (Sum.inr 1), Equiv.swap (Sum.inr 2) (Sum.inr 3),
        Equiv.swap (Sum.inr 0) (Sum.inr 1) * Equiv.swap (Sum.inr 2) (Sum.inr 3)} := by decide
  have hc : ∀ h : HalfEdge (Fin 0) (Fin 4),
      h ∉ ({Sum.inr 0, Sum.inr 1} : Finset (HalfEdge (Fin 0) (Fin 4))) →
        h ∈ ({Sum.inr 2, Sum.inr 3} : Finset (HalfEdge (Fin 0) (Fin 4))) := by decide
  have hz : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (HalfEdge (Fin 0) (Fin 4)))),
      σ ∉ ({1, Equiv.swap (Sum.inr 0) (Sum.inr 1), Equiv.swap (Sum.inr 2) (Sum.inr 3),
        Equiv.swap (Sum.inr 0) (Sum.inr 1) * Equiv.swap (Sum.inr 2) (Sum.inr 3)} :
          Finset (Equiv.Perm (HalfEdge (Fin 0) (Fin 4)))) →
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (A (σ (Sum.inr 0)) (σ (Sum.inr 1)) * B (σ (Sum.inr 2)) (σ (Sum.inr 3))) = 0 := by
    intro σ _ hσ
    rw [← hS, Finset.mem_filter] at hσ
    have h3 : A (σ (Sum.inr 0)) (σ (Sum.inr 1)) = 0 := by
      rcases not_and_or.1 fun h => hσ ⟨Finset.mem_univ _, h⟩ with h | h
      · have h4 := h1 _ (hc _ h)
        exact ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2)
          ((congrArg₂ _ h4.2 h4.1).trans (sub_self _))
      · have h4 := h1 _ (hc _ h)
        exact ContinuousAlternatingMap.map_coord_zero _ (1 : Fin 2)
          ((congrArg₂ _ h4.2 h4.1).trans (sub_self _))
    rw [h3, zero_mul, mul_zero]
  have hsw : ∀ y u v : Space, solidAngleForm y ![v, u] = -solidAngleForm y ![u, v] := by
    intro y u v
    simp only [SolidAngle.apply_eq_det, Matrix.det_fin_three]
    simp
    ring
  rw [h2, ← Finset.sum_subset (Finset.subset_univ _) hz,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, Equiv.Perm.sign_one, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)]
  have h3 : A (Sum.inr 1) (Sum.inr 0) = -A (Sum.inr 0) (Sum.inr 1) := hsw _ _ _
  have h4 : B (Sum.inr 3) (Sum.inr 2) = -B (Sum.inr 2) (Sum.inr 3) := hsw _ _ _
  change (2 ^ 2 : ℝ)⁻¹ * (((1 : ℤˣ) : ℤ) * (A (Sum.inr 0) (Sum.inr 1) * B (Sum.inr 2) (Sum.inr 3)) +
    (((-1 : ℤˣ) : ℤ) * (A (Sum.inr 1) (Sum.inr 0) * B (Sum.inr 2) (Sum.inr 3)) +
      (((-1 : ℤˣ) : ℤ) * (A (Sum.inr 0) (Sum.inr 1) * B (Sum.inr 3) (Sum.inr 2)) +
        ((-1 * -1 : ℤˣ) : ℤ) * (A (Sum.inr 1) (Sum.inr 0) * B (Sum.inr 3) (Sum.inr 2))))) =
    A (Sum.inr 0) (Sum.inr 1) * B (Sum.inr 2) (Sum.inr 3)
  rw [h3, h4]
  push_cast
  ring

end Published3.EdgeFormProductSanity

end
