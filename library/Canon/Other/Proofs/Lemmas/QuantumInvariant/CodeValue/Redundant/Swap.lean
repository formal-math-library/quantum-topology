import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.CurveValue

/-!
# Exchanging the two families of curves

The upper and lower family may be exchanged when the surface is reversed and the value of codes
is read with the families exchanged.

## Main results

* `CodeValue.IsCurveValue.swap`, `CodeValue.isCurveValue_swap_iff`
-/

noncomputable section

open Set Module Function
open scoped Manifold ContDiff

namespace Canon

open Kuperberg

/-- Exchanging two vectors of the plane is reversing the orientation. -/
theorem isPositiveFrame_swap_neg
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    (v w : EuclideanSpace ℝ (Fin 2)) :
    IsPositiveFrame (-o) (![w, v] ∘ Fin.cast finrank_euclideanSpace_fin) ↔
      IsPositiveFrame o (![v, w] ∘ Fin.cast finrank_euclideanSpace_fin) := by
  induction o using Module.Ray.ind with | h f hf =>
  have c : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin (𝕜 := ℝ)
  rw [isPositiveFrame_neg_rayOfNeZero, isPositiveFrame_rayOfNeZero,
    show ![w, v] ∘ Fin.cast c =
      (![v, w] ∘ Fin.cast c) ∘ Equiv.swap (Fin.cast c.symm 0) (Fin.cast c.symm 1) from
      funext fun i => by
        obtain ⟨j, rfl⟩ : ∃ j, Fin.cast c.symm j = i := ⟨Fin.cast c i, by simp⟩
        fin_cases j <;> simp,
    f.map_swap _ (by simp [Fin.ext_iff])]
  exact neg_lt_zero

namespace CodeValue

universe u

variable {k : Type u} [Field k] {E : CodeValue k}
  {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : ManifoldOrientation (𝓡 2) F} {m m' n : ℕ}
  {a : Fin m → SimpleClosedCurve (𝓡 2) F} {b : Fin m' → SimpleClosedCurve (𝓡 2) F}

/-- A crossing code with the two families exchanged is one for the opposite orientation. -/
theorem _root_.Canon.Kuperberg.IsCrossingCode.swap {upper : Fin m' → List (Fin n)}
    {lower : Fin m → List (Fin n)}
    {s : Fin n → Bool} {tA tB : Fin n → ℝ} (h : IsCrossingCode o a b upper lower s tA tB) :
    IsCrossingCode (-o) b a lower upper s tB tA where
  mem_Ico p := (h.mem_Ico p).symm
  existsUnique_upper := h.existsUnique_lower
  existsUnique_lower := h.existsUnique_upper
  pairwise_upper := h.pairwise_lower
  pairwise_lower := h.pairwise_upper
  eq_point i j p hi hj := (h.eq_point j i p hj hi).symm
  existsUnique_crossing i j x hx y hy hxy := by
    obtain ⟨p, ⟨h₁, h₂, h₃, h₄⟩, hu⟩ := h.existsUnique_crossing j i y hy x hx hxy.symm
    exact ⟨p, ⟨h₂, h₁, h₄, h₃⟩, fun q hq => hu q ⟨hq.2.1, hq.1, hq.2.2.2, hq.2.2.1⟩⟩
  isPositive_iff i j p hi hj := by
    rw [h.isPositive_iff j i p hj hi, ManifoldOrientation.neg_orient,
      h.eq_point j i p hj hi]
    exact (isPositiveFrame_swap_neg _ _).symm

/-- The exchanged families have the same value, read with the families exchanged and with the
opposite orientation. -/
theorem IsCurveValue.swap {z : k} (h : IsCurveValue E o a b z) :
    IsCurveValue E.swap (-o) b a z := by
  obtain ⟨n, upper, lower, s, tA, tB, hc, rfl⟩ := h
  exact ⟨n, lower, upper, s, tB, tA, hc.swap, rfl⟩

/-- The exchanged families have the same values, read with the families exchanged and with the
opposite orientation. -/
theorem isCurveValue_swap_iff {z : k} :
    IsCurveValue E.swap (-o) b a z ↔ IsCurveValue E o a b z := by
  refine ⟨fun h => ?_, IsCurveValue.swap⟩
  obtain ⟨n, lower, upper, s, tB, tA, hc, rfl⟩ := h
  have hc' := hc.swap
  rw [neg_neg] at hc'
  exact ⟨n, upper, lower, s, tA, tB, hc', rfl⟩

end CodeValue

end Canon

end
