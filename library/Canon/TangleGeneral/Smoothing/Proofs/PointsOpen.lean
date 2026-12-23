import Canon.TangleGeneral.Generation.Proofs.Classes.Filtration

/-!
# Framed heights form an open condition

The height of a marked curve is framed at a point when its first derivative does not vanish, or the
second derivative is positive, or it is negative and the mark does not vanish on the velocity, or
the third derivative and the value of the mark on the velocity have a positive product.  This is
an open condition on the four numbers, which at a horizontal point does not depend on the
parameter.

## Main results

* `TangleGeneral.Generation.isOpen_framedHeightData`: the condition on numbers is open.
* `TangleGeneral.Generation.heightData_mem_iff`: it is the condition of `framedPoint`.
-/

open Set Filter HigherBord HigherTangle
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

/-- The first three derivatives of a height and the value of the mark on the velocity for which
the height is framed. -/
def framedHeightData : Set (ℝ × ℝ × ℝ × ℝ) :=
  {d | d.1 ≠ 0 ∨ 0 < d.2.1 ∨ d.2.1 < 0 ∧ d.2.2.2 ≠ 0 ∨ 0 < d.2.2.1 * d.2.2.2}

/-- The framed data form an open set. -/
theorem isOpen_framedHeightData : IsOpen framedHeightData := by
  simp only [framedHeightData, ofPred_or, ofPred_and]
  exact (isOpen_ne_fun continuous_fst continuous_const).union
    ((isOpen_lt continuous_const (by fun_prop)).union
      (((isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_ne_fun (by fun_prop) continuous_const)).union
          (isOpen_lt continuous_const (by fun_prop))))

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ}

/-- The first three derivatives of the height along a curve and the value of a covector on its
velocity. -/
def heightData (c : ℝ → Fin (k + 1) → ℝ) (w : Fin (k + 1) → ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (heightDeriv c 1, heightDeriv c 2, heightDeriv c 3, w ⬝ᵥ deriv c 0)

/-- A point is horizontal exactly if the height of a parameter is critical there. -/
theorem isHorizontal_iff_heightDeriv_one (σ : PBordSimplex 0 1 (k + 1) kk l)
    {x : Total 0 (k + 1) l} (hx : x ∈ σ.M) {c : ℝ → Fin (k + 1) → ℝ} (hc : IsCurveAt σ.M x c) :
    IsHorizontal σ.M x ↔ heightDeriv c 1 = 0 := by
  rw [heightDeriv, iteratedDeriv_one]
  refine ⟨fun h ↦ h.deriv_height hc, fun h u hu ↦ ?_⟩
  have hne : (⟨_, hc.mem_verticalSpace⟩ : verticalSpace σ.M x) ≠ 0 := fun h0 ↦
    hc.deriv_ne_zero (congrArg Prod.snd (congrArg Subtype.val h0))
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 (σ.finrank_verticalSpace hx) ⟨u, hu⟩
  have hu' : u.2 = a • deriv c 0 := (congrArg (fun v ↦ (Subtype.val v).2) ha).symm
  have hd := (hasDerivAt_pi.1 (hc.contDiffAt.differentiableAt (by simp)).hasDerivAt) (Fin.last k)
  rw [hu', Pi.smul_apply, ← hd.deriv, h, smul_zero]

/-- **The condition of framed heights on the data of a parameter.** -/
theorem heightData_mem_iff (σ : PBordSimplex 0 1 (k + 1) kk l) {x : Total 0 (k + 1) l}
    (hx : x ∈ σ.M) {c : ℝ → Fin (k + 1) → ℝ} (hc : IsCurveAt σ.M x c) (w : Fin (k + 1) → ℝ) :
    heightData c w ∈ framedHeightData ↔ (IsHorizontal σ.M x → framedPoint σ.M x w) := by
  refine ⟨fun h hh ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h | ⟨h, hw⟩ | h
    · exact absurd ((isHorizontal_iff_heightDeriv_one σ hx hc).1 hh) h
    · exact Or.inl ⟨hh, c, hc, h⟩
    · exact Or.inr (Or.inl ⟨hh, c, hc, h, hw⟩)
    · obtain h₂ | h₂ | h₂ := lt_trichotomy (heightDeriv c 2) 0
      · exact Or.inr (Or.inl ⟨hh, c, hc, h₂, fun h0 ↦ by simp [heightData, h0] at h⟩)
      · exact Or.inr (Or.inr ⟨hh, c, hc, h₂, h⟩)
      · exact Or.inl ⟨hh, c, hc, h₂⟩
  · by_cases hh : IsHorizontal σ.M x
    · rcases h hh with h | h | h
      · exact Or.inr (Or.inl (h.pos σ hx hc))
      · exact Or.inr (Or.inr (Or.inl (h.neg σ hx hc)))
      · exact Or.inr (Or.inr (Or.inr (h.pos σ hx hc).2))
    · exact Or.inl fun h0 ↦ hh ((isHorizontal_iff_heightDeriv_one σ hx hc).2 h0)

end TangleGeneral.Generation
