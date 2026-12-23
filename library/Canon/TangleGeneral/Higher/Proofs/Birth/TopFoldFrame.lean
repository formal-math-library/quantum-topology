import Canon.TangleGeneral.Higher.Proofs.Birth.FoldFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.TopInflectionFrame

/-!
# The fields at the inflection at the top axis

At the inflection of a family at the top axis, where the data of the mark are of the class of the
pairs of matrices with the unit one, the restrictions to the plane are those of a top birth: the
fields are aligned and for each matrix the rows with times after the weights, with the row without
time at a large factor, allow the form and rise along the axis.

## Main results

* `TangleGeneral.Higher.exists_topRestriction_foldBirthPoint`: **the restrictions.**
* `TangleGeneral.Higher.isTopAllowed_foldBirthPoint`: **the fields and the slopes.**
-/

open Set Matrix HigherBord CobordismGeneral

noncomputable section

namespace TangleGeneral.Higher

variable {k j l : ℕ} {K : Fin (k + (j + 1 + 1)) → ℕ} {p : Fin (j + 1 + 1)} {ι : Type*}
  {g : ι → Matrix (Fin (k + (j + 1))) (Fin (k + (j + 1))) ℝ}
  {σ : PBordSimplex 0 (j + 1 + 1) (k + (j + 1 + 1)) K l}
  (hc : HasMemberCharts σ p) (hex : ∀ s, ∃ X, IsFoldInflection σ s X) (hp : (p : ℕ) = j + 1)
  {a₀ : ι} (hg : g a₀ = 1) {ax : Fin (k + (j + 1))} (hax : (ax : ℕ) + 1 = k + (j + 1))
  {μ : ExtSimplex l → Mark k (j + 1)} {s : ExtSimplex l}
  (hclass : (((s, foldInflection σ s), 0), μ s) ∈ markValueSet p (IsPairClass g p) σ)
include hc hex hp hg hax hclass

/-- **The restrictions at the inflection are those of a top birth**, with the pairings of the rows
with times positive where the row without time vanishes. -/
theorem exists_topRestriction_foldBirthPoint :
    ∃ (E : Matrix (Fin (k + (j + 1))) (Fin (j + 1 + 1)) ℝ)
      (B : Matrix (Fin (j + 1 + 1)) (Fin (j + 1 + 1)) ℝ) (v : Fin (j + 1 + 1) → ℝ),
      (foldBirthPoint p σ μ s).IsTopRestriction ax E B v ∧
        ∀ a, (∀ x, x ≠ 0 → x ⬝ᵥ (Eᵀ * (foldBirthPoint p σ μ s).form * E) *ᵥ x ≤ 0 →
            (B *ᵥ x) 0 = 0 → 0 < ∑ b : Fin (j + 1), ((timedSelection le_rfl * g a *
              diagonal (fun r ↦ Real.exp ((μ s).2.2 r.castSucc / 2)) * E) *ᵥ x) b *
                (B *ᵥ x) b.succ) ∧
          0 < ((timedSelection le_rfl * g a *
            diagonal (fun r ↦ Real.exp ((μ s).2.2 r.castSucc / 2)) * E) *ᵥ v) (Fin.last j) := by
  obtain ⟨E, B, v, h⟩ := exists_foldRestriction (g := g) (Nat.le_add_left 1 j) hc hex a₀ hp hax
    hclass
  set D := foldBirthPoint p σ μ s
  set W : Fin (k + (j + 1)) → ℝ := fun r ↦ Real.exp ((μ s).2.2 r.castSucc / 2)
  set S : ι → Matrix (Fin (j + 1)) (Fin (k + (j + 1))) ℝ := fun a ↦
    timedSelection le_rfl * g a * diagonal W
  have hS : ∀ a x (b : Fin (j + 1)), ((timedSlope (Nat.le_add_left 1 j) (j + 1) D (g a) * E) *ᵥ x)
      b.succ = ((S a * E) *ᵥ x) b := fun a x b ↦ by
    simp only [S, ← mulVec_mulVec]
    rw [timedSelection_mulVec, mulVec_mulVec (E *ᵥ x) (g a)]
    show ((g a * diagonal W) *ᵥ (E *ᵥ x))
      (Fin.natAdd k ⟨j + 1 + (b.succ : ℕ) - (j + 1 + 1), _⟩) = _
    exact congrArg _ (Fin.ext (by simp; omega))
  have hpair : ∀ a x, x ≠ 0 → x ⬝ᵥ (Eᵀ * D.form * E) *ᵥ x ≤ 0 → (B *ᵥ x) 0 = 0 →
      0 < ∑ b : Fin (j + 1), ((S a * E) *ᵥ x) b * (B *ᵥ x) b.succ := fun a x hx hle h₀ ↦ by
    refine (h.pairing a x hx hle fun b hb ↦ ?_).trans_eq ?_
    · obtain rfl : b = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      exact h₀
    · rw [dotProduct, Fin.sum_univ_succ, h₀, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [hS]
  have hrise : ∀ a, 0 < ((S a * E) *ᵥ v) (Fin.last j) := fun a ↦
    (h.rise a).trans_eq (hS a v (Fin.last j))
  have hB := rowProjection_eq_one h.isUnit_rows
  have hv0 : v ≠ 0 := fun e ↦ by simpa [e] using h.axis_dual
  refine ⟨E, B, v, ⟨⟨h.plane_mul, h.exists_eq, h.transpose_plane, ?_, h.orthonormal⟩,
    h.isUnit_rows, h.aligned, h.axis_dual, fun a ↦ ?_, h.speed⟩,
    fun a ↦ ⟨hpair a, hrise a⟩⟩
  · -- the rows with times are onto the plane
    have hBu : IsUnit B := (isUnit_iff_isUnit_det _).2
      (isUnit_of_mul_isUnit_left (det_mul B Bᵀ ▸ h.isUnit_rows))
    let T : (Fin (j + 1) → ℝ) →ₗ[ℝ] (Fin (j + 1) → ℝ) :=
      (timedSelection le_rfl * E).mulVecLin ∘ₗ B⁻¹.mulVecLin ∘ₗ
        { toFun := fun y ↦ Fin.cons 0 y
          map_add' := fun y y' ↦ by ext b; induction b using Fin.cases <;> simp
          map_smul' := fun c y ↦ by ext b; induction b using Fin.cases <;> simp }
    have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun y hy ↦ by
      by_contra hy0
      set x := B⁻¹ *ᵥ (Fin.cons 0 y : Fin (j + 1 + 1) → ℝ)
      have hBx : B *ᵥ x = Fin.cons 0 y := by
        rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hBu), one_mulVec]
      have hx : x ≠ 0 := fun e ↦ hy0 (funext fun b ↦ by
        simpa [e] using (congrFun hBx b.succ).symm)
      have hle : x ⬝ᵥ (Eᵀ * D.form * E) *ᵥ x ≤ 0 :=
        h.aligned.nonpos h.axis_span hv0 (by rw [hB, one_mulVec])
      have hsel : (timedSelection (k := k) le_rfl * E) *ᵥ x = 0 := hy
      refine (hpair a₀ x hx hle (by rw [hBx]; rfl)).ne' (Finset.sum_eq_zero fun b _ ↦ ?_)
      have hb := congrFun hsel b
      rw [← mulVec_mulVec, timedSelection_mulVec, Pi.zero_apply] at hb
      simp only [S, hg, Matrix.mul_one, ← mulVec_mulVec, timedSelection_mulVec, mulVec_diagonal,
        hb, mul_zero, zero_mul]
    intro c
    obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hT c
    exact ⟨_, hy⟩
  · have := h.label a
    rwa [hB, one_mulVec] at this

/-- **The fields are aligned and the slopes allow the form at large factors.** -/
theorem isTopAllowed_foldBirthPoint :
    (foldBirthPoint p σ μ s).IsTopAllowed ax ∧ ∀ a,
      (∃ c₀ : ℝ, ∀ c, c₀ ≤ c → IsSlopeForm
        ((foldBirthPoint p σ μ s).topSlope ax (timedSelection le_rfl * g a *
          diagonal fun r ↦ Real.exp ((μ s).2.2 r.castSucc / 2)) c)
        ((foldBirthPoint p σ μ s).topRows ax)
        ((foldBirthPoint p σ μ s).formRead ax le_rfl)) ∧
      ∀ c, 0 < ((foldBirthPoint p σ μ s).topSlope ax (timedSelection le_rfl * g a *
          diagonal fun r ↦ Real.exp ((μ s).2.2 r.castSucc / 2)) c *ᵥ
        (foldBirthPoint p σ μ s).axisRead ax le_rfl) (Fin.last (j + 1)) :=
  let ⟨_, _, _, h, hS⟩ := exists_topRestriction_foldBirthPoint hc hex hp hg hax hclass
  ⟨h.isTopAllowed, fun a ↦ h.exists_topSlope (hS a).1 (hS a).2⟩

end TangleGeneral.Higher
