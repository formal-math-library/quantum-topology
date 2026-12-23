import Canon.TangleGeneral.Higher.Proofs.Birth.DualMove
import Canon.TangleGeneral.Higher.Proofs.Meets.SlopeMatrixRows
import Canon.TangleGeneral.Higher.Proofs.Meets.MeetPath

/-!
# The slopes allow the models at the ends of moves to the chosen maps

At the framing and product of the chosen map at a frame of a meet, the slopes of the meet allow the
models at scales up to the bound of the cone.  Once the rows of a move of framings to them are those
of the reference slope, they also allow multiples of these models with second derivatives along the
axis above minus the bound times the multiple, in the coordinates before the map.

## Main results

* `TangleGeneral.Higher.slopeScale_le_one`: the scales of slopes are at most one.
* `TangleGeneral.Higher.meetEnd_allowed`: **the slopes allow the models of the chosen map.**
* `TangleGeneral.Higher.IsDualEnds.isSlopeForm_meetEnd`: **and their multiples after the rows have
  moved.**
-/

open Matrix Set

noncomputable section

namespace TangleGeneral.Higher

/-- The scales of slopes are at most one. -/
theorem slopeScale_le_one {d j : ℕ} {ι : Type*} [Fintype ι] (R : ι → Matrix (Fin j) (Fin d) ℝ)
    (B : Matrix (Fin j) (Fin d) ℝ) : slopeScale R B ≤ 1 :=
  inv_le_one_of_one_le₀
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ slopeBound_nonneg))

variable {k n l : ℕ} {p : Fin (n + 2)} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} (hp : (p : ℕ) ≤ n)
  (hone : ∃ a, g a = 1) {Dir : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  (hDir : Dir ∈ meetFrames p g)

include hp hDir in
/-- **The slopes of a meet allow the models of the chosen map** with second derivatives along the
axis above minus the bound of the cone. -/
theorem meetEnd_allowed (a : ι) {ε c : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ meetConeBound)
    (hc : -meetConeBound ≤ c * axisEntry (meetMap p hone Dir) ^ 2)
    {x : Fin (k + (n + 1)) → ℝ} (hx : x ≠ 0) :
    let P := meetEndFraming Dir (meetFraming (p := p) hone Dir)
    let B := dualRows (slopeMatrix p 1) P
    let z := x - (P * B) *ᵥ x
    let G := splitProduct P B
      (meetEndProduct Dir (meetFraming (p := p) hone Dir) (meetMapFactor p hone Dir))
    z ⬝ᵥ G *ᵥ z - ε *
        (B *ᵥ x ⬝ᵥ B *ᵥ x - (B *ᵥ x) (Fin.last (p : ℕ)) * (B *ᵥ x) (Fin.last (p : ℕ))) +
        c * (slopeMatrix p 1 *ᵥ x) (Fin.last (p : ℕ)) ^ 2 ≤ 0 →
      0 < slopeMatrix p (g a) *ᵥ x ⬝ᵥ B *ᵥ x := by
  obtain ⟨a₁, ha₁⟩ := id hone
  obtain ⟨hdual, hδ, hpos⟩ := meetMap_spec hone hDir
  exact meetEndForm_allowed hp (ha₁ ▸ hdual a₁) hδ hε hε' hc (hpos a) hx

variable {κ : Type*} [Fintype κ] {R₀ : κ → Matrix (Fin ((p : ℕ) + 1)) (Fin (k + (n + 1))) ℝ}
  {a₀ : κ} {D : DualEnds k (n + 1) (p : ℕ) l}

include hp hDir in
/-- **Once the rows have moved to those of the reference slope at the chosen map**, multiples of
the models there are allowed with second derivatives along the axis above minus the bound times
the multiple. -/
theorem IsDualEnds.isSlopeForm_meetEnd (h : IsDualEnds R₀ a₀ D)
    (hR : R₀ a₀ = slopeMatrix p 1) {τ : (Fin (l + 1) → ℝ) → ℝ} {u : Fin (l + 1) → ℝ}
    (hc1 : DualEnds.rowClock τ u = 1)
    (hframing : D.endFraming u = meetEndFraming Dir (meetFraming (p := p) hone Dir))
    (hproduct : ∀ r, r (Fin.last (k + n)) = 0 → r ⬝ᵥ D.endProduct u *ᵥ r =
      r ⬝ᵥ meetEndProduct Dir (meetFraming (p := p) hone Dir) (meetMapFactor p hone Dir) *ᵥ r)
    {b : κ} {a : ι} (hb : R₀ b = slopeMatrix p (g a)) {ε m c : ℝ} (hε : 0 ≤ ε)
    (hε' : ε ≤ meetConeBound) (hm : 0 < m)
    (hc : -(meetConeBound * m) ≤ c * axisEntry (meetMap p hone Dir) ^ 2) :
    let F := D.baseFields τ R₀ a₀
    let r := F.readSlopes R₀ u a₀ (Fin.last (p : ℕ))
    IsSlopeForm (F.readSlopes R₀ u b) (F.readRows u)
      (m • birthModelForm ε (F.readRows u) (dualRow (F.readRows u) (Fin.last (p : ℕ))) +
        c • vecMulVec r r) := by
  obtain ⟨a₁, ha₁⟩ := id hone
  obtain ⟨hdual, -, -⟩ := meetMap_spec hone hDir
  refine h.isSlopeForm_of_allowed τ u hc1 hm fun y hy ↦ ?_
  rw [hframing, hR, hb]
  set P := meetEndFraming Dir (meetFraming (p := p) hone Dir)
  have hz : (y - (P * dualRows (slopeMatrix p 1) P) *ᵥ y) (Fin.last (k + n)) = 0 :=
    sub_meetEndFraming_mulVec_last hp (ha₁ ▸ hdual a₁) y
  have hPz : (P * dualRows (slopeMatrix p 1) P) *ᵥ
      (y - (P * dualRows (slopeMatrix p 1) P) *ᵥ y) = 0 := by
    have hu : IsUnit (slopeMatrix p 1 * P).det :=
      isUnit_det_mul_framing (pairing_meetEndFraming _ _ hp (ha₁ ▸ hdual a₁))
    have hBP : dualRows (slopeMatrix p 1) P * P = 1 := by
      rw [dualRows, Matrix.mul_assoc, nonsing_inv_mul _ hu]
    rw [← mulVec_mulVec, mulVec_sub, mulVec_mulVec _ _ (P * _), ← Matrix.mul_assoc, hBP,
      Matrix.one_mul, sub_self, mulVec_zero]
  have e : ∀ G : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ,
      let z := y - (P * dualRows (slopeMatrix p 1) P) *ᵥ y
      z ⬝ᵥ splitProduct P (dualRows (slopeMatrix p 1) P) G *ᵥ z = z ⬝ᵥ G *ᵥ z := fun G ↦ by
    intro z
    simp only [z]
    rw [dotProduct_splitProduct, hPz, zero_dotProduct, zero_add, sub_zero]
  intro B z G hle
  refine meetEnd_allowed hp hone hDir a hε hε' (c := c / m) ?_ hy (le_of_eq_of_le ?_ hle)
  · rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith
  · simp only [z, G, B]
    rw [e, e (D.endProduct u), hproduct _ hz]

end TangleGeneral.Higher
