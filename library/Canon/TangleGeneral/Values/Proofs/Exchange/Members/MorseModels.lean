import Canon.TangleGeneral.Values.Proofs.Exchange.Members.Theory
import Canon.TangleGeneral.Values.Proofs.Exchange.Planes.RegularModels

/-!
# Regular and Morse members among the marked tangles

Models none of whose critical values lie in the span of the last intervals are members without
critical points of the height, so they lie in every step of the filtration.  Models whose critical
points there are minima or saddles of the plane, the covector `(2, -1)` not vanishing on the
negative direction of a saddle, lie with the mark of the exchange in the step two above the
number of negative squares.

## Main definitions

* `TangleGeneral.Values.ModelTheory.AllowsMorse`: the allowance.
* `TangleGeneral.Values.HasExchangeForm q z p`: the form at a critical point.

## Main results

* `TangleGeneral.Values.ModelTheory.allowsMorse_ofTang`.
-/

open CategoryTheory Opposite Set CobordismGeneral
open TangleGeneral.Local (Sub Diagram)
open TangleGeneral.Higher
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

/-- The second derivative along the plane at a point is positive, or a saddle on whose negative
direction the covector `(2, -1)` does not vanish. -/
def HasExchangeForm {E : Type} (q : (Fin 2 → ℝ) × E → ℝ) (z : Fin 2 → ℝ) (pt : E) : Prop :=
  let G := fderiv ℝ (fderiv ℝ fun w ↦ q (w, pt)) z
  (∀ v, v ≠ 0 → 0 < G v v) ∨
    G (Pi.single 0 1) (Pi.single 0 1) * G (Pi.single 1 1) (Pi.single 1 1) <
        G (Pi.single 0 1) (Pi.single 1 1) ^ 2 ∧
      (0 < G ![1, 2] ![1, 2] ∨ G ![1, 2] ![2, -1] ≠ 0)

namespace ModelTheory

variable {Z : Diagram 3}

/-- Models with minima and saddles of the exchange only at those values are allowed. -/
def AllowsMorse (τ : ModelTheory Z) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Fin 3 → SimplexCategory}
    {G : SolidGrid E K} {q : (Fin 2 → ℝ) × E → ℝ}, IsSolidModel G q →
    (∀ pt, ∀ z ∈ G.box pt, (∀ r, fderiv ℝ q (z, pt) (Pi.single r 1, 0) = 0) →
      q (z, pt) ∈ G.span 2 pt → HasExchangeForm q z pt) → τ.Allowed G q

/-- Allowing those allows the regular models. -/
theorem AllowsMorse.allowsRegular {τ : ModelTheory Z} (h : τ.AllowsMorse) : τ.AllowsRegular :=
  fun hm hr ↦ h hm fun pt z hz hd hs ↦
    let ⟨r, hr'⟩ := hr pt z hz hs
    absurd (hd r) hr'

end ModelTheory

variable {j p : ℕ} (ε : Fin p → ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Fin 3 → SimplexCategory} {G : SolidGrid E K} {q : (Fin 2 → ℝ) × E → ℝ}

/-- At a critical point of a height the squares vanish and the function is critical on the plane,
with the value of the height. -/
theorem exists_plane_critical (h : IsSolidModel G q) (hε : ∀ a, |ε a| = 1) {pt : E}
    {x : Fin (p + 2) → ℝ} (hd : fderiv ℝ (squaresHeight ε fun z ↦ q (z, pt)) x = 0) :
    squaresHeight ε (fun z ↦ q (z, pt)) x = q (planeProj p x, pt) ∧
      ∀ r, fderiv ℝ q (planeProj p x, pt) (Pi.single r 1, 0) = 0 := by
  have hg : ContDiff ℝ ∞ fun z ↦ q (z, pt) := h.smooth.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨hx, hdg⟩ := eq_zero_of_fderiv_squaresHeight hg (fun a e ↦ by simpa [e] using hε a) hd
  have e : HasFDerivAt (fun w ↦ q (w, pt)) _ (planeProj p x) :=
    (h.smooth.differentiable (by simp) (planeProj p x, pt)).hasFDerivAt.comp (planeProj p x)
      (hasFDerivAt_prodMk_left (planeProj p x) pt)
  exact ⟨by simp [squaresHeight, hx], fun r ↦
    (DFunLike.congr_fun e.fderiv (Pi.single r 1)).symm.trans
      (DFunLike.congr_fun hdg (Pi.single r 1))⟩

/-- **Members with minima and saddles of the exchange** lie in the step two above the negative
squares. -/
theorem markedMember_mem_of_morse (h : IsSolidModel G q) (hε : ∀ a, |ε a| = 1)
    (hm : ∀ pt, ∀ z ∈ G.box pt, (∀ r, fderiv ℝ q (z, pt) (Pi.single r 1, 0) = 0) →
      q (z, pt) ∈ G.span 2 pt → HasExchangeForm q z pt)
    (L : SimplexCategoryᵒᵖ) (v : (SSet.codisc E).obj L) :
    (memberStep j p (negativeCount ε + 2)).Mem
      ((markedMember ε (exchangeMark j ε) h hε).app L v) :=
  markedMember_mem ε _ h hε rfl (fun pt x hz hs hd J hH hl _ _ ↦ by
    have hg : ContDiff ℝ ∞ fun z ↦ q (z, pt) := h.smooth.comp (contDiff_id.prodMk contDiff_const)
    obtain ⟨hval, hcrit⟩ := exists_plane_critical ε h hε hd
    have hlabel : J.label = exchangeRow ε :=
      funext fun a ↦ funext fun b ↦ by simp [hl, exchangeMark]
    have hH' : ∀ a b, J.hessian a b =
        fderiv ℝ (fderiv ℝ fun w ↦ q (w, pt)) (planeProj p x) (planeProj p a) (planeProj p b) +
          2 * ∑ i, ε i * (a (Fin.castAdd 2 i) * b (Fin.castAdd 2 i)) :=
      fun a b ↦ (hH a b).trans (fderiv_fderiv_squaresHeight hg x a b)
    refine (CriticalData.isInFiltration_succ J).2 (Or.inl ?_)
    rcases hm pt _ hz hcrit (hval ▸ hs) with hpos | ⟨hdet, hv⟩
    · exact ⟨_, Nat.le_succ _, isMorse_squaresMinimum hε hpos hH' hlabel⟩
    · exact ⟨_, le_rfl, isMorse_squaresHeight hε (fun a b ↦
        (hg.contDiffAt.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]
                                             exact WithTop.coe_le_coe.2 le_top)) a b)
        hdet hv hH' hlabel⟩) L v

namespace ModelTheory

variable (w : Mark (j + 1) (p + 1)) (S : Sub (memberTangles j p))
  {C : Diagram (j + 1 + (p + 2))} (y : S.toDiagram ⟶ C) (hε : ∀ a, |ε a| = 1)
  (hS : memberStep j p 0 ≤ S)

/-- **With the mark of the exchange they allow its minima and saddles** on the classes which
contain the step two above the negative squares. -/
theorem allowsMorse_ofTang (hS' : memberStep j p (negativeCount ε + 2) ≤ S) :
    (ofTang ε (exchangeMark j ε) S y rfl hε hS).AllowsMorse :=
  fun h hm ↦ ⟨h, fun L v ↦ hS' _ (markedMember_mem_of_morse ε h hε hm L v)⟩

end ModelTheory

end TangleGeneral.Values
