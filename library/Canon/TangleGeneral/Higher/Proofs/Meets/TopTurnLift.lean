import Canon.TangleGeneral.Higher.Proofs.Meets.TopSignReading
import Canon.TangleGeneral.Higher.Proofs.Morse.TopSignModels

/-!
# Signs of values and of covectors on the starts of frames

A natural family of values with signs over parameters has a sign, which is constant along them.
Covectors with a sign on a turn have it on the starts of the frames along the turn.

## Main definitions

* `TangleGeneral.Higher.signPart`: the sign of signed values.

## Main results

* `TangleGeneral.Higher.signPart_app`: it is that of each value.
* `TangleGeneral.Higher.chirality_mul_det_startDir_pos`: **the sign on the starts of frames.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open HigherCat (extSimplexTop)
open TangleGeneral.Generation (chirality)
open TangleGeneral.Continuous
open CartesianMonoidalCategory (snd)
open scoped Matrix

noncomputable section

namespace TangleGeneral.Higher

variable {T : SSet.{0}}

/-- A nonzero value has its sign. -/
theorem chirality_signOf_mul_pos {x : ℝ} (hx : x ≠ 0) :
    0 < chirality (signOf ⟨x, hx⟩) * x := by
  rcases hx.lt_or_gt with h | h
  · rw [show signOf ⟨x, hx⟩ = false from decide_eq_false h.not_gt]
    simpa [chirality] using h
  · rw [show signOf ⟨x, hx⟩ = true from decide_eq_true h]
    simpa [chirality] using h

variable {Y : Type} [TopologicalSpace Y]
  (ρ : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Y × Bool))

/-- The sign of signed values, which is constant. -/
def signPart : T ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Bool :=
  have := isIso_constSigns
  ρ ≫ pairSignIso.inv ≫ snd _ _ ≫ inv constSigns

/-- Its value. -/
theorem signPart_app {L : SimplexCategoryᵒᵖ} (x : T.obj L) (s : ExtSimplex L.unop.len) :
    (show Bool from (signPart ρ).app L x) =
      ((show C(ExtSimplex L.unop.len, Y × Bool) from ρ.app L x) s).2 := by
  have := isIso_constSigns
  have h := ConcreteCategory.congr_hom (congrArg (fun φ ↦ NatTrans.app φ L)
    (show signPart ρ ≫ constSigns = ρ ≫ pairSignIso.inv ≫ snd _ _ by simp [signPart])) x
  exact congrArg (fun v : C(ExtSimplex L.unop.len, Bool) ↦ v s) h

/-- Covectors with a sign on a turn have it on the starts of its frames. -/
theorem chirality_mul_det_startDir_pos {k n : ℕ} (w : Mark k n) (f : CapFrames k n) {c : ℝ}
    (h : 0 < c * covectorDet (w, CapFrames.plane f)) :
    0 < c * (Matrix.of fun a i ↦
      w.1 a ⬝ᵥ horizontalIncl k n (startDir f (Pi.single i 1))).det := by
  rw [CapFrames.covectorDet_plane_mul_pos_iff, ← horizontalIncl_comp_startDir f] at h
  exact h

end TangleGeneral.Higher

end
