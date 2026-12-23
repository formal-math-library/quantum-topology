import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningDiagrams
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Collar

/-!
# Rows of vertical strands and the half turn of the cube

Near the faces of the cubes of a frame a graph shows rows of vertical strands. The half turn about
the depth axis exchanges the bottom and the top face and turns such a row into one read from
right to left with its directions reversed.

## Main definitions

* `Canon.Skein.rowPicture`: a row of vertical strands.
* `Canon.Skein.halfTurnCube`: the half turn about the depth axis.
* `Canon.Skein.topSlab`: the thin slab next to the top face, the half turn of `bottomSlab`.
-/

noncomputable section

open Set

namespace Canon.Skein

open RibbonExamples (Space)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Vertical strands with the ends of a line at given places, all of one width. -/
def rowPicture (s : List (TangleEnd κ)) {ν : ℝ} (hν : 0 < ν) (x : Fin s.length → ℝ) :
    SpacePicture κ Coupon :=
  stepPicture (fun i => StepStrand.vertical (s.get i) hν (x i) (lo := -2) (hi := 2) (by norm_num))
    fun c : Empty => c.elim

/-- The half turn about the depth axis. -/
def halfTurnCube (z : Space) : Space := !₂[-z 0, -z 1, z 2]

/-- The part of the closed cube at most `ε` below its top face. -/
def topSlab (ε : ℝ) : Set Space := {z | (∀ j, |z j| ≤ 1) ∧ 1 - ε ≤ z 1}

/-- The half turn is its own inverse. -/
lemma halfTurnCube_halfTurnCube (z : Space) : halfTurnCube (halfTurnCube z) = z := by
  ext i
  fin_cases i <;> simp [halfTurnCube]

/-- The half turn takes the thin slab at the top face onto that at the bottom face. -/
lemma halfTurnCube_preimage_bottomSlab (ε : ℝ) :
    halfTurnCube ⁻¹' bottomSlab ε = topSlab ε := by
  ext z
  simp only [bottomSlab, topSlab, halfTurnCube, mem_preimage, mem_ofPred_eq,
    Fin.forall_fin_succ, Fin.forall_fin_zero]
  simp
  intros
  constructor <;> intro <;> linarith

end Canon.Skein
