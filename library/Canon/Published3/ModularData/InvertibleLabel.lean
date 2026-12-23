import Canon.CategoryTheory.Monoidal.Fusion.ModularData.Abstract

/-!
# Invertible labels and charges

A label `g` of a fusion ring is invertible if its product with its dual is the unit label. For two
labels `g` and `i` of modular data the ratio `S̃_{gi} / (d_g d_i)` of the entry of the `S`-matrix to
the product of the quantum dimensions is the charge of `i` with respect to `g`.

## Main definitions

* `Published3.ModularData.IsInvertibleLabel`: a label of a fusion ring is invertible.
* `Published3.ModularData.monodromyCharge`: the ratio `S̃_{gi} / (d_g d_i)`.
-/

namespace Published3.ModularData

variable {L : Type*}

/-- A label `g` of a fusion ring is **invertible** if its product with its dual label `ĝ` is the
unit label: among the labels `k`, with their multiplicities `N g ĝ k`, the unit occurs once and no
other label occurs.

See more: gelaki-nikshych-nilpotent-fusion-categories p.5
Convention: the multiplicities are natural numbers; they may be written in any ring, since `ModularFusionRule` has them in `ℚ`. -/
def IsInvertibleLabel [Finite L] (Λ : LabelSet L) {R : Type*} [Zero R] [One R]
    (N : L → L → L → R) (g : L) : Prop :=
  N g (Λ.dual g) Λ.unit = 1 ∧ ∀ k, k ≠ Λ.unit → N g (Λ.dual g) k = 0

variable [Fintype L] [DecidableEq L] {Λ : LabelSet L}

/-- The **charge** of the label `i` with respect to the label `g`: the ratio `S̃_{gi} / (d_g d_i)`
of the entry of the unnormalised `S`-matrix to the product of the quantum dimensions. For an
invertible label `g` it is the exponential `exp (2 π i Q)` of the monodromy charge `Q`.

See more: gelaki-nikshych-nilpotent-fusion-categories p.17 -/
noncomputable def monodromyCharge (F : ModularFusionRule Λ) (g i : L) : ℂ :=
  F.sTilde g i / (F.quantumDim g * F.quantumDim i)

end Published3.ModularData
