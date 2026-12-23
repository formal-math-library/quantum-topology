import Canon.Associator.Drinfeld
import Canon.KZ.DrinfeldAssociator

/-!
# Crossings with the Knizhnik–Zamolodchikov associator

The representations of the braid groups that Drinfeld attaches to an associator `Φ` and to the
R-matrix `exp(ħ t / 2)` send the generator `σ_i` to the exchange of two neighbouring strands,
corrected by the R-matrix and conjugated by the value of `Φ` that brackets these strands together.

## Main definitions

* `Published2.KZ.crossingSeries T s i`: the value of `σ_i`, a power series in `ħ`.
-/

noncomputable section

namespace Published2.KZ

open PowerSeries

/-- The **value of a crossing** for the Knizhnik–Zamolodchikov associator `Φ`: the power series
`Φ_i⁻¹ exp(ħ T_{i,i+1} / 2) s Φ_i` in `ħ`, where `Φ_i = Φ(ħ ∑_{j<i} T_{j,i}, ħ T_{i,i+1})`.  Here
the elements `T_ab` of an algebra over the complex numbers stand for the chords between two of
`n + 1` strands, and `s` for the exchange of the strands `i` and `i + 1`.  On the tensor power
`V^{⊗(n+1)}` of a module over a Lie algebra, with an invariant symmetric tensor `t` that acts on two
factors as `T_ab = t_ab`, this is the action of the generator `σ_i` of the braid group in Drinfeld's
braided category, the factors being bracketed from the left.

See more: le-murakami-universal-vk p.23
See more: le-murakami-universal-vk p.23
See more: egno-tensor-categories p.285
Convention: strands numbered from 0; `Φ(A, B)` is `KZ.drinfeldAssociator` at `A / (2πi)`, `B / (2πi)`, and begins with `1`, so that it is invertible. -/
def crossingSeries {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (T : Fin (n + 1) → Fin (n + 1) → A)
    (s : A) (i : Fin n) : A⟦X⟧ :=
  let Φ := Associator.eval _root_.KZ.drinfeldAssociator
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∑ j ∈ Finset.Iio i.castSucc, T j i.castSucc)
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ • T i.castSucc i.succ)
  Ring.inverse Φ * (Associator.expSeries (2⁻¹ : ℂ) (T i.castSucc i.succ) * C s) * Φ

end Published2.KZ
