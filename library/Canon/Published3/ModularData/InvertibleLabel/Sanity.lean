import Canon.Published3.ModularData.InvertibleLabel
import Canon.Lemmas.Links3.ModularData.CyclicThree
import Canon.Lemmas.Links3.ModularData.Fibonacci
import Canon.Models.ToricCodeDatum
import Canon.RingTheory.ZPlusRing.Basic

/-!
# Tests of the invertible labels and the charges

Invertible labels of fusion rings, of group rings and of two small tables; charges in the toric
code, in the Fibonacci category and in modular data with the fusion rules of the cyclic group of
order `3`.
-/

namespace Published3.ModularData.InvertibleLabelSanity

/-! ### Invertible labels -/

/-- In a fusion ring a label is invertible if and only if the product of its basis element with
the dual basis element is `1`. -/
theorem isInvertibleLabel_fusionRing {ι A : Type*} [Finite ι] [Ring A] (R : FusionRing ι A)
    (Λ : LabelSet ι) (hunit : R.basis Λ.unit = 1) (hdual : Λ.dual = R.dual) (g : ι) :
    IsInvertibleLabel Λ (fun i j k => R.basis.repr (R.basis i * R.basis j) k) g ↔
      R.basis g * R.basis (R.dual g) = 1 := by
  rw [IsInvertibleLabel, hdual, ← hunit]
  constructor
  · intro h
    refine R.basis.ext_elem fun k => ?_
    rw [R.basis.repr_self]
    by_cases hk : k = Λ.unit
    · rw [hk, h.1, Finsupp.single_eq_same]
    · rw [h.2 k hk, Finsupp.single_eq_of_ne hk]
  · intro h
    rw [h, R.basis.repr_self]
    exact ⟨Finsupp.single_eq_same, fun k hk => Finsupp.single_eq_of_ne hk⟩

/-- In the group ring of a finite abelian group all basis elements are invertible. -/
theorem isInvertibleLabel_group {G : Type*} [Finite G] [DecidableEq G] [CommGroup G] (g : G) :
    IsInvertibleLabel (⟨1, (·⁻¹), inv_inv, inv_one⟩ : LabelSet G)
      (fun a b c => if a * b = c then (1 : ℕ) else 0) g :=
  ⟨if_pos (mul_inv_cancel g), fun _ hk => if_neg fun h => hk (h.symm.trans (mul_inv_cancel g))⟩

/-- The labels of the cyclic group of order `3`, where the dual of `1` is `2`, are invertible. -/
theorem isInvertibleLabel_cyclic (g : ZMod 3) :
    IsInvertibleLabel (⟨0, Neg.neg, neg_neg, neg_zero⟩ : LabelSet (ZMod 3))
      (fun a b c => if a + b = c then (1 : ℕ) else 0) g := by
  unfold IsInvertibleLabel
  revert g
  decide

/-- The Fibonacci label `τ` is not invertible. -/
theorem isInvertibleLabel_fibonacci (g : Fin 2) :
    IsInvertibleLabel Fibonacci.labels FusionRules.fibonacci g ↔ g = 0 := by
  unfold IsInvertibleLabel
  revert g
  decide

/-- The invertible labels of `SU(2)` at level `3` are those of the spins `0` and `3/2`. -/
theorem isInvertibleLabel_a13 (g : Fin 4) :
    IsInvertibleLabel (⟨0, id, fun _ => rfl, rfl⟩ : LabelSet (Fin 4)) FusionRules.a13 g ↔
      g = 0 ∨ g = 3 := by
  unfold IsInvertibleLabel
  revert g
  decide

/-! ### Charges -/

variable {L : Type*} [Fintype L] [DecidableEq L] {Λ : LabelSet L}

/-- The charge is symmetric in the two labels. -/
theorem monodromyCharge_comm (F : ModularFusionRule Λ) (g i : L) :
    monodromyCharge F g i = monodromyCharge F i g := by
  rw [monodromyCharge, monodromyCharge, F.isSymm.apply, mul_comm]

/-- The charge of any label with respect to the unit label is `1`. -/
theorem monodromyCharge_unit (F : ModularFusionRule Λ) (i : L) :
    monodromyCharge F Λ.unit i = 1 := by
  rw [monodromyCharge, ModularFusionRule.quantumDim, ModularFusionRule.quantumDim,
    F.sTilde_unit_unit, one_mul, F.isSymm.apply, div_self (F.sTilde_ne_zero i)]

/-- In the toric code `e` and `m` have charge `-1` with respect to each other, and `e` has charge
`1` with respect to itself. -/
theorem monodromyCharge_toricCode :
    monodromyCharge ToricCodeDatum.toricRule 1 2 = -1 ∧
      monodromyCharge ToricCodeDatum.toricRule 1 1 = 1 := by
  constructor <;>
    simp [monodromyCharge, ModularFusionRule.quantumDim, ToricCodeDatum.toricRule,
      ToricCodeDatum.sT, ToricCodeDatum.toricLabels]

/-- The charge of the Fibonacci label `τ` with respect to itself is `-φ⁻²`. -/
theorem monodromyCharge_fibonacci :
    monodromyCharge Fibonacci.rule 1 1 = -(Fibonacci.phi ^ 2)⁻¹ := by
  simp [monodromyCharge, ModularFusionRule.quantumDim, Fibonacci.rule, Fibonacci.sFib,
    Fibonacci.labels, pow_two, neg_div]

/-- With the fusion rules of the cyclic group of order `3`, the charge of the label `1` with
respect to itself is `ω = exp (2 π i / 3)`, and with respect to the dual label `2` it is `ω²`. -/
theorem monodromyCharge_cyclicThree :
    monodromyCharge CyclicThree.rule 1 1 = CyclicThree.omega ∧
      monodromyCharge CyclicThree.rule 2 1 = CyclicThree.omega ^ 2 := by
  constructor <;>
    simp [monodromyCharge, ModularFusionRule.quantumDim, CyclicThree.rule, CyclicThree.sCyc,
      CyclicThree.labels]

end Published3.ModularData.InvertibleLabelSanity
