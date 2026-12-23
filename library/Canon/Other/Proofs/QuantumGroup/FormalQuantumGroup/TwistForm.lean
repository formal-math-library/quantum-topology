import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.CoreSubalgebra

/-!
# The twist forms of the core subalgebra

The sum that is the ribbon element of `U_√ℏ` with balanced element `K_{-2ρ}`, and the twist forms
of the core subalgebra: the pairings with this element and with its inverse by the clasp form.

## Main definitions

* `Canon.FormalQuantumGroup.IsRibbonSum`: the PBW sum of the ribbon element, formula (73).
* `Canon.FormalQuantumGroup.IsTwistFormValue`: the twist forms `T₊` and `T₋`.
* `Canon.FormalQuantumGroup.IsTwistTensorValue`: their completed tensor products.
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  (D : CartanDatum I) (d : I → kˣ) (w : List I)

/-- The Cartan part `r₀ = K_{-2ρ} exp (-ℏ ∑ C i j H i H j / 2)` of the ribbon element, with `C`
inverse to the Gram matrix of the coroots and `2ρ` the sum of the roots of the word. -/
def ribbonCartan : FormalQuantumGroup D.a d :=
  K D.a d (-∑ r, D.wordRoot w r) * mk D.a d (expSeries (k := k)
    (algebraMap ℚ k (-1 / 2) • ∑ i, ∑ j, (gramMatrix D.a d)⁻¹ i j • (freeH i * freeH j)))

/-- For standard data, `x` is the sum `∑ F_n K_n r₀ E_n` in `U_√ℏ` of formula (73), the source's
expansion of the ribbon element `r` with balanced element `K_{-2ρ}`; here
`F_n ⊗ E_n = u''(n) ℏ ^ ‖n‖ F^(n) ⊗ E^(n)` are the terms of the quasi-R-matrix. The predicate
itself asks for the sum alone; over a field it is proved to be central and to equal
`(∑ R₁ S (R₂)) K_{-2ρ}` for the universal R-matrix (`IsStandardData.ribbonUnit_commute`,
`IsStandardData.sandwichLeg_rMatrix_one`).


-/
def IsRibbonSum (x : RootPower D.a d 1) : Prop :=
  IsStandardData D d w ∧ HasAdicSum (PowerSeries.X : PowerSeries k)
    (fun n : Fin w.length → ℕ ↦
      (HAdic.squareParameter (k := k) (claspFactor d w n) * PowerSeries.X ^ (2 * ∑ r, n r)) •
        rootLeg D.a d 0
          (pbwMonomial D d w n 0 0 * ribbonCartan D d w * pbwMonomial D d w 0 0 n))
    x

/-- `z` is the value at `y` of the twist form `T_ε` of the core subalgebra: the clasp form
`L(r ⊗ y)` for `ε = 1` and `L(r⁻¹ ⊗ y)` for `ε = -1`, with `r` the ribbon element, given by its sum (73).


-/
def IsTwistFormValue (ε : ℤˣ) (y : RootPower D.a d 1) (z : PowerSeries k) : Prop :=
  ∃ r x : RootPower D.a d 1, IsRibbonSum D d w r ∧
    (if ε = 1 then x = r else x * r = 1 ∧ r * x = 1) ∧ IsClaspValue D d w x y z

/-- `z` is the value at `x` of the completed tensor product `T_{ε₁} ⊗ ⋯ ⊗ T_{εₙ}` of twist forms
on the completed tensor power of the core subalgebra: with `x = ∑ c_J c'(J₁) ⊗ ⋯ ⊗ c'(Jₙ)` it is
`∑ c_J T_{ε₁}(c'(J₁)) ⋯ T_{εₙ}(c'(Jₙ))`.


-/
def IsTwistTensorValue {n : ℕ} (ε : Fin n → ℤˣ) (x : RootPower D.a d n) (z : PowerSeries k) :
    Prop :=
  ∃ (h : IsStandardData D d w) (c : (Fin n → PBWIndex w) → PowerSeries k)
    (t : Fin n → PBWIndex w → PowerSeries k),
    IsAdicNull (PowerSeries.X : PowerSeries k) c ∧
      HasAdicSum (PowerSeries.X : PowerSeries k) (fun J ↦ c J • coreTensorBasis D d w h J) x ∧
      (∀ i J, IsTwistFormValue D d w (ε i) (coreTensorBasis D d w h fun _ ↦ J) (t i J)) ∧
      HasAdicSum (PowerSeries.X : PowerSeries k) (fun J ↦ c J * ∏ i, t i (J i)) z

end Canon.FormalQuantumGroup

end
