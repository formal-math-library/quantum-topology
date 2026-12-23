import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreUniqueness
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.TwistForm

/-!
# Uniqueness of the values of the twist forms

For a word of the longest element of a datum of finite type the ribbon element, the twist forms and
their tensor products are functions.

## Main results

* `Canon.FormalQuantumGroup.IsTwistFormValue.unique`: the twist forms are functions.
* `Canon.FormalQuantumGroup.IsTwistTensorValue.unique`: so are their tensor products.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I}

/-- The ribbon element is unique. -/
theorem IsRibbonSum.unique {x y : RootPower D.a d 1} (hx : IsRibbonSum D d w x)
    (hy : IsRibbonSum D d w y) : x = y :=
  hasAdicSum_rootPower_unique hx.2 hy.2

variable (hb : IsTopologicalBasis (k := k)
  fun p : PBWIndex w ↦ pbwMonomial D d w p.1 p.2.1 p.2.2)

include hb in
/-- The twist forms are functions. -/
theorem IsTwistFormValue.unique [IsDomain k] [CharZero k] (hg : IsUnit (gramMatrix D.a d).det)
    {ε : ℤˣ} {y : RootPower D.a d 1} {z z' : PowerSeries k}
    (h : IsTwistFormValue D d w ε y z) (h' : IsTwistFormValue D d w ε y z') : z = z' := by
  obtain ⟨r, x, hr, hx, hz⟩ := h
  obtain ⟨r', x', hr', hx', hz'⟩ := h'
  obtain rfl := hr.unique hr'
  have : x = x' := by
    split_ifs at hx hx' with hε
    · rw [hx, hx']
    · exact left_inv_eq_right_inv hx.1 hx'.2
  subst this
  exact hz.unique hb hg hz'

include hb in
/-- The tensor products of twist forms are functions. -/
theorem IsTwistTensorValue.unique [IsDomain k] [CharZero k] (hg : IsUnit (gramMatrix D.a d).det)
    {n : ℕ} {ε : Fin n → ℤˣ} {x : RootPower D.a d n} {z z' : PowerSeries k}
    (h : IsTwistTensorValue D d w ε x z) (h' : IsTwistTensorValue D d w ε x z') : z = z' := by
  obtain ⟨_, c, t, -, hc, ht, hz⟩ := h
  obtain ⟨_, c', t', -, hc', ht', hz'⟩ := h'
  obtain rfl := coreTensorBasis_coeff_unique hb hc hc'
  obtain rfl : t = t' := funext fun i ↦ funext fun J ↦ (ht i J).unique hb hg (ht' i J)
  exact hz.unique series_eq_zero hz'

end Canon.FormalQuantumGroup

end
