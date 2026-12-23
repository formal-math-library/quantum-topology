/-
The bar operator of the h-adic quantum groups.
-/
import Canon.Lemmas.QuantumGroup.UhComp.Neg
import Canon.Lemmas.QuantumGroup.UhComp.Semilinear
import Canon.Lemmas.QuantumGroup.UhMirror

/-!
# The bar operator

The defining relations of a quantum group do not change when `q` is replaced by `q⁻¹`.  So there is
an automorphism of the ring that sends `h` to `-h`, hence `q` to `q⁻¹`, and fixes the generators
`E_i`, `F_i`, `H_i`.

## Main definition

* `Published3.barOperator k C ht`: the bar operator of the `h`-adic quantum group.
-/

namespace Published3

open PowerSeries QuantumGroup UhComp.ofSeries

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I)
  {t t' : C.Component → k⟦X⟧}

/-- The ring homomorphism that is semilinear over `h ↦ -h` and fixes the generators `E_i`, `F_i`,
`H_i`. -/
noncomputable def barHom (ht : ∀ j, evalNegHom (t j) = t' j) :
    UhComp.ofSeries k C t →+* UhComp.ofSeries k C t' :=
  liftSemilinear (RingHom.id k) (isUnit_one.neg : IsUnit (-1 : k)) (t := -t')
    (fun j => by rw [UhB.scalarHom_id_neg_one, ht, map_neg, map_one, neg_one_mul, Pi.neg_apply])
    (E k C t') (F k C t') (H k C t')
    (preEval_eq_zero_neg _ _ _ (preEval_algHom_eq_zero (AlgHom.id k⟦X⟧ _)))

variable {k C}

theorem barHom_smul (ht : ∀ j, evalNegHom (t j) = t' j) (r : k⟦X⟧) (u : UhComp.ofSeries k C t) :
    barHom k C ht (r • u) = evalNegHom r • barHom k C ht u :=
  liftSemilinear_smul ..

theorem barHom_barHom (ht : ∀ j, evalNegHom (t j) = t' j) (ht' : ∀ j, evalNegHom (t' j) = t j)
    (u : UhComp.ofSeries k C t) : barHom k C ht' (barHom k C ht u) = u := by
  let ψ : UhComp.ofSeries k C t →ₐ[k⟦X⟧] UhComp.ofSeries k C t :=
    { (barHom k C ht').comp (barHom k C ht) with
      commutes' := fun r => by
        change barHom k C ht' (barHom k C ht (algebraMap k⟦X⟧ _ r)) = _
        rw [Algebra.algebraMap_eq_smul_one, barHom_smul, map_one, barHom_smul, map_one,
          UhB.evalNegHom_evalNegHom] }
  have e : ψ = AlgHom.id k⟦X⟧ _ :=
    hom_ext (fun i => by simp [ψ, barHom]) (fun i => by simp [ψ, barHom]) fun i => by
      simp [ψ, barHom]
  exact AlgHom.congr_fun e u

variable (k C)

/-- The **bar operator** of the `h`-adic quantum group with the parameters `q_i = e^{d_i t_i h}`:
the isomorphism of rings that sends `h` to `-h` and fixes the generators `E_i`, `F_i`, `H_i`.  It
inverts the elements `K_i`.  Its target is the quantum group with the series `t_i(-h)`.  For
constant `t_i` this is the same algebra, so that the bar operator is an automorphism.

See more: habiro-le-unified-simple-lie p.38
Convention: over any `ℚ`-algebra `k`, for any Cartan datum, with one series `t` for each component of the Dynkin diagram; the source has `t = 1/2`, so `t' = t`, and the generators `H_α = d_i H_i`. -/
noncomputable def barOperator (ht : ∀ j, evalNegHom (t j) = t' j) :
    UhComp.ofSeries k C t ≃+* UhComp.ofSeries k C t' :=
  have ht' : ∀ j, evalNegHom (t' j) = t j := fun j => by rw [← ht, UhB.evalNegHom_evalNegHom]
  .ofRingHom (barHom k C ht) (barHom k C ht') (RingHom.ext (barHom_barHom ht' ht))
    (RingHom.ext (barHom_barHom ht ht'))

end Published3
