/-
Tests for the bar operator of the h-adic quantum groups.
-/
import Canon.Published3.QuantumGroup.InverseParameter
import Canon.Lemmas.QuantumGroup.UhComp.Example

/-!
# Tests for the bar operator

* It fixes the generators, sends `h` to `-h` and `q` to `q⁻¹`, and inverts the `K_i`; the first two
  properties determine it.
* For a constant parameter it is an automorphism of one algebra and an involution, as in the source.
* It is not linear over `k⟦h⟧`.
* Up to the change of scalars it is the linear isomorphism between the quantum groups at inverse
  parameters.
-/

namespace Published3

namespace InverseParameterSanity

open PowerSeries QuantumGroup CartanDatum UhComp.ofSeries

section General

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I)
  {t t' : C.Component → k⟦X⟧} (ht : ∀ j, evalNegHom (t j) = t' j)

/-- The generators `E_i` are fixed. -/
theorem barOperator_E (i : I) : barOperator k C ht (E k C t i) = E k C t' i := by
  simp [barOperator, barHom]

/-- The generators `F_i` are fixed. -/
theorem barOperator_F (i : I) : barOperator k C ht (F k C t i) = F k C t' i := by
  simp [barOperator, barHom]

/-- The generators `H_i` are fixed. -/
theorem barOperator_H (i : I) : barOperator k C ht (H k C t i) = H k C t' i := by
  simp [barOperator, barHom]

/-- In the scalars `h` is replaced by `-h`. -/
theorem barOperator_smul (r : k⟦X⟧) (u : UhComp.ofSeries k C t) :
    barOperator k C ht (r • u) = evalNegHom r • barOperator k C ht u :=
  barHom_smul ht r u

/-- The element `h` is sent to `-h`. -/
theorem barOperator_X : barOperator k C ht ((X : k⟦X⟧) • 1) = -((X : k⟦X⟧) • 1) := by
  rw [barOperator_smul, map_one, ← neg_smul]
  congr 1
  exact (UhB.scalarHom_X (RingHom.id k) (-1)).trans (by simp)

/-- **Uniqueness**: it is the only homomorphism of rings that is semilinear over `h ↦ -h` and fixes
the generators. -/
theorem eq_barOperator (φ : UhComp.ofSeries k C t →+* UhComp.ofSeries k C t')
    (hφ : ∀ (r : k⟦X⟧) u, φ (r • u) = evalNegHom r • φ u) (hE : ∀ i, φ (E k C t i) = E k C t' i)
    (hF : ∀ i, φ (F k C t i) = F k C t' i) (hH : ∀ i, φ (H k C t i) = H k C t' i) :
    φ = (barOperator k C ht : _ →+* _) :=
  ringHom_ext_of_semilinear (RingHom.id k) (isUnit_one.neg : IsUnit (-1 : k)) hφ
    (barOperator_smul k C ht) (fun i => (hE i).trans (barOperator_E k C ht i).symm)
    (fun i => (hF i).trans (barOperator_F k C ht i).symm)
    fun i => (hH i).trans (barOperator_H k C ht i).symm

/-- The elements `K_i` are inverted. -/
theorem barOperator_K (i : I) : barOperator k C ht (K k C t i : UhComp.ofSeries k C t) =
    (((K k C t' i)⁻¹ : (UhComp.ofSeries k C t')ˣ) : UhComp.ofSeries k C t') := by
  have h1 := UhB.map_cartanEval_of_semilinear (RingHom.id k) (isUnit_one.neg : IsUnit (-1 : k))
    (barOperator k C ht : _ →+* UhComp.ofSeries k C t') (barOperator_smul k C ht) (H k C t i)
    ((exp (Polynomial k)).subst (UhB.cartanArg k (C.d i • t (C.component i))))
  rw [UhB.scalarHom_exp_subst_cartanArg, UhB.C_mul_scalarHom_nsmul, UhB.scalarHom_id_neg_one, ht,
    map_neg, map_one, neg_one_mul, smul_neg] at h1
  rw [K_eq_cartanEval, K_inv_eq_cartanEval]
  refine h1.trans ?_
  rw [show (barOperator k C ht : _ →+* UhComp.ofSeries k C t') (H k C t i) = H k C t' i from
    barOperator_H k C ht i, UhB.cartanArg, map_neg, mul_neg, UhB.cartanArg]

/-- **The bar operator of the source**: for a constant parameter it is an automorphism of one
algebra and an involution. -/
theorem barOperator_const (c : k) (u : UhComp.ofSeries k C fun _ => PowerSeries.C c) :
    barOperator k C (fun _ => UhB.evalNegHom_C c)
      (barOperator k C (fun _ => UhB.evalNegHom_C c) u) = u :=
  barHom_barHom (fun _ => UhB.evalNegHom_C c) (fun _ => UhB.evalNegHom_C c) u

/-- **The quantum groups at inverse parameters**: the bar operator is the change of the scalars
`h ↦ -h`, which leads to the algebra with the parameters `q_i⁻¹`, followed by the isomorphism of
algebras over `k⟦h⟧` that fixes the generators. -/
theorem exists_changeOfScalars : ∃ β : UhComp.ofSeries k C t →+* UhComp.ofSeries k C (-t'),
    (∀ (r : k⟦X⟧) u, β (r • u) = evalNegHom r • β u) ∧ (∀ i, β (E k C t i) = E k C (-t') i) ∧
      (∀ i, β (F k C t i) = F k C (-t') i) ∧ (∀ i, β (H k C t i) = H k C (-t') i) ∧
      ∀ u, barOperator k C ht u = ofNeg k C t' (β u) := by
  obtain ⟨β, hβ, hE, hF, hH⟩ := exists_ringHom_semilinear (RingHom.id k)
    (isUnit_one.neg : IsUnit (-1 : k)) (C := C) (t₀ := t) (t := -t') fun j => by
      rw [UhB.scalarHom_id_neg_one, ht, map_neg, map_one, neg_one_mul, Pi.neg_apply]
  have e : (ofNeg k C t').toRingHom.comp β = (barOperator k C ht).toRingHom := by
    refine eq_barOperator k C ht _ (fun r u => ?_) (fun i => ?_) (fun i => ?_) fun i => ?_
    · change ofNeg k C t' (β (r • u)) = _ • ofNeg k C t' (β u)
      rw [hβ, map_smul, UhB.scalarHom_id_neg_one]
    · exact (congrArg (ofNeg k C t') (hE i)).trans (ofNeg_E k C t' i)
    · exact (congrArg (ofNeg k C t') (hF i)).trans (ofNeg_F k C t' i)
    · exact (congrArg (ofNeg k C t') (hH i)).trans (ofNeg_H k C t' i)
  exact ⟨β, hβ, hE, hF, hH, fun u => (RingHom.congr_fun e u).symm⟩

end General

/-- **It is not linear over `k⟦h⟧`**: in type `A₁ × A₁` the elements `h` and `-h` differ. -/
theorem barOperator_X_ne (c : ℚ) : barOperator ℚ typeA1A1 (fun _ => UhB.evalNegHom_C c)
    ((X : ℚ⟦X⟧) • 1) ≠ (X : ℚ⟦X⟧) • 1 := by
  intro h
  rw [barOperator_X, neg_eq_iff_add_eq_zero] at h
  have h1 := congrArg (pairRep ℚ fun _ => PowerSeries.C c) h
  rw [map_add, map_smul, map_one, map_zero] at h1
  have h2 : (X : ℚ⟦X⟧) + X = 0 := by simpa using congrFun (congrFun h1 (0, 0)) (0, 0)
  have h3 := congrArg (coeff 1) h2
  rw [map_add, coeff_one_X, map_zero] at h3
  norm_num at h3

end InverseParameterSanity

end Published3
