/-
Drinfeld's coproducts into sets of legs and their alternating sums.
-/
import Canon.Export.QuantumGroup.DrinfeldLattice

/-!
# The coproducts `Δ_T` and the defects `δ_S` of `U_h(𝔤)`

Drinfeld's quantum duality principle uses the iterated coproducts of a quantized enveloping algebra
with values in a set `T` of legs of a completed tensor power, and alternating sums of them over the
subsets of a set `S`.

## Main definitions

* `Published3.DrinfeldJimbo.comulLegs k C t T`: the iterated coproduct `Δ_T` into the legs `T`.
* `Published3.DrinfeldJimbo.defect k C t S`: the operator `δ_S = ∑_{T ⊆ S} (-1)^{|S| - |T|} Δ_T`.
-/

noncomputable section

namespace Published3.DrinfeldJimbo

open PowerSeries QuantumGroup
open scoped TensorProduct

section Place

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {n : ℕ} (T : Finset (Fin n))

/-- The multilinear map that sends a family of `|T|` elements to the pure tensor of order `n` with
these elements in the places of the set `T`, in their order, and `1` in the other places. -/
def placeTensor : MultilinearMap R (fun _ : Fin T.card => A) (⨂[R] _ : Fin n, A) :=
  ((PiTensorProduct.tprod R (s := fun _ : Fin n => A)).domDomRestrict (· ∈ T) 1).domDomCongr
    (T.orderIsoOfFin rfl).symm.toEquiv

theorem placeTensor_apply (x : Fin T.card → A) :
    placeTensor T x = PiTensorProduct.tprod R fun j =>
      if h : j ∈ T then x ((T.orderIsoOfFin rfl).symm ⟨j, h⟩) else 1 :=
  rfl

/-- The algebra map from the tensor power of order `|T|` to that of order `n` that puts the factors
into the places of the set `T`, in their order, and `1` into the other places. -/
def placeLegs : (⨂[R] _ : Fin T.card, A) →ₐ[R] ⨂[R] _ : Fin n, A :=
  PiTensorProduct.liftAlgHom (placeTensor T)
    (by
      rw [placeTensor_apply, PiTensorProduct.one_def]
      congr 1 with j
      split <;> rfl)
    fun x y => by
      rw [placeTensor_apply, placeTensor_apply, placeTensor_apply, PiTensorProduct.tprod_mul_tprod]
      congr 1 with j
      by_cases hj : j ∈ T <;> simp [hj]

end Place

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧) {n : ℕ}

/-- The **coproduct into the legs `T`** of the quantized enveloping algebra `U = U_h(𝔤)`, for a set
`T` of places in `{1, …, n}`: Drinfeld's algebra map `Δ_T : U → U^{⊗̂ n}`.  It is the iterated
coproduct with values in the completed tensor power of order `|T|`, whose factors are then put in
the places of `T`, in their order, with `1` in all other places.  For `T = ∅` it is the counit.

See more: standard notion (Drinfeld, Quantum groups, Proc. ICM 1986)
See more: standard notion (Gavarini, The quantum duality principle)
Convention: the places are numbered from `0`. -/
def comulLegs (T : Finset (Fin n)) : UhB k C t →ₐ[k⟦X⟧] Hadic.completedPower k (UhB k C t) n :=
  (Hadic.completionMap k (placeLegs T)).comp (Export.iteratedComul k C t T.card)

/-- The **defect** of an element of the quantized enveloping algebra `U = U_h(𝔤)` at a set `S` of
places in `{1, …, n}`: Drinfeld's linear map `δ_S : U → U^{⊗̂ n}`, the alternating sum
`δ_S = ∑_{T ⊆ S} (-1)^{|S| - |T|} Δ_T` of the coproducts into the subsets of `S`.

See more: standard notion (Drinfeld, Quantum groups, Proc. ICM 1986)
See more: standard notion (Gavarini, The quantum duality principle)
Convention: the places are numbered from `0`. -/
def defect (S : Finset (Fin n)) : UhB k C t →ₗ[k⟦X⟧] Hadic.completedPower k (UhB k C t) n :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) • (comulLegs k C t T).toLinearMap

end Published3.DrinfeldJimbo

end
