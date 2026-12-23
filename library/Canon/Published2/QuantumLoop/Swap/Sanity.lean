import Canon.Lemmas.Links2.QuantumLoop.CurrentRelations
import Canon.Published2.QuantumLoop.Currents
import Canon.Published2.QuantumLoop.Swap

/-!
# Tests for the exchange of raising and lowering currents

* The values of the isomorphism, which determine it.
* Families of currents with the relations for `q` have those for `q⁻¹` after the exchange.
-/

namespace Published2.QuantumLoop.SwapSanity

open QuantumGroup QuantumGroup.QuantumAffine

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- `x^±_{i,r}` goes to `x^∓_{i,r}`. -/
theorem swapEquiv_x (s : ℤˣ) (i : I) (r : ℤ) :
    swapEquiv C q (toLoop C q⁻¹ (x C q⁻¹ s i r)) = toLoop C q (x C q (-s) i r) :=
  swapHom_xgen C _ s i r

/-- `φ^±_{i,n}` goes to `φ^±_{i,n}`. -/
theorem swapEquiv_phi (s : ℤˣ) (i : I) (n : ℤ) :
    swapEquiv C q (toLoop C q⁻¹ (phi C q⁻¹ s i n)) = toLoop C q (phi C q s i n) :=
  swapHom_phiGen C _ s i n

/-- `k_i` is fixed. -/
theorem swapEquiv_k (s : ℤˣ) (i : I) :
    swapEquiv C q (toLoop C q⁻¹ (k C q⁻¹ s i)) = toLoop C q (k C q s i) := by
  simpa only [phi_zero] using swapEquiv_phi C q s i 0

/-- For `q_i` of infinite order the isomorphism is the only algebra map with these values. -/
theorem eq_swapEquiv (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    {f : QuantumLoop C q⁻¹ →ₐ[ℂ] QuantumLoop C q}
    (hx : ∀ s i r, f (toLoop C q⁻¹ (x C q⁻¹ s i r)) = toLoop C q (x C q (-s) i r))
    (hφ : ∀ s i n, f (toLoop C q⁻¹ (phi C q⁻¹ s i n)) = toLoop C q (phi C q s i n)) :
    f = swapEquiv C q := by
  refine algHom_ext_phiGen (fun i => ?_) (fun s i n => (hφ s i n).trans (swapEquiv_phi C q s i n).symm)
    fun s i r => (hx s i r).trans (swapEquiv_x C q s i r).symm
  rw [qPow_eq_inv C (inv_mul_cancel q), inv_inv, ← neg_sub, neg_ne_zero, Units.val_inv_eq_inv_val]
  exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (hq i)

/-- **Exchanged currents.**  Families with the relations of the quantum loop algebra for `q` have
those for `q⁻¹` after the exchange of `x^+` and `x^-`. -/
theorem currentRelations_swap (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) {A : Type*} [Ring A]
    [Algebra ℂ A] {ψ x' : ℤˣ → I → ℤ → A} (h : CurrentRelations C q ψ x') :
    CurrentRelations C q⁻¹ ψ fun s => x' (-s) := by
  obtain ⟨ρ, ⟨hψ, hx⟩, -⟩ := h.existsUnique_algHom hq
  have e := (currentRelations_phiGen_xgen (C := C) (q := q⁻¹)).map
    (ρ.comp (swapEquiv C q : QuantumLoop C q⁻¹ →ₐ[ℂ] QuantumLoop C q))
  have h1 : ∀ s i k, ρ (swapEquiv C q (Loop.phiGen C q⁻¹ s i k)) = ψ s i k := fun s i k => by
    rw [← hψ, ← swapEquiv_phi]
    rfl
  have h2 : ∀ s i k, ρ (swapEquiv C q (Loop.xgen C q⁻¹ s i k)) = x' (-s) i k := fun s i k => by
    rw [← hx, ← swapEquiv_x]
    rfl
  convert e using 1
  exacts [funext fun s => funext fun i => funext fun k => (h1 s i k).symm,
    funext fun s => funext fun i => funext fun k => (h2 s i k).symm]

end Published2.QuantumLoop.SwapSanity
