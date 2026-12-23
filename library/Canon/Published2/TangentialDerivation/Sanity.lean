import Canon.Published2.TangentialDerivation
import Canon.Lemmas.KashiwaraVergne.Cosimplicial
import Canon.Lemmas.KashiwaraVergne.TderExamples
import Canon.Lemmas.KashiwaraVergne.TanExp

/-!
# Tests for the derivation given by a tangential derivation
-/

namespace Published2.TangentialDerivation.Sanity

open KV Published2.TangentialDerivation

variable {K : Type*} [Field K] {n : ℕ}

/-- The derivation with tuple `a` sends the generator `x_k` to `[x_k, a_k]`. -/
theorem derivation_gen (a : tder K n) (k : Fin n) :
    derivation K n a (Ass.gen k) = Ass.gen k * a.1 k - a.1 k * Ass.gen k :=
  tupleDer_gen a.1 k

/-- The Leibniz rule. -/
theorem derivation_mul (a : tder K n) (f g : Ass K (Fin n)) :
    derivation K n a (f * g) = derivation K n a f * g + f * derivation K n a g := by
  rw [add_comm]
  exact tupleDer_mul a.1 f g

/-- A linear map that satisfies the Leibniz rule, does not lower degrees and has the right values
on the generators is the derivation with tuple `a`. -/
theorem eq_derivation (a : tder K n) (D : Module.End K (Ass K (Fin n)))
    (hL : ∀ f g, D (f * g) = D f * g + f * D g)
    (hdeg : ∀ d, ∀ f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) d,
      D f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) d)
    (hgen : ∀ k, D (Ass.gen k) = Ass.gen k * a.1 k - a.1 k * Ass.gen k) :
    D = derivation K n a := by
  rw [← sub_eq_zero]
  refine Ass.eq_zero_of_leibniz (fun d f hf => ?_) (fun f g => ?_) fun k => ?_
  · exact Submodule.sub_mem _ (hdeg d f hf) (Ass.der_mem_degreeGE _ hf)
  · simp only [LinearMap.sub_apply, hL, derivation_mul, mul_sub, sub_mul]
    abel
  · rw [LinearMap.sub_apply, hgen, derivation_gen, sub_self]

/-- Tuples that give the same derivation are equal. -/
theorem derivation_injective : Function.Injective (derivation K n) :=
  fun a b h => Subtype.ext (tupleDer_injOn_tder a.2 b.2 h)

/-- The derivation maps Lie series to Lie series. -/
theorem derivation_mem_lie (a : tder K n) {f : Ass K (Fin n)} (hf : f ∈ lie K (Fin n)) :
    derivation K n a f ∈ lie K (Fin n) :=
  tupleDer_mem_lie (fun k => (mem_tder_iff.mp a.2 k).1) hf

/-- The commutator of the derivations with tuples `a` and `b` is the derivation with the tuple
`u(b_k) - v(a_k) + [a_k, b_k]`, where `u` and `v` are the derivations with tuples `a` and `b`. -/
theorem derivation_commutator (a b c : tder K n)
    (hc : ∀ k, c.1 k = derivation K n a (b.1 k) - derivation K n b (a.1 k) +
      (a.1 k * b.1 k - b.1 k * a.1 k)) :
    derivation K n a * derivation K n b - derivation K n b * derivation K n a =
      derivation K n c := by
  have h : c.1 = tbr a.1 b.1 := funext hc
  exact (tupleDer_tbr a.1 b.1).symm.trans (congrArg tupleDer h.symm)

/-- The derivation with tuple `(y, 0)` sends `x y` to `[x, y] y`. -/
theorem derivation_gen_one_zero (h : (![Ass.gen 1, 0] : Fin 2 → Ass K (Fin 2)) ∈ tder K 2) :
    derivation K 2 ⟨![Ass.gen 1, 0], h⟩ (Ass.gen 0 * Ass.gen 1) =
      (Ass.gen 0 * Ass.gen 1 - Ass.gen 1 * Ass.gen 0) * Ass.gen 1 := by
  rw [derivation_mul, derivation_gen, derivation_gen]
  simp

/-- The derivation with tuple `(y, 0)` is not zero. -/
theorem derivation_ne_zero : derivation K 2 ≠ 0 := by
  intro h
  have h1 : derivation K 2 ⟨_, gen_one_zero_mem_tder⟩ = derivation K 2 0 := by simp [h]
  have h2 := congrArg (fun a => a.1 0) (derivation_injective h1)
  simp only [Matrix.cons_val_zero, ZeroMemClass.coe_zero, Pi.zero_apply] at h2
  have h3 := congrArg (Ass.coeff [1]) h2
  simp [Ass.coeff_gen] at h3

/-- The derivation with tuple `a` is the library's `KV.tupleDer a`. -/
theorem derivation_eq_tupleDer (a : tder K n) : derivation K n a = tupleDer a.1 :=
  rfl

end Published2.TangentialDerivation.Sanity
