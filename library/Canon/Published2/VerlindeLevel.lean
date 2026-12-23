import Canon.Lemmas.QuantumSl2.Modular
import Canon.Lemmas.QuantumSl2.TiltingWeylSeq
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.TensorCat.WittGroup

/-!
# Verlinde categories of `sl₂` as non-degenerate braided fusion categories

For a primitive root of unity `q = s ^ 2` of order `2 (k + 2)`, the Verlinde category of quantum
`sl₂` at `q` is the category `C_k(q)` of level `k`. It is a non-degenerate braided fusion category
with the simple objects `V_0, …, V_k`, and so it has a class in the Witt group.

## Main definitions

* `Published2.VerlindeLevel.category k s hs`: the category `C_k(q)`, with `q = s ^ 2`.
-/

noncomputable section

namespace Published2.VerlindeLevel

variable (k : ℕ) {s : ℂˣ}

/-- If `q` has order `2 (k + 2)`, then `q ^ 2` has order `k + 2`. -/
theorem isPrimitiveRoot_pow_four (hs : IsPrimitiveRoot ((s : ℂ) ^ 2) (2 * (k + 2))) :
    IsPrimitiveRoot ((s : ℂ) ^ 4) (k + 2) := by
  have h := hs.pow (by omega) rfl
  rwa [← pow_mul] at h

/-- If `q` has order `2 (k + 2)`, then the Müger centre of the Verlinde category at `q` is
trivial. -/
theorem hasTrivialMugerCenter (hs : IsPrimitiveRoot ((s : ℂ) ^ 2) (2 * (k + 2))) :
    TensorCat.HasTrivialMugerCenter (QuantumSl2.VerlindeCat s) := by
  have h := isPrimitiveRoot_pow_four k hs
  refine (QuantumSl2.VerlindeCat.isBraidedEquivalent (by omega) h).hasTrivialMugerCenter_iff.2
    (QuantumSl2.FundamentalQuotient.hasTrivialMugerCenter (by omega) h ?_)
  rw [pow_mul]
  exact hs.pow_ne_one_of_pos_of_lt (by omega) (by omega)

/-- The **Verlinde category** `C_k(q)` of `sl₂` at level `k`, a non-degenerate braided fusion
category: the Verlinde category of quantum `sl₂` at a primitive root of unity `q = s ^ 2` of order
`2 (k + 2)`, for instance `q = exp(π i / (k + 2))`.

See more: egno-tensor-categories p.252
Convention: the source asks `q ^ 2` to have order `k + 2`; when `q` itself has this order, `k` being odd, the braiding is degenerate. -/
def category (s : ℂˣ) (hs : IsPrimitiveRoot ((s : ℂ) ^ 2) (2 * (k + 2))) :
    TensorCat.NondegenerateBraidedFusionCat.{0, 0} ℂ :=
  ⟨QuantumSl2.VerlindeCat s, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, QuantumSl2.VerlindeCat.isFusion (by omega) (isPrimitiveRoot_pow_four k hs),
    hasTrivialMugerCenter k hs⟩

end Published2.VerlindeLevel

end
