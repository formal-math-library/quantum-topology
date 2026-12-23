/-
The completed tensor powers of the core subalgebra of the quantum group.
-/
import Canon.Hadic.Core
import Canon.QuantumGroup.UhCore

/-!
# The completed tensor powers of the core subalgebra

The core subalgebra `X_h` of the quantum group `U_√h` has the topological basis of the monomials
`h^{‖n‖/2} e_h(n)` along a longest reduced word.  The tensors of `m` of these monomials are a
topological basis of its completed tensor power `X_h^{⊗̂ m}`, a submodule of `U_√h^{⊗̂ m}`.

## Main definitions

* `Published3.DrinfeldJimbo.coreTensor k C w n`: the tensor of the monomials
  `h^{‖n i‖/2} e_h(n i)`.
* `Published3.DrinfeldJimbo.coreTensorPower k C w m`: the completed tensor power `X_h^{⊗̂ m}`.
-/

noncomputable section

namespace Published3.DrinfeldJimbo

open PowerSeries QuantumGroup

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)

/-- The tensor `h^{‖n 1‖/2} e_h(n 1) ⊗ ⋯ ⊗ h^{‖n m‖/2} e_h(n m)` in the completed tensor power
`U_√h^{⊗̂ m}` of the quantum group, for the monomials `e_h(n i)` along a word `w`.  Here
`n i = (n₁, n₂, n₃)` is an index of these monomials and `‖n i‖` is the sum of all its entries.  For
a longest reduced word these tensors are the topological basis of `X_h^{⊗̂ m}` that is given by the
basis `h^{‖n‖/2} e_h(n)` of the core subalgebra `X_h`.

See more: habiro-le-unified-simple-lie p.49
See more: habiro-le-unified-simple-lie p.14
Convention: the variable `X` is `√h`; the source has a longest reduced word. -/
def coreTensor (w : List I) {m : ℕ}
    (n : Fin m → (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ)) :
    Hadic.completedPower k (UhSqrt k C) m :=
  Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i =>
    (X ^ (∑ r, (n i).1 r + ((n i).2.1.sum fun _ e => e) + ∑ r, (n i).2.2 r) : k⟦X⟧) •
      (UhB.pbwElement k C (UhSqrt.parameter k) w (n i) : UhSqrt k C))

/-- The completed tensor power `X_h^{⊗̂ m}` of the core subalgebra `X_h`, as a submodule of the
completed tensor power `U_√h^{⊗̂ m}` of the quantum group: the elements that are sums
`∑ a_n h^{‖n 1‖/2} e_h(n 1) ⊗ ⋯ ⊗ h^{‖n m‖/2} e_h(n m)`, in the topology of the powers of `√h`, with
coefficients `a_n` in `k⟦√h⟧` tending to `0`, for the monomials `e_h(n i)` along a word `w`.

See more: habiro-le-unified-simple-lie p.49
See more: habiro-le-unified-simple-lie p.14
Convention: the variable `X` is `√h`; the source has a longest reduced word. -/
def coreTensorPower (w : List I) (m : ℕ) :
    Submodule k⟦X⟧ (Hadic.completedPower k (UhSqrt k C) m) :=
  Hadic.convergentSpan k fun n : Fin m → (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ) =>
    coreTensor k C w n

end Published3.DrinfeldJimbo

end
