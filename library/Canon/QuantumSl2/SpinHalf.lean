/-
The object of spin one half of the Verlinde category of quantum `sl₂`.
-/
import Canon.QuantumSl2.Verlinde

/-!
# The anyon of spin one half

The simple objects of the Verlinde category of quantum `sl₂` are `V_0 = 1, V_1, …, V_k`,
labelled by their highest weights. As the types of anyons of `SU(2)_k` they are labelled by the
spins `0, 1/2, …, k/2`, half the highest weights. The anyon of spin `1/2` is `V_1`, the image
of the fundamental tilting module; every object of the category is a summand of a sum of its
tensor powers.

* `QuantumSl2.VerlindeCat.spinHalf s`: the image of the fundamental tilting module in the
  Verlinde category at `q = s ^ 2`.
-/

namespace QuantumSl2

universe u

variable {k : Type u} [Field k]

namespace VerlindeCat

/-- The object of spin `1/2` of the Verlinde category of quantum `sl₂` at `q = s ^ 2`, the anyon
of type `1/2` of `SU(2)_k`: the image under the quotient functor of the fundamental tilting
module `V`, the module with two basis vectors `v₀`, `v₁` of weights `1` and `-1` with
`E v₁ = v₀` and `F v₀ = v₁`, on which the divided powers `E^(r)` and `F^(r)` vanish for
`r ≥ 2`. Among the simple objects `V_0 = 1, V_1, …, V_k` of the Verlinde category, labelled by
their highest weights, it is `V_1`.

See more: egno-tensor-categories p.252
See more: rowell-wang-math-tqc p.33
Convention: the types of anyons of `SU(2)_k` are the spins `0, 1/2, …, k/2`, half the highest weights of `V_0, …, V_k`; type `1/2` is `V_1`, given as the image of the two-dimensional tilting module. At `s ^ 4 = -1`, level `k = 0`, where the source has no such anyon, the object is zero. -/
def spinHalf (s : kˣ) : VerlindeCat s :=
  (VerlindeCat.functor s).obj ⟨LusztigModule.std (s ^ 2), isTilting_std⟩

end VerlindeCat

end QuantumSl2
