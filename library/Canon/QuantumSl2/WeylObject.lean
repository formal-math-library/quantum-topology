/-
The objects of the Verlinde category of quantum `sl₂` given by the Weyl modules.
-/
import Canon.QuantumSl2.Verlinde
import Canon.Lemmas.QuantumSl2.TiltingWeylInvertible

/-!
# The objects `V_n` of the Verlinde category

The Weyl module of highest weight `n` of quantum `sl₂`, with the divided powers `E ^ r / [r]!`
and `F ^ r / [r]!`, is a tilting module when the quantum integers `[1], …, [n]` do not vanish.
Its image in the Verlinde category is the object `V_n`. When `q ^ 2` is a primitive root of
unity of order `ℓ ≥ 2`, these are the objects `V_0, …, V_{ℓ-1}`: the objects `V_0, …, V_{ℓ-2}`
are the simple objects of the category, labelled by their highest weights, `V_0` is the unit
object, `V_1` is the object of spin `1/2` and `V_{ℓ-1}` is a zero object.

* `QuantumSl2.VerlindeCat.weyl s n h`: the object `V_n` of the Verlinde category at `q = s ^ 2`,
  for `n` such that `[1], …, [n]` do not vanish at `q`.
-/

namespace QuantumSl2

universe u

variable {k : Type u} [Field k]

namespace VerlindeCat

/-- The object `V_n` of the Verlinde category of quantum `sl₂` at `q = s ^ 2`, for a highest
weight `n` such that the quantum integers `[1], …, [n]` at `q` do not vanish: the image under
the quotient functor of the Weyl module of highest weight `n` with its divided powers. That
module has the basis vectors `v₀, …, vₙ`, with `vᵢ` of weight `n - 2 i`, `F vᵢ = vᵢ₊₁` and
`E vᵢ₊₁ = [i + 1] [n - i] vᵢ`; its divided powers are `E ^ r / [r]!` and `F ^ r / [r]!`, where
`[r]!` is invertible for `r ≤ n` and both powers vanish for `r > n`. When `q ^ 2` is a primitive
root of unity of order `ℓ ≥ 2`, the hypothesis says `n < ℓ`, the objects `V_0, …, V_{ℓ-2}` are
the simple objects of the category, labelled by their highest weights, and `V_{ℓ-1}` is zero.

See more: egno-tensor-categories p.252
Convention: `s ^ 2 = q`. Defined for every `n` with the quantum integers of `1, …, n` not zero at `q`; the source has `0 ≤ n ≤ ℓ - 2`, where these objects are simple (`simple_weyl`), pairwise non-isomorphic (`eq_of_nonempty_weyl_iso`) and exhaust the simple objects (`exists_weyl_iso_of_simple`). -/
noncomputable def weyl (s : kˣ) (n : ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) : VerlindeCat s :=
  (VerlindeCat.functor s).obj
    ⟨LusztigModule.weyl (s ^ 2) n, isTilting_weyl_of_qInt_ne_zero h⟩

end VerlindeCat

end QuantumSl2
