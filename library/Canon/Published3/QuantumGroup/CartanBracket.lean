/-
The elements `[K_i; a]` of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.KBinomial
import Canon.QuantumGroup.Basic

/-!
# The elements `[K_i; a]` of a quantum group

## Main definition

* `Published3.cartanBracket`: the element `[K_i; a]` of the quantum group, for an integer `a`.
-/

noncomputable section

namespace Published3

open _root_.QuantumGroup

/-- The element `[K_i; a] = (q_i ^ a K_i - q_i ^ (-a) K_i⁻¹) / (q_i - q_i⁻¹)` of a quantum group,
for an index `i` and an integer `a`, where `q_i = q ^ d_i`.  The field and the unit `q` are those
of the quantum group, with `q_i ^ 2 ≠ 1`; for `q_i ^ 2 = 1` the value is `0`.

See more: andersen-jantzen-soergel p.51 -/
def cartanBracket {I Λ : Type*} [AddCommGroup Λ] (k : Type*) [Field k] (q : kˣ)
    {C : CartanDatum I} (R : LatticeDatum C Λ) (i : I) (a : ℤ) : Uq k q R :=
  kBracket (q ^ C.d i) (Uq.K k q R (R.root i)) (Uq.K k q R (-R.root i)) a

end Published3

end
