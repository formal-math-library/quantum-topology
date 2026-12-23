/-
The specialisation of the De Concini–Kac form of the simply connected quantum group.
-/
import Canon.QuantumGroup.DeConciniKacSpecialization
import Canon.QuantumGroup.SimplyConnectedQuantumGroup

/-!
# The simply connected De Concini–Kac algebra at `q = ζ`

The simply connected quantum group over the field `k(q)` of rational functions has generators
`E_i`, `F_i` and `K_λ`, where `λ` runs through the weight lattice.  They generate its
De Concini–Kac form, an algebra over `k[q, q⁻¹]`.  For a unit `ζ` of `k` such that the order of
`ζ ^ 2` is greater than every symmetrizer `d_i`, the quotient of the form by `q - ζ` is the algebra
`U_ζ` over `k`.

With the root lattice in place of the weight lattice one gets the algebra
`QuantumGroup.Uq.deConciniKacSpecialization`, which for a Cartan matrix of nonzero determinant is
a subalgebra.

## Main definitions

* `QuantumGroup.Uq.simplyConnectedForm k C`: the form.
* `QuantumGroup.Uq.simplyConnectedSpecialization k C ζ hζ`: the specialisation.
* `QuantumGroup.Uq.simplyConnectedSpecialization.mk`: the reduction modulo `q - ζ`.
* `QuantumGroup.Uq.simplyConnectedSpecialization.E`, `.F`, `.K`: the classes of the generators.
-/

noncomputable section

namespace QuantumGroup

namespace Uq

variable {I : Type*} (k : Type*) [Field k] (C : CartanDatum I)

/-- The De Concini–Kac form of the simply connected quantum group over `k(q)`, which the `E_i`, the
`F_i` and the `K_λ` generate over `k[q, q⁻¹]`, as an algebra over `k`. -/
abbrev simplyConnectedForm :
    Subalgebra k (C.simplyConnectedQuantumGroup (RatFunc k) (genericParameter k)) :=
  deConciniKacFormBase k C.weightDatum

variable (ζ : kˣ) (hζ : ∀ i n, 0 < n → n ≤ C.d i → ζ ^ (2 * n) ≠ 1)

/-- The **simply connected De Concini–Kac algebra** `U_ζ` of a Cartan datum `C` over a field `k` at
a unit `ζ` such that the order of `ζ ^ 2` is greater than every symmetrizer `d_i`: the
specialisation at `q = ζ` of the simply connected quantum group.

Let `U_q` be `C.simplyConnectedQuantumGroup` over `k(q)`, with generators `E_i`, `F_i` and `K_λ` for
`λ` in the weight lattice.  Put `A = k[q, q⁻¹]`, and let `U_A` be the `A`-subalgebra of `U_q` that
the `E_i`, the `F_i` and the `K_λ` generate.  With `K_i = K_(α_i)` and `q_i = q ^ (d_i)` it contains
`(K_i - K_i⁻¹) / (q_i - q_i⁻¹) = E_i F_i - F_i E_i`; no divided powers are adjoined.  Then
`U_ζ = U_A / (q - ζ) U_A`, that is `U_A ⊗_A k`, where `q` acts on `k` as `ζ`.

Tanisaki specialises the form of De Concini and Procesi, the smallest `A`-subalgebra of `U_q` that
contains the `K_λ`, `(q_i - q_i⁻¹) E_i` and `(q_i - q_i⁻¹) F_i` and that the braid group preserves.
For a semisimple Lie algebra and `ζ` as above, which he assumes too, this gives the same algebra.
At other `ζ`, such as `ζ = 1`, the two forms can have different specialisations; there nothing is
defined.

See more: tanisaki-center-quantized-enveloping p.2
See more: tanisaki-center-quantized-enveloping p.10
See more: egno-tensor-categories p.120
Convention: defined only where `ζ ^ 2` has order above every `d_i`, as the source assumes (p.2). In finite type its De Concini–Procesi form then has the same specialisation (p.2) as the De Concini–Kac form taken here. Any Cartan datum and field; weights by values on simple coroots; all `K_λ`, not just `K_i`. -/
@[nolint unusedArguments]
def simplyConnectedSpecialization
    (_hζ : ∀ i n, 0 < n → n ≤ C.d i → ζ ^ (2 * n) ≠ 1) : Type _ :=
  RingQuot (R := simplyConnectedForm k C) (deConciniKacSpecializationRel k C.weightDatum ζ)
deriving Ring, Algebra k

namespace simplyConnectedSpecialization

/-- The reduction modulo `q - ζ`. -/
def mk : simplyConnectedForm k C →ₐ[k] simplyConnectedSpecialization k C ζ hζ :=
  RingQuot.mkAlgHom k (deConciniKacSpecializationRel k C.weightDatum ζ)

/-- The generator `E_i` of `U_ζ`: the class of `E_i`. -/
def E (i : I) : simplyConnectedSpecialization k C ζ hζ :=
  mk k C ζ hζ ⟨CartanDatum.simplyConnectedQuantumGroup.E C (RatFunc k) (genericParameter k) i,
    E_mem_deConciniKacFormBase k _ i⟩

/-- The generator `F_i` of `U_ζ`: the class of `F_i`. -/
def F (i : I) : simplyConnectedSpecialization k C ζ hζ :=
  mk k C ζ hζ ⟨CartanDatum.simplyConnectedQuantumGroup.F C (RatFunc k) (genericParameter k) i,
    F_mem_deConciniKacFormBase k _ i⟩

/-- The generator `K_λ` of `U_ζ`, for the weight `λ` with coordinates `x` on the fundamental
weights: the class of `K_λ`. -/
def K (x : I → ℤ) : simplyConnectedSpecialization k C ζ hζ :=
  mk k C ζ hζ ⟨CartanDatum.simplyConnectedQuantumGroup.K C (RatFunc k) (genericParameter k) x,
    K_mem_deConciniKacFormBase k _ x⟩

end simplyConnectedSpecialization

end Uq

end QuantumGroup

end
