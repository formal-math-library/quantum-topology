/-
The bracket of the specialised De Concini–Kac form that comes from the quantisation.
-/
import Canon.QuantumGroup.DeConciniKacSpecialization

/-!
# The bracket `{a, b} = (â b̂ - b̂ â) / (v - ζ)` of the specialised De Concini–Kac form

Two elements of `U_ζ` whose classes commute have preimages `â`, `b̂` in the form with a commutator
divisible by `v - ζ`; the class of the quotient is their bracket.  On the centre of `U_ζ` this is
the Poisson bracket of De Concini, Kac and Procesi.

## Main definition

* `QuantumGroup.Uq.deConciniKacSpecialization.IsBracket k R ζ a b c`: `c` is a value of `{a, b}`
  for the form of the lattice datum `R`.
-/

noncomputable section

namespace QuantumGroup

namespace Uq

namespace deConciniKacSpecialization

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

/-- The relation `c = {a, b}` on the quotient by `v = ζ` of the De Concini–Kac form of the lattice
datum `R`, whose torus elements are the `K_μ` for `μ` in the lattice: some preimages `x`, `y`, `z`
of `a`, `b`, `c` in the form satisfy `x y - y x = (v - ζ) z`.  At the root lattice the quotient is
`deConciniKacSpecialization k C ζ`.  Such a `c` exists exactly when `a` and `b` commute; at the
root lattice it is unique when they are central.

See more: De Concini–Kac–Procesi, Quantum coadjoint action, J. Amer. Math. Soc. 5 (1992), §5
Convention: the commutator is divided by v − ζ, where De Concini–Kac–Procesi divide by l(v^l − v^(-l)) at ζ^l = 1: this is theirs times 2l²/ζ. A relation for any two elements, lattice datum, field and unit; their case is central elements at a root of unity, root lattice, where the value is unique. -/
def IsBracket (k : Type*) [Field k] (R : LatticeDatum C Λ) (ζ : kˣ)
    (a b c : RingQuot (deConciniKacSpecializationRel k R ζ)) : Prop :=
  ∃ x y z : deConciniKacFormBase k R,
    RingQuot.mkAlgHom k (deConciniKacSpecializationRel k R ζ) x = a ∧
    RingQuot.mkAlgHom k (deConciniKacSpecializationRel k R ζ) y = b ∧
    RingQuot.mkAlgHom k (deConciniKacSpecializationRel k R ζ) z = c ∧
    x * y - y * x = (deConciniKacParameter k R - algebraMap k _ (ζ : k)) * z

end deConciniKacSpecialization

end Uq

end QuantumGroup

end
