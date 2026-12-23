import Canon.Other.Proofs.Braid.FramedClosure
import Canon.Other.Proofs.QuantumGroup.RMatrixAction
import Canon.Other.Proofs.QuantumInvariant.YangBaxter

/-!
# Link invariants from a module over a quantum group

The R-matrix of a quantum group and the element `K_2ρ` make a finite-dimensional simple module `V`
into an enhanced Yang–Baxter operator. Its traces on braids are the Reshetikhin–Turaev invariants
of framed links, and after the writhe correction of links, with every component coloured by `V`.

## Main definitions

* `Canon.EnhancedYangBaxterOperator.framedInvariant`: the number of a framed closed braid.
* `Canon.LusztigSpecialisation.IsModuleOperator`: the operator of a module.
* `Canon.LusztigSpecialisation.IsFramedLinkInvariant`: the invariant of a framed link.
* `Canon.LusztigSpecialisation.IsLinkInvariant`: the framing-independent invariant of a link.
-/

noncomputable section

namespace Canon

/-- The number `θ^fr` of a braid read as a framed closed braid, before deframing: the product of
the operators of its crossings, traced with `μ` on every strand.


-/
def EnhancedYangBaxterOperator.framedInvariant {k V : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] [Module.Free k V] [Module.Finite k V] (e : EnhancedYangBaxterOperator k V)
    {n : ℕ} (β : BraidGroup n) : k :=
  ((e.a ^ (BraidGroup.exponentSum β).toAdd : kˣ) : k) * e.invariant β

namespace LusztigSpecialisation

variable {I : Type*} [Fintype I] (D : CartanDatum I) {k : Type*} [Field k] [CharZero k]
  (ζ s : kˣ) (V : Type*) [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

/-- The enhanced Yang–Baxter operator of a module over the quantum group: the flip composed with
the action of the R-matrix, weighted by the action of `K_2ρ`, with `b = 1`.


-/
def IsModuleOperator [FiniteDimensional k V] (word : List I)
    (e : EnhancedYangBaxterOperator k V) : Prop :=
  (∃ R, IsRMatrixAction D ζ s word V V R ∧
    e.R.toLinearMap = (TensorProduct.comm k V V).toLinearMap ∘ₗ R) ∧
  (∀ v, e.μ v = pivotalElement D ζ • v) ∧ e.b = 1

/-- The number `x` is the Reshetikhin–Turaev invariant of the framed link `F` with every component
coloured by `V`: `F` is the closure of a braid, and `x` is the trace of the R-matrices along the
braid composed with `K_2ρ` on every strand. For `D` of finite type, a simple module of type one, a
transcendental `ζ` and `s ^ D.weightDenominator = ζ` exactly one number is related to each framed
link.


-/
def IsFramedLinkInvariant (F : SpatialFramedLink) (x : k) : Prop :=
  ∃ _ : FiniteDimensional k V, ∃ (word : List I) (e : EnhancedYangBaxterOperator k V) (n : ℕ)
    (β : BraidGroup n), IsModuleOperator D ζ s V word e ∧ β.IsFramedClosure F ∧
      x = e.framedInvariant β

/-- The number `x` is the quantum invariant of the oriented link `L` with every component coloured
by `V`: the Reshetikhin–Turaev invariant of a blackboard-framed closed braid, times the twist of
`V` to the power minus the writhe. For `D` of finite type, a simple module of type one, a
transcendental `ζ` and `s ^ D.weightDenominator = ζ` exactly one number is related to each link.


-/
def IsLinkInvariant (L : Link) (x : k) : Prop :=
  ∃ _ : FiniteDimensional k V, ∃ (word : List I) (e : EnhancedYangBaxterOperator k V) (n : ℕ)
    (β : BraidGroup n), IsModuleOperator D ζ s V word e ∧ β.IsClosure L ∧ x = e.invariant β

end LusztigSpecialisation

end Canon

end
