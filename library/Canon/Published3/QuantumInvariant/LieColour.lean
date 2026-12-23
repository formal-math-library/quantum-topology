/-
Colours of link components for the quantum invariants of a Lie algebra.
-/
import Canon.Export.Invariant.ColouredBraidInvariant
import Canon.Published3.QuantumInvariant.WeylQuantumDimension
import Canon.RootSystem.Alcove
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Colours and the Kirby colour

Let `C` be the Cartan datum of a simple Lie algebra.  A colour is a formal combination of the
irreducible modules `V_μ` of the dominant weights `μ`.  The invariant of a coloured link is extended
to colours so that it is linear in the colour of each component.  At a root of unity the Kirby
colour is the sum of the `V_μ`, each multiplied by its quantum dimension, over a box of weights.

## Main definitions

* `Published3.lieColours C R`: the module of the colours with coefficients in `R`, and
  `Published3.moduleColour C R μ`: the module `V_μ` as a colour.
* `Published3.IsRootColour x`: the weights of the colour `x` are in the root lattice.
* `Published3.kirbyColour C v`: the Kirby colour at the value `v` of the quantum parameter.
* `Published3.IsColourValue C v s β Ω x`: `x` is the invariant of the closure of the braid `β`
  whose components carry the colours `Ω`.
-/

namespace Published3

open QuantumGroup

variable {I : Type*} (C : CartanDatum I)

/-- The colours of the Lie algebra of `C` with coefficients in `R`: the finite formal combinations
`∑ a μ • V_μ` of the irreducible modules `V_μ` with dominant highest weights `μ`.

See more: habiro-le-unified-simple-lie p.92
Convention: the module `V_μ` is recorded by its highest weight `μ`, in fundamental weight coordinates, and a colour by the function `a` on the weights, which is zero on the weights that are not dominant; any ring of coefficients and any Cartan datum. -/
def lieColours (R : Type*) [Semiring R] : Submodule R ((I → ℤ) →₀ R) :=
  Finsupp.supported R R {μ | C.IsDominant μ}

/-- The irreducible module `V_μ` of a dominant highest weight `μ`, as a colour. -/
noncomputable def moduleColour (R : Type*) [Semiring R] (μ : {μ : I → ℤ // C.IsDominant μ}) :
    lieColours C R :=
  ⟨Finsupp.single μ 1, Finsupp.single_mem_supported R 1 μ.2⟩

variable {C} in
/-- A root colour: a combination of modules `V_μ` whose highest weights `μ` are in the root lattice.

See more: habiro-le-unified-simple-lie p.92 -/
def IsRootColour [Fintype I] {R : Type*} [Semiring R] (x : lieColours C R) : Prop :=
  ∀ μ, x.1 μ ≠ 0 → μ ∈ Set.range C.toWeight

variable [Fintype I] [DecidableEq I] {k : Type*} [CommRing k]

/-- The Kirby colour `∑ dim_q(V_μ) V_μ` at the value `v` of the quantum parameter: the sum over the
dominant weights `μ` whose coordinates in the fundamental weights are less than `2 r D`, where `r`
is the order of `v ^ 2` and `D` the determinant of the Cartan matrix.  It has the two properties of
a Kirby colour, invariance under handle slides and nonzero values on the unknots with framing `1`
and `-1`, at the levels of `WRT.Lie.IsStrongKirbyLevel`.

See more: habiro-le-unified-simple-lie p.93
Convention: `v = ζ ^ D` for the source's root of unity `ζ`, and the coefficients are values at `v`; in any commutative ring; when `v` is of infinite order, `r` is `0` and the sum is empty unless there are no simple roots. -/
noncomputable def kirbyColour (v : kˣ) : lieColours C k :=
  ∑ᶠ μ ∈ {μ : {μ : I → ℤ // C.IsDominant μ} | ∀ i, μ.1 i < 2 * orderOf (v ^ 2) * C.index},
    weylQuantumDim C v μ.1 • moduleColour C k μ

/-- `IsColourValue C v s β Ω x` says that `x` is the invariant `J_L(Ω)`, at the value `v` of the
quantum parameter, of the closure `L` of the braid `β` whose component `c` carries the colour `Ω c`:
the value at `Ω` of the function, linear in each colour, that is the coloured invariant of the
closure when the components carry modules `V_μ`.  The components are the cycles of the permutation
of the braid.

See more: habiro-le-unified-simple-lie p.92
See more: habiro-le-unified-simple-lie p.91
Convention: `s` is the root of `v` that enters the braiding, as in `Export.IsColouredBraidInvariant`; the closure has the blackboard framing; in any commutative ring. -/
def IsColourValue (v s : kˣ) {n : ℕ} (β : Braid.BraidGroup n)
    (Ω : Quotient (Equiv.Perm.SameCycle.setoid (Braid.BraidGroup.toPerm n β)) → lieColours C k)
    (x : k) : Prop :=
  ∃ J : MultilinearMap k
      (fun _ : Quotient (Equiv.Perm.SameCycle.setoid (Braid.BraidGroup.toPerm n β)) =>
        lieColours C k) k,
    (∀ μ : Quotient (Equiv.Perm.SameCycle.setoid (Braid.BraidGroup.toPerm n β)) →
        {μ : I → ℤ // C.IsDominant μ},
      Export.IsColouredBraidInvariant C v s β (fun p => (μ (Quotient.mk _ p)).1)
        (J fun c => moduleColour C k (μ c))) ∧
    J Ω = x

end Published3
