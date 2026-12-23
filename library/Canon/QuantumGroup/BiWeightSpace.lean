/-
Bi-weight spaces of the Hopf dual of a quantized enveloping algebra.
-/
import Canon.QuantumGroup.Basic
import Canon.Lemmas.QuantumGroup.CartanDatum
import Canon.QuantumInvariant.WeightForm
import Canon.RingTheory.HopfAlgebra.Quantized.CoordinateRing

/-!
# Bi-weight spaces of the Hopf dual

Let `U` be the quantized enveloping algebra of a Cartan datum `C` of finite type whose torus `K ν`
is indexed by the weight lattice `P`, with symmetrizers for which the invariant form is integral on
`P`.  The two-sided regular action of `U` on its dual restricts to the Hopf dual `U°`, and the
elements `K ν` act there diagonally on both sides.

## Main definitions

* `QuantumGroup.Uq.biWeightSpace k q hC γ δ`: the bi-weight space `U°_{γ,δ}` of the Hopf dual, the
  joint eigenspace of the `K ν` for the pair of weights `γ`, `δ`.
-/

variable {I : Type*} [Fintype I] [DecidableEq I] {C : QuantumGroup.CartanDatum I}

namespace ComplementaryLemmas.BiWeight

/-- The Cartan datum `C` is of finite type, and its symmetrizers `d i` are chosen so that the form
`(· | ·)` with `(α_i | γ) = d i * ⟨γ, α_i^∨⟩` takes integer values on the weight lattice.  In the
coordinates of the fundamental weights this form is `scaledWeightForm` divided by the determinant
of the Cartan matrix. -/
def HasIntegralForm (C : QuantumGroup.CartanDatum I) : Prop :=
  C.IsFiniteType ∧ ∀ x y : I → ℤ, C.index ∣ C.scaledWeightForm x y

/-- The integer `(x | y)`, for weights `x` and `y`. -/
def HasIntegralForm.form (hC : HasIntegralForm C) (x y : I → ℤ) : ℤ :=
  (C.scaledWeightForm x y).divExact C.index (hC.2 x y)

end ComplementaryLemmas.BiWeight

namespace QuantumGroup

variable (k : Type*) [Field k] (q : kˣ)

/-- The bi-weight space `U°_{γ,δ}` of the Hopf dual of the quantized enveloping algebra
`U = Uq k q (LatticeDatum.weightLattice C)`, the algebra with generators `E i`, `F i` and `K ν`
for `ν` in the weight lattice `P`.  It is the space of all linear forms `f` on `U` that lie in
the Hopf dual `U°` (`Algebra.restrictedDual`: `f` vanishes on a two-sided ideal of finite
codimension) and satisfy `K μ • f • K ν = q ^ ((ν | γ) + (μ | δ)) f` for all weights `ν`, `μ`,
where `(Y • f • X) u = f (X u Y)` is the regular bimodule action
(`Algebra.regularBimoduleAction`); in other words `f (K ν * u * K μ) = q ^ ((ν | γ) + (μ | δ)) f u`
for all `u`.  Here `(· | ·)` is the symmetric form on `P` with `(α_i | γ) = d i * ⟨γ, α_i^∨⟩`.  As
in the source, the Cartan matrix is of finite type and the `d i` are chosen so that this form takes
integer values on `P`.

See more: standard textbooks
See more: berenstein-zelevinsky-quantum-cluster p.32
Convention: a weight is the vector of its values on the simple coroots, P = ℤ^I; any field k and unit q stand for ℚ(q) and its indeterminate. -/
noncomputable def Uq.biWeightSpace (hC : ComplementaryLemmas.BiWeight.HasIntegralForm C) (γ δ : I → ℤ) :
    Submodule k (Module.Dual k (Uq k q (LatticeDatum.weightLattice C))) :=
  Algebra.restrictedDual k (Uq k q (LatticeDatum.weightLattice C)) ⊓
    ⨅ (ν : I → ℤ) (μ : I → ℤ),
      LinearMap.ker (Algebra.regularBimoduleAction k (Uq.K k q (LatticeDatum.weightLattice C) μ)
          (Uq.K k q (LatticeDatum.weightLattice C) ν) -
        ((q ^ (hC.form ν γ + hC.form μ δ) : kˣ) : k) • LinearMap.id)

end QuantumGroup
